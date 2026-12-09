"""Replay the formal pilot. Python 3.10+ and the standard library suffice."""
import argparse
import ast
import csv
import re
import subprocess
from collections import Counter
from dataclasses import replace
from itertools import combinations, groupby, permutations, product
from pathlib import Path
from statistics import median
from urllib.request import urlopen

from ursynow_pilot import (
    BUDGET, DATA_URL, ESTIMATE, LIGHTING_ID, ballot_masks, check_small_cases,
    coverage_mask, fund, project_from_row, sweep,
)

ROOT = Path(__file__).resolve().parent
LOW, HIGH = 94_620_000, 104_580_000
WITNESS = 98_000_000


def lean_list(name):
    source = (ROOT / "Audit.lean").read_text()
    match = re.search(r"^def " + name + r" : List [^\n]+? := (\[.*?\])(?=\n(?:\n|def |theorem ))",
                      source, re.M | re.S)
    return ast.literal_eval(match[1].replace("true", "True").replace("false", "False"))


def interaction(order, original):
    def replay(a, b):
        revised = [replace(p, cost=p.cost + {244: a, 1752: b}.get(p.id, 0)) for p in order]
        return fund(revised, LIGHTING_ID, ESTIMATE, BUDGET)[0]
    assert replay(5000, 0) == replay(0, 5000) == original
    joint = replay(5000, 5000)
    assert original - joint == {1921} and joint - original == {2068, 2075}
    print("Two PLN 50 increases individually preserve all winners. Together they replace 1921 with 2068 and 2075.")
    for pair in combinations(original, 2):
        revised = [replace(p, cost=p.cost + 5000) if p.id in pair else p for p in order]
        price = ESTIMATE + (5000 if LIGHTING_ID in pair else 0)
        assert fund(revised, LIGHTING_ID, price, BUDGET)[0] == joint
    print("All 231 pairs of baseline winners give the same allocation at joint increases of PLN 50 each.")
    return joint


def compare_histogram(order, blocks, masks, original):
    common = frozenset.intersection(*(w for _, _, w in blocks))
    varying = frozenset.union(*(w for _, _, w in blocks)) - common
    exposed = coverage_mask(original, masks) & ~coverage_mask(common, masks)
    patterns = Counter()
    for bit in range(exposed.bit_length()):
        if exposed >> bit & 1:
            slots = tuple(i for i, p in enumerate(order) if p.id in varying and masks[p.id] >> bit & 1)
            patterns[slots] += 1
    assert len(common) == 19 and len(varying) == 8 and exposed.bit_count() == 79
    assert dict(patterns) == {tuple(k): n for k, n in lean_list("patterns")}
    for _, _, w in blocks:
        loss = sum(n for slots, n in patterns.items() if all(order[i].id not in w for i in slots))
        assert loss == (coverage_mask(original, masks) & ~coverage_mask(w, masks)).bit_count()
    print(f"All 17 aggregate pattern counts and all {len(blocks)} losses agree with direct ballot replay.")


def report(order, blocks, original, joint, raw):
    masks, n = ballot_masks(raw, order)
    baseline = coverage_mask(original, masks)
    assert baseline.bit_count() == 8733
    compare_histogram(order, blocks, masks, original)
    def loss(w):
        return (baseline & ~coverage_mask(w, masks)).bit_count()
    assert loss(joint) == 26
    print(f"Joint loss {loss(joint)}. Baseline coverage {baseline.bit_count()}/{n}.")
    for x in [LOW, WITNESS, ESTIMATE, HIGH]:
        w = fund(order, LIGHTING_ID, x, BUDGET)[0]
        print(f"Price {x} grosz, lost {loss(w)}, gained {(coverage_mask(w,masks) & ~baseline).bit_count()}.")
    assert max(loss(w) for _, _, w in blocks) == 67
    assert [loss(fund(order, LIGHTING_ID, x, BUDGET)[0]) for x in (LOW, WITNESS, HIGH)] == [38,67,32]
    maxima, missed, changed = [], [], 0
    for p in order:
        assert p.cost % 100 == 0
        parts = list(sweep(order, p.id, BUDGET, p.cost * 95 // 100, p.cost * 105 // 100))
        losses = [loss(w) for _, _, w in parts]
        maxima.append(max(losses))
        changed += len(parts) > 1
        if max(losses) > max(losses[0], losses[-1]):
            missed.append(p.id)
    assert (changed, sum(v > 0 for v in maxima), median(maxima), sorted(missed)) == (22,22,0,[128,651,915,1497])
    print(f"121 one-price bands. Winners change in {changed}. Positive maximum loss in 22. Median maximum {median(maxima)}. Endpoint misses {sorted(missed)}.")
    groups = [list(g) for _, g in groupby(order, key=lambda p:p.votes)]
    checked = 0
    for variant in product(*(permutations(g) for g in groups)):
        alt = [p for g in variant for p in g]
        other = list(sweep(alt, LIGHTING_ID, BUDGET, LOW, HIGH))
        assert other == blocks
        checked += 1
    assert checked == 8
    print("All eight tie orders give the same lighting sweep.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--pb", type=Path)
    source.add_argument("--download", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with (ROOT / "ursynow_projects.csv").open() as f:
        order = sorted(map(project_from_row, csv.DictReader(f)), key=lambda p:(-p.votes,p.id))
    assert len(order) == len({p.id for p in order}) == 121 and min(p.votes for p in order) >= 50
    assert [order[i].id for i in (0,1,3,22,30)] == [244,1752,LIGHTING_ID,1184,1921]
    assert [p.cost for p in order] == lean_list("before651") + [ESTIMATE] + lean_list("after651")
    assert [p.selected for p in order] == lean_list("recorded")
    original, balance = fund(order, LIGHTING_ID, ESTIMATE, BUDGET)
    assert original == {p.id for p in order if p.selected} and len(original) == 22 and balance == 8100
    blocks = list(sweep(order, LIGHTING_ID, BUDGET, LOW, HIGH))
    assert [b for _, b, _ in blocks] == lean_list("ends")
    assert len(blocks) == len({w for _, _, w in blocks}) == 41
    print(f"{HIGH-LOW+1:,} prices, 41 distinct allocations, 22 baseline winners. Lean inputs match.")
    joint = interaction(order, original)
    check_small_cases()
    if args.download or args.pb:
        if args.download:
            with urlopen(DATA_URL, timeout=60) as response:
                raw = response.read()
        else:
            raw = args.pb.read_bytes()
        report(order, blocks, original, joint, raw)
    else:
        print("Use --download or --pb FILE for ballot checks.")
    if args.lean:
        version = subprocess.check_output(["lean","--version"], cwd=ROOT, text=True)
        assert "version 4.8.0," in version
        print(version.strip())
        log = subprocess.check_output(["lean","Audit.lean"], cwd=ROOT, text=True)
        assert "sorry" not in log and log.count("'Budget.") == 7
        print(log.strip())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    main()
