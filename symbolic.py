"""Exact two-price search, independent cover checks and district replication."""

import argparse
import csv
import hashlib
import itertools
from collections import Counter
from functools import lru_cache
from pathlib import Path
from urllib.request import urlopen

from ursynow_pilot import project_from_row, coverage_mask, sweep, BUDGET
from reproduce import compare_histogram
from check_regions import verify_cell

ROOT = Path(__file__).resolve().parent


def read_pool(raw):
    meta, rest = raw.decode("utf-8-sig").replace("\r", "").split("\nPROJECTS\n")
    projects, ballots = rest.split("\nVOTES\n")
    fields = dict(line.split(";", 1) for line in meta.splitlines() if ";" in line)
    rows = list(
        map(project_from_row, csv.DictReader(projects.splitlines(), delimiter=";"))
    )
    masks = {p.id: 0 for p in rows}
    assert len(masks) == len(rows) == int(fields["num_projects"])
    count = 0
    for row in csv.DictReader(ballots.splitlines(), delimiter=";"):
        for key in set(row["vote"].split(",")):
            if key:
                masks[int(key)] |= 1 << count
        count += 1
    assert count == int(fields["num_votes"])
    assert all(masks[p.id].bit_count() == p.votes for p in rows)
    order = sorted((p for p in rows if p.votes >= 50), key=lambda p: (-p.votes, p.id))
    budget = int(fields["budget"]) * 100
    original = {p.id for p in rows if p.selected}
    assert replay(order, budget, {}) == original
    return order, budget, masks, original, count


def replay(order, budget, changes):
    winners = set()
    for p in order:
        price = changes.get(p.id, p.cost)
        if price <= budget:
            winners.add(p.id)
            budget -= price
    return winners


def witness(bounds):
    """Integer point in the intersection of bounds on x, y and x+y."""
    (xl, xu), (yl, yu), (sl, su) = bounds
    total = max(sl, xl + yl)
    if xl > xu or yl > yu or total > min(su, xu + yu):
        return None
    x = max(xl, total - yu)
    return x, total - x


def regions(order, budget, keys, ranges):
    """Yield a disjoint exhaustive partition. Variable bit 1 denotes x, bit 2 denotes y."""
    x, y = ranges
    start = (x, y, (x[0] + y[0], x[1] + y[1]))
    flags = {key: 1 << i for i, key in enumerate(keys)}
    pending = [(0, budget, 0, (), start)]
    while pending:
        index, residual, spent, winners, bounds = pending.pop()
        while index < len(order):
            p = order[index]
            index += 1
            flag = flags.get(p.id, 0)
            threshold = residual - (0 if flag else p.cost)
            active = spent | flag
            if active == 0:
                if threshold >= 0:
                    residual = threshold
                    winners += (p.id,)
                continue
            axis = active - 1
            lo, hi = bounds[axis]
            if hi <= threshold:
                residual, spent, winners = threshold, active, winners + (p.id,)
                continue
            if lo > threshold:
                continue
            left = list(bounds)
            right = list(bounds)
            left[axis] = (lo, threshold)
            right[axis] = (threshold + 1, hi)
            if witness(right) is not None:
                pending.append((index, residual, spent, winners, tuple(right)))
            if witness(left) is None:
                break
            bounds = tuple(left)
            residual, spent, winners = threshold, active, winners + (p.id,)
        else:
            yield bounds, winners


def check_regions():
    """Compare every lattice point with direct replay on small ordered instances."""
    from ursynow_pilot import Project

    checked = 0
    for costs in itertools.product(range(1, 4), repeat=3):
        order = [Project(i, 1, c, False) for i, c in enumerate(costs)]
        for budget, keys in itertools.product(
            range(7), itertools.combinations(range(3), 2)
        ):
            parts = list(regions(order, budget, keys, [(0, 4), (0, 4)]))
            for x, y in itertools.product(range(5), repeat=2):
                matches = [
                    set(w)
                    for bounds, w in parts
                    if all(lo <= v <= hi for (lo, hi), v in zip(bounds, (x, y, x + y)))
                ]
                assert matches == [replay(order, budget, dict(zip(keys, (x, y))))]
                checked += 1
    return checked


def exact_cover(edges):
    """Independent integer recursion. Include a high-degree vertex or all its neighbours."""

    @lru_cache(None)
    def solve(graph):
        if not graph:
            return frozenset()
        counts = Counter(v for edge in graph for v in edge)
        pivot = max(counts, key=counts.get)
        neighbours = frozenset(
            v for edge in graph if pivot in edge for v in edge if v != pivot
        )

        def take(chosen):
            rest = tuple(edge for edge in graph if chosen.isdisjoint(edge))
            return chosen | solve(rest)

        return min(take(frozenset([pivot])), take(neighbours), key=len)

    return solve(tuple(sorted(edges)))


def milp_size(ids, bad):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp

    if not bad:
        return 0
    matrix = np.array([[int(v in edge) for v in ids] for edge in bad])
    n = len(ids)
    answer = milp(
        np.ones(n),
        integrality=np.ones(n),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(matrix, 1, np.inf),
        options={"mip_rel_gap": 0.0},
    )
    assert answer.success and answer.mip_gap == 0
    selected = {i for i, value in zip(ids, answer.x) if value > 0.5}
    assert all(not selected.isdisjoint(edge) for edge in bad)
    return len(selected)


def scan(order, budget, masks, original, count, district, output, use_milp):
    ids = sorted(p.id for p in order)
    costs = {p.id: p.cost for p in order}
    baseline = coverage_mask(original, masks)

    @lru_cache(None)
    def loss(winners):
        return (baseline & ~coverage_mask(winners, masks)).bit_count()

    maxima = {}
    for size in (1, 2):
        for keys in itertools.combinations(ids, size):
            ranges = [(costs[i] * 95 // 100, costs[i] * 105 // 100) for i in keys]
            if size == 1:
                ranges.append((0, 0))
            best = -1
            leaves = 0
            seen = set()
            points = 0
            for bounds, winners in regions(order, budget, keys, ranges):
                # Different verified decisions cannot overlap on a deterministic rule.
                signature = frozenset(winners)
                assert signature not in seen
                seen.add(signature)
                points += verify_cell(order, budget, keys, ranges, bounds, winners)
                leaves += 1
                value = loss(winners)
                if value > best:
                    best, point = value, witness(bounds)
            assert points == (ranges[0][1] - ranges[0][0] + 1) * (
                ranges[1][1] - ranges[1][0] + 1
            )
            changes = dict(zip(keys, point))
            assert all(lo <= changes[k] <= hi for k, (lo, hi) in zip(keys, ranges))
            assert loss(tuple(sorted(replay(order, budget, changes)))) == best
            maxima[keys] = best
            output.writerow(
                [
                    district,
                    *keys,
                    *([""] if size == 1 else []),
                    best,
                    point[0],
                    point[1] if size == 2 else "",
                    leaves,
                ]
            )
    if district == "Ursynów":
        assert maxima[244, 651] == 67 and maxima[244,] == 26
        blocks = list(sweep(order, 651, BUDGET, 93625000, 105575000))
        assert len(blocks) == 49
        compare_histogram(order, blocks, masks, original)
    ranking = sorted(ids, key=lambda i: (-costs[i], i))
    print(
        district,
        "eligible",
        len(ids),
        "ballots",
        count,
        "winners",
        len(original),
        "covered",
        baseline.bit_count(),
        "max loss",
        max(maxima.values()),
    )
    for t in (0, 25, 50):
        bad = [keys for keys, v in maxima.items() if v > t]
        forced = {k[0] for k in bad if len(k) == 1}
        edges = [k for k in bad if forced.isdisjoint(k)]
        chosen = forced | set(exact_cover(edges))
        assert all(not chosen.isdisjoint(k) for k in bad)
        if use_milp:
            assert milp_size(ids, bad) == len(chosen)
        first = set(ranking[: len(chosen)])
        remaining = max(
            (v for k, v in maxima.items() if first.isdisjoint(k)), default=0
        )
        worst = max((v for k, v in maxima.items() if chosen.isdisjoint(k)), default=0)
        assert worst <= t
        if district == "Wola" and t == 25:
            packing = [
                (2157, 781),
                (1973, 1784),
                (1132, 1610),
                (1961, 384),
                (2158, 252),
            ]
            assert all(tuple(sorted(pair)) in edges for pair in packing)
            assert len(forced.union(*packing)) == len(forced) + 2 * len(packing)
            assert len(forced) + len(packing) == len(chosen)
            print("Lower bound from disjoint harmful supports", sorted(forced), packing)
        print(
            "limit",
            t,
            "forced",
            len(forced),
            "residual edges",
            len(edges),
            "minimum",
            len(chosen),
            "achieved worst",
            worst,
            "cost-first worst",
            remaining,
            "one optimum",
            sorted(chosen),
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--download", action="store_true")
    source.add_argument(
        "--data", type=Path, help="Directory of pinned files named VERSION.pb"
    )
    parser.add_argument(
        "--milp", action="store_true", help="Cross-check with SciPy/HiGHS"
    )
    parser.add_argument(
        "--output", type=Path, required=True, help="New CSV path for witnesses"
    )
    args = parser.parse_args()
    print("Exhaustive points checked", check_regions())
    print("MILP cross-check enabled", args.milp)
    with args.output.open("x", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            ["district", "first", "second", "max_loss", "x_grosz", "y_grosz", "regions"]
        )
        for row in csv.DictReader((ROOT / "sources.csv").read_text().splitlines()):
            version = row["version"]
            if args.download:
                with urlopen(
                    "https://pabulib.org/download-version/" + version, timeout=60
                ) as response:
                    raw = response.read()
            else:
                raw = (args.data / (version + ".pb")).read_bytes()
            assert hashlib.sha256(raw).hexdigest() == row["sha256"]
            scan(*read_pool(raw), row["district"], writer, args.milp)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
