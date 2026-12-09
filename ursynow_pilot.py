"""Reproduce the Ursynów 2020 cost audit. All arithmetic uses integer grosz."""

import argparse
import csv
import hashlib
from collections import defaultdict
from dataclasses import dataclass
from itertools import groupby, permutations, product
from pathlib import Path
from urllib.request import urlopen


DATA_URL = "https://pabulib.org/download-version/3267"
DATA_SHA256 = "4bf915b1ccdfea764a3de5166dff169f0deea1298052bf850eed17b445349504"
BUDGET = 498_668_200
ESTIMATE = 99_600_000
CONTRACT = 32_659_206
LIGHTING_ID = 651
MIN_APPROVALS = 50


@dataclass(frozen=True)
class Project:
    id: int
    votes: int
    cost: int
    selected: bool


def project_from_row(row):
    return Project(int(row["project_id"]), int(row["votes"]),
                   100 * int(row["cost"]), row["selected"] == "1")


def fund(order, changed_id, price, budget):
    winning = set()
    for project in order:
        cost = price if project.id == changed_id else project.cost
        if cost <= budget:
            winning.add(project.id)
            budget -= cost
    return frozenset(winning), budget


def price_interval(order, changed_id, budget, winning):
    """For a given allocation, solve all prefix inequalities in one price."""
    lower, upper = 1, None
    fixed_prefix_cost = 0
    variable_in_prefix = False
    for project in order:
        variable = project.id == changed_id
        fixed = fixed_prefix_cost + (0 if variable else project.cost)
        selected = project.id in winning
        if variable or variable_in_prefix:
            if selected:
                bound = budget - fixed
                upper = bound if upper is None else min(upper, bound)
            else:
                lower = max(lower, budget - fixed + 1)
        else:
            assert selected == (fixed <= budget)
        if selected:
            if variable:
                variable_in_prefix = True
            else:
                fixed_prefix_cost += project.cost
    return lower, upper


def sweep(order, changed_id, budget, start, end):
    """Partition an inclusive price range into constant-allocation intervals."""
    while start <= end:
        selected, _ = fund(order, changed_id, start, budget)
        lower, upper = price_interval(order, changed_id, budget, selected)
        assert lower <= start and (upper is None or start <= upper)
        end_of_run = end if upper is None else min(end, upper)
        assert fund(order, changed_id, end_of_run, budget)[0] == selected
        if end_of_run < end:
            assert fund(order, changed_id, end_of_run + 1, budget)[0] != selected
        yield start, end_of_run, selected
        start = end_of_run + 1


def ballot_masks(raw, expected_table):
    """Process only selections. Do not retain voter IDs or other attributes."""
    assert hashlib.sha256(raw).hexdigest() == DATA_SHA256
    text = raw.decode("utf-8-sig").replace("\r\n", "\n")
    projects, ballots = text.split("PROJECTS\n", 1)[1].split("VOTES\n", 1)
    parsed = [project_from_row(row) for row in csv.DictReader(projects.strip().splitlines(), delimiter=";")]
    assert sorted(parsed, key=lambda project: project.id) == sorted(expected_table, key=lambda project: project.id)
    known_projects = {project.id for project in parsed}
    masks = defaultdict(int)
    count = 0
    for row in csv.DictReader(ballots.strip().splitlines(), delimiter=";"):
        chosen = {int(value) for value in row["vote"].split(",") if value.strip()}
        assert chosen and chosen <= known_projects
        bit = 1 << count
        for project_id in chosen:
            masks[project_id] |= bit
        count += 1
    assert count == 10_105
    return masks, count


def coverage_mask(winning, masks):
    coverage = 0
    for project_id in winning:
        coverage |= masks[project_id]
    return coverage


def check_small_cases():
    # Every price is replayed to check partitions, including exact affordability,
    # repeated scores, budget zero, and candidates that are never funded.
    instances = 0
    for cost_a, cost_b, cost_c in product(range(1, 5), repeat=3):
        order = [Project(i, 2, cost, False) for i, cost in enumerate((cost_a, cost_b, cost_c))]
        for budget, changed_id in product(range(7), range(3)):
            results = list(sweep(order, changed_id, budget, 1, 8))
            expanded = [winning for low, high, winning in results for _ in range(low, high + 1)]
            brute = [fund(order, changed_id, price, budget)[0] for price in range(1, 9)]
            assert expanded == brute
            instances += 1
    assert list(sweep([], 0, 0, 1, 1)) == [(1, 1, frozenset())]
    print(f"Exact replay matched on {instances} small instances and a degenerate case.")


def main(raw):
    with Path(__file__).with_name("ursynow_projects.csv").open(newline="", encoding="utf-8") as handle:
        projects = [project_from_row(row) for row in csv.DictReader(handle)]
    eligible = [project for project in projects if project.votes >= MIN_APPROVALS]
    order = sorted(eligible, key=lambda project: (-project.votes, project.id))
    assert len(order) == len(projects) == 121
    assert next(project for project in order if project.id == LIGHTING_ID).cost == ESTIMATE
    actual, original_remaining = fund(order, LIGHTING_ID, ESTIMATE, BUDGET)
    revised, revised_remaining = fund(order, LIGHTING_ID, CONTRACT, BUDGET)
    assert actual == {project.id for project in projects if project.selected}
    assert len(actual) == 22 and len(revised) == 24
    assert original_remaining == 8_100 and revised_remaining == 314_894
    assert revised - actual == {1567, 2068, 2101} and actual - revised == {1921}

    interval = price_interval(order, LIGHTING_ID, BUDGET, actual)
    segments = list(sweep(order, LIGHTING_ID, BUDGET, CONTRACT, ESTIMATE))
    assert interval == (99_258_101, 99_608_100) and len(segments) == 274
    assert len({winning for _, _, winning in segments}) == len(segments)
    blocks = [tuple(block) for _, block in groupby(order, key=lambda project: project.votes)]
    tie_variants = 0
    for alternative in product(*(permutations(block) for block in blocks)):
        alternative_order = [project for block in alternative for project in block]
        assert fund(alternative_order, LIGHTING_ID, ESTIMATE, BUDGET)[0] == actual
        assert fund(alternative_order, LIGHTING_ID, CONTRACT, BUDGET)[0] == revised
        tie_variants += 1
    assert tie_variants == 8

    print(f"{len(projects)} projects; {len(actual)} recorded winners reproduced; {len(revised)} in the scenario.")
    print(f"Contract-price replay added {sorted(revised - actual)} and dropped {sorted(actual - revised)}.")
    print(f"{tie_variants} tied-project orders agree at the estimate and contract endpoints.")
    print(f"Stable price range (grosz) {interval}; {len(segments)} allocations between the two prices in ID order.")
    if raw is not None:
        masks, count = ballot_masks(raw, projects)
        old_mask = coverage_mask(actual, masks)
        new_mask = coverage_mask(revised, masks)
        gained = (new_mask & ~old_mask).bit_count()
        lost = (old_mask & ~new_mask).bit_count()
        assert (gained, lost, old_mask.bit_count(), new_mask.bit_count()) == (104, 21, 8733, 8816)
        print(f"Of {count:,} ballots, {gained} gain coverage and {lost} lose it.")
        all_covered = [coverage_mask(winning, masks).bit_count() for _, _, winning in segments]
        print(f"Modeled covered ballots over the 274 allocations: {min(all_covered):,} to {max(all_covered):,}.")
    else:
        print("Use --download or --pb to recompute the aggregate ballot coverage.")
    check_small_cases()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--download", action="store_true", help="read the pinned public archive into memory")
    source.add_argument("--pb", type=Path, help="use a local copy of the pinned .pb archive")
    args = parser.parse_args()
    data = args.pb.read_bytes() if args.pb else None
    if args.download:
        with urlopen(DATA_URL, timeout=30) as response:
            data = response.read()
    main(data)
