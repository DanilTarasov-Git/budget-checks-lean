# Replication package: which budget checks protect voter representation?

Supplement to the Kimi for Science application of Danil M. Tarasov (HSE University). The research plan is `Tarasov_Research_Plan.pdf` (in the repository root). This package reproduces every number in it.

## Requirements

- Python 3.10+ with assertions enabled. `symbolic.py --milp` also needs NumPy and SciPy (HiGHS).
- Lean 4.8.0, pinned in `lean-toolchain`. The Lean files import only the core distribution (no Mathlib).

## Commands

Run inside this folder.

```sh
# 1. Offline checks of the Ursynów inputs, one-price blocks, the PLN 50 pair example and 1,344 small instances
python3 reproduce.py

# 2. Same, plus direct ballot replay from the pinned Pabulib archive and the Lean build of Audit.lean
python3 reproduce.py --download --lean

# 3. Two-price Lean certificate (Joint.lean imports Audit)
lean -o Audit.olean Audit.lean
LEAN_PATH=. lean Joint.lean

# 4. Five-district two-price search with an independent cell checker and an exact MILP cross-check
python3 symbolic.py --download --milp --output new_witnesses.csv
```

Expected output: `verification.txt` (steps 1–2), `joint_verification.txt` (step 3), `district_results.txt` and `witnesses.csv` (step 4). On 9 December 2026 step 4 was rerun from a clean copy. The log and the 1 MB witness table matched the stored files byte for byte.

## Files

| File | Role |
|---|---|
| `Audit.lean` | Funding rule as a Boolean decision vector over an ordered list; exhaustive block certificate for one price; exact maximum of 67 lost ballots for the Ursynów lighting estimate; PLN 50 interaction example |
| `Joint.lean` | Two simultaneous prices (projects 244 and 651, each within ±5%): loss ≤ 67 for every pair, loss ≤ 26 once lighting is confirmed, sharp witnesses, and `review_iff`: for any tolerance 26–66 a check list over these two estimates is sufficient exactly when it contains lighting |
| `reproduce.py` | Rebuilds Lean inputs from Pabulib, replays ballots, compares the 17-pattern histogram with direct counts |
| `symbolic.py` | Deterministic branch-on-affordability partition of each two-price box into decision regions; minimum check lists by exact recursion and by MILP |
| `check_regions.py` | Independent verifier of each region: recomputes every prefix decision from interval extrema and counts lattice points |
| `ursynow_pilot.py` | Shared replay functions |
| `ursynow_projects.csv` | Ursynów 2020 project list in priority order |
| `sources.csv` | Pabulib version IDs and SHA-256 of the five Warsaw 2020 district files |
| `witnesses.csv` | For every one- and two-estimate change in five districts: worst loss and a price vector attaining it |

## Model and scope

Approvals, eligibility, the budget and priority (descending votes, ascending ID on ties) are fixed. Projects with fewer than 50 votes are ineligible, as in the recorded outcome. Each scenario moves one or two estimates within ±5% of baseline, in integer grosz. A ballot is covered if at least one approved project is funded. Loss is the number of baseline-covered ballots left with no funded approved project. A check list confirms its estimates at baseline. The results describe sensitivity of the recorded allocation. They are not a legal reading of Warsaw rules or a forecast of real price errors.

## Authorship

The research direction is Danil M. Tarasov's. ChatGPT (Codex) and Claude assisted with the prototype, code, formalization and typesetting. Kimi reviewed earlier versions of the proposal. Controlled Kimi proof runs and independent specialist review are planned work.
