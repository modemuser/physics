# Lab notes: BoxesTheSpineEarns (Batch 4, Part F1)

## Searched first

1. `.venv/bin/python scripts/registry.py find "named box"` -> 6 records (`CRY-457`, `CRY-570`, `CRY-588`, `CRY-595`, `CRY-615`, `CRY-617`), showing the `Attach/` naming/earning rules and `whole` status semantics.
2. `.venv/bin/python scripts/registry.py find "standing whole"` -> 0 records.
3. `.venv/bin/python scripts/seen.py "named box"` -> hits in `notes/lab_notes.md`, `notes/map-audit-2026-12-01-evening.md`, `notes/tag-review-quantum-block-2026-12-01.md`, `registry/results/crystal.jsonl`, `sims/run1791/lab_notes.md`.
4. `.venv/bin/python scripts/seen.py "standing whole"` -> 1 hit in `notes/lab_notes.md` (old BOT-118 wording).
5. `ls` confirmed `sims/batch4/BoxesTheSpineEarns`, `notes/batch4/BoxesTheSpineEarns.md`, and `notes/batch4/BoxesTheSpineEarns.json` did not exist.

## What is tested and why

We enumerate every record in `registry/results/crystal.jsonl` carrying a `"name"` field, compute its current standing (`status`, `whole` flag, `fill_level` via `scripts/registry.py`'s rule, attached `part_of` records, `lean` / `target_lean` entries, and `scripts/named_stands.json` summary), and cross-reference against:
- `registry/headlines.json` and `spine/*.md`
- Records `CRY-780` through `CRY-860`
- Exact Lean theorem statements in `Physics/Attach/` and `Physics/Storeys/`

This ensures zero non-whole named boxes are missed and each candidate is strictly classified under the rule in `the working rules` ("the Lean statement must really be the named law, not a neighbour of it") into F1's four buckets:
- **(a)** Already earned by a Lean theorem (`Storeys/` or `Attach/`) stating the textbook law on the tower's objects -> proposed standing `'whole'`
- **(b)** Earned in part -> which part, by which record, and what is missing
- **(c)** Waits on one of the definitions (temperature and a crowd CRY-858, charge as a source of turns CRY-859, bound state, many identical walkers, counts that change in time, what a reading is, amounts on Higgs-shaped roots, growth)
- **(d)** A constant that needs a running or a scale

## Predictions (before running `audit_boxes.py`)

1. There will be ~125-135 named records in `crystal.jsonl`, with ~25-35 already whole (`fill_level == 3`) and ~95-110 not whole.
2. Among F1's explicit candidates:
   - `CRY-111` (Tolman's law) and `CRY-168` (leading Lorentz defect) may already be whole in `crystal.jsonl` (let's verify exact `whole`/`fill_level` and Lean theorem!).
   - `CRY-091` (Heisenberg, `CRY-821`) has a proven `part_of` (`HeisenbergLimitOnTheRing`) with `sigma_x sigma_p >= 1/2` for circular momentum spread `(1-s)/s`, so it will be either (b) earned in part (missing the Taylor equivalence `(1-s)/s ~ Var(p)` in Lean / 3D space) or (a) depending on strictness against the textbook law. Let's inspect `HeisenbergLimitOnTheRing.lean` directly.
   - `CRY-092` (Ehrenfest, `CRY-755`, `CRY-771`, `CRY-801`): (b) earned in part, because `EhrenfestManyTicks` is for an abstract free step `F` commuting with `K`, which the moving pair tick does not satisfy.
   - `CRY-072` (Fresnel's drag, `CRY-762`): (b) earned in part, because `FresnelDragFromTheBoost` proves velocity addition for `C(U)` in a field region, not light in a moving medium.
   - `CRY-108` (Fermion doubling): (b) or open/neighbour — `WeylPointsInPairsOnTheTick` (`CRY-765`) is a neighbour on the combined tick (`CRY-636` is computed).
   - `CRY-105` (Coulomb), `CRY-104` (Reissner-Nordstrom), `CRY-159` (Aharonov-Bohm), `CRY-110` (Boltzmann's distribution): wait on `CRY-858`/`CRY-859` definitions (plus Lean proofs) -> (b)/(c).
   - `CRY-157` (Three generations), `CRY-344` (Weak mixing angle): (b)/(c) and (d) respectively.

## Results

1. `audit_boxes.py` found **132** named records in `registry/results/crystal.jsonl`: **43** already whole (`fill_level == 3`) and **89** non-whole (19 at `fill_level == 2`, 4 at `fill_level == 1`, and 66 at `fill_level == 0`).
2. Predictions check:
   - Confirmed: `CRY-111` (Tolman's law, `TolmanOnTheShares.tolman_on_the_shares`) and `CRY-168` (Lorentz violation on a net, `LeadingLorentzViolationOnTheWalk.leading_lorentz_violation`) and `CRY-010` (`sin^2 theta_W = 3/8` at full symmetry) are ALREADY `'whole'` in `crystal.jsonl`.
   - Confirmed: `CRY-091` (Heisenberg, `CRY-821`) is **(b) earned in part** because `HeisenbergLimitOnTheRing.lean` explicitly states the circular `(1-s)/s` spread is not proven equal to ordinary `<p^2> - <p>^2` in Lean and it is 1D ring only.
   - Confirmed: `CRY-092` (Ehrenfest), `CRY-072` (Fresnel's drag), `CRY-108` (fermion doubling), `CRY-094` (special relativity: defect + full group), `CRY-358` (number of generations) are **(b) earned in part**.
   - Confirmed: `CRY-105` (Coulomb), `CRY-159` (Aharonov-Bohm) are **(b) earned in part** (`CRY-750`/`CRY-795`, `CRY-807` on tower objects) and wait on **(c)** `CRY-859`; `CRY-104` (Reissner-Nordstrom), `CRY-107` (Lorentz force), `CRY-153` (pair creation), `CRY-151` (photon — `CRY-622` superseded, `CRY-804` wrong sector), `CRY-114`, `CRY-167`, `CRY-177` (`CrowdTemperature.lean` is pure `Mathlib` without tower objects) are **(c) `'open'`** under the uniform Lean-on-tower-objects criterion (`'in part'` `(b)` requires at least one earned partial Lean theorem on tower objects).
   - Confirmed: `CRY-344` (weak mixing angle at low energy) is **(d) needs running/scale**.
   - Zero of the 89 non-whole boxes qualify to flip to `'whole'` under the strict textbook-law rule.
3. `generate_classification.py` cross-checked all 89 records, verified every cited record ID and `Storeys/`/`Attach/` theorem name, and generated `notes/batch4/BoxesTheSpineEarns.json` and `notes/batch4/BoxesTheSpineEarns.md` (`a=0`, `b=26`, `c=55`, `d=8`).

## Slips and limits

- Initially predicted ~25-35 whole boxes; actual count is 43.
- Read-only audit: `crystal.jsonl`, `LOG.md`, and all existing Lean/registry files were left untouched.
