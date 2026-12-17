# Run 2796: Full Pairwise Covering Array and Rescuing Pairs (18 Dec)

Branch `gem/2796`, branched from `cloud` tip (`d756d71b`, after `gem/2795` landed at `19223ac0` / `d9635c1b`, three unread settings got targets at `7e09cf0f`, and method docs updated at `d756d71b`). Aim:
- **Step A**: Make `tools/covering_array.py` cleanly resumable (skipping completed `(row, module)` jobs and Stage-2 localizations), fix `<module>`-abort masking in `compute_interaction_from_cmp`, carry over run 2795's 1,539 Stage-1 jobs and 368 Stage-2 localizations, run all 130 stratified rows (Tier 1 + Tier 2), and localize Stage-2 candidates in priority order ((a) `rescued:` interactions, (b) cross-side pairs, (c) remaining) within the 12-hour budget.
- **Step B**: Investigate every cross-side (and non-numerics, non-family) rescuing pair on `config.py` and the rescued tests, scan 2D value grids on the rescued tests to find candidate algebraic combinations (product, ratio, sum, difference, or none), pin genuine grid-wide invariants as RED-first tests in `src/python/physics/tests/test_se_rescue_relations.py`, and add `kind: "lead"` records in `registry/results/crystal.jsonl` (never changing defaults or removing settings).

## Searched first

- `scripts/registry.py find covering array rescue interaction`: 2 records hold at least half (`CRY-NEW-578` for run 2795's audit and `CRY-NEW-576` for run 2785's fuzzing; 0 records yet analyze what the covering array's rescuing pairs hide as equations/relations between settings).
- `scripts/seen.py covering_array rescued`: 1 line holds at least most (`CRY-NEW-578` in `registry/results/crystal.jsonl`).

## Tested

1. `tools/covering_array.py` + `src/python/physics/tests/test_se_covering_array.py` (`LEVEL = 1`) — resumable per-(row, module) and Stage-2 execution, prioritized Stage-2 ordering (rescued -> cross-side -> rest), `<module>`-abort masking fix in `compute_interaction_from_cmp`, pair kind classification (`both_numerics`, `one_family`, `across_sides`, `same_side`), and full 130-row + Stage-2 run seeded from `sims/run2795/covering_array.json`.
2. `tools/rescue_relations.py` + `src/python/physics/tests/test_se_rescue_relations.py` (`LEVEL = 1`) — grid scans and algebraic invariant tests for genuine cross-side rescuing pairs (written RED first before implementing checks).

## Predictions (written before running Step A.2)

1. **Step A (Full covering array)**:
   - Carrying over run 2795's 1,539 jobs leaves 6,979 unique `(row, module)` jobs across rows 21–130 (Tier 1 + Tier 2), which will complete all 130 rows in ~3.0–3.5 hours wall at 8 workers, leaving ~6 hours for Stage-2 localization.
   - Fixing `<module>`-abort masking in `compute_interaction_from_cmp` will eliminate false `rescued:` entries caused by import/module crashes or timeouts (`weak_per_day=0` crashing `<module>`, `chronon_placement=unit` timing out `<module>`, `a_B=6.0/8.0` timing out `<module>`), reducing run 2795's 38 apparent rescues to genuine test-level rescues while full 130-row + Tier-2 execution will uncover at least 150+ new epistatic interactions and additional genuine rescues (especially involving Tier-2 hubs `tick_element` and `reflection_order` and cross-side pairs).
2. **Step B (What each rescue hides)**:
   - Cross-side rescues involving `reading_share + weak_per_day` (in `modem.test_seesaw`) and `gravity_halvings / gravity_full_turn + weak_per_day` will trace either to `<module>` crashes at `weak_per_day=0` or to discrete coupling-sum/exponent equations in `modem.modulation.tick_laws` / `modem.projection`, whereas `entropic_constraint` with `mass_angle` / `net_box_L` and `a_B` with `gravity_base_field` will reflect either discrete regime switches or scale combinations on the net atom / water views.
   - Numerics pairs (`fk_alpha + fk_dtau`, `net_box_L + net_levels_k`, `a_B + g`) and single-family pairs (`chart_*`) will show standard numerical convergence/discretization or shared-formula trade-offs.
