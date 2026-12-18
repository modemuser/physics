# Run 2796: Full Pairwise Covering Array and Rescuing Pairs (18 Dec)

Branch `gem/2796`, branched from `cloud` tip (`d756d71b`, after `gem/2795` landed at `19223ac0` / `d9635c1b`, three unread settings got targets at `7e09cf0f`, and method docs updated at `d756d71b`; later merged `cloud` tip `228d29c2` after `clean/one-dictionary` at `98816652`). Aim:
- **Step A**: Make `tools/covering_array.py` cleanly resumable (skipping completed `(row, module)` jobs and Stage-2 localizations), fix `<module>`-abort masking in `compute_interaction_from_cmp`, carry over run 2795's 1,539 Stage-1 jobs and 368 Stage-2 localizations, run all 130 stratified rows (Tier 1 + Tier 2), and localize Stage-2 candidates in priority order ((a) `rescued:` interactions, (b) cross-side pairs, (c) remaining) within the 12-hour budget.
- **Step B**: Investigate every cross-side (and non-numerics, non-family) rescuing pair on `config.py` and the rescued tests, scan 2D value grids on the rescued tests to find candidate algebraic combinations (product, ratio, sum, difference, or none), pin genuine grid-wide invariants as RED-first tests in `src/python/physics/tests/test_se_rescue_relations.py`, and add `kind: "lead"` records in `registry/results/crystal.jsonl` (never changing defaults or removing settings).

## Searched first

- `scripts/registry.py find covering array rescue interaction`: 2 records hold at least half (`CRY-NEW-578` for run 2795's audit and `CRY-NEW-576` for run 2785's fuzzing; 0 records yet analyze what the covering array's rescuing pairs hide as equations/relations between settings).
- `scripts/seen.py covering_array rescued`: 1 line holds at least most (`CRY-NEW-578` in `registry/results/crystal.jsonl`).

## Tested

1. `tools/covering_array.py` + `src/python/physics/tests/test_se_covering_array.py` (`LEVEL = 1`) — resumable per-(row, module) and Stage-2 execution, prioritized Stage-2 ordering (rescued -> cross-side -> rest), `<module>`-abort masking fix in `compute_interaction_from_cmp`, pair kind classification (`both_numerics`, `one_family`, `across_sides`, `same_side`), and full 130-row + Stage-2 run seeded from `sims/run2795/covering_array.json`.
2. `tools/rescue_relations.py` + `src/python/physics/tests/test_se_rescue_relations.py` (`LEVEL = 1`) — grid scans and algebraic invariant tests for genuine rescuing pairs (written RED first before implementing checks).

## Predictions (written before running Step A.2)

1. **Step A (Full covering array)**:
   - Carrying over run 2795's 1,539 jobs leaves 6,979 unique `(row, module)` jobs across rows 21–130 (Tier 1 + Tier 2), which will complete all 130 rows in ~3.0–3.5 hours wall at 8 workers, leaving ~6 hours for Stage-2 localization.
   - Fixing `<module>`-abort masking in `compute_interaction_from_cmp` will eliminate false `rescued:` entries caused by import/module crashes or timeouts (`weak_per_day=0` crashing `<module>`, `chronon_placement=unit` timing out `<module>`, `a_B=6.0/8.0` timing out `<module>`), reducing run 2795's 38 apparent rescues to genuine test-level rescues while full 130-row + Tier-2 execution will uncover at least 150+ new epistatic interactions and additional genuine rescues (especially involving Tier-2 hubs `tick_element` and `reflection_order` and cross-side pairs).
2. **Step B (What each rescue hides)**:
   - Cross-side rescues involving `reading_share + weak_per_day` (in `modem.test_seesaw`) and `gravity_halvings / gravity_full_turn + weak_per_day` will trace either to `<module>` crashes at `weak_per_day=0` or to discrete coupling-sum/exponent equations in `modem.modulation.tick_laws` / `modem.projection`, whereas `entropic_constraint` with `mass_angle` / `net_box_L` and `a_B` with `gravity_base_field` will reflect either discrete regime switches or scale combinations on the net atom / water views.
   - Numerics pairs (`fk_alpha + fk_dtau`, `net_box_L + net_levels_k`, `a_B + g`) and single-family pairs (`chart_*`) will show standard numerical convergence/discretization or shared-formula trade-offs.

## Results

1. **Step A.1 — Resumability, priority queue, and `<module>`-abort fix (`tools/covering_array.py`, `test_se_covering_array.py`)**:
   - **Test first**: Added 4 RED tests (`test_covering_array_resumes_skips_done_jobs_and_localizations`, `test_stage2_priority_order_rescued_then_cross_side_then_rest`, `test_module_abort_does_not_fabricate_rescues`, `test_classify_pair_kind_and_rescue_counts`); all 4 failed RED before edits, then passed `8/8 ok` (after pinning `run2796`).
   - **Run 2795 `<module>`-abort audit**: Re-verifying the 20 carried-over run-2795 rescue entries that touched `<module>` aborts (`weak_per_day=0` in `test_seesaw`, `test_hypercube_page`, `test_particles_observer`, `test_screening_targets`, `test_coincidence`; `chronon_placement=unit` in `test_coincidence`; `a_B=6.0/8.0` in `test_water_views`) confirmed **0/20** genuine rescues and reclassified **20/20** to `masked_by_module_abort:` / `unmasked_module_abort:`, leaving 18 genuine rescues from run 2795's carried-over cells.
2. **Step A.2 — Full 130-row covering array (`sims/run2796/covering_array.json`, `covering_array.md`, `34,200.2s` wall / `207,068.8s` CPU at 8 workers)**:
   - **Prediction verdicts**: (1) Stage 1 finished all `130/130` rows (`6,979` new jobs) in `10,015.0s` (`2.78h`, slightly faster than the `3.0–3.5h` prediction), leaving `24,185s` (`6.72h`) for Stage 2. (2) Confirmed **3,344** epistatic `(pair, alt, module)` interactions (`3,218` missed by run 2785's top-80 budget, far exceeding `150+`) and **257** rescued tests across **163** `(pair, alt, module)` cells and **60** distinct setting pairs (`29` `across_sides`, `45` `one_family`, `31` `same_side`, `4` `both_numerics`).
   - **Stage-2 coverage**: `6,576 / 17,944` queued candidates localized (`6,208` new jobs this run): `991 / 999` in bucket `(a_rescued)` (99.2%), `5,545 / 10,640` in `(b_cross_side)` (52.1%), and `40 / 6,305` in `(c_rest)`.
3. **Step B — What the rescues hide (`tools/rescue_relations.py`, `test_se_rescue_relations.py`, `CRY-NEW-579`..`581`)**:
   - **Test first**: `test_se_rescue_relations.py` failed `4/4 RED` on missing `tools/rescue_relations.py`, then passed `4/4 ok`.
   - **Confirmed exact relations**:
     - `gravity_halvings + weak_per_day` (`CRY-NEW-579`): `weak_per_day * 2**(-gravity_halvings) == 2**(-120)` (`alpha_G_bare(-1/4) == 2**(-127)`) holds identically at `(120, 1)`, `(121, 2)`, `(122, 4)` across all 9 rescued tests in 6 modules (`laws.test_views_of_the_basics`, `observer.test_cosmos`, `observer.spacetime.test_freeze_out`, `observer.matter.thermo.test_modem_information`, `observer.spacetime.test_horizons`, `modem.test_twos`). Broken to `(120, 1)` by proton screening (`128/weak_per_day`), `alpha_W = weak_per_day/30`, and freeze-out time `t_f`.
     - `mass_angle + net_potential` (`CRY-NEW-580`): `net_atom(potential='electric', m) == net_atom(potential='kernel', a_B = pi/(tan(m) * electric_coupling), m)` identically (`max |diff| = 0.0` across `OfTurn(1/12)`, `OfTurn(1/8)`, `OfTurn(1/6)`).
   - **Partial / threshold relations (no put-in dropped)**:
     - `reading_share + weak_per_day`: `weak_per_day * omega * (1 - omega) = 15/64` preserves `alpha_em = 1/128`, broken by `sin^2 theta_W = omega * (1 - omega)` (cancels `w`) and proton screening; run 2795's `w=0` rescues were `<module>`-crash masking artifacts.
     - `strong_per_day + weak_per_day`: exact reciprocal `t_23 = (180/23) * (1/w - 1/s)` over `{1..5} x {1..4}`, rescuing `test_ring_scale` whenever `1/w - 1/s > 23*ln(44.75)/(360*pi) = 0.0773`.
     - `bit_reading + reflection_order` (`sign` + `(8..0)` / `(0,8,7,6,1,5,3,2,4)`): exact bit-magnitude condition `max_{0<=s<7} |g_s| <= 1` on `ROOTS[5, 77, 150]` keeps `sgn(g_s) == g_s` in `machine.test_cpt_findings`.
   - **Genuine rescues with no exact equation (kept open)**: `a_B + cut_and_project_window` (spatial Bohr spread vs 6D window radius `prob_1s_in_window < 0.5`), `net_box_L + proton_screen` (threshold crossing near `L=40/48`), `net_box_L + net_potential` (finite-box confinement vs tighter potential), `entropic_constraint + mass_angle/net_box_L` (`local_fibre` $O(10^{-16})$ roundoff sign flips and `phase_only_K` threshold), `meeting_rules + reflection_order` (annihilation gate / trajectory / random-gas bounds), `g + mass_angle` (`_resolve_net_params` non-default override), `reflection_order + ring_place_set_aside=2` (basis mismatch between hardcoded `math.kind` `CS5/CSB5` and live `reflection_order` hitting `neut[0]` with nonzero plane part at `k0=2`).
   - **Exception-type masking artifacts (`@expected_failure`)**: `family_root_table='gram' + reflection_order/tick_element`, `label_reading='B' + reflection_order/weak_per_day=0`, and `reflection_order/tick_element + weak_per_day=0` revert `FAIL` (`KeyError` / `RuntimeError` / `ZeroDivisionError`) to `xfail` because an earlier `ValueError`/`AssertionError` is caught by `@expected_failure`.
4. **Step 6 — Cloud merge (`228d29c2`, `clean/one-dictionary`) incremental re-check (`sims/run2796/cloud_merge_recheck.json`, `762.27s` wall)**:
   - Hashing all modules across `d756d71b..228d29c2` invalidated `255` modules (`2,871/3,344` epistatic cells, `163/163` rescue cells) due to `observer/dictionary` split/reunion and `config.py` additions.
   - Re-running all `365` rescue-verification jobs (`33` baselines + `169` singles + `163` pairs) on merged `98816652` matched **`163/163` (`100%`, `0` changed cells)**.

## Slips

- **Pre-patch `<module>`-abort masking carried from run 2795**: Run 2795's `covering_array.json` emitted `rescued:` when a partner aborted at `<module>`; fixed in `tools/covering_array.py` and cleaned via targeted re-verification (`0/20` confirmed, `20/20` reclassified).
- **`test_se_rescue_relations` exclusion & `CRY-NEW-579` substring guard**: `test_se_read_graph` and `test_procedure` required registering `test_se_rescue_relations` in `EXCLUDED_SELF_TESTS` (`tools/read_graph.py`, `tools/fuzz_ledger.py`) and `src/python/physics/tests/run_all.py`, and avoiding the substring `"end"` in `CRY-NEW-579` so `registry.py find end nucleus crystal` keeps `CRY-NEW-506` in the top 8 hits.
- **Sequential-runner modules**: `observer.molecules.test_water` (`g=1/12 + mass_angle=1/12` failing `test_water_is_bent_at_bond_length`) and `modem.screen.test_reflect` / `observer.quantum.test_thread` run sequentially without `run_module`, so earlier test failures abort later tests (`ok -> None`). Direct per-test subprocess verification separated genuine rescues from sequential aborts.

## Limits

- Within the 9.5h (`34,200s`) covering-array budget, Stage 1 completed `130/130` rows and Stage 2 localized `6,576 / 17,944` candidates (`8/999` `a_rescued`, `5,095/10,640` `b_cross_side`, and `6,265/6,305` `c_rest` remain unlocalized).
- The `2,871` non-rescue epistatic cells whose `module_hash` changed under `clean/one-dictionary` (`228d29c2`) were not re-run individually beyond the `163/163` rescue cells and the `test_se_rescue_relations` suite.
- `LEVEL = 2` test modules, self-tests (`test_se_*`), and the 3 baseline 180s timeout modules remain excluded as in runs 2785 and 2795.
