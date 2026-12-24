# Run 2785: Informed fuzzing of the settings ledger (`physics.config`)

Batch 29 (`gem/2785`), branched from `cloud` tip (`62388bc2`). Aim: map how the settings in `src/python/physics/config.py` relate to each other and to the test suite by recording both mark transitions (`ok`, `xfail`, `FAIL`, `reached`) and quantitative assertion shifts $\Delta[s, a, t, k]$ via AST `assert` rewriting in fresh subprocesses with `PHYSICS_NO_DISK_CACHE=1`.

## Searched first

- `scripts/registry.py find fuzz sweep settings`: 0 records hold at least half (`fuzz`, `sweep`, `settings`).
- `scripts/registry.py find knock out cascade take a put-in out`: 537 records, top hits including `ONE-481` (run 2743: the machine only ticks; 53 modules swept both ways with `meeting_rules=found`), `ONE-448` (`place_merge`), `ONE-489` (`bit_reading`, 22 tests red in 14 modules when set to `'cosine'`).
- `scripts/seen.py fuzz sweep knock`: 4 matches (`ONE-491`, `sims/run2770/lab_notes.md`, noting `test_knock_sweeps` level-2 subprocess harness).
- Inspected `python -m physics.config --ledger` and all 135 `Setting` entries in `src/python/physics/config.py`:
  - **Fuzzable (79)**: `put in` (26), `interpretation` (23), `ansatz` (12), `numerics` (18).
  - **Not fuzzed this round (56)**:
    - `given` (9): external dimensional/CODATA/IAEA inputs or calibration constants (`eps`, `k_B`, `turn`, `alpha_em`, `mass_ratio_mp_me`, `hydrogen_scale`, `observer_depth`, `helium4_binding`, `deuteron_binding`) — external inputs rather than model choices.
    - `borrowed` (40): textbook equations and QED/QCD/stellar-evolution coefficients awaiting derivation (already catalogued by `to_find`).
    - `found` (7): derived structural laws pinned by `found_by` tests rather than free choices.

## Tested

1. `src/python/physics/tests/test_ledger_fuzz.py` (`LEVEL = 2`) and `test_ledger_fuzz_pins.py` (`LEVEL = 1`):
   - Every setting of kind `put in`, `interpretation`, `ansatz`, `numerics` has an explicit `alternatives` tuple (distinct from default, typed in its price class) that round-trips through `config.format_setting_value` / `config.parse_setting_value` and `PHYSICS_SET`.
   - Every non-fuzzable kind (`given`, `borrowed`, `found`) has empty `alternatives` with an explicit rationale.
   - `sims/run2785/ledger_fuzz.json` covers every fuzzable setting.
2. `tools/fuzz_ledger.py` (8-worker subprocess orchestrator + AST `assert`-rewriting import hook):
   - Static reach (`used_by` reverse closure vs text-seed reverse closure via `tools/touched_tests.py`).
   - Baseline capture of all reachable non-`LEVEL=2` test modules.
   - Single-setting sweep over all `(setting, alternative)` pairs: marks (`ok`, `xfail`, `FAIL`, `reached`) + quantitative assertion shifts $\Delta[s, a, t, k]$.
   - Informed pairs / epistasis $\varepsilon(s, s') = \Delta(s, s') - \Delta(s) - \Delta(s')$ over overlapping load-bearing settings.
   - Structural analysis in `sims/run2785/relations.md` and `sims/run2785/ledger_fuzz.md`: setting clusters, Jaccard overlaps $J(s, s') > 0.5$ with shared functions, transposed test clusters vs `registry/headlines.json` sections, hidden couplings, slack, SVD singular values / rank of $\Delta$, and epistatic pairs.
3. Guards: `test_sides`, `test_config`, `test_ansatze`, `test_procedure`, `test_one_text`, `test_targets`, `test_cache`, `tools/procedure.py --lab-notes`, `tools/check_forbidden.py`, and `tools/check.sh --no-build`.

## Predictions (written before running the fuzz sweep)

1. **Setting classification (out of 79 fuzzable settings)**:
   - **Load-bearing**: ~45–58 settings will turn at least one passing test red under at least one alternative.
   - **Only a label**: ~18–28 settings will change no test mark under any alternative (including metadata-only or test-only settings such as `lens_plane`, `stream_temperature_side`, `observer_price_side`, permutation-invariant choices such as `ring_place_set_aside` or `place_order` where tests verify invariance or guard `!= default`, and tolerance/metadata knobs whose alternatives stay within bounds or are never read dynamically).
   - **Pure candidates** (turns an `@expected_failure` test `reached` while turning 0 passing tests red): very rare — predicted 0 to 3 settings (most `reached`-capable switches such as `bit_reading='cosine'` or `meeting_rules='found'` are known to turn many passing tests red simultaneously; `strong_per_day`, `strong_reading`, `echo_surface`, `nucleon_spin_split`, or `reading_share` may turn a few targets `reached`, possibly alongside red guards).
2. **Top load-bearing settings**: `reflection_order`, `chart_closures`, `chart_pair`, `chart_count`, `bit_reading`, `meeting_rules`, `tick_element`, `one_i`, `gravity_halvings`, `mass_angle`, `a_B`, `g`, `fk_alpha`.
3. **Slack (static reach without response)**: `ring_place_set_aside`, `lens_plane`, `stream_temperature_side`, `observer_price_side`, and possibly `scoreboard_close` or `alpha_one_loop_budget` if no passing test sits near the threshold.
4. **Hidden couplings (response outside `used_by`)**: several settings will move tests in modules not reachable from `used_by` alone (e.g., `reflection_order`, `gravity_halvings`, `a_B`, `g`, `chart_closures`, `weak_per_day`, `strong_per_day`) because downstream consumers or config/ansatz guard tests read them without being enumerated in `used_by`.
5. **Matrix rank**: the singular values of the normalized response matrix $\Delta$ (settings $\times$ assertions) will decay sharply, with effective rank strictly smaller than the number of load-bearing settings (~15–30 independent directions carrying $>99\%$ of variance) because settings cluster into shared pathways (nuclear chart cluster, modem couplings/projection cluster, lattice atom/walk cluster, E8/tick/places cluster, quantum singlet/Born cluster).
6. **Epistasis**: strongly overlapping settings acting on the same chain (`gravity_halvings` $\times$ `gravity_full_turn` $\times$ `reading_share`; `meeting_rules` $\times$ `chronons_meeting` $\times$ `place_merge`; `a_B` $\times$ `mass_angle` $\times$ `coulomb_attraction`; nuclear chart parameters) will exhibit nonzero epistasis $\varepsilon \ne 0$, whereas settings in disjoint subsystems will be additive ($\varepsilon = 0$).

## Results

Observed across **246 baseline modules** (excluding `LEVEL = 2` sweeps, `test_ledger_fuzz*`, and 3 cold-cache 180s baseline timeouts noted in `Limits`) and all **79 fuzzable settings (167 setting-alternative pairs, 7,572 single jobs)** plus **10 out-of-union `--probe-hidden` runs** and **80 overlapping epistatic pairs** (`sims/run2785/ledger_fuzz.json`, `sims/run2785/ledger_fuzz.md`, `sims/run2785/relations.md`, filtered above `|Delta| >= 0.01` / `|eps| >= 0.01` to remove `<= 0.00286` unseeded `eigsh` ULP jitter):

1. **Classification (79 fuzzable)**:
   - **Load-bearing**: **60** settings (`>= 1` red test on at least one alternative) -> **Prediction 1a FAILED** (predicted 45–58, observed 60: 2 more than upper bound).
   - **Only a label**: **19** settings (`0` red and `0` reached across all alternatives; 16 slack with `0` assertion shifts `>= 0.01`, and 3 moving numeric assertions silently within passing bounds: `coupling_per_light` max `|Delta| = 174.85`, `scoreboard_close` `9.00`, `cut_and_project_radius` `2.99`) -> **Prediction 1b HELD** (predicted 18–28, observed 19).
   - **Pure candidates (`0 red, >= 1 reached`)**: **0** (`14` `(setting, alt)` runs turned `@expected_failure` targets `reached`, but every one also broke `1..703` passing tests: `echo_surface='one link'` `red=1, reached=1`; `bit_reading='cosine'` `red=13, reached=4`; `strong_per_day=2,4,5` `red=17..24, reached=1..2`; `chart_closures` `red=31..37, reached=1..2`; `meeting_rules='found'` `red=38, reached=1`; `reading_share=1/3,1/4,3/10` `red=39..40, reached=1..2`; `reflection_order` `red=558..562, reached=4`; `tick_element='eight reflections'` `red=703, reached=5`) -> **Prediction 1c HELD** (predicted 0–3, observed 0).
2. **Top load-bearing (`max red / moved assertions` at `|Delta| >= 0.01`)**: `tick_element` (703 / 124), `reflection_order` (562 / 262; 570 red across alts), `weak_per_day` (115 / 64; 117 across alts), `reading_share` (43 / 68), `meeting_rules` (38 / 36), `chart_closures` (37 / 56; 39 across alts), `chart_bit_positions` (35 / 56), `chart_count` (31 / 52), `chart_pair` (28 / 50), `strong_per_day` (28 / 42; 31 across alts) -> **Prediction 2 PARTIALLY HELD** (`tick_element`, `reflection_order`, `meeting_rules`, `chart_*`, `strong_per_day` ranked near the top; `weak_per_day` and `reading_share` displaced `bit_reading` (13 red), `one_i` (7), `mass_angle` (25), `a_B` (5), `g` (2)).
3. **Slack**: **16** settings had 0 marks changed and 0 assertion shifts `>= 0.01` (`chronons_meeting`, `meeting_by_demodulation`, `meeting_weights`, `link_order`, `modem_placement`, `lens_plane`, `electron_screen`, `neutrino_screen`, `photon_screen`, `ecg_basis`, `fk_box_L`, `fk_sign_source`, `place_order`, `observer_directions_continuous`, `echo_surface_links`, `echo_reflectivity`) -> **Prediction 3 PARTIALLY HELD** (`lens_plane`, `electron/neutrino/photon_screen`, `fk_box_L`, `place_order`, `ecg_basis` held; `ring_place_set_aside` (`red=1`, 40 assertions) and `scoreboard_close` (1 assertion, `|Delta|=9.0`) moved dynamically instead of being slack; `stream_temperature_side` and `observer_price_side` moved 1 test red in `test_information`!).
4. **Hidden couplings**: **12** settings moved tests outside `used_by` (still inside static text/import `union`: `test_cache`, `test_config`, `test_ansatze`, `observer.test_scoreboard`, `observer.particles.test_{angle_guesses,hand_pairing,quark_angle}`, `modem.projection.test_reading_point`, `observer.atoms.test_alpha_from_the_hinge`). `--probe-hidden` across 10 core settings found **0** hits `>= 0.01` outside `union` (6 raw hits in `observer.atoms.test_recoil` were `0.000111..0.00133` eigensolver ULP noise) -> **Prediction 4 HELD** (12 settings moved outside `used_by`, validating text-seed augmentation of `used_by`).
5. **Matrix rank**: Across `50` active numeric settings x `732` moved assertion sites (`asinh`-scaled `Delta`), numerical rank is **49** (`99%` variance in **27** singular directions, `95%` in **17**; top singular values `278.0, 195.3, 133.3, ...`; only 1 near-collinear pair `boltzmann_measure ~ jaynes_2p_constraint` at `cos = 1.0`). Transposed test modules form 26 clusters cutting orthogonally across spine chapters (`nucleus-in-units-of-e8` splits across 14 clusters) -> **Prediction 5 HELD** (17/27 effective rank < 50; sharp SVD decay and clear modular clusters).
6. **Epistasis**: Across 80 overlapping pairs, **22 epistatic** (`|eps| >= 0.01` or mark interaction) and **58 additive**. Highest nonlinear interactions: `label_reading x entropic_constraint` (`max|eps| = 4.42e14`), nuclear-chart term pairs (`chart_pair x chart_count` `7.18e11`, `chart_pair x chart_push` `7.03e11`, plus `rescued` / `synergy_red` mark interactions), `proton_screen x entropic_constraint` (`3.40e9`), `g x net_potential` (`7.66e5`), `cut_and_project_window x cut_and_project_radius` (`2.58`), `boltzmann_measure x jaynes_2p_constraint` (`1.0`). `mass_angle`/`a_B`/`gravity_halvings`/`weak_per_day` overlaps were small enough not to enter the top-80 Jaccard pair budget -> **Prediction 6 HELD** (same-chain pairs showed strong epistasis including mark-level cancellation; separate-chain pairs were additive).

## Slips

- **Raw `touched_tests` fanout**: library function-body lazy imports (`math/e8/__init__.py -> math/kind/__init__.py -> observer/dictionary -> chart/tick_laws`) initially inflated static reach to 20,985 jobs (`~691 min`). Refined `tools/fuzz_ledger.py` to traverse top-level-only imports in non-test modules while preserving all AST imports inside `test_*.py` (`7,572` jobs).
- **`cache.py::_is_default_state()` disabling RAM memoization under `PHYSICS_SET`**: on the first sweep attempt (40 pairs), `PHYSICS_SET` caused `@disk_cache` to bypass in-process RAM memoization as well as disk cache, producing 61 false `TIMEOUT`s (e.g., `test_particle_bounds` slowed from `5.5s` to `>180s` timeout and `link_order` falsely failed in `test_anomalous_moment`). Fixed `tools/fuzz_ledger.py::run_worker` to preserve in-process RAM memoization for each worker's fixed startup `PHYSICS_SET` (skipping `test_cache`), reset contaminated `singles`, smoke-tested `link_order` (`206.8s -> 95.5s`, `red=0`), and re-ran cleanly (`2` genuine timeouts total across all `7,572` jobs, both in `test_white_dwarf`).
- **Floating-point ULP noise floor**: unseeded `scipy.sparse.linalg.eigsh` runs in `test_objects`, `test_water_views`, `test_recoil`, `test_hydrogen`, and `test_bbn_targets` produce `~1e-16` roundoff differences across subprocess runs, which divided by `tol = 1e-12` yield `|Delta| <= 0.00286`. Initially (with `1e-12` threshold) this generated 88 spurious overlaps, 6 `test_recoil` probe hits, and 57 fake `0.0001..0.003` epistatic pairs. Filtered `analyze_and_write_reports()` at `DELTA_MIN = 0.01`, `EPS_MIN = 0.01` while keeping raw JSON intact.

## Limits

- Only 79 fuzzable settings (`put in`, `interpretation`, `ansatz`, `numerics`) were tested; 56 settings (`given`, `borrowed`, `found`) stayed fixed.
- Excluded from sweep: `LEVEL = 2` sweeps (too slow for per-setting subprocess fuzzing), `test_ledger_fuzz*`, and 3 cold-cache 180s baseline timeouts (`observer.atoms.test_nist_pins`, `observer.atoms.test_many_electron`, `observer.atoms.field.test_field`).
- Pair epistasis tested only the top 80 overlapping `(setting, alt)` pairs using each active setting's single strongest alternative; higher-order 3-way interactions and all-pair matrices remain untested.
- Non-fuzzable settings' assertions inside excluded `LEVEL = 2` tables are untouched here; `test_white_dwarf` timed out twice cleanly (`weak_per_day=0`, `gravity_halvings=119`).

## Extension (18 Dec, coordinator): eight settings added on cloud after the run's base

After the merge, eight ansätze added on cloud since the base (62388bc2) had no alternatives and no row:
body_one_sign (not negative, never meet), body_co_moving (day sums of one sign), chronon_placement (unit),
antibody_reading (strict), one_exchange_amplitude (contact), first_creation_reading (both), meeting_adds_place (none),
density_to_shares (ratio); most alternatives are the rivals each setting's meaning names, `contact` and the other body
rule are the coordinator's. Run with `tools/fuzz_ledger.py --only ...` (531.8 s), resuming the table: modules added
since the base got a fresh baseline, older modules keep the base's baseline (a limit). All eight are load-bearing
(red 1 to 8); first_creation_reading = both reaches one target at the price of one red test (a lead). Totals now: 87
fuzzable settings, 68 load-bearing, 19 labels (16 slack), 0 free hits. The record ONE-502 of the run was
renumbered ONE-508 (569 was taken on cloud meanwhile). The pre-extension table is the merged commit's.

**Extended by the eight settings of the mass formula, and the old cells refreshed (24 Dec, before 0.3).** The settings
least_moved, nothing_told_apart, quark_stretch_by_charge, joins_keep, stay_and_step_alike, three_steps_plus,
ticks_gathered and down_quark_in_its_proton have rows now; all eight are load-bearing. Totals: 95 settings with an
alternative, 76 load-bearing, 19 labels (16 slack), 0 free hits; 145 of 184 swaps turn a test red (with the three
hidden ones of run 2795). Eight cells still named tests that no longer read the setting, or a module that is gone (the
knock-out pins, retired in run 2799): `tools/fuzz_ledger.py --refresh-stale` reruns exactly the cells the read graph
cannot explain. Limit: the other cells of the 87 older settings keep the run of 17 and 18 Dec.
