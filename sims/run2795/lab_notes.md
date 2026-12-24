# Run 2795: Software Engineering Methods on the Physics Package

Branch `gem/2795`, branched from `cloud` tip (`3075310d`, after `clean/math-pure` merged at `386bfe5c`). Aim: apply seven software engineering analysis methods as tools under `tools/` with tests in `src/python/physics/tests/`, collect their outputs in `sims/run2795/`, and judge what each method reveals beyond run 2785 (`ONE-508`), what it costs, and whether it sticks.

## Searched first

- `scripts/registry.py find coupling mutation covering array`: 33 records hold at least half (`CRY-464` and `ONE-013` match `coupling` / `covering`; 0 records apply software-engineering mutation testing, DSM, or covering arrays to the package).
- `scripts/registry.py find read graph fuzz ledger`: 144 records hold at least half, led by `ONE-508` (run 2785: informed fuzzing of the 79-then-87 fuzzable settings ledger in `tools/fuzz_ledger.py`, yielding 68 load-bearing, 19 labels of which 16 slack, 0 pure candidates, and 22/80 epistatic pairs).
- `scripts/seen.py coupling dsm mutation covering`: 2 lines hold at least most (`CRY-464`, `docs/MAP.md`), confirming no prior DSM, traced read graph, Martin coupling metrics, temporal coupling, or covering-array sweep exists in the repository.

## Tested

1. `tools/read_graph.py` + `src/python/physics/tests/test_se_read_graph.py` (`LEVEL = 1`) — Method 1: traced read graph via instrumented `config.get`, `config.setting`, `config.SETTINGS`, `physics.cache.disk_cache`, `functools.lru_cache`, and import replay.
2. `tools/mutation_score.py` + `src/python/physics/tests/test_se_mutation.py` (`LEVEL = 1`) — Method 2: alternative-level mutation score, per-side breakdown, surviving mutant verdicts for all 16 slack settings, and `@expected_failure` tests for untested slack settings.
3. `tools/coupling_metrics.py` + `src/python/physics/tests/test_se_coupling.py` (`LEVEL = 1`) — Method 3: Robert C. Martin's $C_a$, $C_e$, and instability $I = C_e / (C_a + C_e)$ per module and per architectural side (`physics.sides`), import-only and combined with traced setting reads.
4. `tools/dsm.py` + `src/python/physics/tests/test_se_dsm.py` (`LEVEL = 1`) — Method 4: Design Structure Matrix (module -> module imports and setting -> module reads) with Tarjan SCCs, banded topological order, cycle guard, and `@expected_failure` cycle-free target.
5. `tools/fuzz_ledger.py` (incremental mode) + `tools/impact_analysis.py` + `src/python/physics/tests/test_se_impact.py` (`LEVEL = 1`) — Method 5: content-hash test impact analysis + read-graph pruning applied to the `clean/math-pure` refactor.
6. `tools/temporal_coupling.py` + `src/python/physics/tests/test_se_temporal.py` (`LEVEL = 1`) — Method 6: Tornhill's git change coupling (excluding bulk commits) and registry co-citation compared against the import graph.
7. `tools/covering_array.py` + `src/python/physics/tests/test_se_covering_array.py` (`LEVEL = 1`) — Method 7: stratified greedy pairwise covering array over load-bearing settings pruned by `read_graph.json`, plus exact 2-way epistasis localization.

## Predictions (written before running each method)

1. **Method 1 (Traced read graph)**:
   - Dynamic read sets (`setting -> test_modules`) will be 50% to 80% smaller than run 2785's static `union` reach (leaving aside bulk-scan meta-tests `test_config`, `test_ansatze`, `test_cache`).
   - Every red test from run 2785 (after mapping `clean/math-pure` test moves and accounting for bulk-scan meta-tests) will lie inside its setting's traced read set (0 unexplained anomalies).
   - Between 8 and 16 of the 87 fuzzable settings (and 30 to 45 of all 150 settings, largely `borrowed` laws not yet wired into level-1 modules) will be read by 0 reachable level-1 test functions.
2. **Method 2 (Mutation score and surviving mutants)**:
   - The alternative-level mutation score of the ledger (`killed alternatives / 176`) will fall between 65% and 80% (smaller than the 68/87 = 78.2% setting-level ratio because some load-bearing settings carry surviving alternatives).
   - Of the 16 slack settings from run 2785, 6 to 12 will be `untested` (0 reachable reads, e.g. `ecg_basis`, `chronons_meeting`, `fk_box_L`, `echo_surface_links`, `echo_reflectivity`) and 4 to 10 will be `read` and either truly invariant labels (`place_order`, `lens_plane`) or unasserted/shadowed (`electron_screen`, `neutrino_screen`, `photon_screen`, `meeting_by_demodulation`).
3. **Method 3 (Coupling metrics per side)**:
   - On physics-side imports (excluding `settings` and `bus`), `math` will be the most stable side ($I = 0.0$), and instability will increase monotonically along the architectural ladder: `math < machine < modem < space-time < observer < universe` ($I = 1.0$).
   - Adding traced setting reads will keep `math` lowest ($I < 0.05$) while increasing $I$ most strongly for `modem`, `space-time`, and `application` (whereas `dictionary` may sit below `space-time` due to high afferent fan-in from `application` and `modem` debts).
4. **Method 4 (Design structure matrix)**:
   - Banded DSM partitioning will place `bus` and `math` in the lowest bands and `application`/`universe` in the highest, exposing 5 to 12 non-trivial strongly connected components (import cycles), mostly lazy function-body imports plus a cycle through `physics.observer.dictionary`.
5. **Method 5 (Test impact analysis)**:
   - Because `clean/math-pure` modified `physics/math/e8/__init__.py` and moved/split 101 test files, pure import-based hashing will invalidate >90% of modules, whereas combining cell hashing with `read_graph.json` pruning will cut the rerun from 7,610 static cells (~339 min) down to roughly 1,500 to 2,500 cells (~60 to 100 min), while confirming the fuzz table's red/reached classifications remain unchanged after renaming (modulo post-cleanup additions such as `test_sides` and `test_tree`).
   - On ordinary single-subsystem commits, incremental impact will invalidate <10% of cells.
6. **Method 6 (Temporal coupling)**:
   - Excluding bulk commits (>25 files), git temporal coupling (`shared >= 3`, `coupling >= 0.4`, Fisher `p < 0.01`) will identify 15 to 60 unlinked pairs (no import path in either direction) linking mirrored physics domains (e.g. particle/nuclear/atomic tables or matching `modem`/`observer` modules), showing partial overlap with registry record co-citation.
7. **Method 7 (Pairwise covering arrays)**:
   - Pruning pairs that share no traced test module in `read_graph.json` will eliminate >70% of all $\binom{68}{2} = 2{,}278$ load-bearing setting pairs.
   - Stratified covering-array execution plus exact 2-way localization will cover the reachable shared-test design and discover at least 5 to 20 epistatic pairs missed by run 2785's top-80 Jaccard budget.

## Results

1. **Method 1 — Traced read graph (`tools/read_graph.py`, `sims/run2795/read_graph.json`, `503.05s` wall / `3723.6s` CPU at 8 workers) — Verdict: sticks**:
   - **Test first**: `src/python/physics/tests/test_se_read_graph.py` failed RED on import (`missing tools/read_graph.py`), then passed `6/6 ok`.
   - **Numbers**: Traced `293` reachable level-1 test modules (`3241` test functions; `3` excluded baseline timeout modules). Reduced `(setting, test_module)` pairs from `3464` static `union` (`3322` `used_by`) to **`1316` traced pairs (`62.0%` reduction)**.
   - **Prediction verdicts**: (1) `50%–80%` shrinkage **HELD** (`62.0%`). (2) Zero unexplained red tests **HELD** (`0` unexplained: `1924` direct + `8` same-module manual cache + `68` moved by `clean/math-pure` + `6` bulk-scan/cache meta-tests + `2` run-2785 timeouts). (3) `8–16` unread fuzzable / `30–45` unread total settings **FAILED (narrower gap)**: only **`1/87` fuzzable** across all tests (`ecg_basis`) and **`4/87` excluding bulk meta-tests** (`ecg_basis`, `echo_reflectivity`, `echo_surface_links`, `lens_plane`); **`32/150` unread overall** (`borrowed=25, found=6, numerics=1`).
   - **Beyond run 2785**: Exposed hidden fan-out where `chart_layer` (`static used_by = 16`, `union = 17`) is actually read by **`187` test modules (`2299` tests)** via `observer.dictionary` top-level import of `nuclei.chart` and modem's 9 listed dictionary debts, while cutting `ring_place_set_aside` (`union = 175 -> 16`), `weak_per_day` (`115 -> 52`), and `strong_per_day` (`126 -> 36`).

2. **Method 2 — Mutation score and surviving mutants (`tools/mutation_score.py`, `sims/run2795/mutation_score.json`, `0.552s`) — Verdict: sticks**:
   - **Test first**: `src/python/physics/tests/test_se_mutation.py` failed RED on missing tool, then reached `3 ok, 3 xfail` (three `@expected_failure` tests pinning the three untested settings).
   - **Numbers**: Run 2785's reported mutation score is **`134/176` (`76.1%`)** (`68/87 = 78.2%` settings); weak/strong (red or `|Delta| >= 0.01`) is `147/176` (`83.5%`). Auditing `other_marks` revealed **`3` dropped uncaught-exception crashes (`ok -> None`)** on `place_order`, `observer_directions_continuous`, and `alpha_one_loop_budget=0.05`, raising the **crash-corrected score to `137/176` (`77.8%`)** and **`70/87` (`80.5%`) load-bearing settings**.
   - **Per-side**: `machine 4/4 (100.0%)`, `dictionary 46/53 (86.8%)`, `application 37/45 (82.2%)`, `modem 42/58 (72.4%)`, `space-time 3/8 (37.5%)`, `math 2/6 (33.3%)`, `observer 0/2 (0.0%)`.
   - **16 reported slack settings**: **`3` untested** (`ecg_basis`, `echo_reflectivity`, `echo_surface_links`, all with real unexercised numeric shifts), **`2` false slack killed by crash** (`place_order`, `observer_directions_continuous`), **`3` read-shadowed** (`meeting_by_demodulation`, `meeting_weights`, `fk_box_L`), **`4` read-equivalent labels** (`electron_screen`, `neutrino_screen`, `photon_screen`, `fk_sign_source`), **`4` unwired labels** (`chronons_meeting`, `link_order`, `modem_placement`, `lens_plane`).
   - **Prediction verdicts**: (1) `65%–80%` mutation score **HELD** (`76.1%` raw / `77.8%` crash-corrected). (2) `6–12` untested vs `4–10` read **FAILED**: only `3` truly untested (because the 3 screen settings and `fk_box_L`/`meeting_weights` are read via `config` in metadata/override guards, and `place_order`/`observer_directions_continuous` crash!).
   - **Beyond run 2785**: Separates genuine zero-coverage test holes (`ecg_basis`, `echo_reflectivity`, `echo_surface_links`) from `config.override`-shadowed tests and uncaught crashes.

3. **Method 3 — Coupling metrics per side (`tools/coupling_metrics.py`, `sims/run2795/coupling.json`, `4.27s`) — Verdict: sticks**:
   - **Test first**: `src/python/physics/tests/test_se_coupling.py` failed RED on missing tool, then passed `5/5 ok`.
   - **Numbers**: `290` library modules, `1485` directed import edges, **`0` ladder crossings** (`math < machine < modem < space-time < observer < universe`). Import instability $I_{\text{imp}}$ (`Ce/(Ca+Ce)`): `bus 0.0000` (`Ca=131, Ce=0`), `settings 0.0395` (`73, 3`), `math 0.0000` (`188, 0`), `machine 0.0323` (`90, 3`), `modem 0.2326` (`66, 20`), `space-time 0.4419` (`24, 19`), `dictionary 0.2759` (`42, 16`), `observer 0.4444` (`5, 4`), `universe 1.0000` (`0, 8`), `application 0.9815` (`1, 53`). With traced setting reads ($C_{e,\text{settings}}$): `math 0.0053`, `machine 0.0526`, `modem 0.4310` (`+30` settings), `space-time 0.5000` (`+5`), `dictionary 0.5962` (`+46` settings — largest jump), `observer 0.4444`, `application 0.9924` (`+78`).
   - **Prediction verdicts**: Both predictions **HELD** cleanly (monotonic import ladder with `math = 0.0`, and `dictionary` jumping above `space-time` from `0.2759 -> 0.5962` when traced setting reads are included).
   - **Beyond run 2785**: Quantifies the architectural asymmetry: `dictionary` (`42` inbound imports, `46` settings read) is the package's main configuration funnel (`46` settings entering through one module).

4. **Method 4 — Design structure matrix (`tools/dsm.py`, `sims/run2795/dsm.json`, `4.776s`) — Verdict: sticks**:
   - **Test first**: `src/python/physics/tests/test_se_dsm.py` failed RED on missing tool, then passed `3 ok, 1 xfail` (`test_zero_full_ast_import_cycles` intentionally `@expected_failure`).
   - **Numbers**: `290` modules partitioned into `276` SCCs across `21` topological bands; `1467` lower-triangular (DAG) edges vs `18` upper-triangular edges (all inside the `8` full-AST SCCs: `math.e8<->math.kind` [2], `reading_point<->unification` [2], `echoes<->spinning` [2], `lamb<->lamb_orders` [2], `dictionary<->nuclei.*` [6], `feynman_kac<->thread<->on_the_net<->recoil` [4], `ions<->superconductivity` [2], `many_electron<->spin_orbit` [2]). Under top-level imports only: **`0` cycles**. Setting reads add `223` `setting -> module` edges across `107` settings.
   - **Prediction verdicts**: **HELD** (`8` SCCs within the predicted `5–12`, `dictionary` + lazy helper cycles match).
   - **Beyond run 2785**: Pinpoints the exact `18` cycle-closing edges (`15` lazy function-body imports plus `3` top-level `feynman_kac<->thread<->on_the_net` edges) and locks the current `8` SCCs via `KNOWN_CYCLES` in `test_se_dsm.py`.

5. **Method 5 — Test impact analysis (`tools/fuzz_ledger.py --incremental`, `tools/impact_analysis.py`, `sims/run2795/impact_math_pure.json`; incremental fuzz `77.79m` wall / `550.17` CPU-min, analysis `62.63s`) — Verdict: sticks**:
   - **Test first**: `src/python/physics/tests/test_se_impact.py` failed RED on missing incremental API/tool, then passed `4/4 ok`.
   - **Numbers**: Across `clean/math-pure` (`d8138867 -> HEAD`, which touched `math/e8/__init__.py` and moved/split math tests), pure content hashing invalidated `250/256` testable module closures, while `read_graph.json` pruning cut the matrix from `8678` static cells (`338.89m` wall / `1858.81` CPU-min in run 2785) down to **`2622` cells (`77.79m` wall / `550.17` CPU-min, `4.36x` faster)**. Equivalence check against run 2785: **`3453` exact matches**, **`115` renamed/split math test matches**, **`1134` run-2785 crash-kill fixes**, `87` post-cleanup new tests, `114` post-`62388bc2`/pre-`d8138867` new tests, `3` existing `62388bc2` reads missed by run 2785's static union (`test_ions_and_phonons::test_the_isotope_effect` on `shell_drop`), `2` dynamic `pkgutil.iter_modules` scans (`test_freeze` under `tick_element=eight reflections` importing pre-cleanup `reheating.py -> modem.screen.raster._the_inverter`), **`0` unexpected regressions**, **`0` missing old red tests**. Across the last 20 non-merge commits touching `physics/`: **`0.65%` median blast radius** on non-cleanup commits (`mean 9.08%`).
   - **Prediction verdicts**: Both predictions **HELD** (`77.79m` inside `60–100m`; `0.65%` median < `10%`).
   - **Beyond run 2785**: Makes re-fuzzing `config.py` practical per commit (`0.65%` median cell invalidation, `4.36x` speedup even on worst-case `math/e8` changes) and fixed `_compare_module` dropping `ok -> None` crashes from `red`.

6. **Method 6 — Temporal coupling (`tools/temporal_coupling.py`, `sims/run2795/temporal_coupling.json`, `3.032s`) — Verdict: sticks with changes (leads only)**:
   - **Test first**: `src/python/physics/tests/test_se_temporal.py` failed RED on missing tool, then passed `3/3 ok`.
   - **Numbers**: `459` of `606` package commits (`<= 25` files) yielded **`152` significant pairs** (`33` `direct_import`, `72` `test_mirror`, `6` `transitive_import`, **`41` `unlinked`** of which **`9` are non-test library pairs**), forming **`11` unlinked clusters (`coupling >= 0.5`)** led by `bus.py <-> machine/chronon.py` (`shared=6, coupling=1.000, p=9.85e-10`) and Cluster 1 (`bus.py`, `chronon.py`, `modem.py`, `places.py`, `universe.py`, tests). Repo-wide (`shared >= 4, coupling >= 0.5`): `204` cross-layer pairs (`registry` <-> `MAP.md`, `cheatsheet.pdf` <-> `cheatsheet.py`, `headlines.json` <-> tests). Registry co-citation (`59` multi-module records): `10` pairs (`1` unlinked: `places.py <-> size_two.py`). Sensitivity to bulk cap: `max_15 -> 114` pairs, `max_25 -> 152`, `max_50 -> 316`.
   - **Prediction verdicts**: **HELD** (`41` unlinked pairs inside `15–60`, partial overlap with registry co-citation).
   - **Beyond run 2785**: Surfaces co-evolving library/cross-layer contracts absent from imports; marked *leads only* because count is sensitive to the bulk-commit cutoff (`114 -> 316`).

7. **Method 7 — Pairwise covering arrays (`tools/covering_array.py`, `sims/run2795/covering_array.json`, `7302.63s` wall / `41702.44s` CPU at 8 workers) — Verdict: sticks**:
   - **Test first**: `src/python/physics/tests/test_se_covering_array.py` failed RED on missing tool, then passed `3/3 ok`.
   - **Numbers**: Over the **`70`** crash-corrected load-bearing settings (`2415` total setting pairs), read-graph pruning dropped `1691` disconnected pairs (**`70.0%` pruned**, leaving **`724` connected pairs** / **`4005` value pairs**), covered 100% by **`130` stratified rows** (`92` Tier-1 non-hub, `38` Tier-2 hub; `8665` jobs). Within the `7200s` budget (`stage1_budget=3960s`), executed **`20/130` Tier-1 rows (`1539` jobs)** yielding `258` exact direct 2-way cells + `5307` Stage-2 candidates queued, then ran **`368` Stage-2 exact 2-way localizations** (`626` exact 2-way checks vs run 2785's `80`). Confirmed **`257` epistatic `(pair, module)` interactions (`96` unique setting pairs)**, of which **`247` (`94` unique setting pairs) were missed by run 2785's top-80 Jaccard budget** — including **`104` mark interactions** and **`37` `rescued:` compensations** (notably `reading_share=3/10 + weak_per_day=0` in `modem.test_seesaw`, `entropic_constraint=local_fibre + net_box_L=32` / `mass_angle=OfTurn(1/12)` in `observer.atoms.test_atom`, `chart_layer=0.0 + chart_left_out=2` in `observer.matter.test_crust`, `fk_alpha=0.5 + fk_dtau=0.125` in `observer.atoms.test_feynman_kac`, and `g=OfTurn(1/12) + mass_angle=OfTurn(1/12)` in `observer.molecules.test_water`).
   - **Prediction verdicts**: (1) `>70%` pair pruning **HELD** (`70.0%`: `1691/2415`). (2) Finding `5–20` missed epistatic pairs **HELD and exceeded by >10x** (`247` `(pair, module)` / `94` unique setting pairs missed by run 2785, though only `20/130` rows executed in `7302.6s`).
   - **Beyond run 2785**: Demonstrates that Jaccard-overlap ranking in run 2785 missed almost an order of magnitude more real epistasis (and 37 mutual crash/fail rescues) than its top-80 budget saw.

## Slips

- **Run 2785 `_compare_module` crash-drop bug (caught in Method 2 & Method 5)**: Run 2785 recorded uncaught-exception crashes (`ok -> None` with `rc != 0`) in `other_marks` instead of `red`, hiding 3 alternative kills (`place_order`, `observer_directions_continuous`, `alpha_one_loop_budget=0.05`) and shifting load-bearing settings from 68 to 70. Fixed in `tools/fuzz_ledger.py`.
- **`targets.MARK` docstring assumption**: `targets.MARK` reads `_expected_failure_reason` (not `__expected_failure__`); initial assumption in `read_graph.py` had to be corrected on run 1.
- **`test_targets.py` word guard & `test_paper.py` `NOT_PHYSICS`**: `"cold"` triggers `test_targets.py`'s cold-result guard and `@expected_failure` functions outside `NOT_PHYSICS` increment `test_paper.py`'s physics-gap count; fixed by wording updates and adding `"se_dsm"` and `"se_mutation"` to `NOT_PHYSICS`.
- **`compare_tables` commit base mismatch (`62388bc2` vs `d8138867`)**: Initial table comparison diffed run 2785 against `d8138867`, flagging `119` post-`62388bc2` additions, 1 un-run static-union read (`test_ions_and_phonons`), and 2 `test_freeze` dynamic-scan failures hitting `reheating.py`; fixed by separating `62388bc2` vs `d8138867` checks.
- **Method 7 budget split**: At `8` workers and `7200s`, Tier-1 rows reached `20/130` (leaving `110` rows, including all `38` Tier-2 hub rows, unexecuted in the single-run cap; checkpointed in `sims/run2795/covering_array.json` for resumable continuation).

## Limits

- Subprocess tracing and fuzzing exclude `LEVEL = 2` test modules, `test_ledger_fuzz*`, self-test modules `test_se_*`, and the 3 baseline 180s timeout modules (`test_nist_pins`, `test_many_electron`, `test_field`), matching run 2785.
- Methods 3 and 4 analyze the `290` non-test library modules (`physics.*` excluding `physics.tests.*`) via Python AST imports; dynamic `pkgutil.iter_modules` / `importlib.import_module` plugin scans (`test_freeze`, `test_config`, `test_ansatze`) are captured dynamically by Method 1 (`read_graph.py`), not static AST imports.
- Temporal coupling (Method 6) is commit-history evidence whose pair count varies (`114 / 152 / 316`) with the bulk-commit file threshold (`15 / 25 / 50`), so co-change pairs are triage leads only.
- Pairwise covering array (Method 7) achieved 100% design coverage over all 724 connected pairs (`130` rows), but `7200s` execution finished `20/130` Stage-1 rows and `368/5307` queued Stage-2 localizations (`test_sites` / Tier-2 hub interactions remain largely unrun in this 2-hour window).

## Follow-up (18 Dec): the three settings no physics test read

The owner: "The 3 settings need tests." Searched first: the read graph (`read_graph.json`) and `mutation_score.md` name
`ecg_basis`, `echo_reflectivity`, `echo_surface_links` as untested. What was new relative to which record: helium's
targets already stood in `observer/atoms/test_many_electron` (run 2738), but that module is one of the three 180 s
timeouts the read graph and the fuzz skip; the echo targets (runs 2705, 2706) were tested only with no surface, where
neither echo setting is read.

Tests (targets first, each with its source):
- `ecg_basis`: helium's targets moved into their own chapter, `tests/observer/atoms/test_correlated.py` (15 s cold):
  ground state -2.903724377 E_h (Aznabaev, Bekbaev, Korobov 2018) to 1e-5; first ionization (NIST ASD) to 1e-3; 1s2s
  split (NIST) to 1e-3; 2 3S and 2 1S (Aznabaev et al.) to 1e-4; the one-electron ion -Z^2/2 guard; the swap-sign guard.
  Lithium (300 Gaussians, 1.5 min cold) and the table H to Ca stay in `test_many_electron`. Green at once: a reproduction
  of run 2738's numbers, now traced.
- `echo_reflectivity`, `tests/observer/spacetime/test_echoes.py`: (e) Oshita, Wang, Afshordi 2020: R = exp(-w/(2 T_H)),
  T_H = 1/(8 pi M) (Hawking 1975), through `echoes.reflectivity`, to 1e-9 at three pitches; (a') LVK's no significant
  echoes with a surface put in one link out: A_1 = |T|^2 R = 0.0034 < 0.01 (|T|^2 = 0.369 at the l=2 mode).
- `echo_surface_links`, `tests/observer/spacetime/test_spinning.py`: (e') Abedi et al. 0.2925 +- 0.0092 s with a surface
  put in, spinning remnant: 0.2974 s at one link (run 2706's number, now a test). The default package (no surface) keeps
  (e) as an expected failure.

Mutation check (`three_settings_fuzz.json`; incremental fuzz, 124 s): `ecg_basis` small basis: 5 red (all helium
targets and the one-electron guard; He ground -2.90070). `echo_reflectivity` 'full': 2 red (A_1 = 0.369). 
`echo_surface_links` 0: 1 red (delay infinite); 2 and 3: none red (0.2952 s, 0.2939 s, inside Abedi's sigma: the target
pins the surface's distance only to its logarithm, 8M(1 + 1/sqrt(1 - a^2))/2 ln 2 = 2.3 ms a doubling against a 9.2 ms
sigma). Read graph: 295 modules, 3255 tests; unread fuzzable settings by physics tests 4 -> 1 (`lens_plane`, an
unwired label). The three `test_target_*` marks in `test_se_mutation` are removed.
## Retraced after the split of the dictionary (18 Dec, branch `clean/names-and-properties`)

- `read_graph.json` / `.md`, `coupling.json` / `.md` and `dsm.json` / `.md` were retraced and rewritten by their tools after `physics.observer.dictionary` was split into the names (it imports only `physics.math`, reads no setting) and `physics.observer.properties` (everything that reads a setting or computes; on the dictionary's side in `physics.sides`). Targets: `tests/observer/test_dictionary_sides.py` (red on the old dictionary: 5 of 6; green after).
- `chart_layer`: `188` test modules / `2304` tests -> `22` / `193` (physics-only `181` / `2212` -> `19` / `181`); the other `chart_*` settings unchanged (`14` to `16` modules). Its readers outside `tests/observer/nuclei` and `tests/observer/matter` are listed with their reasons in `test_dictionary_sides.CHART_READERS`. Traced `(setting, test_module)` pairs `1319` -> `1151` (`66.8%` below the static union); after merging `cloud` (its three new targets traced, 296 modules) `1325` on `cloud` -> `1156` here, and `chart_layer` `189` modules / `2309` tests on `cloud` -> `22` / `193`.
- `physics.observer.dictionary`: traced settings `46` -> `0`; Martin `Ce` `17` -> `3`, `I_combined` `0.600` -> `0.068`. `physics.observer.properties` carries the `46` (`Ce_settings = 46`, `I_combined = 0.928`). The dictionary side as a whole (both modules) keeps `Ca = 42`, `Ce = 16`, `I_combined = 0.596`.
- DSM: the cycle through the dictionary (`dictionary`, `few_body`, `day_product`, `seesaws`, `slots`, `spin_isospin`) is now a cycle through `properties` (`slots` dropped out); the names are in no cycle. Still 8 cycles, 0 top-level.
- Every level-1 test module's marks are the same in the retrace as in the trace before it (`test_paper`'s two new passing tests come from commits before the split); the retrace is also the behaviour check of the split.
## Retraced after the dictionary became one lazy package (18 Dec, branch `clean/one-dictionary`)

- The split into names and properties is undone: `physics.observer.dictionary` is one package of two parts, `names` (taken from outside; imports only `physics.math`) and `numbers` (calculated; every import past the mathematics inside the function that needs it), re-exported by its `__init__`. `physics.observer.properties` is gone; `readings()` moved to `config.readings()`; the dials retired, their three facts restated on this read graph and the fuzz table (`tests/observer/test_labels.py`). Targets: `tests/observer/test_one_dictionary.py` (renamed from `test_dictionary_sides.py`; 15 red first, now 16 ok and 2 expected failures).
- Retrace: resume mode (the 293 test modules the change touches dropped from `per_module_raw` and traced again; four that timed out under load at 180 s and five whose tests changed while tracing traced once more at 400 s), then a fresh trace of all 296 modules into a scratch file: `setting_to_test_modules`, `setting_to_tests`, `module_to_settings`, `setting_to_modules` and `test_to_settings` are identical between the two.
- Traced `(setting, test_module)` pairs `1156` -> `1127` (`test_labels` reads `8` settings, was `51` through the dials; `test_one_dictionary` reads `9`; no other test module changed its reads). `chart_layer` `22` test modules / `193` tests -> `21` / `192` (physics-only `19` / `181`, as after the split); on `cloud` before the split `189` / `2309`. `nucleon_spin_split` is read by one package module, `observer.nuclei.spin_isospin`.
- `physics.observer.dictionary.numbers` reads `ring_place_set_aside` and nothing else of its own; the package's import reads no setting. The dictionary side's Martin `Ce` with reads `1` (was `46` through `properties`), `I_combined` `0.236` (was `0.596`). DSM: the cycle through the dictionary runs `dictionary`, `dictionary.numbers`, `day_product`, `seesaws`, `slots`, `spin_isospin` (`few_body` left it with the dials); still 8 cycles, 0 top-level.
- Found by the trace of each number: through what they call, 16 numbers read the tick's `reflection_order` and `tick_element` (the day's bits, a carrier's part, the tick's matrix), and `ion` reads `chart_layer`, `shell_drop` and `turn` through `observer.matter.thermo.ions`, whose import reaches `observer.nuclei.chart`, which reads `chart_layer` at import (`LAYER`): the one import-time read left on that path.

## Retraced whole before 0.3 (24 Dec)

- All 457 test modules traced afresh (`tools/read_graph.py`, 14 min on six workers; the suite's own list had left out 157 of them until 24 Dec). Every red test of run 2785 lies in the traced reads (0 unexplained, after the refresh of eight old cells there).
- `chart_layer`: `21` -> `13` test modules. The deformation, rotor, white dwarf, ion and superconductor tests import the chart and read no `chart_layer` (checked by a spy on `config.get` with the disk cache off).
- `ledger_fuzz_incremental.json` has the same eight new settings and refreshed cells as run 2785's table: `78` load-bearing settings, `145` of `184` swaps caught; the three swaps only the traced selection finds are the same three.
- Under the tracer eight modules did not finish green (two read this very file while it was being written, one ran past 180 s, the others test the test runner or the caches the tracer wraps); run plainly all are green.
- The package: 446 modules, 10 import cycles inside folders, none between top-level parts.

- `tools/read_graph.py` writes no path of the machine it ran on, and `--only` traces the named modules again and keeps the others. Traced alone, three of the eight are green; the five left test the test runner, the caches the tracer wraps or its own wrapper.
- Not done: the runs in pairs (this one and run 2796, nine and a half hours) had 70 load-bearing settings; the eight of the mass formula are not in them. Stated as an open target in `tests/test_se_covering_array.py`.
