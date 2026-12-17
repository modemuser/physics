# Run 2795: Software Engineering Methods on the Physics Package

Branch `gem/2795`, branched from `cloud` tip (`3075310d`, after `clean/math-pure` merged at `386bfe5c`). Aim: apply seven software engineering analysis methods as tools under `tools/` with tests in `src/python/physics/tests/`, collect their outputs in `sims/run2795/`, and judge what each method reveals beyond run 2785 (`CRY-NEW-576`), what it costs, and whether it sticks.

## Searched first

- `scripts/registry.py find coupling mutation covering array`: 33 records hold at least half (`CRY-464` and `CRY-NEW-13` match `coupling` / `covering`; 0 records apply software-engineering mutation testing, DSM, or covering arrays to the package).
- `scripts/registry.py find read graph fuzz ledger`: 144 records hold at least half, led by `CRY-NEW-576` (run 2785: informed fuzzing of the 79-then-87 fuzzable settings ledger in `tools/fuzz_ledger.py`, yielding 68 load-bearing, 19 labels of which 16 slack, 0 pure candidates, and 22/80 epistatic pairs).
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

(Pending execution of Methods 1 to 7.)

## Slips

(None yet.)

## Limits

- Subprocess tracing and fuzzing exclude `LEVEL = 2` test modules, `test_ledger_fuzz*`, self-test modules `test_se_*`, and the 3 baseline 180s timeout modules (`test_nist_pins`, `test_many_electron`, `test_field`), matching run 2785.
