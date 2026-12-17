# Test Impact Analysis (`sims/run2795/impact_math_pure.json`)

## 1. Incremental Rerun Across `clean/math-pure` (`d8138867 -> HEAD`)

- **Full static union (run 2785)**: 8678 cells in 338.9 min wall (1858.8 CPU-min)
- **Incremental + read-graph pruned**: 2622 cells (2622 recomputed, 0 reused)
- **Incremental runtime**: 77.8 min wall (550.2 CPU-min) — **4.36x** faster wall clock

## 2. Fuzz Table Equivalence After `clean/math-pure` Test Renames/Splits

- **Exact matches**: 3453
- **Renamed/split math test matches**: 115
- **Run-2785 crash-kill bug fixes (`ok -> None` now in `red`)**: 1134 (making `new_only_load_bearing = ['observer_directions_continuous', 'place_order']`)
- **Post-cleanup newly added tests (`d8138867 -> HEAD`)**: 87
- **Post-run-2785 / pre-cleanup tests & modules (`62388bc2 -> d8138867`)**: 114
- **Existing `62388bc2` tests missed by run-2785 static union (caught via read graph)**: 3
- **Dynamic `pkgutil.iter_modules` scan hitting pre-cleanup `reheating.py` (`test_freeze` under `tick_element=eight reflections`, `modem.screen.raster._the_inverter`)**: 2
- **Unexpected regressions**: 0
- **Missing old red tests**: 0

## 3. Blast Radius Across the Last 20 Non-Merge Commits

- **Median invalidated cells on non-cleanup commits**: 0.65% of pruned cells (mean 9.08%)

| Commit | Invalidated | % pruned | % static | Subject |
|---|---:|---:|---:|---|
| `f7168ed3` | 54 | 2.1% | 0.6% | Run 2795: Methods 1-4 and 6 (read graph, mutation score, coupling metrics, DSM,  |
| `6bfc8907` | 0 | 0.0% | 0.0% | Every level takes the abstract up in its body: % abstract: ties beside each pass |
| `4fe756ac` | 17 | 0.7% | 0.2% | The tree grows from 0 and 1: the 0 the root, the 1 the first distinction with it |
| `fc6630a1` | 2622 | 100.0% | 30.2% | Math reads nothing of physics: names to the dictionary, reach to the modem, gold |
| `719e0adf` | 437 | 16.7% | 5.0% | Run 2785 landed: its record renumbered CRY-NEW-576; the eight settings added sin |
| `06572add` | 642 | 24.5% | 7.4% | The forbidden-word scan green before the merge into main: 198 forbidden and 77 s |
| `3c8ede9d` | 4 | 0.1% | 0.1% | README: the old heading back, Physics, Generated |
| `e8ec5c48` | 4 | 0.1% | 0.1% | README: GitHub's front door again in its old structure, updated: the package's f |
| `d4c9c9ff` | 2622 | 100.0% | 30.2% | Run 2785: informed fuzzing of the settings ledger (tools/fuzz_ledger.py, tests,  |
| `c3e43a07` | 4 | 0.1% | 0.1% | README: headed by the short name, opens with the question, its example runs, eve |
| `35a7a2a1` | 4 | 0.1% | 0.1% | The article's sections 3 and 4 in cadence: symbols into displayed equations, cro |
| `b9ea5a92` | 54 | 2.1% | 0.6% | The article's sections 1 and 2 in cadence: the same claims, strings of symbols m |
| `f43e6448` | 4 | 0.1% | 0.1% | The article's sections 5 and 6 in cadence: strings of symbols turned into words, |
| `48e6a783` | 54 | 2.1% | 0.6% | The article's cadence as six targets, one per section of its body, expected fail |
| `e5108d43` | 0 | 0.0% | 0.0% | Marks: the note and the letter read by the mark guards too; the families' table  |
| `3f26d531` | 524 | 20.0% | 6.0% | Marks by kind: a reading is marked R, a put-in P, an ansatz called an ansatz |
| `5d97933c` | 50 | 1.9% | 0.6% | The hedge test now reads the note and the letter too, rewritten in cadence |
| `ccd610f6` | 0 | 0.0% | 0.0% | test_marks: drop a definitions entry the nuclear chart's legend no longer has |
| `dc2293a3` | 50 | 1.9% | 0.6% | Readings stated flatly in the article and the book; a test keeps the hedges out |
| `f260c392` | 0 | 0.0% | 0.0% | test_procedure: the home page has no method section since the laws table took it |
