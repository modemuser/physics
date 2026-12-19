# Run 2799: The knock-out table and the sweep both ways moved out of the test suite

A shake question is a run, not a standing test (Gemini 37, Part 1: moving `tests/machine/test_knock_sweeps.py` and `tests/machine/test_knock_sweeps_pins.py` out of the standing test suite into `tools/knock_sweeps.py` and `sims/run2799/`).

## Searched first

- `scripts/registry.py find knock`: 4 records (`CRY-NEW-558`, `CRY-NEW-548`, `CRY-NEW-527`, `CRY-NEW-523`).
- `scripts/registry.py find meeting_rules`: 13 records led by `CRY-NEW-527` (`run 2731`) and `CRY-NEW-548` (`run 2743`).
- `scripts/registry.py find knock_out_table`: 0 records; `scripts/registry.py find 2728 2731`: `CRY-NEW-523` (run 2728 knock-out table) and `CRY-NEW-527` (run 2731 sweep both ways).
- Read `sims/run2728/lab_notes.md`, `sims/run2731/lab_notes.md`, `sims/run2731/sweep.txt`, `src/python/physics/tests/machine/test_knock_sweeps.py`, `test_knock_sweeps_pins.py`, `test_light_lead.py`, and `test_found_meetings.py`.

## Predictions

Written before running `tools/knock_sweeps.py --out sims/run2799`:

1. All 25 modules of `KNOCK_MODULES` under the baseline (`put in`, no knock-out), the four knock-outs (`raster`, `chronons`, `modem`, `all`), and `meeting_rules=found` (150 cold subprocess runs with `PHYSICS_NO_DISK_CACHE=1`) complete without timeout (`< 600 s` per child).
2. In the knock-out table, knocking out `'all'` turns tests red across meeting-reading modules (including `modem.modulation.test_one_arrow` and `machine.test_stateless`), while non-meeting modules such as `observer.nuclei.test_nucleus_views` stay wholly green under every knock-out.
3. In the sweep both ways (`put in` vs `meeting_rules=found`), `meeting_rules=found` changes test marks in meeting-reading modules (fewer reds than run 2731's 55 because run 2743 wired bracket fusion into `'found'`, leaving ~18+ fusion reds and other rule differences, while non-meeting modules such as `observer.nuclei.test_nucleus_views` stay unchanged).

## Results

Command run:
```sh
PYTHONPATH=src/python .venv/bin/python tools/knock_sweeps.py --out sims/run2799
```
Completed in `142.92 s` using 8 workers (150 cold subprocess runs, `PHYSICS_NO_DISK_CACHE=1`, 0 timeouts). Outputs saved in `sims/run2799/knock_out_table.txt`, `sims/run2799/sweep_both_ways.txt`, and `sims/run2799/results.json`.

### Knock-out table (`sims/run2799/knock_out_table.txt`)

| Knock-out | Modules changed (of 25) | Modules unchanged (of 25) | Notes |
|---|---:|---:|---|
| `raster` | 8 | 17 | `machine.test_stateless` and `modem.modulation.test_one_arrow` both change (`reached` / `FAIL`) |
| `chronons` | 8 | 17 | `machine.test_conservation`, `test_cpt_sweep`, `test_stateless`, `test_chronon`, `modem.test_light`, `test_places`, `test_seesaw`, `test_one_arrow` |
| `modem` | 9 | 16 | `observer.atoms.test_binding`, `machine.test_conservation`, `test_cpt_sweep`, `modem.screen.test_meetings`, `test_one_arrow`, `test_chronon`, `test_light`, `test_places`, `test_seesaw` |
| `all` | 15 | 10 | All meeting-reading suites break; `observer.nuclei.test_nucleus_views` stays wholly green across all 4 knock-outs |

### Sweep both ways (`sims/run2799/sweep_both_ways.txt`, `put in` vs `meeting_rules=found`)

- 18 of 25 modules change (`38` `red` and `23` `stopped` entries across modules where `run_module` halted at an earlier failure; `0` `reached` entries).
- 7 of 25 modules stay unchanged: `observer.atoms.test_binding` (after run 2743 wired bracket fusion into `found` and Gemini 36 renamed `test_fuse_meeting_merges_twelve_pairs_with_energy_unaccounted`), `modem.modulation.test_loop`, `modem.stack.test_e12_tick`, `observer.spacetime.test_gravity`, `observer.matter.thermo.test_temperature`, `observer.nuclei.test_nucleus_views`, and `modem.screen.test_photon`.

Predictions 1, 2, and 3 held. Both tables reproduce the conclusions of `CRY-NEW-523` (run 2728), `CRY-NEW-527` (run 2731), and `CRY-NEW-548` (run 2743), so no new registry record was added. The standing test suite now replaces the 21 subprocess pins (`test_knock_sweeps_pins.py`) with direct in-process assertions in `test_light_lead.py` and `test_found_meetings.py`.

## Slips

None. Every child finished cleanly within 71 s (longest child `observer.atoms.test_binding` at ~70.4 s).
