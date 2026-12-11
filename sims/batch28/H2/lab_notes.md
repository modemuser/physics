# Lab Notes: H2 `TheFourthAndTheZ`

## searched first
- `.venv/bin/python scripts/registry.py find neutrino Z fourth dimensionless` (`59`+ hits including `CRY-1167`, `CRY-229`, `CRY-1576`, `CRY-1567`, `CRY-1627`, `CRY-1632`).
- `.venv/bin/python scripts/seen.py "neutrino Z"` (pointing to `sims/run1950/lab_notes.md`, which we read in full).
- Read `CRY-1576`, `CRY-1627`, `CRY-1632` from `registry/results/crystal.jsonl`.

## tested
`sims/batch28/H2/run.py` (exact `fractions.Fraction` arithmetic on `physics.e8`, `physics.tick`, `physics.labels`), constructing `t_vec = w_+ / 2`, `y_vec = -b / 6`, `q_vec = t_vec + y_vec`, `z_vec = t_vec - (3/8) q_vec = (5/8) t_vec + b / 16` (`|z|^2 = 5/16`, `<z, q> = 0`), verifying `T3`, `Y`, `Q` across all 240 roots, and recounting neutral `Z`-coupling states across old labels, tick's frame, `CRY-1627` (one-slot Higgs), `CRY-1632` (two mirrors `1~2, 3~4`), and `CRY-1576(b)` (four frames = one body) against PDG `S007NE`: `N_nu = 2.9963 +- 0.0074`.

## predicted
Saved before running in `sims/batch28/H2/predictions.md`: old `4` (`+136 σ`), tick `10` (`+946 σ`) + `20` movers at `0`, `CRY-1627` (`1` Higgs + `3` disjoint + `6` sharing, all `<r, z> = +1/2`), `CRY-1632` (`5` kept doublet states, `2` massless), `CRY-1576(b)` (`1`), no reading fixing `N_nu = 3` without an uncomputed mass > `M_Z/2`.

## results (`sims/batch28/H2/out.txt`)
- Exact vectors verified: `|t|^2 = 1/2`, `|y|^2 = 5/6`, `|q|^2 = 4/3`, `|z|^2 = 5/16`, `<z, q> = 0`.
- Old frame (`physics.labels.old_label`, `colour == (0,0)`, `T3 = +1/2, Y = -1/2`): **10** roots total (`4` `nu` in generations `1..4`, plus `6` `Higgs_10_6`).
- Tick frame (`physics.labels.tick_frame_label`, `Q = 0`, colourless): **10** `.L` roots (`<r, z> = +1/2`), **10** `.Lbar` roots (`-1/2`), and **20** `nu^c/singlet` movers (`0`).
- `CRY-1627` one-slot (with Higgs at `{4, X}`): `1` Higgs (`{4,X}`), **3** disjoint (`{1,2}`, `{1,3}`, `{2,3}`), **6** sharing a place (`{1,4}`, `{1,X}`, `{2,4}`, `{2,X}`, `{3,4}`, `{3,X}`), all with `<r, z> = +1/2`.
- `CRY-1632` two mirrors (`1~2, 3~4` acting on the 10 pairs): **5** orbits `[('1','2')]` (size 1), `[('3','4')]` (size 1), `[('1','X'),('2','X')]` (size 2), `[('3','X'),('4','X')]` (size 2), and `[('1','3'),('1','4'),('2','3'),('2','4')]` (size 4), giving `5` kept doublet modes (`2` massless, `3` massive/paired).
- Against PDG `N_nu = 2.9963 ± 0.0074` (`S007NE`): `4` (`+135.6 σ`), `10` (`+946.4 σ`), `CRY-1627` `3` disjoint only (`+0.5 σ`) vs `9` (`+811.3 σ`), `CRY-1632` `2` massless (`-134.6 σ`) vs `5` kept (`+270.8 σ`), `CRY-1576(b)` `1` body (`-269.8 σ`), movers `0` (`-404.9 σ`).

## slips
- First run of `H2/run.py` had two script bugs: (1) passed tick-frame roots directly to `old_label(r)` without applying `gN` and filtered `old_label` by `colour == '1'` instead of `(0, 0)`; (2) treated `tick_frame_label(r).generation` (which is a tuple `('1', p, -1)`) as a string `'1'..'4'`, making all 10 `CRY-1632` orbits appear to be fixed points of size 1. Fixed both bugs (`ec_by_place[gen[1]]` and explicit `m01, m23` mover reflections); re-run exited `0` cleanly.

## limits
- Counts Cartan pairings `<r, z>` in the algebra; no decay width calculation, no derivation of why the `6` sharing doublets or Higgs slot in `CRY-1627` lie above `M_Z/2`.
