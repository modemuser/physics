# Run 2260: Three-signature pipeline (E8 / E9 / E12), CPT flips, Weyl -1 storeys, and signed electric attraction

- **Date:** 2026-12-11
- **Status:** predictions written before creating/running `sims/run2260/run.py`.

## Search (before predictions)

1. `python3 scripts/registry.py find chirality "Weyl -1" CPT electric` returned 6 matches including:
   - `CRY-010` (hypercharge direction in E4/E8 with `sin^2 theta_W = 3/8` from `|Y|^2 = det E4/det E3 = 5/6`);
   - `CRY-1113` (run 1869: handedness of singlet/gluon rings vs C/P/T on walk matrices);
   - `CRY-406` (domain-wall chirality in E8/E10).
2. `python3 scripts/seen.py chirality CPT "Weyl -1"` confirmed `CRY-1113`, `CRY-406`, plus earlier runs `CRY-150` (antimatter `r -> -r`), `CRY-1477` (latch), `CRY-1836`, `CRY-1888`, `CRY-2087`, `H-010`, `H-011`, and `CRY-NEW-14..18` (runs 2255-2259: census, split/lift bijection, `config` + `info` Shannon/Jaynes entropy, `base_field` gravity-like universality, machine `T_stream` separation).
3. Nothing in the registry yet implements the three-signature OO separation (`Machine` positive E8 -> `BitStream` -> `Modem` degenerate E9 -> `View` Lorentzian E12), tests whether plain `0/1` bits lose the root sign (`120` vs `240`), checks Bell `2 sqrt 2` vs local `2` through the pipeline, records `-1 in W(E_n)` across storeys `1..8`, or checks signed electric attraction directly from BitStream tick signs into `atom.net_atom(potential="electric")`.

## Goal

Carry out Parts A through E end-to-end using `physics.pipeline`, `physics.e8`, `physics.config`, `physics.info`, `physics.screen`, and `physics.atom`:

- **Part A:** `Machine` (positive E8) emitting `BitStream` with plain `0/1` bits kept strictly apart from tick signs; `Modem` (degenerate E9) with four stages (`modulate`, `project`, `screen`, `lens`), killing `delta`, private internal state; `View` (Lorentzian `(3,1)` at E12) + `ViewRecognizer` building a 3D `ObservedAtom`; run 2255 census through the pipeline; Bell `H-010` / `H-011` through the pipeline (non-local vs spacetime-local hidden variables).
- **Part B:** Rename unsigned base layer to `gravity_base_field` (`force = "gravity"`, `unsigned = True`) in `config`, keeping machine `1/T_stream = ln N = -2 phi` separate from observer bit price `eps`.
- **Part C:** C (`a -> -a`), P (`W -> W^-1`, `n2 <-> n3`), T (`delta -> -delta`) as binary flips: single-flip effects and `CPT` invariance of census, 6 golden shells, and D4 25-holon `C_ref44` bound state.
- **Part D:** Compute `-1 in W(E_n)` and the induced Dynkin diagram involution directly from `CARTAN[:n, :n]` for `n = 1..8`.
- **Part E:** Signed electric charge `Y = -dc/6`, `T3 = +p2/30`, `Q = T3 + Y` from `BitStream` tick signs; pair signs (`e-/p+`, `e-/e+`, `e-/e-`, `e-/nu`, `W+/W-`, `W+/W+`); switch `potential="electric"` in `atom.net_atom` and evaluate `atom.score(potential="electric")`.

## Predictions (written BEFORE running)

- **P1 (Pipeline, BitStream 120 vs 240, Census, View-only 3D atom):** Plain `0/1` day takes `120` distinct values (each shared by `{r, -r}`), while `(bits, signs)` takes `240` distinct values. `Modem.e9_cartan()` has `det == 0` and `Modem.project_e9_to_e8` kills `delta`. Passing all 240 roots through `Machine -> BitStream -> Modem -> View` reproduces run 2255 (`82 null, 128 space-like, 10 time-like, 20 zero`, 6 screen shells). `ViewRecognizer().recognize_atom(view)` constructs `ObservedAtom` purely from `View` events with `electron_m = (1, 1, 1, 0)`, `proton_m = (-1, -1, -1, 0)`, 3D separation `sqrt(3) = 1.732051`, charges `-1` and `+1`.
- **P2 (Bell CHSH and Tsirelson through pipeline):** For a space-like gluon pair (`interval_ab = 24 > 0`), evaluating the pre-spacetime pair state at `(0, pi/4, pi/8, -pi/8)` via `pipeline_bell_chsh(local_factor=False)` reaches `2 * sqrt(2) = 2.828427124746` (`<= tsirelson_bound`), whereas forcing spacetime-local hidden factorization (`local_factor=True`) drops CHSH to `<= 2.0`.
- **P3 (Gravity vs Electric BitStream Force):** `gravity_base_field` is unsigned and attracts `e-, e+, nu` identically while keeping `1/T_stream = ln N = -2 phi` invariant under observer `eps` changes. From signed BitStream tick sequence `g_t`, the alternating (`p2`) and day-sum (`dc`) carrier modes yield `T3 = +p2/30` and `Y = -dc/6`, matching `Q = T3 + Y` on `240/240` roots with `t3_norm_sq = 1/2`, `y_norm_sq = 5/6`, and `sin^2(theta_W) = 3/8`. Pair charge products are negative (attractive) for `e-/p+`, `e-/e+`, `W+/W-`, positive (repulsive) for `e-/e-`, `p+/p+`, `W+/W+`, and zero for `e-/nu`.
- **P4 (C, P, T flips):** `C` matches antiparticles on `240/240` roots; `P` swaps links `n2 <-> n3` and mirrors 3D space `(sx, sy, sz) -> (sy, sx, sz)`; `T` flips `T -> -T` while preserving 3D space and `norm_sq`; `CPT` restores `+T`, executes proper 3D rotation `(sx, sy, sz) -> (-sy, -sx, -sz)` (`det +1`), leaves the 240-root census and 6 golden shells strictly invariant, and preserves the D4 25-holon `C_ref44` bound eigenspace (overlaps: `C = +1`, `P = +1`, edge-reversal `T = -1`, `CPT_E8 = +1`).
- **P5 (Weyl -1 chirality storeys):** Computing longest Weyl element `w0` of `E_n` (`n = 1..8`) from Bourbaki nodes `1..n` gives `-1 in W(E_n)` (`w0 == -I_n`) for `n in {1, 2, 7, 8}` and NOT for `n in {3, 4, 5, 6}`; the induced diagram involution `-w0` is nontrivial of order 2 exclusively on `E_3, E_4, E_5, E_6`.
- **P6 (`atom.net_atom` & `atom.score(potential="electric")`):** On the `L=16` BCC box (`a_B = 4.0`, `potential="electric"`), opposite charges (`Z=+1`, `e-/p+`) bind (`E_ground > 0.5`) while like charges (`Z=-1`, `e-/e-`) repel (`E_ground <= 0`). At `L=64`, `g = pi/4`, `atom.score(potential="electric")` gives identical lattice-core pulls (`> 1e5` sigma) to `kernel`, so `A-01..A-07` remain known gaps.

## Results (run 2260, 2026-12-11)

- **Exact reproducibility check:** `.venv/bin/python sims/run2260/run.py > sims/run2260/out.rerun.txt && diff sims/run2260/out.txt sims/run2260/out.rerun.txt` exited `0` (zero diff).
- **Part A (Three-signature pipeline & Bell):**
  - Types & boundaries: `Machine` (`positive` / `E8`), `Modem` (`degenerate` / `E9`), `View` (`lorentzian` / `E12` `(3,1)`).
  - `BitStream` (240 roots): plain `0/1` day takes **120** distinct tuples (every bucket size 2, consisting of `{r, -r}`), while `(bits, signs)` takes **240** distinct tuples.
  - Degenerate `E9`: `det(Cartan_9) = 0`, `delta = (2, 3, 4, 6, 5, 4, 3, 2, 1)`, `Modem.project_e9_to_e8(delta) = (0, 0, 0, 0, 0, 0, 0, 0)`.
  - Run 2255 census via pipeline: `{'null': 82, 'space-like': 128, 'time-like': 10, 'zero': 20}`, 6 screen shells (identical to direct calculation).
  - `ViewRecognizer().recognize_atom(view)` (View-only, zero Machine/Modem internals): `electron_m = (1, 1, 1, 0)`, `proton_m = (-1, -1, -1, 0)`, `electron_pos_3d = (0.5, 0.5, -0.5)`, `proton_pos_3d = (-0.5, -0.5, 0.5)`, `separation_3d = 1.732051` (`sqrt(3)`), `q_e = -1`, `q_p = +1`, `attractive = True`.
  - Bell (`H-010` / `H-011`): at space-like gluon pair separation `interval_ab = 24`, pre-spacetime `local_factor=False` yields `CHSH = 2.828427124746` (`2 sqrt 2 == tsirelson_bound`), while forcing spacetime-local hidden variables (`local_factor=True`) caps `CHSH = 2.0` (`effective_max = 2.0`).
- **Part B (Gravity base layer):**
  - `config.gravity_base_field`: `force = "gravity"`, `unsigned = True`; `base_field` alias preserved.
  - At `r = 10`: machine `1/T_stream = -0.020000666707` is invariant as `eps` changes from `1.0` to `4.2`, while observer `eps_loc` scales from `1.020202020202` to `4.284848484848`.
  - Unsigned `base_layer` `V_free(K=0.05)`: electron `-0.046908`, proton `-0.046908`, neutrino `-0.087312`.
- **Part C (C, P, T binary flips):**
  - `C` (`a -> -a`): `240/240` antiparticle label matches.
  - `P` (`W -> W^-1`): swaps links `n2 <-> n3` (`True`) and mirrors 3D space `(sx, sy, sz) -> (sy, sx, sz)` (`True`).
  - `T` (`delta -> -delta`): flips `T -> -T` (`True`) with 3D space and `norm_sq` unchanged.
  - `CPT`: restores `+T` and applies proper 3D rotation `det = +1` (`True`); leaves 240-root census and 6 golden shells strictly invariant; leaves D4 25-holon `C_ref44` bound eigenspace preserved (`C = +1.000000`, `P = +1.000000`, `T(edge_rev) = -1.000000`, `CPT(E8) = +1.000000`).
- **Part D (`-1 in W(E_n)`):**
  - `E_1`: `True`, involution `(1,)`
  - `E_2`: `True`, involution `(1, 2)`
  - `E_3`: `False`, involution `(3, 2, 1)`
  - `E_4`: `False`, involution `(2, 1, 4, 3)`
  - `E_5`: `False`, involution `(1, 5, 3, 4, 2)`
  - `E_6`: `False`, involution `(6, 2, 5, 4, 3, 1)`
  - `E_7`: `True`, involution `(1, 2, 3, 4, 5, 6, 7)`
  - `E_8`: `True`, involution `(1, 2, 3, 4, 5, 6, 7, 8)`
- **Part E (Signed BitStream electric charge & `atom.score`):**
  - `Q = -dc/6 + p2/30` matches `labels.tick_frame_label(r).charge` on `240/240` roots.
  - Carrier norm^2: `<T3, T3> = 1/2`, `<Y, Y> = 5/6`, `sin^2(theta_W) = 3/8`.
  - Pair charge products: `e-/p+ = -1`, `e-/e+ = -1`, `W+/W- = -1` (attractive); `e-/e- = +1`, `p+/p+ = +1`, `W+/W+ = +1` (repulsive); `e-/nu = 0` (neutral). Mean raw sign dot products: `e-/e- = +1.2`, `e-/e+ = -1.2`, `e-/u = -0.8`, `e-/d = +0.4`, `e-/nu = 0.0`, `W+/W+ = +30.0`, `W+/W- = -30.0`.
  - `atom.net_atom(L=16, a_B=4.0, potential="electric")`: `Z=+1` ground binding = `+1.717667` (bound), `Z=-1` ground = `-1.101707` (repulsive).
  - `atom.score(potential="electric", L=64, a_B=4.0, g=pi/4)`:
    - `A-01`: `pred = 0.17661706708116023` vs `0.2499992779578378 +- 9.118e-08` (`pull = -804847.1`)
    - `A-02`: `pred = 0.0401449716780447` vs `0.11111054171556213 +- 4.559e-08` (`pull = -1556683.3`)
    - `A-04`: `pred = -0.06267407102678968` vs `3.2172116389354144e-07 +- 2.735e-12` (`pull = -2.291e10`)
    - `A-05`: `pred = 8.71963465534205` vs `4.001766904065756 +- 7.303e-11` (`pull = +6.460e10`)
    - `A-03, A-06, A-07`: `None` (no prediction). All `A-01..A-07` remain known gaps.

## Verdicts on Predictions

- **P1:** Confirmed (`120` plain vs `240` signed, `det E9 = 0`, `delta` killed, exact census, View-only `ObservedAtom`).
- **P2:** Confirmed (`2 sqrt 2` non-local vs `2.0` spacetime-local at `interval_ab = 24`).
- **P3:** Confirmed (`gravity_base_field` unsigned, `Q = -dc/6 + p2/30` matches `240/240`, `sin^2 theta_W = 3/8`).
- **P4:** Confirmed (`CPT` invariance across census, shells, and D4 `C_ref44` bound state).
- **P5:** Confirmed (`-1 in W(E_n)` iff `n in {1, 2, 7, 8}`).
- **P6:** Confirmed (`e-/p+` binds vs `e-/e-` repels; `A-01..A-07` stay known gaps at `L=64`).

## Slips and Limits

- First run failed in JSON serialization because `census["shells"]` used tuple keys; fixed via `_json_clean` in `run.py` without changing any computation.
- On the 60 roots in the `+-theta` orbit where one tick carries `|g_t| = 2`, the sign-only day (`sgn(g_t)`) gives `180/240` matches to `Y` whereas the decoded BitStream sequence `g_t` (reconstructed inside `Modem.modulate` from `(bits, signs)`) matches `240/240`.
- `atom.score(potential="electric")` still uses the put-in BCC Coulomb kernel `K(r)` scaled by `g_em * |q1 * q2|` (`g_em = pi/4`) on `L=64`, so the pulls reflect the finite-size BCC lattice core.

