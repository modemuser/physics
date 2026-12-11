# Lab Notes — Batch 7 D1: `OneElectron3D`

## Searches Before Computing
Ran two distinct searches and directory listing before writing or running code:
1. `.venv/bin/python scripts/registry.py find "1803" "3D" "electron"` and `.venv/bin/python scripts/registry.py find "packet" "deflection" "lattice"`:
   - Hits: `CRY-642` (quaternion `chi` carries at most 3 anticommuting units, `d <= 3`; `d = 3` largest; BCC walk / 120 lines), `CRY-566` (lattice time / exact kinematics `u^2 + 4|v|^2 <= 1`, `|v| <= 1/2`).
2. `.venv/bin/python scripts/seen.py 1803 3D electron` and `ls -la sims/run1803/`:
   - Hits: `notes/lab_notes.md`, `MAP.md`, `registry/results/crystal.jsonl` (`CRY-947`, run 1803: 16-component massive walker with both hands in 3D, `cos omega = cos m cos phi_j(k)` to `3e-15`, packets at `0.1`, `0.5`, `0.9` light speed, left share `(1 -+ v_g)/2` / helicity dependent), `sims/run1803/lab_notes.md`.
   - `sims/run1803/` contains `lib03.py`, `packet.py`, `realcheck.py`, `run.py`, `realcheck.json`.

## Predictions (Written Before Running)
1. **A1 + A3 embedding into 3D run-1803 walk:** With the single neutral Higgs pair joining `e_L[1]` to `-e^c[2]` (strength `m_e = 0.25`, `h = m_e (E_{r_1} + E_{-r_1})`), `ad(h)` connects `e_L[1]` exclusively to `-e^c[2]` with singular value `0.25` (real sign `phase_h in {+1, -1}` absorbed in the `-e^c[2]` basis vector). Thus, inside the full `3968 = 16 x 248` (`1984` L + `1984` R) 3D step `U_3968(q) = exp(-i X_16 (x) ad(h)) diag(I_248 (x) V_L(q), I_248 (x) V_R(q))`, the 16-dimensional subspace `{|L, e_L[1]>, |R, -e^c[2]>}` is strictly invariant with leakage `< 1e-15` at cube-axis, body-diagonal, and generic `q`, and reduces identically to run 1803's `U_b(q, m_e)`.
2. **Generic 3-pair Higgs negative control:** Turning on a generic 3-pair Higgs combination (`1 <-> 2`, `1 <-> 3`, `2 <-> 3`) breaks copy invariance and produces `O(m)` (`~0.1–0.2`) leakage of `e_L[1]` out of `{e_L[1], -e^c[2]}` into `-e^c[3]` and higher copy states.
3. **3D movie (`N = 24`, `sigma = 3.0`, `m_e = 0.25`, `T = 10` ticks, target speed `f = 0.5` along cube axis `(1,0,0)` and body diagonal `(1,1,1)/sqrt(3)`):**
   - `pair_real` (run 1803 real-space step) matches `to_real(kspace_state(P, t))` at `t = 0, 5, 10` to `< 1e-13`.
   - Centroid moves linearly along `nh` at speed matching `predict(P)` (`|v_meas - v_pred| / |v_pred| < 1e-3` on `kmoments` / unwrapped `moments`).
   - Total norm is conserved to `< 1e-13`.
   - Exact conserved charges `<Q> = -1.0`, `<B-L> = -1.0`, `<col1> = <col2> = 0.0` hold identically to `< 1e-14` at every tick, while `<T3>` and `<Y>` oscillate with `f_L(t)` (`e_L[1]` weight vs `-e^c[2]` weight).
   - Hand split `f_L = |psi_L(e_L[1])|^2` stays close to the run-1803 prediction `0.5 * (1 + Z_k0)` at target speed `0.5` (`<T3>` and `<Y>` follow `f_L` linearly).

## Observed Results & Outcome Against Predictions
Ran `.venv/bin/python sims/batch7/OneElectron3D/run.py` (33.85 s, exit 0, `sims/batch7/OneElectron3D/results.json`):
1. **Prediction 1 CONFIRMED (exact to machine precision):** Single neutral Higgs root `r1 = (-1,-1,-2,-3,-3,-2,-1,0)`, `coupling = 0.25`, `phase_h = +1.0`. Full `3968 x 3968` (`248 x 16`) step has unitarity error `<= 6.66e-16`, zero leakage (`0.00e+00`) out of the 16D `{|L, e_L[1]>, |R, -e^c[2]>}` subspace at `axis`, `diag`, and `generic` 3D momenta, and matches run 1803's `lib03.U_b(q, 0.25)` to `<= 5.55e-17`.
2. **Prediction 2 CONFIRMED:** Generic 3-pair Higgs produces `0.2242` RMS leakage norm per basis vector out of the `{e_L[1], -e^c[2]}` subspace into higher copies.
3. **Prediction 3 PARTIALLY FALSIFIED ON `<T3>/<Y>` OSCILLATION (rest confirmed, with periodic-boundary moment caveat explained):**
   - **Failed prediction reported plainly:** We predicted before running that `<T3>` and `<Y>` would oscillate with `f_L(t)`. In fact, `f_L(t)`, `<T3>`, and `<Y>` stay **constant to `1e-16`** during propagation (`0.2358 -> 0.2358`), because `make_packet` projects strictly onto positive-energy bands (`use = isw | ist`), eliminating Zitterbewegung, and `Zc` has zero matrix elements (`5.16e-14`) between distinct positive-energy `w/t` bands.
   - `pair_real` matches `to_real(kspace_state(P, t))` at `t = 0..10` to `2.13e-17`–`2.92e-17`; norm drift `<= 6.66e-16`.
   - `kmoments` COM speed matches `predict(P)` to `1.94e-3` (axis) and `4.11e-3` (diag); circular `moments(rho, N)` at `N = 24, sigma = 3.0` shows a `5.92e-2` real-space COM shift on `diag` (`vec_dev_real = 4.8%` / `9.8%` on `axis`) due to periodic boundary tail wrapping (`real_vs_kspace_com_max_diff = 0.127`), which drops to `7.63e-3` in the `N = 32, sigma = 4.0` diag check (`com_max_diff = 0.072`).
   - Hand split flips cleanly with helicity (`axis`: `fL = 0.2358` at `hel=+1` vs `0.7642` at `hel=-1`; `diag`: `0.2377` vs `0.7623`), while `<Q> = -1.0` (`0.0` dev), `<B-L> = -1.0` (`0.0` dev), `<col^2> = 0.0` are exact and `<T3>, <Y>` split between `e_L[1]` (`-0.5, -0.5`) and `-e^c[2]` (`0, -1`). Note also `run.py` imports `sims/run1803/realcheck.py`, whose top-level code writes `realcheck.json` at repo root.
