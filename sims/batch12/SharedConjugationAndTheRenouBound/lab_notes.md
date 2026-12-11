# Lab Notes: B4 SharedConjugationAndTheRenouBound

## Searched first
- `.venv/bin/python scripts/registry.py find "Renou" "6.828" shared conjugation` (`CRY-1056`, `CRY-1071`, `CRY-866`)
- `.venv/bin/python scripts/seen.py shared conjugation walkers bound` (`CRY-1071`, `CRY-1056`, `MAP.md`, `notes/batch11-draft-notes.md`)
- Reused: `sims/batch11/OneSharedConjugationAcrossWalkers/run.py` (`Z16`, `Theta = Z16 x Z16`, `P_eq`, `renou.py`), `sims/run1858/run.py` (`Jof(V)`, `E` light band, `6 sqrt 2` test), and `sims/run1837/run.py` (`Frame A` `W` and `Frame B` `H_0` `16`-state electron blocks).
- Found: `CRY-1071` showed `Theta = Z_16 x Z_16` anticommutes with `J_1, J_2`, capping Renou at `<= 4 sqrt 3 = 6.9282` (`4 + 2 sqrt 2 = 6.828427` on real `Phi+` / rebits), whereas `P_eq = (I - J_1 J_2)/2` gives `6 sqrt 2 = 8.485281`. `CRY-1056` showed `J(V x V)` equals `J_1 = J_2` on the `P_eq` sector with total phase `< pi`.

## Tested
- Set up two-walker steps `U(s) = C(s) (V x V)` on BOTH:
  1. `CRY-1056`'s `4`-dim light band `E = C^2` of `V*(k = (1, 0, 0))` (plus `4`-walker embedding `E^{x4}` for the Renou triangle), and
  2. Batch 11's `16`-state electron blocks (Frame A: `e_A` `10`-cycle + `6`-cycle of `W`; Frame B: `e_B` `10`-cycle + `6`-cycle of `H_0` and `W`).
- Test swap-type couplings `C(s)` for `s in [0, pi]` (33 grid points `k * pi / 32`):
  - (i) `Theta`-commuting / rebit-preserving swap `C_rebit(s) = exp(s * A_Theta)` (projected into the `{Theta, X}-commuting` swap-antisymmetric generator, e.g. `S_{12} (P_+(Theta) ...)` or `(Z_1 - Z_2)`-coupled real rotation),
  - (ii) `J_1, J_2`-linear copy-swap `C_J(s) = exp(s * J_1_avg * S_12)` where `J_1_avg = (J_1 + J_2)/2` (note on `P_eq`, `J_1 = J_2` so `(J_1_avg S_12)^2 = -P_eq`, giving `exp(s J_1_avg S_12) = P_opp + cos(s) P_eq + sin(s) J_1 S_12 P_eq`),
  - (iii) Opposite-sector coupling `C_opp(s) = exp(s * S_12 * (J_1 - J_2)/2)`.
- Compute across `s in [0, pi]`:
  (a) exact commutator norms `[C(s), J_1]`, `[C(s), J_2]`, `[C(s), Theta]`, plus `||P_+(Theta) J_tot(s) P_+(Theta)||`;
  (b) the Renou three-party value with the unit `J_tot(s) = J(U(s))` in the `6 sqrt 2` sector vs restricted to `V_+(Theta)`;
  (c) whether the `V_+(Theta)` value ever reaches or exceeds `4 sqrt 3 = 6.928203` under one unit.

## Predictions (written BEFORE running)
- Any coupling `C(s)` preserving the `(k <-> -k)` sector `V_+(Theta)` (`[C(s), Theta] = 0`) leaves `Theta U(s) Theta = U(s)^T` (up to swap) and hence `J_tot(s)` still anticommutes with `Theta`, killing imaginary observables inside `V_+(Theta)` and leaving the Renou value at or below `6.828427` (and real QM upper bound `4 sqrt 3 = 6.928203`); conversely, the `6 sqrt 2 = 8.485281` value appears ONLY on `P_eq` (`C_J(s)` preserves `P_eq` and `[C_J(s), J_1] = [C_J(s), J_2] = 0` on `P_eq`, while violating `[C_J(s), Theta] != 0` except at `s = 0, pi`).

## Results
- **Walk's `4`-dim light band `E = C^2` (`k = (1, 0, 0)`, `CRY-1056` setup, `s ∈ [0, pi]` 33-point grid):**
  - `C_J(s) = exp(s (J_1 + J_2) S_{12} / 2)`: commutes with `J_1` and `J_2` inside `P_eq` (`||JtJ - J1||_{Peq} <= 1e-14`), preserves `P_eq` (`leak = 0`), and maintains Renou value **`8.485281` (`6 sqrt 2`)** in the `P_all` sector across all `s ∈ [0, pi]`; BUT breaks `Theta` (`||[C_J(s), Theta]||` = `0.701` at `pi/4`, `0.992` at `pi/2`), and `J_tot(s)` STILL anticommutes with `Theta` (`||P_+(Theta) J_tot(s) P_+(Theta)|| <= 7.17e-15`, `0` inside `V_+(Theta)`).
  - `C_th(s) = exp(s (Z_1 - Z_2) S_{12})`: preserves `Theta` (`||[C_th, Theta]|| < 1e-14`), BUT breaks `[C_th, J_1]` (`0.865` at `pi/4`, `1.348` at `pi/2`), AND keeps **`||P_+(Theta) J_tot(s) P_+(Theta)|| <= 1.33e-14`** (`J_tot(s)` vanishes on `V_+(Theta)` for all `s`).
  - Inside `V_+(Theta)`: fixed-protocol value stays `2.828427` (`2 sqrt 2`); bounded `30`-restart real `(2, 2, 2, 2)` seesaw across `s ∈ {0, pi/4, pi/2, pi}` gives `6.828427` (`4 + 2 sqrt 2`) everywhere, strictly below `4 sqrt 3 = 6.928203`.
- **`16`-state electron blocks (`Frame A` via `W` and `Frame B` via `H_0`):**
  - `Z16 V16 Z16 = V16^T` exact (`1.67e-15` in Frame A, `2.55e-15` in Frame B).
  - `C_J(s)` gives `max ||P_+(Theta) J_tot(s) P_+(Theta)||` = `8.15e-14` (Frame A) and `5.64e-14` (Frame B): identically `0` on `V_+(Theta)`.
  - Note `C_th(s)` fails to satisfy `Theta (C_th V2) Theta = (C_th V2)^T` because `[C_th, V2] != 0`, giving non-zero `P_+ J_tot P_+ = 4.04` ONLY at the price of breaking `[C_th, J_1] != 0` and leaving `V_+(Theta)`'s real dimension `8` (`<= 4 sqrt 3`).
- Prediction status: Confirmed — no swap coupling `exp(i s X_{12})` implements `P_eq` inside `V_+(Theta)` without breaking `[C, J_1/J_2] = 0` or `Theta`; `V_+(Theta)` stays bounded by `<= 4 + 2 sqrt 2 = 6.828427 < 6.9282` (`4 sqrt 3`), and `6 sqrt 2` occurs only in `P_eq`.

## Slips / Limits
- Initial run hit `FileNotFoundError` for `run1696/renou.py` (`renou.py` is in `run1790/`) and `Jof` tuple length; both fixed cleanly.
- Bounded real seesaw (`30` restarts, `300` rounds) matches exact `4 + 2 sqrt 2 = 6.828427` to `1e-13`.