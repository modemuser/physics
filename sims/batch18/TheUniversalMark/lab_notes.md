# B11 TheUniversalMark — Lab Notes (Pre-Run)

Date: 2026-12-04

## Aim
Investigate Batch 17 B1 (`sims/batch17/TheMarkLivesOnTheStack/run.py`): why `(f)` gives `M = 0.456947` universally across every root label, what its exact closed-form expression is in terms of the BCC lattice Green function at the origin `G_0`, `15`, and `2`, what equivalence (`G = M/m`) implies about inertia vs mark on the stack walk, and whether `M` is a function of `1/2` (`CRY-1208`) or `19/40`.

## Layer tags for planned checks
- `[whole counts]` / `[smooth profile]`: Batch 17 B1's Green-function derivation for `M = 0.456947`; relation of active mass `M` vs rest mass angle `m` on the stack walk.
- `[lattice dynamics]`: exact 3D BCC Watson integral `G_0` and whether `1/2` (`CRY-1208`) or `19/40` enters `M`.

## Pre-run predictions
1. **Exact closed form for `M = 0.456947...`:**
   - For the 3D BCC simple random walk, the Watson integral at the origin is
     `G_0 = (1/pi^3) int_0^pi int_0^pi int_0^pi dx dy dz / (1 - cos x cos y cos z) = Gamma(1/4)^4 / (4 pi^3) = 1.393203929685676859...`.
   - Notice `2 / (pi * G_0) = 8 pi^2 / Gamma(1/4)^4 = 0.45694658104446...`, which matches `0.456947` to 6 digits! We will inspect Batch 17 B1's exact equation (`J`, `15`, `2`, `G_0`) and check whether `M = 2 / (pi * G_0)` holds identically (with `15` cancelling, or entering via `(1 + q(G_0 - 1))` vs `G_0`).
2. **Equivalence (`G = M/m`):**
   - Prediction: On the stack, `X_day^2 = X_tick^2 = 2` universally for all 240 E8 roots, so `(f)` yields the same active mass `M = 0.45694658...` per unit coupling regardless of the root label / rest mass angle `m`. Meanwhile the walk's inertial parameter / turn-back (`N_0/N = (pi - m)/m`) uses the rest mass angle `m` (which differs across species/families). Hence `G = M/m` is NOT universal as written. Universality requires either that inertia also comes from the universal second-order term `X^2/2` (`m proportional to M`), OR that gravity couples to the walk's rest energy/mass angle `m` rather than `X^2/2` alone; we expect a sharp unresolved conflict between `M` universal under `(f)` and label-dependent `m` on the walk's mass shell.
3. **Relation to `1/2` (`CRY-1208`) and `19/40`:**
   - Prediction: `19/40 = 0.475` differs from `0.45694658` by `~3.8%` and is rational whereas `8 pi^2 / Gamma(1/4)^4` is transcendental. `1/2` (`CRY-1208`, variance of a balanced bit, and the `1/2` in `X^2/2` or `u = M/(2 rho)`) enters as a normalization constant in the Poisson/Green formula rather than making `M` a nontrivial function of `19/40`.
