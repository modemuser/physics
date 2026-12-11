# Lab Notes: S8 `WhichStateOutside`

## 1. Searched first
- Read `notes/batch19/WhichStateIsIt.md` (`U9`) and `notes/batch19/PairsFromAFallingClock.md` (`B6`).

## 2. Tested and predicted BEFORE running
- **Test:** Model numerically the far observer's outgoing flux `Phi_out(t)` for a black sphere formed by finite-time collapse (`u(t)` rising toward `1` over infall time `~ 4M`), comparing:
  1. Smooth continuum (`B = inf`, `u -> 1` asymptotically as `N ~ exp(-t/(2M))`? Wait: `t_ray ~ 8M phi` so `N = exp(-2 phi) ~ exp(-t/(4M)) = exp(-kappa t)`!): outgoing Unruh/Hawking flux rises smoothly and plateaus at steady thermal flux `F_Hawking ~ int (E / (e^{E/T_H} + 1)) dE`!
  2. Whole-count capacity `B in {30, 100, 300, 1000}`: collapse halts at `N_1 = 1/(B - 1)` (`phi_1 = (1/2) ln(B - 1)`), shutting off the exponentially redshifted Hawking burst at `Delta t_shutoff ~ 4M ln(B - 1)` (`B6`).
- **Prediction:**
  1. Static `|0_W>` (chosen by single-valuedness in `phi + i pi`, `U9`) is **Hartle–Hawking** (two-sided equilibrium, **zero net flux** `F_net = 0`).
  2. Static `|0_B>` is **Boulware** (zero flux, $T = 0$, singular at $\rho = M/2$).
  3. Dynamic collapse from an initial vacuum (`|0_in>`) produces the **Unruh state** (outgoing positive flux at `T_H = kappa/(2 pi)` in smooth `B = inf`, zero incoming flux), which for finite whole-count `B` becomes a **transient burst** lasting `~ 4M ln(B - 1)` (e.g. `13.5 M` for `B=30`, `18.4 M` for `B=100`, `27.6 M` for `B=1000`), after which `N(t)` freezes at `1/(B-1)` and radiation ceases!
