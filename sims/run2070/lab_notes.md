# Run 2070 — Unified Colour-Breaking Exponential `Z_{5bar} = exp(-c_d * Delta_col)`
- Verified `max |Delta_col(L)| = 1.110e-16` across all 105 W10-breaking vectors (62 unique): `Z_L = (1, 1, 1)` is exact for free.
- `Q12, Q14` and `nl.ops['Q13_J13','Q18_J18','Q25_J25']` have `Delta_col = 0`; `H_BASE['13_J13','18_J18','25_J25']` match `Q13, Q18, Q25` on diagonals.
- **FAILED 1-feature centered `exp(-c_d*(D-mean))`**: best `Q13.brk_rms` (`[0.53875, 0.46657, 0.71270]`) gives `sh=1.2323, ex=1.4274` (`c_d=-18.433`) and `chi2=1803.80` fixed / `1189.58` fit5p (`max17=1.340`) vs `5p_A` baseline `2.71 (1.0124)`.
- **FAILED 1-feature shifted `exp(c0+c_d*D)`**: best `Q13.brk_rms` gives `ex=1.2323` (`c0=-10.764, cd=18.433`) and `chi2=707.15` fixed / `579.72` fit5p (`max17=1.311`).
- Note `Q13.brk_c0 = [0.38095, 0.57143, 0.19048]` (`2:3:1`) gives exact `(1.0000, 0.0991, 10.0912)` at `c_d=12.136`, missing `s_dc[0] = c25 = 0.5355`.
- **2-feature `exp(-c1*D1-c2*D2)` (1 dof over 1891 pairs)**: `E25_km.F1_im + phi_orb.dL_c0` hits `ex=1.0012` (`c=-119.537, 36.546`), `5p_A` `chi2=2.92` fixed / `2.72` fit5p / `2.03` joint (`max17=1.012..1.018`).
- `E38_km.F1_im + phi_orb.dL_c0` hits `ex=1.0080`, `chi2=3.22` fixed / `2.46` fit5p; `Q25.sgn_c0 + Q38_K8inv2.sgn_c0` hits `ex=1.0164`, `chi2=8.57` fixed / `5.10` fit5p.
- **Caveat**: 2-feature hits come from 1891 pairs fitting 3 entries with 2 parameters (`1 dof`) and large coefficients (`|c| ~ 37..154`), so look-elsewhere risk is high.
- **Next**: Test why `s_{dc}[1]*s_{dc}[2] = 1` (`1/B, B`) matches `Q13.brk_c0` while `s_{dc}[0] = c25` breaks the `2:3:1` symmetry (pair-specific `c25` coupling vs 2-operator exponential).
