# Lab Notes — T5: EntropyAgain

- **Searched first:** `seen.py "area law" "BCC"` (`CRY-1331`, `CRY-1267`, `CRY-1233`), Batch 20 `S6`, Batch 21 `T6`.
- **Tested:**
  1. Reconcile Batch 20 S6 (`1.24, 3.51 l_P`) vs Batch 21 T6 (`5.88..13.81 l_P`).
  2. Compute the Peschel slab entanglement entropy area-law coefficient `c_0` directly on the **model's own BCC 4-link generator** (`H_BCC(k) = (1/4) sum sin(k.s_a) (s_a . sigma)`) AND the **Strang Dirac walk (`U_strang`)**, with **NO Wilson term put in** (`Nt = 8, 12, 16, Lz = 40`).
- **Predictions:**
  - Batch 20 vs Batch 21 factor is purely `sqrt(N_2comp / 2)` at fixed `c_0 = 0.19217`.
  - Removing the Wilson term (`r = 0`) leaves species doublers at Brillouin-zone edges (`k_i = pi`), multiplying `c_0` by a factor of ~`2–4` relative to `r = 0.5` (`c_0_local_cubic = 0.401` in T6), while keeping the area law `S ~ Area` intact.
