# Lab Notes — J3 `TheCapacityAgain`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find Brillouin bounce mark capacity shutoff` -> 4 records (`CRY-591` run 1646 saturation capacity `mu_max/T` and factor `6.4x` vs `CRY-582`; `CRY-1306` `4M ln(1/gap)`).
2. `.venv/bin/python scripts/registry.py find WAL-194 conformal Koide boost latitude horizon` -> 1 record (`CRY-451` noting `G_lat_FCC` and `S = A/(4G)` vs raw link count).

## Goal
Test the three candidate horizon capacity scalings **`B ~ M/a`**, **`B ~ M ln M`**, and **`B ~ M^2`** (plus fixed constant `B`) against:
1. **S1 + S6 area law:** entanglement entropy per lattice mode `c_0 = 0.192170` (`W_wilson r=0.5`, matching S6's planar wall `a/l_P = 1.2399` for 1 Dirac, `3.5070` for 16 Weyl) giving `S_BH = A / (4 l_P^2) = 4 pi (M / M_Pl)^2`.
2. **Batch 19 B6 / S8 last-bit shutoff time:** `t_shut(B) = 4 M ln(B - 1)` in units of `M` (and in seconds at `1 M_sun` and `4e6 M_sun` Sgr A*).
3. **`CRY-582` lattice scale (`a_cube = 2.2870 l_P`):** Batch 19 B1 core capacity `B * n_full` (`u = M / (2 rho)` -> full ball radius `~ M/2`).

## Predictions (written BEFORE running `run.py`)
- **P1 (`B ~ M/a` — 1D radial/linear capacity):** Gives shutoff time `t_shut ~ 4 M ln(M/a)` (e.g. `~ 350..400 M` at `M = 1 M_sun`, logarithmic in `M` just like the fast scrambling time `beta / (2 pi) ln S`!), AND keeps `ln B ~ 90` moderate so the last-bit step `t_shut` stays `~ 1-2 ms` at `1 M_sun`. However, total bit capacity inside volume `n_full ~ (M/a)^3` scales as **`B * n_full ~ (M/a)^4`**, whereas surface shell sites scale as `n_shell ~ (M/a)^2`, NOT matching `B` itself unless `B` sits on one bit per link (`O(1)` local capacity -> `S ~ M^2`).
- **P2 (`B ~ M ln M`):** Similar logarithmic scrambling time `t_shut ~ 4 M ln(M ln M)`, slightly above `M/a`, while `B * n_full ~ (M/a)^4 ln(M/a)` grows faster than Bekenstein's `(M/l_P)^2` bound (`(M/a)^4 >> (M/a)^2` for astrophysical `M`).
- **P3 (`B ~ M^2`):** Gives `t_shut ~ 8 M ln(M/a)` (`2x` the fast-scrambling time `4 M ln S`!) and puts `B * n_full ~ (M/a)^5` bits inside the ball while `B` alone equals the total area `A / l_P^2` (`~ 10^{77}` at `1 M_sun`) — violating holographic/Bekenstein bounds by `(M/l_P)^3 ~ 10^{114}` if every core vertex holds `B` bits!
- **P4 (Reconciliation with S1+S6):** S6 derives the Bekenstein-Hawking `M^2` area law **strictly from `O(1)` (`1` Fermion/Weyl bit per UV cell across the boundary shell `0 < omega < 1`)** WITHOUT requiring site capacity `B` to grow with `M^2`; constant `B ~ O(1..30)` gives `t_shut ~ O(M)` (`13.5 M` at `B=30`) unless `B` grows at least as a power of `M/a` (`t_shut ~ 4 M ln(M/a)`).
