# Predictions for Run 2007: E38 as a complete modem

Written BEFORE writing or running `sims/run2007/run.py`.

## Searched first
- `.venv/bin/python scripts/registry.py find E38 c_8 orbit` and `find alpha omega Mercator wave E9`
- `.venv/bin/python scripts/seen.py E38 c_8 orbit` and `seen.py Mercator wave E38`
- Read `sims/run2005/lab_notes.md`, `sims/run2001/run.py` (C3) + `out.txt`, `sims/run1997/run.py`, `sims/run2000/lab_notes.md`, `sims/run2004/lab_notes.md`, `sims/run2006/lab_notes.md`, `SPINE-INDEX.md` (`HL-32`, `HL-34`, `HL-35`, `HL-46`, `HL-47`, `HL-88`), and records `CRY-684`, `CRY-1556`, `CRY-1759`, `CRY-1760`, `CRY-1761`, `CRY-1764`, `CRY-1766`, `CRY-1768`, `CRY-1769`.

## Predictions for the 4 questions

### 1. All 8 `c_8`-orbits of 30 roots in `E8`
- **Orbit counts and symmetries:** Any `c_8` has order 30 and `c_8^15 = -I`, so the 240 roots split into 8 centrally symmetric orbits of 30 roots (`r` and `-r` always lie in the same orbit). Because `c_8` acts orthogonally on each 2D Coxeter plane `P_m` (`m in {1, 7, 11, 13}`) and commutes with `K_8`, the 4-plane weights `(|r_1|^2, |r_7|^2, |r_11|^2, |r_13|^2)`, pocket norm `n(r) = <r, K_8^-1 r>`, `E8` share `alpha(r) = <u, u>/<v, v>`, chain share `omega(r) = <w, w>/<v, v>`, clock `N_38(r) = alpha/omega`, and Mercator height `phi_38(r) = (1/2) ln(omega/alpha)` will all be strictly constant on each of the 8 orbits.
- **Exact shares identity:** Since `v = Pi_P r = (u, 0, w)` has `u = K_8^-1 r`, `<u, u> = <r, K_8^-2 r>`, `<v, v> = <r, K_8^-1 r>`, and `<w, w> = <v, v> - <u, u>`, we will verify `alpha(r) + omega(r) = 1` with `alpha(r) < 1/3 < omega(r)` (because `min kappa_m > 3.228`), so `0 < N_38(r) < 1/2` and `phi_38(r) > 0` for all 8 orbits.
- **Two Galois quartets of orbits:** Based on the 8 distinct 4-tuples observed in `sims/run2001/out.txt`, we predict the 8 orbits fall into two `Z_4`-Galois quartets (`Gal(Q(cos 2pi/30)/Q)` acting on `(m=1, 7, 11, 13)`):
  - Quartet I (`|r_m|^2` values are a permutation of `(kappa_m - 1)/15` for `m in {1, 7, 11, 13}`), containing the `n = 370/1711` orbit (`|r_1|^2 = (kappa_1 - 1)/15 ~ 1.2986`).
  - Quartet II (`|r_m|^2` values are a permutation of a second 4-tuple `{0.0568, 0.4960, 0.5879, 0.8593}`).
  - In each quartet, 2 orbits will have `S_A = 4/5 + 2/5 phi` (`<r, c_8^3 r> = 1`) and 2 orbits will have `S_A = 6/5 - 2/5 phi` (`<r, c_8^3 r> = 0`), giving the `120 + 120` split of `run2005`.
- **Plastic-divisible `A_5` roots (`run2000`):** Because the 30 plastic-divisible `A_5` roots include `X (2)`, `d^c (4)` (whose `S_A` mean in `run2005` is `1`, i.e., split 50/50 between `S_A` values), and no tick `e^c`, we predict they do NOT form one `c_8`-orbit, and instead distribute across multiple `c_8`-orbits.
- **Do not know:** We do not know the exact distribution of the 16 older states across Copies 1..4 or tick kinds/places across all 8 orbits, nor whether the exact multiset of `(|r_1|^2, |r_7|^2, |r_11|^2, |r_13|^2)` assignments differs between `standard` and `bipartite` on the 30 `A_5` roots or older/tick classes (though `run2005` showed `e^c` splits in `bipartite` order).

### 2. The `370/1711` nexus orbit
- **Exact origin of `|r_m|^2 = (kappa_m - 1)/15` and `n(theta) = 370/1711`:** From `CRY-684`, the `E38` pocket perturbation `K_8 - I` equals `sum_{k=0}^{29} |c_8^k theta><c_8^k theta|` (outer product in the `C_8` inner product). Averaging over the 30-element `c_8`-orbit of `theta` projects onto each 2D plane `P_m` as `15 |theta_m|^2 Pi_m`. Equating this to `(kappa_m - 1) Pi_m` yields `|theta_m|^2 = (kappa_m - 1)/15` identically on all 4 planes, and `n(theta) = sum_m (kappa_m - 1)/(15 kappa_m) = (4 - 1294/1711)/15 = 370/1711`.
- **Do not know:** We do not yet know the algebraic mechanism explaining why all 5 tick `e^c`/`ebar` roots (in `standard` order) AND Copy 4 of the 6 exact half-turn ladder states (`e, e^c, nu^c, u(1,0), u^c(-1,0), d(0,-1)` in `standard` order; and which 6 Copy-4 states in `bipartite` order) land inside `+-theta`'s `c_8`-orbit (nor which powers `c_8^k theta` they correspond to, or how `W_std = s_0 c_{8,std}` / `W^6` / `C4` connect them).

### 3. The 30-step wave on `A_29` (nodes `10..38`)
- **Orthogonality in frequency to `E9`'s `g_t(r)`:** Since `v_t = c_38^t Pi_P r in ker Phi_30(c_38)`, `w_10(t)` over `t = 0..29` has ONLY primitive order-30 DFT harmonics `m in {1, 7, 11, 13, 17, 19, 23, 29}` (8 frequencies, zero steady part and zero period-2, 3, 5 parts), whereas `E9`'s `g_t(r)` has ONLY periods `1, 2, 3, 5` (8 frequencies, `CRY-1556`). Thus `g_t(r)` and `w_10(t)` are strictly orthogonal in the 30-point DFT (`sum_t g_t(r) w_10(t) = 0`)!
- **Link energy and half-day antisymmetry:** Because `c_38^15 = -I` on `P`, `w_10(t + 15) = -w_10(t)`, so positive and negative sign counts of `w_10(t)` are equal (`pos == neg`, `zero` even). On `A_29`, the total chain energy `<w(t), w(t)>_{A_29} = omega(r) n(r)` is independent of `t`, and if `w_10(t)` tracks the cyclic link shift of `CRY-684`, then `sum_{t=0}^{29} w_10(t)^2 = <w, w>_{A_29} = omega(r) n(r)`. Meanwhile node energies `sum_{t=0}^{29} w_j(t)^2` for `j = 10..38` should vary symmetrically (`j <-> 48 - j`) and peak near the center (`j = 24`) for `m=1`-dominated orbits like `370/1711`.
- **Do not know:** We do not know whether any orbit has `w_10(t) = 0` at some `t` (`zero > 0`), nor whether `bipartite` order alters the link-shift relation `sum_t w_10(t)^2 = <w, w>` or merely shifts `t`.

### 4. Order-invariance
- **Simultaneous conjugacy in `W(E8)`:** Since all Coxeter elements `c_8` are conjugate in `W(E8)` with centralizer `<c_8>` of order 30, there are exactly 30 `g in W(E8)` with `g c_{8,std} g^-1 = c_{8,bip}` and 30 with `g c_{8,std} g^-1 = c_{8,bip}^-1`. Because all Part 1 overlaps `Tr(Pi_m Pi_s)` in `run2005` were identical between `standard` and `bipartite`, we predict that a single `g in W(E8)` DOES simultaneously conjugate `(c_{8,std}, W_std)` to one of `(c_{8,bip}, W_bip)`, `(c_{8,bip}^-1, W_bip^-1)`, `(c_{8,bip}, W_bip^-1)`, or `(c_{8,bip}^-1, W_bip)` — though we do not know before running which sign combination holds (nor whether `det(g) = +1` or `-1` in `O(E8)`).
- **`Tr(Pi_A Pi_b)` across 16 diverse `E9` orientations:** We do not know whether `Tr(Pi_A Pi_b)` (for matched `(c_8(ord9), W(ord9))`) is constant across all 256 orientations or varies across a few discrete values depending on the orientation of the `(0, 8)` edge and nearby edges; we will test both matched `(c_8(ord9), W(ord9))` and fixed `Pi_{A,std}` vs `Pi_b(ord9)` across 16 diverse orientations from `Tk.all_orders()`.
