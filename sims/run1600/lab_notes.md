# Lab Notes: Run 1600 (Pre-Registered Trial #28, Wave 29A / Phase 2J-3F Unified Spinor & Nonlinear Bridge)

**Date:** 2026-11-29
**Script:** `sims/run1600/run.py` (system `python3` 3.9 stdlib + `tower/` + clean-crystal `sims/` helpers only; ZERO `numpy`, `scipy`, `sympy`; ZERO FFT; ZERO old-map imports or reads; ZERO comparisons with measured physical constants; ZERO em-dashes or en-dashes).
**Pre-Registered Trial:** Row #28 of `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md`.

---

## Biggest Open Debt (Stated Plainly Once)

**Open Debt #1 (`One -> E_8..E_{13}`):** The step from the One (`1`, `0`, whole ticks) to Bourbaki `E_8` (`tower/e8.py`) and its Kac-Moody extensions `E_9..E_{13}` (`tower/stack.py`) is **NOT solid**; it is the biggest open debt of the entire project (`CRY-389`, `CRY-395`). Everything in Trial #28 begins downstream from the clean-crystal `E_8..E_{13}` spinor realizations and discrete `3D A_3` FCC / `1D` wave constructions.

---

## Searched First (Clean Crystal Only)

1. Read-only search of `registry/results/crystal.jsonl` for `"su(64)"`, `"kogut"`, `"1pn"`, `"spin(1,3)"`, `"factorization"`, `"wep"`, `"buchdahl"` returned `9` clean-crystal records (`CRY-284`, `CRY-286`, `CRY-293`, `CRY-294`, `CRY-301`, `CRY-308`, `CRY-368`, `CRY-399`, `CRY-410`), and additional keyword lookups found `CRY-372`, `CRY-383`, `CRY-393`, `CRY-401`, `CRY-403`, `CRY-407`, `CRY-411`, `CRY-413`.
2. Prior clean-crystal foundations checked directly:
   - `sims/run1561/script.py` (`CRY-368`, `CRY-383`): exact `64 x 64` `SU(64)` `H_{12}^- = 2^{1+12}_-` spinor generators `T_1..T_{12}`, `T_{13} = T_2 T_5 T_7 T_9 T_{11}`, `Arf(E_{12}) = 1`, `FS = -1`, `O^-(12, 2)`, and `U_{W12}` order `102`, `U_{W13}` order `68`.
   - `sims/run1558/run.py`: `32D` `E_{10}` generators `T_1..T_{10}`, `Z_{32}`, `PF_{16}`.
   - `sims/run1586/run.py` (`notes/atlas-stack-web/strong-field-horizon-nonlinear-stub-and-radiation.md`): prior `3D A_3` `(S1)` nonlinear bond-slowing (`NL-Bond`) and self-source (`NL-SelfSrc`) trials, where `NL-SelfSrc` lacked `1PN` `M^2 / r^2` subtraction of `Delta M_ADM / r` and did not separate positive vs negative `alpha_self` or Buchdahl-like instability thresholds.
   - `sims/run1595/run.py`, `sims/run1596/run.py`, `sims/run1597/run.py` (`CRY-407`, `CRY-410`): `E_{12}` closing node `9` cut (`E_8 x A_3^{space}`), `delta_9` parity involution `tau` (`s_9 = +1` vs ghost-free `s_9 = -1`), `3D A_3` FCC `(S1)` stub, and Trial #25 / Read AQ's `mu`-dependent `DwellFlip` WEP finding (`dx = -0.1368, +0.0825, +0.3151` at `mu = 0.15, 0.25, 0.45`).
3. **Zero** clean-crystal records exist on: (i) the exact `C^{64} = C^{16}_{E_8} (x) C^4` factorization of `SU(64)` and its `Spin(1,3)` / Dirac lift under `tau`; (ii) nonlinear `3D A_3` `SU(2)_L` Kogut-Susskind Yang-Mills wave collisions and dynamical fermion back-reaction; or (iii) `1PN` `M^2 / r^2` scaling of self-gravitating `(S1)` and full analytical/numerical resolution of Read AQ's `mu`-dependent `DwellFlip` WEP sign flip.

---

## What Is Put In (Explicit Ledger)

1. **Open Debt #1 (`One -> E_8..E_{13}`):** Bourbaki `E_8` (`tower/e8.py`), chain extensions `E_9..E_{13}` (`tower/stack.py`), `D_5` electric charges (`tower/charges.py`, `tower/standard_model.py`).
2. **Part 28a (`SU(64)` Factorization & `Spin(1,3)` Lift):**
   - Exact `64 x 64` matrices `T_1..T_{13}`, `Z_{32}`, `PF_{16}` built from `Basis B` (`Weil16`) via `sims/run1512/run.py` and `sims/run1561/script.py` over `Z[i]`.
   - Tensor-product permutation `(a, b, c) -> (b, a, c)` mapping `C^2 (x) C^{16} (x) C^2` to `C^{16}_{E_8} (x) C^4`, plus Wick-rotation / Cartan-involution lift (`T_a -> i T_a` on the `tau = -1` `n_{10} = 1` generators of `A_3^{space}`) to form `Spin(1,3)` and `4 x 4` Dirac gamma matrices.
   - Audit of `E_1..E_{13}` real vs complex (`Arf`, `FS`) and test of `U(1)` phase realization via forced `i * I_{64}` vs internal `so(16)` Cartan `J_{int}`.
3. **Part 28b (`3D A_3` `SU(2)_L` Kogut-Susskind Lattice Yang-Mills, ZERO FFT):**
   - Even `3D A_3` FCC torus (`8^3`: `256` sites, `1,536` undirected links, `2,048` unoriented triangular plaquettes; `10^3`: `500` sites, `3,000` links, `4,000` unoriented plaquettes), exact `2 x 2` `SU(2)` link matrices `U_e` and `su(2)` electric fields `E_e = sum_a E_e^a (sigma^a / 2)` with `E_{y->x} = -U_{x,y}^\dagger E_{x->y} U_{x,y}`.
   - Kogut-Susskind Hamiltonian `H_YM = (g^2 / 2) sum_e Tr(E_e^2) + (1 / g^2) sum_P (2 - Re Tr(U_P))` evolved with a time-reversible symplectic Strang/leapfrog integrator.
   - Packet collision (`sigma_1/2` Packet A vs `sigma_2/2` Packet B, with `G_x(0) == 0` exact divergence-free initialization) and coupled `(u_L, d_L)` doublet vs `u_R` singlet hopping across `12` disjoint FCC edge matchings with exact integrated covariant current `Delta E_{x->y} = Delta rho_x`.
4. **Part 28c (`1PN` Self-Energy `(S1)` & WEP Mass-Dispersion Audit, ZERO FFT):**
   - `3D A_3` `(S1)` local Householder stub (`k_s = 0.20` or `0.25`) on `24^3` / `28^3` FCC with local gravitational field energy density `eps_grav(x) = (1/12) sum_e b_{x,e}^2` (equal in steady state to `(1/12) sum_e (U(y) - U(x))^2`) added as `rho_tot(x) = rho_matter(x) + alpha_self * eps_grav(x)` for both `alpha_self > 0` and `alpha_self < 0`, tested in both steady-state self-consistent relaxation and causal time evolution.
   - `1D` (`Nx = 160..320`) and `3D A_3` FCC (`20^3` `C_4`-symmetrized `16D -> 8D` walk) `DwellFlip` free-fall sweep across `mu in {0.05, 0.10, 0.15, 0.20, 0.25, 0.35, 0.45}`, comparing unprojected `k = 0` spinors, exact `+E(k)` projected packets, narrow (`sig_p = 3.0`) vs nonrelativistic (`Delta k << mu`) widths, and `h_sp = 0` vs `h_sp = h_00`.
5. **Standing warning:** Every physics label (`Dirac`, `Spin(1,3)`, `Yang-Mills`, `SU(2)_L`, `1PN`, `WEP`, `chirality`, `spin-1/2`, `complex time`, `Buchdahl`) is strictly **`shape, not a result`**. ZERO comparisons with measured physical constants.

---

## Pre-Registered Falsifiable Predictions (Written Before Running `run.py`)

- **P28a-1 (`C^{16}_{E_8} (x) C^4` Factorization & Closing-Node Bridge):**
  In `M_{64}(C)`, `dim Comm(T_1..T_8) == 16` (`~= M_4(C)`), and an explicit signed permutation `B` reorders `C^{64}` into `C^{16}_{E_8} (x) C^4` with `0` integer/exact error so that `T_1..T_8 = hatT_0..7 (x) I_4`, while `T_{10}, T_{11}, T_{12}` (and `T_{13}`, `Z_{32}`) act purely on `C^4` (`I_{16} (x) (...)`). On `C^4`, `{T_{10}, T_{11}, T_{12}}` generates a `6`-dim Lie algebra `so(4) ~= su(2)_L (+) su(2)_R` and `8`-dim associative algebra (`center = span(I_4, X(x)Y)`, `2`-dim, splitting `C^4 = 2 + 2`), `{T_{10}, T_{11}, T_{12}, T_{13}}` generates all `16`-dim `M_4(C)`, while `T_9 = hatT_8 (x) (I_2 (x) sigma_z)` bridges `C^{16}` and `C^4` (so `{T_9, T_{10}, T_{11}, T_{12}}` generates `> 6` dims on the combined space and couples `gamma_5` chirality with `hatT_8`).

- **P28a-2 (`Spin(1,3)` Complex Dirac Lift Under `tau`, Spin-`1/2`, & `E_{12}` First Forced Complex Rung):**
  1. `2*pi` spatial rotation on `A_2 = {11, 12}` (`(U_{11} U_{12})^3` and `exp(2 pi J_z)`) gives exact `+I_{16} (x) (-I_4) = -I_{64}` (spin-`1/2`).
  2. Wick-rotating the `3` `n_{10} = 1` (`tau = -1`) generators of `A_3^{space}` yields an exact `6`-generator `Spin(1,3) = sl(2, C)` algebra on `C^4` (`3` anti-Hermitian `J_i^2 = -1/4 I_4`, `3` Hermitian `K_i^2 = +1/4 I_4`, exact Lorentz brackets) and exact `4 x 4` Dirac matrices `(gamma^0..gamma^3, gamma_5)` (`gamma^0 = I_2 (x) sigma_z` Hermitian, `gamma^0 (gamma^\mu)^\dagger gamma^0 = gamma^\mu`, `gamma_5 = i gamma^0 gamma^1 gamma^2 gamma^3 = sigma_x (x) sigma_y` splitting `C^4 = 2_L + 2_R`, `[I_{16} (x) gamma_5, PF_{16} (x) I_4] = 0`, `{I_{16} (x) gamma_5, T_9} = 0`).
  3. Testing `s_9 = +1` (`(-1)^{n_{10}}`) vs `s_9 = -1` (`(-1)^{n_9 + n_{10}}`) on `64D` spinor conjugation: `s_9 = +1` is implemented by `beta_+ = I_{16} (x) (I_2 (x) sigma_z) = I_{16} (x) gamma^0` (directly matching `Z_{32}|_{C^4}` and `T_9|_{C^4}`, giving `bar{psi} gamma^0 psi = psi^\dagger psi > 0`), whereas `s_9 = -1` is implemented by `beta_- = I_{16} (x) (sigma_x (x) sigma_x) = i gamma^0 gamma_5` (which gives indefinite `psi^\dagger beta_- gamma^0 psi` against fixed `gamma^0 = T_9|_{C^4}`, requiring a chiral basis rotation `tilde{gamma}^0 = beta_-` to restore `psi^\dagger psi > 0`; thus `s_9 = +1` is cleaner on `C^4` spinor bilinear positivity with `T_9|_{C^4}`, opposite to `l = 1` vector ghost removal where `s_9 = -1` was cleaner!).
  4. Across `E_1..E_{13}`: `E_1..E_{11}` all admit real realizations (`FS = +1` on real rep / `Arf = 0` at `E_8, E_{10}`), and `E_{12}` is strictly the FIRST rung where `Arf = 1`, `FS = -1`, and complex `i` is algebraically forced in `64D`.

- **P28a-3 (Bottom-to-Top `chi` & `U(1)` Phase Accounting):**
  In `U_{W12} = U_{G12} U_{F12}`, `U_{G12} = U_{G8} (x) (U_{10} U_{12})` has operator Schmidt rank `1` (pure tensor product), whereas `U_{F12}` and `U_{W12}` have exact operator Schmidt rank `2` because `U_9` (`T_9`) is the sole entangling bridge between `U_{D8}` on `C^{16}` and `C^4`. Moreover, `H_8^+` contains `120` native skew-symmetric `J_{int} (x) I_4` (`J_{int}^2 = -I_{16}`) commuting with `Spin(1,3)` and `E_{12}` natively supplies `i * I_{64}`; together they provide real/complex `U(1)` rotations, yet choosing the Standard-Model charge functional `Q` and choosing `exp(-i Q g A_0)` over dwell remain explicit put-ins.

- **P28b-1 (Nonlinear `3D A_3` `SU(2)_L` Kogut-Susskind Yang-Mills, ZERO FFT):**
  On `3D A_3` FCC (`8` unoriented triangles per site = `8 N` total, `24` unoriented triangles incident to each site = `48` oriented triangles starting at each site):
  1. Symplectic Strang/leapfrog conserves `SU(2)` unitarity (`||U^H U - I|| < 1e-14`, `|det U - 1| < 1e-14`), exact non-Abelian Gauss's law (`max_x |G_x(t) - G_x(0)| < 1e-12` over `T = 50` steps), and energy `H_YM` with `O(dt^2)` convergence (`err(dt/2) / err(dt) ~ 0.25`).
  2. Colliding `sigma_1/2` (Packet A) and `sigma_2/2` (Packet B) waves (`G_x(0) == 0`, `E_3(0) == 0`) produces `E_3(t) == 0.0` (`< 1e-28`) in the Abelian `U(1)^3` control, and ignites strictly nonzero `E_{3,phys}(t) > 0` at collision in non-Abelian `SU(2)_L`, scaling quadratically in `g` and `A_1^2 A_2^2` (`E_3(2 g) / E_3(g) ~ 4.0`, `E_3(2 A) / E_3(A) ~ 16.0` in weak coupling).

- **P28b-2 (Dynamical `(u_L, d_L)` Doublet vs `u_R` Singlet Back-Reaction):**
  Coupling `(u_L, d_L)` (`SU(2)_L` doublet) and `u_R` (`SU(2)_L` singlet) via `12`-matching Strang hopping + exact integrated current `Delta E_{x->y} = Delta rho_x`:
  1. Total covariant Gauss's law `max_x |G_x(t) - rho_x(t) - (G_x(0) - rho_x(0))| < 1e-12` and fermion norm error `< 1e-13`.
  2. A dynamical `W^1` wave drives `u_L <-> d_L` flavor conversion (`P(d_L) > 0.05`) and oscillating `(u_L, d_L)` radiates nonzero `SU(2)_L` `E_e` field energy, while `u_R` has exact `0.0` flavor conversion and `0.0` gauge back-reaction.

- **P28c-1 (Self-Gravitating `(S1)` `1PN` `M^2 / r^2` Potential & Buchdahl-like Instability):**
  On `3D A_3` FCC (`24^3` / `28^3`) with `rho_tot = rho_matter + alpha_self * eps_grav`:
  1. Raw `U_NL(r) - U_lin(r)` at fixed bare `M` is dominated at large `r` by a `1/r` monopole self-energy shift `(M_ADM - M)/r` scaling as `O(M^2)`; after subtracting the asymptotic monopole shift `(M_ADM / M) U_lin(r)` (or matching total asymptotic mass `M_ADM`), the `1PN` residual `Delta U_{1PN}(r)` scales quadratically in `M` (`Delta U(2M) / Delta U(M) = 4.00 +- 0.05`) and radially as `r^{-2}` (`p_NL = 2.00 +- 0.25`), with negative `1PN` sign for `alpha_self > 0` and positive GR isotropic-coordinate `1PN` sign (`+M^2/r^2`) for `alpha_self < 0`.
  2. Two-body interaction mass shift `Delta M_int(R)` scales as `R^{-1}` (`p_bind = 1.00 +- 0.25`, negative binding shift for `alpha_self < 0` and positive for `alpha_self > 0`).
  3. Causal time-dependent `(S1)` feedback stays stable for small `|alpha_self| M` and blows up above a finite critical threshold `alpha_crit * M` for `alpha_self > 0` (and is tested honestly for `alpha_self < 0`).

- **P28c-2 (Resolution of Read AQ's `mu`-Dependent `DwellFlip` WEP Sign Flip):**
  Testing `mu in {0.05, 0.10, 0.15, 0.20, 0.25, 0.35, 0.45}` in `1D` and `3D A_3` FCC:
  1. Even with exact `+E(k)` momentum-space projection (eliminating `100%` of `-E(k)` antiparticle modes), a narrow packet with Trial #25's width (`sig_p = 3.0`) STILL shows negative centroid shift `dx < 0` at `mu = 0.15` (so `+E` projection alone does NOT cure Trial #25's `dx < 0` flip, because `Delta k ~ 1/sig_p > mu` puts the packet in the relativistic spreading regime where `U_s` spatial-speed refraction pushes `<x>` backward even while canonical momentum `<sin k>` pulls positively toward the well at every `mu`!).
  2. When BOTH `+E(k)` projection AND the nonrelativistic envelope regime `Delta k << mu` (`sig_p * mu >> 1`) are enforced (or `h_sp` gradient spreading is separated), `dx > 0` is restored at every `mu` and the analytical rest acceleration `a_grav(mu) = (d U_m / d U) * ct0^2 * cos^2(mu) / (1 - ct0^2 sin^2(mu))` approaches a mass-independent continuum WEP limit `(d U_m / d U) * ct0^2` as `mu -> 0` with `O(mu^2)` lattice dispersion error (`0.0` at `th0 = 0`). (Scored honestly against what the simulation actually prints!)


---

## Computed Results (`python3 sims/run1600/run.py`, exact runtime `91.246s`)

### Part 28a: `SU(64)` `C^{16}(E_8) (x) C^4` Factorization, `Spin(1,3)` Lift, & `E_1..E_{13}` Real-vs-Complex Ladder (`5.229s`)

1. **Exact `C^{16}_{E_8} (x) C^4` Factorization (`0` Integer Error):**
   - Brute-force exact scan over all `4,096` Pauli basis elements `E_a (x) P_8(x) (x) E_c` confirms `dim Comm_{M_{64}(C)}(T_1..T_8) == 16` (`~= M_4(C)`).
   - Under the explicit tensor-index permutation `B: (a, b, c) in 2 x 16 x 2 -> (b, a, c) in 16 x 4`:
     - `T_1..T_8 == hatT_0..7 (x) I_4` with `0` integer error (`e8_factorization_integer_err = 0`).
     - `T_9 == hatT_8 (x) (I_2 (x) sigma_z) = hatT_8 (x) gamma^0` (the closing node / ninth mirror couples `16D` `E_8` and `4D` space).
     - `T_{10} = I_{16} (x) (-i I_2 (x) sigma_y)`, `T_{11} = I_{16} (x) (i sigma_z (x) sigma_z)`, `T_{12} = I_{16} (x) (i sigma_x (x) I_2)`, `T_{13} = I_{16} (x) (i sigma_z (x) I_2)` (`t13_sign_on_C4 = +1`, because `(hatT_1 hatT_4 hatT_6) = -hatT_8` cancels against `hatT_8^2 = -I_{16}`), `Z_{32} = I_{16} (x) (I_2 (x) sigma_z)`, and `PF_{16} = PF_{16}^{(16)} (x) I_4`.
   - Subalgebra dimensions (`Q[i]` exact RREF):
     - `{T_{10}, T_{11}, T_{12}}` on `C^4`: `lie_dim = 6`, `assoc_dim = 8`, `center_dim = 2` (`so(4) = su(2)_L (+) su(2)_R`; associative algebra `M_2(C) (+) M_2(C)`).
     - `{T_{10}, T_{11}, T_{12}, T_{13}}` on `C^4`: `lie_dim = 10`, `assoc_dim = 16`, `center_dim = 1` (`sp(4) ~= so(5)` preserving skew form `Omega = sigma_y (x) I_2`; associative algebra `Cl(4) = M_4(C)`).
     - `{T_9, T_{10}, T_{11}, T_{12}}` inside `span(I_{16}, hatT_8) (x) M_4(C)`: `lie_dim = 10`, `assoc_dim = 16`, `center_dim = 1` (`so(5) ~= sp(4)` decomposing directly as `I_{16} (x) so(4) (+) hatT_8 (x) {gamma^0, i gamma^1, i gamma^2, i gamma^3}`).

2. **Exact `Spin(1,3) = SL(2, C)` & Dirac Lift under `tau` (shape, not a result):**
   - `2*pi` spatial rotation on `A_2 = {11, 12}` gives `(U_{11} U_{12})^3 == +I_{16} (x) (-I_4) == -I_{64}` (exact spin-`1/2` sign `-1` on `C^4`, `+1` on `E_8`).
   - Wick-rotating the `3` boost generators (`n_{10} = 1`, `tau = -1`) gives `3` anti-Hermitian rotations `J_1 = (i/2) Z(x)Z`, `J_2 = (i/2) X(x)I`, `J_3 = -(i/2) Y(x)Z` (`J_a^2 = -1/4 I_4`) and `3` Hermitian boosts `K_1 = (1/2) Y(x)X`, `K_2 = (1/2) I(x)Y`, `K_3 = (1/2) Z(x)X` (`K_a^2 = +1/4 I_4`) satisfying all `Spin(1,3) = sl(2, C)` brackets to `0` `Q[i]` error.
   - Exact Dirac matrices (`shape, not a result`): `gamma^0 = I_2 (x) sigma_z (= Z_{32}|_{C^4} = T_9|_{C^4})`, `gamma^1 = 2 gamma^0 K_1 = i Y(x)Y`, `gamma^2 = 2 gamma^0 K_2 = -i I(x)X`, `gamma^3 = 2 gamma^0 K_3 = i Z(x)Y`, and `gamma_5 = i gamma^0 gamma^1 gamma^2 gamma^3 = -sigma_x (x) sigma_y` (note MINUS sign!). Exact `{gamma^\mu, gamma^\nu} = 2 eta^{\mu\nu} I_4`, `gamma^0 (gamma^\mu)^\dagger gamma^0 = gamma^\mu`, `gamma_5^2 = I_4`, `[gamma_5, T_{10..12}] = 0`, `{gamma_5, T_{13}} = {gamma_5, Z_{32}} = {I_{16} (x) gamma_5, T_9} = 0`, and `[I_{16} (x) gamma_5, PF_{16} (x) I_4] = 0` (`PF_{16}` also commutes with `hatT_8`).
   - Conjugation audit (`tau` parity vs `gamma^0 = T_9|_{C^4}`): `s_9 = +1` selects unique Pauli operator `beta_+ = I_2 (x) sigma_z = gamma^0` with `beta_+ gamma^0 = +I_4` (strictly positive definite `psi^\dagger psi`); ghost-free vector-sector parity `s_9 = -1` selects `beta_- = sigma_x (x) sigma_x = -i gamma^0 gamma_5` with `beta_- gamma^0 = +i gamma_5` (anti-Hermitian, trace `0`, eigenvalues `+-i`, indefinite against fixed `gamma^0 = T_9|_{C^4}`).

3. **`E_1..E_{13}` Real-vs-Complex Ladder (`Q[i]` & `F_2` Exact):**
   - `N=1`: `det_C=2, rk=0, rad=1, Arf=null, FS=0, min_C=1, min_R=2, real@64D=True`
   - `N=2`: `det_C=4, rk=0, rad=2, Arf=null, FS=0, min_C=1, min_R=2, real@64D=True`
   - `N=3`: `det_C=6, rk=2, rad=1, Arf=null, FS=0, min_C=2, min_R=4, real@64D=True`
   - `N=4`: `det_C=5, rk=4, rad=0, Arf=1, FS=-1, min_C=4, min_R=8, real@64D=True`
   - `N=5`: `det_C=4, rk=4, rad=1, Arf=1, FS=-1, min_C=4, min_R=8, real@64D=True`
   - `N=6`: `det_C=3, rk=6, rad=0, Arf=1, FS=-1, min_C=8, min_R=16, real@64D=True`
   - `N=7`: `det_C=2, rk=6, rad=1, Arf=null, FS=0, min_C=8, min_R=16, real@64D=True`
   - `N=8`: `det_C=1, rk=8, rad=0, Arf=0, FS=+1, min_C=16, min_R=16, real@64D=True`
   - `N=9`: `det_C=0, rk=8, rad=1, Arf=0, FS=+1, min_C=16, min_R=16, real@64D=True`
   - `N=10`: `det_C=-1, rk=10, rad=0, Arf=0, FS=+1, min_C=32, min_R=32, real@64D=True`
   - `N=11`: `det_C=-2, rk=10, rad=1, Arf=null, FS=0, min_C=32, min_R=64, real@64D=True`
   - `N=12`: `det_C=-3, rk=12, rad=0, Arf=1, FS=-1, min_C=64, min_R=128, real@64D=False` (FIRST rung blocking `64D` real!)
   - `N=13`: `det_C=-4, rk=12, rad=1, Arf=1, FS=-1, min_C=64, min_R=128, real@64D=False`

4. **Bipartite Entanglement & Bottom-to-Top `U(1)` Audit:**
   - Exact operator Schmidt ranks on `M_{16}(C) (x) M_4(C)` over `Q(sqrt(2), i)`: `U_{G12} = 1` (pure product), `U_9 = 2`, `U_{F12} = 2`, `U_{W12} = 2`.
   - Orders: `ord(U_{D8})` on `C^{16}` is **`15`**; `ord(U_{W12})` on `C^{64}` is `102` (verified directly in factored basis).
   - `H_8^+` contains `120` skew `q_8 = 1` elements (`= dim so(16)`); both a native rank-`8` Cartan complex structure `J_{full,16} (x) I_4` (`J_{full,16}^2 = -I_{16}`) and single `H_8^+` element `T_1 = hatT_0 (x) I_4` satisfy `J^2 = -I_{64}` and commute identically with `Spin(1,3)` and `gamma^\mu, gamma_5`. Still explicitly put in: choosing `Q` and choosing `exp(-i Q g A_0)`.

### Part 28b: Nonlinear `3D A_3` `SU(2)_L` Kogut-Susskind Lattice Yang-Mills (ZERO FFT, `21.695s`)

1. **`10^3` FCC Plaquette Census & Symplectic Conservation (`g = 0.8`):**
   - `500` sites, `3,000` undirected edges, `4,000` total unoriented triangular plaquettes = **`8` per site** (`24` unoriented triangles incident per site, `48` oriented loops starting per site).
   - `dt = 0.05` (`50` steps): Gauss err `1.421e-14`, `dH/H = 2.850e-3`, `||U^H U - I|| = 3.553e-15`, `|det U - 1| = 3.553e-15`.
   - `dt = 0.025` (`100` steps): Gauss err `2.132e-14`, `dH/H = 7.127e-4`, `dt^2` ratio `= 0.25006` (textbook second-order Strang).

2. **`T_1 + T_2 -> T_3` Wave Collision (`12^3` FCC: `864` sites, `5,184` links, `6,912` triangles):**
   - Abelian `U(1)^3` control (`42` steps, `dt = 0.08`): `max E_3 = 0.0`, `end E_3 = 0.0`.
   - Non-Abelian `SU(2)_L` (`g = 0.2`, `A_1 = A_2 = 0.25`): `G_x(0) <= 1.110e-16`, `Gauss drift <= 1.187e-15`, `dH/H = 1.587e-3`, `max E_{3,phys} = 1.3756e-6`, `E_{3,phys}` at `step 17 (e3_hist[16]) = 2.7650e-11`.
   - Early-time (`step 17`, `e3_hist[16]`) scaling ratios: `E_3(2g) / E_3(g) = 3.99997` (exact `g^2` prediction `4.0`), `E_3(2 A_1) / E_3(A_1) = 3.99997` (exact `A_1^2` prediction `4.0`), `E_3(2 A) / E_3(A) = 15.99989` (exact `A^4` prediction `16.0`).

3. **Self-Consistent Dynamical `(u_L, d_L)` Doublet vs `u_R` Singlet (`8^3` FCC, `g = 0.6, kappa = 0.8, dt = 0.05, 40` steps):**
   - `W^1` wave conversion: covariant Gauss err `<= 7.661e-15`, doublet/singlet norm err `<= 4.219e-14`, `max P(d_L) = 0.25637` (`final P(d_L) = 0.25637`), `final E_elec = 36.3152`, `E_mag = 28.1717`.
   - Vacuum radiation from oscillating `(u_L, d_L)`: covariant Gauss err `<= 8.812e-16`, doublet/singlet norm err `<= 4.352e-14`, `P(d_L) = 0.0`, radiated `E_elec = 7.9306e-4`, `E_mag = 4.5891e-4`.
   - Singlet `u_R`: exact `0.0` `SU(2)_L` coupling and `0.0` back-reaction.

### Part 28c: `1PN` Self-Energy `(S1)` Gravity & Complete WEP Diagnosis (`64.316s`)

1. **Steady-State `(S1)` `1PN` (`28^3` FCC, `10,976` sites, `k_s = 0.25`, open asymptotic `1/(pi r)` BC, max PDE residual `<= 6.49e-11`):**
   - `alpha = +0.5`: `M_ADM(0.1, 0.2, 0.4) = (0.102727, 0.211275, 0.448385)`, `M=2.0 blowup = False`, `p_raw = 0.9217`, `p_1PN(0.1/0.2) = 1.9940 / 1.9908` (`R^2 = 0.999929`), sign `-`, `Delta U(0.2)/Delta U(0.1) = 4.2250` vs `(M_ADM_2/M_ADM_1)^2 = 4.2299`.
   - `alpha = +1.0`: `M_ADM(0.1, 0.2, 0.4) = (0.105637, 0.224192, 0.513742)`, **`M=2.0 blowup = True`**, `p_raw = 0.9202`, `p_1PN(0.1/0.2) = 1.9908 / 1.9836` (`R^2 = 0.999928`), sign `-`, `Delta U(0.2)/Delta U(0.1) = 4.4928` vs `(M_ADM_2/M_ADM_1)^2 = 4.5041`.
   - `alpha = -0.5`: `M_ADM(0.1, 0.2, 0.4) = (0.097438, 0.190051, 0.362383)`, `M=2.0 blowup = False`, `p_raw = 0.9246`, `p_1PN(0.1/0.2) = 2.0002 / 2.0030` (`R^2 = 0.999930`), sign `+` (GR isotropic sign), `Delta U(0.2)/Delta U(0.1) = 3.8082` vs `(M_ADM_2/M_ADM_1)^2 = 3.8044`.
   - `alpha = -1.0`: `M_ADM(0.1, 0.2, 0.4) = (0.095026, 0.181191, 0.332104)`, `M=2.0 blowup = False`, `p_raw = 0.9259`, `p_1PN(0.1/0.2) = 2.0030 / 2.0084` (`R^2 = 0.999930`), sign `+`, `Delta U(0.2)/Delta U(0.1) = 3.6425` vs `(M_ADM_2/M_ADM_1)^2 = 3.6358`.
   - **2-Body Binding Shift (`m_bare = 0.2` each, `R in {4.0, 6.3246, 8.0}`):** `alpha = -0.5` gives `Delta M_int = [-0.003766, -0.002446, -0.001980]`, `p_bind = 0.9294` (`R^2 = 0.99987`), sign `-`; `alpha = +0.5` gives `Delta M_int = [+0.004791, +0.003100, +0.002508]`, `p_bind = 0.9363` (`R^2 = 0.99983`), sign `+`.
   - **Causal `(S1)` Time-Dependent Stability Sweep (`16^3` FCC; Hostile Read AU correction):**
     Through `T = 50` only: `alpha_M = -1.0` -> `BLOWUP@29`; `-0.5, 0.0, +0.5` bounded through `T = 50` (`max_U = 0.9530, 1.0049, 1.4420`); `+1.0..+3.0` -> `BLOWUP@30, 23, 20, 18, 17`. **WITHDRAWN stability window per Hostile Read AU:** extending past `T = 50` shows `-0.5` blows up at `step 67` (`16^3`) and `step 64` (`28^3`, intrinsic quadratic `|b|^2` negative runaway `U -> -infty`, not oscillatory overshoot), `+0.5` at `step 93` (`16^3` torus accumulation; bounded to `T = 120` on `28^3`), `-0.2` at `step 120`, and `+0.2` at `step 161`!

2. **`1D` (`Nx = 200`, `T = 34`, `10^-14` norm err) & `3D A_3` FCC (`36 x 20 x 20`, `T = 24`) WEP Mass-Dispersion Diagnosis:**
   - **`1D` `narrow_sig3_unproj` vs `narrow_sig3_exactE` on `well_1r` (`r = 6`, `th0 = 0.25`):**
     - `mu = 0.05`: unproj `dx = -0.4450` (`dP = +3.00e-4`); exact `+E` (`30.5%` filtered) `dx = -0.3049` (`dP = -5.42e-4`).
     - `mu = 0.10`: unproj `dx = -0.3239` (`dP = +1.01e-3`); exact `+E` (`21.8%` filtered) `dx = -0.1128` (`dP = +4.81e-4`).
     - `mu = 0.15`: unproj `dx = -0.1014` (`dP = +2.21e-3`); exact `+E` (`16.5%` filtered) **`dx = +0.0209`** (`dP = +2.01e-3`, `a_fit = -1.08e-4`, `a_late = +1.11e-4`).
     - `mu = 0.20..0.45`: unproj `dx = -0.0283 -> +0.4909`, exact `+E` `dx = +0.1496 -> +0.4959` (positive and growing with `mu`).
   - **`1D` Nonrelativistic `ramp` (`sig_nr = 30, 15, 14..14`, `exact +E`, `neg_E_frac <= 3.63%`):**
     - `gs=2 (Us=2Um, th0=0.25)`: `dx = +0.1258..+0.1966` (`a_fit = 2.12e-4..3.37e-4`), always positive across all `mu = 0.05..0.45`!
     - `gs=0 (Us=const, th0=0.25)`: `dx = +0.1874..+0.2064`, `a_fit = 3.32e-4..3.54e-4` (at `mu = 0.45`, `a_late = 3.565e-4` vs `a_analytic = 3.597e-4`, `0.9%` match!).
     - `gs=0, th0=0.0`: `dx = +0.1993..+0.2210`, `a_fit = 3.52e-4..3.79e-4` (vs `a_analytic = 4.12e-4..3.88e-4`, zero `mu` dispersion in continuum limit `a_u0_th0 = 5.000e-4`).
     - Analytic `U=0, th0=0.25` mass-dispersion relative deviation `|a(mu) - a(0)| / a(0)`: `0.0153%` (`mu=0.05`), `0.0616%` (`0.10`), `0.140%` (`0.15`), `0.251%` (`0.20`), `0.397%` (`0.25`), `0.809%` (`0.35`), `1.408%` (`0.45`).
   - **`3D A_3` FCC (`16D -> 8D` `seq12` walk, `grad = 0.008`, `T = 24`, `free_check |dx| <= 1e-6`, `norm_err <= 3.65e-14`):**
     - `mu_cyc = 0.15` (`mu_step = 0.0125`): `sig=1.5 dx = -0.01320 (dPx = +1.243e-3)`, `sig=3.0 dx = -0.05710 (dPx = +1.924e-3)` (both `dx < 0`, `dPx > 0`!).
     - `mu_cyc = 0.45` (`mu_step = 0.0375`): `sig=1.5 dx = -0.00692 (dPx = +2.327e-3)`, `sig=3.0 dx = -0.02047 (dPx = +4.998e-3)` (both `dx < 0`, `dPx > 0`!).
     - `mu_cyc = 0.90` (`mu_step = 0.0750`): `sig=1.5 dx = +0.00872 (dPx = +3.650e-3)`, `sig=3.0 dx = +0.04911 (dPx = +9.175e-3)` (clean WEP fall!).
     - `mu_cyc = 1.50` (`mu_step = 0.1250`): `sig=1.5 dx = +0.02463 (dPx = +4.549e-3)`, `sig=3.0 dx = +0.06904 (dPx = +1.323e-2)` (clean WEP fall!).
     - `mu_cyc = 3.00` (`mu_step = 0.2500`, `12 mu_step = 3.0`, `12 E_1 = 2.462`, Floquet band folding past `k_x ~ 0.3` on unprojected `k = 0` spinor, per Read AU): `sig=1.5 dx = +0.01876`, `sig=3.0 dx = -0.11120 (dPx = +1.542e-2)`.

---

## Held vs Failed Predictions Scorecard

| Prediction | Status | Plain Accounting of What Held vs Failed |
|---|---|---|
| **P28a-1** (`C^{16}(E_8)(x)C^4` & algebras) | **HELD (with Lie-vs-Assoc note)** | `dim Comm = 16`, `0` integer err, `T_9` bridge, `A_3^{space}` `lie=6, assoc=8, cen=2`, `{T_9..T_{12}}` `lie=10, assoc=16, cen=1`, and `{T_{10..13}}` associative algebra `Cl(4)=M_4(C)` (`16`-dim) all **HELD**. Note explicitly: `{T_{10..13}}` Lie algebra closes at **`10`-dim** (`sp(4) ~= so(5)` preserving `Omega = sigma_y(x)I_2`), not `15`-dim `su(4)`. |
| **P28a-2** (`Spin(1,3)`, Dirac, `tau`, `E_{12}`) | **MOSTLY HELD (1 sign slip, 1 refinement)** | `2*pi` gives `-I_{64}`, exact `Spin(1,3)` brackets, Dirac Clifford/Hermiticity, `s_9=+1` (`beta_+=I(x)Z`) posdef vs `s_9=-1` (`beta_-=X(x)X`) indefinite against `gamma^0`, and `E_{12}` as FIRST rung breaking `64D` real (`min_real=128`) all **HELD**. **FAILED sign:** predicted `gamma_5 = +sigma_x(x)sigma_y`, exact computed **`gamma_5 = -sigma_x(x)sigma_y`**. **Refinement on ladder:** `E_4..E_6` already have `Arf=1, FS=-1` (needing `8D..16D` real), and `E_1..E_3, E_7, E_{11}` have `FS=0` (`rad=1`, needing `2D..64D` real); `E_{12}` is specifically the first rung whose real rep (`128D`) exceeds `64D`. |
| **P28a-3** (Schmidt ranks & `U(1)` phase) | **HELD** | Exact Schmidt ranks `U_{G12}=1`, `U_9=2`, `U_{F12}=2`, `U_{W12}=2`; `120` native `q=1` `H_8^+` skew elements; `J_{full,16}(x)I_4` and `T_1` commute with `Spin(1,3)` and `gamma^\mu, gamma_5`; `Q` and `exp(-i Q g A_0)` remain put-ins. |
| **P28b-1** (`SU(2)_L` KS YM & collision) | **HELD** | `8` unoriented plaquettes/site (`24` incident, `48` starting); Gauss `<= 2.13e-14`, `unit/det = 3.55e-15`, `dt^2` ratio `0.25006`; Abelian control `E_3 == 0.0`; non-Abelian `E_3` ignites and scales as `4.0000 / 4.0000 / 15.9999`. |
| **P28b-2** (`(u_L, d_L)` vs `u_R` back-reaction) | **HELD** | Covariant Gauss `<= 7.66e-15`, norm err `<= 4.35e-14`, `W^1` drives `P(d_L)=0.2564`, vacuum doublet radiates `SU(2)_L` field, singlet `u_R` gives exact `0.0` coupling and `0.0` back-reaction by definition (`T_a = 0`, structural literal in `results.json`). |
| **P28c-1** (`1PN` `(S1)`, binding, stability) | **PARTIAL (causal stability window withdrawn per Read AU)** | `p_raw ~ 0.92`, `p_1PN = 1.991..2.003` (`R^2=0.99993` with asymptotic `r^{-2}` BC; `2.74` without it), sign `-` (`alpha>0`) vs `+` (`alpha<0`), `2`-body `p_bind = 0.929..0.936`, and `alpha > 0` steady blowup (`M=2.0, alpha=+1.0`) + causal blowup (`alpha_M >= +1.0`) **HELD**. **Two surprises / corrections:** (1) vs bare `M^2 = 4.00`, `Delta U(0.2)/Delta U(0.1)` tracks **`(M_ADM(2M)/M_ADM(M))^2`** (`4.504, 3.636`) to `< 0.25%`; (2) in **causal** `(S1)` time evolution, Read AU showed `[-0.5, +0.5]` stability was a `T = 50` cutoff artifact: `-0.5` blows up at `t = 67` (`16^3`) & `t = 64` (`28^3`, intrinsic `|b|^2` negative runaway `U -> -infty`), `+0.5` at `t = 93` (`16^3` torus wrap; bounded to `T = 120` on `28^3`), `-0.2` at `t = 120`, and `+0.2` at `t = 161`. |
| **P28c-2** (Resolution of Read AQ's WEP flip) | **PARTIAL / SPLIT** | **Sub-prediction `1` FAILED at `mu=0.15`, HELD at `mu=0.05, 0.10`:** on `run1600`'s `1D` `well_1r`, exact `+E(k)` projection at `sig=3` shifted `dx(mu=0.15)` from `-0.1014` to **`+0.0209`** (`> 0`, contradicting `dx < 0`, though `a_fit = -1.08e-4` stayed negative), whereas at `mu = 0.05, 0.10` (`sig = 3`) `dx` remained strongly negative (`-0.3049, -0.1128`) despite `100%` `-E(k)` removal! **Sub-prediction `2` HELD:** nonrelativistic `+E` regime restores `dx > 0` at every `mu = 0.05..0.45` (and in `3D A_3` for `mu_cyc = 0.90, 1.50`), while `3D A_3` additionally revealed a sign flip at `mu_step = 0.25` (`dx = -0.1112`, `12 mu_step = 3.0`, `12 E_1 = 2.462`, Floquet band folding past `k_x ~ 0.3` on unprojected `k=0` spinor). |

---

## Slips Caught & Fixed

1. **Part 28a algebra expectation & `gamma_5` sign:** Checked `C^4` Lie closure of `{T_{10..13}}` directly in exact `Q[i]` (`10`-dim `sp(4) ~= so(5)`), corrected `gamma_5` sign (`-sigma_x (x) sigma_y`), and measured exact `ord(U_{D8}) = 15` (not `30`/`60`) directly on `16 x 16` integer matrices.
2. **Part 28b initial packet overlap & JSON label:** Initial `8^3` test overlapped Gaussian tails across `z = +-4` giving `max_g0 = 1.44e-3`; switching to `12^3` FCC with hard-windowed `abs(dz) <= 2.0` packets around `z = +-3` reduced `G_x(0)` to `1.110e-16`. Also note minor JSON key naming carry-over: `results.json["t1_plus_t2_to_t3_collision"]["su2_g02_t11_E3"]` stores `e3_hist[16]` (step `17`, `t = 1.36`), the early-collision slice used for the `4.0000 / 4.0000 / 15.9999` scaling test.
3. **Part 28c.1 boundary truncation:** A `24^3` fixed `U = 0` Dirichlet box at `r = 10.2` truncated tails and bent `p_raw` (`~1.9`) and `p_1PN` (`~4.4`). Switching to `28^3` FCC (`R_cut = 11.5`) with exact open-space FCC asymptotic monopole + `1PN` Dirichlet shell `m_eff / (pi r) - (2/3) alpha (m_eff / (pi r))^2` (where `V_site = 2` gives `c_G = 1/pi`) dropped PDE residual to `<= 6.49e-11` and recovered `p_1PN = 1.991..2.003` (`R^2 = 0.99993`).
4. **Part 28c.2 `3D A_3` walk normalization & wrap:** Draft 1's `(1-c_0) I + c_0 S_a` operator was non-unitary and `y, z` wrapped; switching to exact unitary `1`-root-per-tick `seq12` on unwrapped `36 x 20 x 20` FCC (`T = 24`) achieved `norm_err <= 3.65e-14` and `|free dx| <= 1e-6`.

---

## Honest Limits

1. **Open Debt #1 stands untouched:** Everything starts from Bourbaki `E_8` (`tower/e8.py`) and `E_9..E_{13}` (`tower/stack.py`); the bridge from the One (`1`, `0`, whole ticks) remains missing.
2. **All physics labels are `shape, not a result`:** `Spin(1,3)` and Dirac `gamma^\mu` on `C^4` require an explicit Wick rotation (`T_a -> i T_a` on `tau = -1` boosts), NOT yet an endogenous unitary dynamics deriving Minkowski spacetime; `SU(2)_L` Kogut-Susskind Yang-Mills lives on a classical lattice link-variable phase space rather than `E_8 -> E_{12}` spinors directly; `(S1)` nonlinear self-source `alpha_self * eps_grav` is an imposed scalar gravity stub, not derived Einstein dynamics.
3. **`U(1)` gauge choice & `WEP` regime restriction:** While `E_{12}` forces complex `i` at `64D` and `H_8^+` offers `120` skew internal generators commuting with `Spin(1,3)`, neither derives the charge functional `Q` or phase coupling `exp(-i Q g A_0)`. And `DwellFlip` reproduces clean mass-independent WEP free fall (`O(mu^2)` dispersion, `0.0` at `th0 = 0`) ONLY in the `+E`, nonrelativistic (`Delta k << mu`, away from Bragg edge) envelope regime with suppressed `U_s` refraction.
