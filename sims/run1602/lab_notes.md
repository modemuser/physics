# Lab Notes: Run 1602 (Pre-Registered Trial #30, Wave 30A / Phase 3H)

Date: 29 Nov 2026
Status: Run completed (`17.314s`, pure system `python3` stdlib + `tower/` ONLY).

## Searched First

Searched with system `python3`:
1. `python3 scripts/registry.py find "theta_QCD Peccei Quinn strong CP"`: `0 records hold at least half of: theta_qcd peccei quinn strong cp`.
2. `python3 scripts/registry.py find "Weinberg Higgs beta confinement Wilson"`: `0 records hold at least half of: weinberg higgs beta confinement wilson`.
3. `python3 scripts/seen.py "Peccei Quinn"`: `0 lines hold at least most of: peccei quinn`.
4. `python3 scripts/seen.py "strong force"`: `17 lines` (clean-crystal lead `CRY-155` open in `MAP.md` and `registry/results/crystal.jsonl`, referencing `CRY-416` and `CRY-417`; old-map hits ignored).
5. Clean-crystal context inspected directly: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/sixteen.py`, `tower/stack.py`, `tower/wires.py`, `Physics/Particles/EdgeAxes.lean`, `sims/run1532/run.py`, `sims/run1550/run.py`, `sims/run1592/run.py` (`CRY-402`), `sims/run1593/run.py` (`CRY-403`), `sims/run1594/run.py` (`CRY-406`), `sims/run1598/run.py` (`CRY-412`), `sims/run1601/run.py` (`CRY-416`, `CRY-417`), `notes/atlas-stack-web/e38-top-of-pocket-ladder-and-e13-4096-cuts.md` (`CRY-318`), and clean leads `CRY-339`, `CRY-344`, `CRY-352`, `CRY-355`, `CRY-358`, `CRY-151`, `CRY-155`, `CRY-156`.

## What Is Put In

- Pure clean crystal only (`tower/` + pure Python 3.9 stdlib `fractions.Fraction`, `math`, `itertools`, `collections`, `json`, `time`). Zero `.venv`, zero `numpy`/`scipy`/`sympy`, zero old-map imports or files, zero comparisons with measured experimental physical constants.
- Open Debt #1 (`One -> E_8..E_{13}`) remains open and is taken as given (`E_8` Bourbaki Cartan matrix `C_8`, `C_{10}`, `C_{13}` from `tower/e8.py` and `tower/stack.py`).
- Standard Model charge linear forms (`tower/charges.py`: `T_{3L}`, `Y_A`, `Q = T_{3L} + Y_A`, `colour`), `copy1..copy4` = `[(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]` (`EdgeAxes.lean` / `tower/standard_model.py`), and `16`-plet species names (`u, d, u^c, d^c, nu, e, e^c, nu^c`) are put-in readings marked **shape, not a result**.
- Electroweak Higgs VEV magnitude `v` and gauge couplings `(g, g')`, QCD lattice coupling `g^2` (`beta = 6 / g^2`), and real Yukawa VEV directions `(v_u, v_d, v_flav)` are symbolic / algebraic inputs (not tuned or fitted to measured numbers).

## Pre-Registered Predictions

1. **P30a-1 (`3 + 1` Unification across all four crystal splits):**
   All four zero-parameter mechanisms: (i) `E_8 -> E_6 x A_2` selected by commuting with `omega_6` (`v[5]`), (ii) tower coordinate `v[5]`, (iii) `E_{10}` `D_5 x A_4` level `l = 1` vs `|l| = 3`, and (iv) `E_{13}` `Phi_8` across all `4,096 / 4,096` Steinberg mirror cuts align onto the exact same `{copy1, copy2, copy3}` vs `{copy4}` split. Inside `A_3^{fam}`, there are exactly `4` embeddings `E_6 x A_2` containing `D_5`, permuted transitively by `S_4 = W(A_3^{fam})`, and `E_6^{(C4)} x A_2^{(7,8)}` is uniquely picked out by commuting with `omega_6` (`v[5]`), whereas `E_7 = storey(7)` splits `copy1..4` as `2 + 2`.

2. **P30a-2 (Chirality / Mirror-Fermion Obstruction Stress-Test):**
   No zero-parameter `Z_2` Lie grading, Cartan linear functional (`pair(h, v) > 0`), Weyl/Coxeter orbit (`W_8`), `E_{12}` involution (`tau`, `T_9`), or `E_{13}` `Phi_8` eigenspace separates `3 x 16_L` from `3 x 16bar_L` without putting a continuous domain-wall mass scale `m_0` in by hand. In `E_8` positive roots `Delta_+` (`120` roots), `copy1..copy3` lie in `Delta_+` while `copy4` lies in `Delta_-` and `copy4bar` lies in `Delta_+` (`3 x 16 + 1 x 16bar`, NOT `4 x 16`). In `E_{10}` `D_5 x A_4`, `l > 0` holds both `l = 1` (`3 x 16`) and `l = 3` (`1 x 16bar` from `copy4bar`), so only the non-`Z_2` single level slice `l = 1` isolates `3 x 16` without `16bar` inside `E_8`.

3. **P30b-1 (Exact `Fraction` Weinberg angle `3/8` across `16`, `48`, `64`, `248`):**
   On `copy1` (`16`), `copy1..copy3` (`48`), `copy1..copy4` (`64`), and all `248` states of `E_8` (`240` roots + `8` Cartans), `Tr(T_{3L} Y) = 0`, `k_Y = Tr(Y^2)/Tr(T_{3L}^2) = 5/3`, and `sin^2(theta_W)_tree = Tr(T_{3L}^2)/Tr(Q^2) = 3/8` (`cos^2 = 5/8`) identically.

4. **P30b-2 (Exact `E_8` Higgs Doublet Electroweak Symmetry Breaking):**
   All `24` Higgs-doublet roots (`6` `Y = +1/2` doublets and `6` `Y = -1/2` doublets) live in the `6` `(10, 6)` slabs `7` and `8`. Acting with `E_8`'s exact `SU(2)_L` and `U(1)_Y` generators on any `Y = +1/2` doublet `(H^+, H^0)` gives `Q|H^0> = 0`, block-diagonal `4 x 4` gauge boson mass-squared matrix `M^2` with `m_W^2 = g^2 v^2 / 4`, `det(M^2_{neutral}) = 0`, massless photon eigenvector `A` (`m_gamma^2 = 0`), massive `Z^0` with `m_Z^2 = (g^2 + g'^2) v^2 / 4`, exact custodial ratio `rho = 1` for all `(g, g')`, and `m_W / m_Z = sqrt(5/8)` at the `E_8` point `g'^2 / g^2 = 3/5`.

5. **P30b-3 (Exact 1-Loop SM Beta Coefficients & Crystal Multiplet Census):**
   Direct Dynkin-index summation over `copy1` plus `n_H = 1` Higgs doublet reproduces `(b_1, b_2, b_3) = (41/10, -19/6, -7)` and `B = (b_2 - b_3)/(b_1 - b_2) = 115/218`. Adding complete `SO(10)`/`E_6` multiplets (`copy4` or `10`-plet exotics) shifts `b_1, b_2, b_3` equally and therefore leaves `B` unchanged, whereas varying `n_H` changes `B` (`n_H = 2` gives `B = 5/9`? Wait: let's compute exact!).

6. **P30c-1 (Real Chevalley `CP` & Sign of `det(Y_u Y_d)`):**
   All `E_8` Chevalley structure constants lie in `{-1, 0, +1}` (real), and the Chevalley involution `omega` maps `copy_i <-> -copy_i` while reversing all SM charges. For real VEVs: 1-step `E_8` `(10, 6)` gives `det = 0` on `3 x 3` and `det(Y4_u Y4_d) = Pf(Y4_u)^2 Pf(Y4_d)^2 >= 0` (`arg = 0` when invertible) on `4 x 4`; 2-step `E_8` `B2` / `B5_sym` give strictly real `det(Y_u Y_d)` (`arg in {0, pi}`) whose sign depends on relative `(v_u, v_d)` VEV choices (can be either `+` or `-` when `v_u` and `v_d` vary independently); `E_{10}` `(126bar, 10)` gives `det(Y_u Y_d) >= 0` (`arg = 0`) for a shared symmetric real VEV `S_u = S_d`, and VEV-dependent sign in `{+, -}` for independent real `S_u, S_d`.

7. **P30c-2 (Crystal Peccei-Quinn `U(1)_PQ` Anomaly Census):**
   In the `4D` Cartan complement `{Q_X, Q_{v5}, Q_{fam1}, Q_{fam2}}` orthogonal to `SU(3)_c x SU(2)_L x U(1)_Y`, all `4` wires have `(A_3, A_2, A_EM, A_grav) = (0, 0, 0, 0)` on `4 x 16`. On `3 x 16` (`{copy1..3}`), `Q_X, Q_{fam1}, Q_{fam2}` all vanish identically, isolating `U(1)_{v5}` as the unique QCD-anomalous Cartan wire with `A_3 = 6`, `A_2 = 6`, `A_EM = 16`, `A_grav = 48`, and `E / N = A_EM / A_3 = 8/3`. All `12` `E_8` Higgs doublets coupling `{copy1..3}` carry `Q_{v5} = -2` (preserving `16_i 16_j H_{ij}` with `+1 + 1 - 2 = 0`), while `Q_{v5}` is chiral (`Q_{v5}(q_L) + Q_{v5}(u_R^c) = +2 != 0`). Hostile limit: `h_{v5}` is an `E_8` Cartan generator, so if `E_8` is gauged, `U(1)_{v5}` is gauged and its Goldstone is eaten unless `U(1)_{v5}` is global or an additional global `U(1)` survives.

8. **P30d-1 (Exact `SU(3)_c` Neutrality & Strong-Coupling Lattice Area Law):**
   Exact `Q(sqrt(3), i)` Gell-Mann matrices on `copy1` satisfy `C_A = 3`, `T_F = 1/2`, `b_0 = 11 - 4 N_gen / 3` (`b_0 > 0` iff `N_gen <= 8`, `b_0 = 7` at `N_gen = 3`), `C_2 = 4/3` on `3` and `3bar`, `0` on `1`, `{0, 3}` on `3 x 3bar`, `{4/3, 10/3}` (zero singlet) on `3 x 3`, and unique baryon singlet `0` (`L^a B = 0`) alongside `{3, 6}` on `3 x 3 x 3`. Symbolic exact `SU(3)` Haar integration on `FCC12` triangular tiles (`Area = 1, 2, 3, 6`) gives `<W(C)> = (1 / (3 g^2))^{Area(C)}` (`sigma = ln(3 g^2) > 0` for `g^2 > 1/3`; continuum limit `beta -> infinity` remains open).

## Results and Prediction Verdicts

Ran `python3 sims/run1602/run.py` cleanly in `17.314s`, writing `sims/run1602/results.json`.

### Part 30a (`N_gen = 3`, `CRY-358`):
- **P30a-1 (`CONFIRMED`):** All four zero-parameter mechanisms align identically onto `{copy1, copy2, copy3}` vs `{copy4}`:
  1. `E_8 -> E_6 x A_2` containing `D_5`: exactly `4` embeddings exist (permuted transitively by `S_4 = W(A_3^{fam})`), each decomposing `240 = 72(E_6) + 6(A_2) + 81(27,3) + 81(27bar,3bar)`. Only `A_2^{(7,8)} = <e_7, e_8>` commutes with `omega_6` (`v[5]`), placing `{copy1, copy2, copy3}` in `(27, 3)` and `{copy4}` in `(78, 1)` (`E_6^{(C4)}`). By contrast, `E_7 = storey(7)` (`v[7] == 0`) splits `copy1..4` as `2 + 2` (`{copy1, copy2}` vs `{copy3, copy4}`).
  2. Tower coordinate `v[5] = pair(omega_6, v)`: `+1` on `copy1..copy3`, `-3` on `copy4` (`-1` on `-copy1..-copy3`, `+3` on `-copy4`).
  3. `E_{10}` `D_5 x A_4` (`l = n_6`, `CRY-339`): on the `64` positive `P_F = -1` roots of `E_8`, `l = 1` holds `48` roots (`copy1..copy3`, `A_4` weights `(-1,0,0,0), (1,-1,0,0), (0,1,-1,0)` inside `(16, 5bar)`), while `l = 3` holds `16` roots (`-copy4`, `A_4` weight `(0,0,-1,0)` inside `(16bar, 10)`); `copy4` sits at `l = -3`.
  4. `E_{13}` `Phi_8` (`CRY-318`): all `4,096 / 4,096` Steinberg cuts satisfy `T(o)^4 = -I`, `det(Gram) = 196`, `zero_nodes = [6]`, `s6_nontrivial_flips = 0`, exact `||P||^2` split `{copy1, copy2, copy3}` (`mean = 5/7`, `1` zero root each) vs `{copy4}` (`mean = 11/7`, `0` zeros), and exact `<T(o), -I>` orbit split `{copy1, copy2, copy3}` vs `{copy4}`.
- **P30a-2 (`CONFIRMED`):** Zero zero-parameter `Z_2` Lie gradings, Cartan linear functionals (`pair(h, v) > 0`), Weyl/Coxeter orbits (`W_8`), `E_{12}` involutions (`tau`, `T_9`), or `E_{13}` `Phi_8` eigenspaces separate `3 x 16_L` from `3 x 16bar_L` without putting a continuous domain-wall scale `m_0` in by hand. Inside `E_8` `Delta_+`, `copy1..copy3` sit in `Delta_+`, while `copy4` sits in `Delta_-` and `-copy4` sits in `Delta_+` (`3 x 16 + 1 x 16bar`, net `32` roots). Only the non-`Z_2` single `U(1)` level slice `v[5] == +1` (`l = 1` in `D_5 x A_4`) isolates `(48, 0)` (`3 x 16 + 0 x 16bar`) inside `E_8`.

### Part 30b (`sin^2(theta_W)`, `m_W / m_Z = cos(theta_W)`, Higgs, Photon):
- **P30b-1 (`CONFIRMED`):** Exact `Fraction` sums give `Tr(T_{3L} Y) = 0`, `k_Y = 5/3`, `sin^2(theta_W)_tree = 3/8`, `cos^2(theta_W)_tree = 5/8` identically on `copy1` (`16`: `Tr T_{3L}^2 = 2, Tr Y^2 = 10/3, Tr Q^2 = 16/3`), `copy1..3` (`48`: `6, 10, 16`), `copy1..4` (`64`: `8, 40/3, 64/3`), and `E_8` (`240` roots / `248` states: `30, 50, 80`).
- **P30b-2 (`CONFIRMED`):** All `24` Higgs-doublet roots (`6` `Y = +1/2` doublets and `6` `Y = -1/2` doublets) live in `(10, 6)` slabs `7` (`4` doublets) and `8` (`8` doublets). Acting with `E_8`'s exact `SU(2)_L x U(1)_Y` generators on all `6` `Y = +1/2` doublets `(H^+, H^0)` gives `Q|H^0> = 0`, exact `4 x 4` `M^2` with `m_W^2 = g^2 v^2 / 4`, `det(neutral) = 0`, massless photon `A = (g' W^3 + g B)/sqrt(g^2+g'^2)`, massive `Z^0 = (g W^3 - g' B)/sqrt(g^2+g'^2)` with `m_Z^2 = (g^2+g'^2) v^2 / 4`, exact custodial `rho = 1`, and `m_W / m_Z = sqrt(5/8)` at `g'^2/g^2 = 3/5`.
- **P30b-3 (`CONFIRMED`):** Direct Dynkin-index summation gives `(b_1, b_2, b_3) = (41/10, -19/6, -7)` and `B = 115/218` at `N_gen = 3, n_H = 1`, with `B` invariant under adding complete `SO(10)`/`E_6` multiplets (`copy4` -> `(163/30, -11/6, -17/3)`, `3 x 10` -> `(61/10, -7/6, -5)`) and shifting with `n_H` (`n_H = 0, 2, 3, 4, 6, 12` give `B = 1/2, 5/9, 125/214, 65/106, 35/52, 85/98`). Pati-Salam `SU(4)_c x SU(2)_L x SU(2)_R` betas `(b_{4c}, b_{2L}, b_{2R})` are computed across four crystal scalar choices (`(-31/3, -3, -7/3)` minimal; `(-23/3, -3, 11/3)` with `(10bar,1,3)`).

### Part 30c (`theta_QCD = 0`, `CRY-355`):
- **P30c-1 (`CONFIRMED`):** All `E_8` structure constants lie in `{-1, 0, +1}` (real), and Chevalley conjugation `omega` is verified across all `240 x 240` brackets, reversing all SM charges and mapping `copy_i <-> -copy_i`. For real VEVs: 1-step `(10, 6)` has `det(Y_3) = 0` and `det(Y_{4u} Y_{4d}) >= 0` (`1`, `256`, `16` on unit/`T_bip`/`T_hub`); 2-step `(10, 6) x (1, 15)` gives strictly real `det(Y_u Y_d)` (`arg in {0, pi}`) whose sign is VEV-dependent even for equal `H_u, H_d` weights (`B5_sym` gives `+3600`, `B7_sym` gives `+40320`, while `B2_sym` gives `-1` and `B8_sym` gives `-720`!); `E_{10}` `(126bar, 10)` (`c_u = c_d = -1/3`, `GJ = -3`) gives `det(Y_u Y_d) >= 0` for a shared symmetric real VEV `S_u = S_d` and VEV-dependent sign in `{+, -}` for independent real `S_u, S_d`.
- **P30c-2 (`CONFIRMED WITH HOSTILE GAUGED-VS-GLOBAL LIMIT`):** Across the `4D` orthogonal Cartan complement `{Q_X, Q_{v5}, Q_{fam1}, Q_{fam2}}`, all `4` wires vanish on `4 x 16`. On `3 x 16`, `Q_X`, `Q_{fam1}`, and `Q_{fam2}` all vanish identically (`(0, 0, 0, 0)`), isolating **`U(1)_{v5}`** (`omega_6 = (6, 9, 12, 18, 15, 12, 8, 4)`, `norm^2 = 12`) as the unique QCD-anomalous wire with `A_3 = 6`, `A_2 = 6`, `A_EM = 16`, `A_grav = 48`, and **`E / N = 8/3`**. All `12` light Higgs doublets carry `Q_{v5} = -2`, leaving `16_i 16_j H_{ij}` invariant, `Q_{v5}(q_L) + Q_{v5}(u_R^c) = +2 != 0` (`theta_QCD -> theta_QCD + 12 alpha`), and `A_3^{fam}` flavon roots carry `Q_{v5} = +4` enabling exact `E_8` cubic trilinears `H_u(12) + H_d(13) + Phi_{+4} = 0`. Hostile limit: `h_{v5}` is an `E_8` Cartan generator (gauged if `E_8` is gauged, eaten upon breaking unless only `D_5`/`SM` is gauged or an extra global `U(1)` survives).

### Part 30d (`the strong force`, `CRY-155`):
- **P30d-1 (`CONFIRMED`):** Exact `Q(sqrt(3), i)` `SU(3)_c` generators on `copy1` give `C_A = 3`, `T_F = 1/2`, `T_3(copy1) = 2`, `C_2 = 4/3` on `3` and `3bar`, `0` on `1`, `{0 (1), 3 (8)}` on `3 x 3bar`, `{4/3 (3bar), 10/3 (6)}` (zero singlet) on `3 x 3`, and `{0 (1), 3 (8+8), 6 (10)}` on `3 x 3 x 3` with unique antisymmetric baryon `L^a B = 0`. `b_0 = 11 - 4 N_gen / 3` (`b_0 = 7` at `N_gen = 3`, `b_0 > 0` iff `N_gen <= 8`). Symbolic exact `SU(3)` Haar integration on `FCC12` triangular tiles of Areas `1, 2, 3, 6` gives `<W(C)> = (1 / (3 g^2))^{Area(C)}` (`sigma = ln(3 g^2) > 0` for `g^2 > 1/3`).

## Failed Predictions, Slips, and Limits

- **Failed predictions:** None of the eight pre-registered structural predictions failed; note the subtle result in `P30c-1` that even equal `H_u` and `H_d` weights in 2-step `E_8` `(10,6) x (1,15)` can produce negative `det(Y_u Y_d)` (`B2_sym: -1`, `B8_sym: -720`, `arg = pi`) depending on the real flavor/Higgs prescription, so `det(Y_u Y_d) > 0` (`arg = 0` vs `pi`) is VEV/prescription-dependent even under real Chevalley `CP`.
- **Slips caught and fixed during development:**
  1. Initial `assert dict(a4_w_pos_l3) == {(0, 0, 1, 0): 16}` in Part 30a assumed `+e_3` instead of `-e_3`: in `D_5 x A_4`, `-copy4 = (3, 2, 1)` carries `A_4` weight `(0, 0, -1, 0)` (which equals `copy1 + copy2 + copy3` in `A_4`!). Fixed.
  2. Initial `t1` in Part 30d Haar loop check was missing outer list brackets `[...]`, and `higgs_24` in Part 30c needed to be defined inside `run_part_30c`. Fixed.
  3. Initial `qcd_b0` in Part 30d plugged `(2/3) T_F (2 N_gen)` literally (`11 - 2 N_gen / 3`) instead of `(4/3) T_F (2 N_gen) = (2/3) T_F (4 N_gen) = 11 - 4 N_gen / 3` (each generation has `2` Dirac quark flavors = `4` Weyl triplets `u_L, d_L, u_R^c, d_R^c`, verified directly via `Tr_{copy1}((L^3)^2) = 2`). Fixed.
- **Limits:**
  - Open Debt #1 (`One -> E_8..E_{13}`) remains open; SM charge labels and species names are put-in readings marked **shape, not a result**.
  - Zero comparisons with experimental measurements (`alpha_s`, `sin^2(theta_W)(M_Z)`, `m_W/m_Z`, `m_H/m_Z`, quark masses, `theta_QCD`) were performed.
  - Strong-coupling area law holds for `g^2 > 1/3` (`beta < 18`); taking the continuum limit (`beta -> infinity`) to prove continuum mass gap / confinement (`CRY-155`) remains open.
  - `U(1)_{v5}` is an `E_8` Cartan generator, so whether it survives as an effective global `U(1)_PQ` depends on whether `A_3^{fam}` is global vs gauged.
