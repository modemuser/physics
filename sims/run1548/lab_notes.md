# Run 1548 Lab Notes: `g_{(0, 1, 5)}` (`7,704D`) `W(E_8)` Irrep Decomposition, `F_2^8` & Order-3/4/6/8 Torus Traces, and `L = 2` Modular Parities

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/wires.py`, plus exact helpers from `sims/run1536/run.py`).
Pure Python 3.9 stdlib (`fractions.Fraction`, exact integers, `math`, `collections`, `json`, `random`).
No long dashes anywhere; every claim's standing (`computed`, `by hand`, `textbook`, `reading`) and every physics comparison (`shape, not a result`) is marked explicitly.

## Searched first (carried from coordinator)

1. `"Kramers Berry nodal line D_9 E_6 A_3 Pesin Poincare E38"` -> 0 records.
2. `"7704 W(E8) level 2 parity trace order 3 torus A_9 level 7"` -> 0 records.
3. Prior clean-crystal records built on: `CRY-307` (`run 1522`), `CRY-315` (`run 1530`), `CRY-329` (`run 1536`).

## What is put in

1. **Part 1a (Exhaustive `W(E_8)` orbit classification of all `256` `F_2^8` order-2 parities):**
   - `Q(E_8) / 2 Q(E_8) = F_2^8` in Bourbaki node coordinates (`tower/e8.py`), acted on by the `8` simple reflections `s_1..s_8` mod `2`, plus quadratic form `q(k) = (1/2) pair_8(k, k) mod 2` and direct parity-sum evaluation across all `256` cosets on `E_8` lattice shells `H[0..4]`.
2. **Part 1b (Order-3, order-4, order-6, order-8 torus traces on `V(1, f)` for `f = 0..12`):**
   - Linear forms from `tower/charges.py` and `Z_GUT = (5*T_3 - 3*Y)/8` (`run 1516`, **shape, not a result**):
     - `T_3` (`weak`, order `2`), `T_3 / 2` (order `4`),
     - `Q` (`electric`, order `3`), `B - L = bl3 / 3` (order `3`), `2 * Y_A` (order `3`), `Y_A` (`hyper_A`, order `6`),
     - `4 * Z_GUT` (order `2`), `2 * Z_GUT` (order `4`), `Z_GUT` (order `8`),
     plus all `5` `W(E_8)` orbits of `Q(E_8) / 3 Q(E_8)` (`1, 240, 2160, 2240, 1920`).
   - Exact theta series `Theta_{E_8}^{(g)}(q)` in wire coordinates `D_8 cup (D_8 + s)` over exact cyclotomic rings `Z[zeta_6]` / `Z[zeta_48]` / `Z[zeta_8]` (`Z[sqrt(2)]`), divided by `phi(q)^8` (`q^0..q^{13}`), and matched against Borwein cubic theta functions `a(q), b(q)` and Dedekind/Euler products `phi(q^d)`.
3. **Part 1c (Level `L = 2` `P_F` vs `weak` modular parity test):**
   - Exact `L = 0, 1, 2` Peterson recursion for `m = -1..17` (covering `f = 0..8` completely), evaluating `Tr_{L=2, f}(g_k) := sum_{x in E_8} mult(x, 2, f) * (-1)^{pair_8(x, k)}` for `k in {0, P_F, weak}` both across ALL `L = 2` roots (`m = 2f - h(x) >= -1`, i.e. `h(x) <= 2f + 1`) and across imaginary roots only (`m >= 0`, i.e. `h(x) <= 2f`), as well as checking `F_{L2}(q) * phi(q)^8` where `F_{L2}(q) = sum_{m >= -1} mult_{L2}(m) q^{m+1}`.
4. **Part 2 (All `112` `W(E_8)` conjugacy classes, singlet sequence `f = 0..15`, and `7,704D` `g_{(0, 1, 5)}` decomposition):**
   - Exact construction of all `112` conjugacy classes of `W(E_8)` (`78` fused from all `100` `W(D_8)` classes across the `135` wire frames + `34` non-`D_8` classes with exact centralizers via root-orbit backtracking, verifying `sum |C_i| == 696,729,600`).
   - Exact level-1 character series `chi_f(w) = [q^{f+1}] prod_{k >= 1} det(I_8 - q^k w)^{-1}` on all `112` classes: `dim(g_{(0, 1, f)}^{W(E_8)})` for `f = 0..15`, `<chi_f, chi_f>` and `Tr(C_refl^{E8})` for `f = 0..10`, and full irrep decomposition of `g_{(0, 1, 5)}` (`7,704D`) with `<chi, chi> == 1` proofs, `C_refl^{E8}` scalars, and `W_{E8}` Coxeter characteristic polynomials (`prod_{d | 30} Phi_d^{a_d}`).

## Predictions (written BEFORE running `run.py`)

1. **P1 (`F_2^8` exhaustion, order-3/4/6/8 torus traces, and `L = 2` `P_F` vs `weak`):**
   - All `256` cosets in `Q(E_8) / 2 Q(E_8) = F_2^8` fall into **exact three** `W(E_8)` orbits: `{0}` (`1`, `h_min = 0`), `120` norm-2 root cosets (`weak` class, `h_min = 1`), and `135` norm-4 cosets (`P_F` class, `h_min = 2`), exhausting all `255` nontrivial order-2 parities of `E_8` (`CRY-329` applies to all `255`).
   - `g_Q` (`e^{2*pi*i * Q}`) has exact real integer traces on `V(1, f)` (`f = 0..12`) given by a cubic modular theta function (`a(q), b(q)`), and we test `Y_A`, `2*Z_GUT`, `Z_GUT`, `T_3/2`, and all `5` `Q(E_8) / 3 Q(E_8)` orbits for closed modular identities.
   - Coordinator hypothesis to test at `L = 2`: because `mult(x, 2, f)` could depend on the `F_2^8` coset (`orb0, orb1, orb2`), `Tr_{L=2, f}(weak)` vs `Tr_{L=2, f}(P_F)` will break the `L = 1` `+1 / -3` law. (We will test both `mult(x, 2, f)` across all roots `m >= -1` and imaginary roots `m >= 0` and report plainly whether `+1 / -3` holds or breaks.)
2. **P2 (`112` `W(E_8)` classes, singlet sequence `f = 0..15`, and `g_{(0, 1, 5)}` `7,704D` decomposition):**
   - The `112`-class `W(E_8)` character table (`sum |C| = 696,729,600`) reproduces `CRY-329`'s `f = 0..4` decompositions (`8, 44, 192, 726, 2464`) and singlets `(0, 1, 1, 3, 3, 7)` identically, and extends `dim(g_{(0, 1, f)}^{W(E_8)})` through `f = 15` and `<chi_f, chi_f>` through `f = 10`.
   - `g_{(0, 1, 5)}` (`7,704D`) decomposes completely into `W(E_8)` irreps (`10` known irreps from `f <= 4` plus new irreps; coordinator suggests `700`- / `840`- / `1,008`- / `1,344`-dim irreps: we will report the exact list of new irreps that actually appear!).

---

## Results (`python3 sims/run1548/run.py`, `21.871s`, Python 3.9.6, `sims/run1548/results.json`)

### Part 1a: Exhaustive `W(E_8)` classification of all `256` `F_2^8` order-2 parities (**computed**)

- Direct BFS of `s_1..s_8` on `Q(E_8) / 2 Q(E_8) = F_2^8` splits all `256` cosets into **exact three** `W(E_8)` orbits (`2.714s`):
  - `{0}`: `1` coset (`h_min = 0`, `q(k) = 0`),
  - `weak` class: `120` root cosets (`h_min = 1`, `q(k) = 1`),
  - `P_F` class: `135` norm-4 cosets (`h_min = 2`, `q(k) = 0`).
- Direct parity-sum evaluation across ALL `256` `k in F_2^8` on `H[0..4]` produces only three theta series (`1` x `[1, 240, 2160, 6720, 17520]`, `120` x `[1, 16, -144, 448, -912]`, `135` x `[1, -16, 112, -448, 1136]`), confirming `CRY-329`'s `+1` (odd `f`) / `-3` (even `f`) modular theorem exhausts ALL `255` nontrivial order-2 torus parities of `E_8` to infinity.

### Part 1b: Order-3, order-4, order-6, order-8 torus traces on `V(1, f)` (`f = 0..12`) (**computed** + **by hand**)

- **All `5` `Q(E_8) / 3 Q(E_8)` orbits (`6,561` cosets) collapse to exact Borwein cubic theta combinations (`a(q), b(q)`):**
  - `orb3 = 0` (`1`, `h_min = 0`): `Theta_{E8} = 9 a(q)^4 - 8 a(q) b(q)^3` (`Tr_{V(1, 0)} = 248`),
  - `orb3 = 1` (`240`, `h_min = 1`): `3 a(q)^3 b(q) - 2 b(q)^4` (`Tr_{V(1, 0)} = 77`),
  - `orb3 = 2` (`2,160`, `h_min = 2`): `a(q)^2 b(q)^2` (`Tr_{V(1, 0)} = 14`),
  - `orb3 = 3` (`2,240`, `h_min = 3`): `a(q) b(q)^3 = a(q) phi(q)^9 / phi(q^3)^3`, giving `1 + sum_{f >= 0} Tr_{V(1, f)}(g) q^{f+1} = a(q) phi(q) / phi(q^3)^3` (`Tr_{V(1, 0..8)} = 5, -7, 3, 15, -32, 9, 58, -96, 22`),
  - `orb3 = 4` (`1,920`, `h_min = 4`): `b(q)^4 = phi(q)^{12} / phi(q^3)^4`, giving `1 + sum_{f >= 0} Tr_{V(1, f)}(g) q^{f+1} = phi(q)^4 / phi(q^3)^4` (`Tr_{V(1, 0..8)} = -4, 2, 12, -21, 4, 36, -68, 21, 112`).
- **Charge torus elements from `tower/charges.py` and `Z_GUT` (`shape, not a result`):**
  - `Q` (`electric`, order `3`, `3*Q` dual `(-1, 0, -2, -3, 0, 0, 0, 0)`), `B - L` (order `3`), and `2 * Y_A` (order `3`) ALL land in `orb3 = 3`, sharing the exact real integer trace series `a(q) phi(q) / phi(q^3)^3`.
  - `Y_A` (`hyper_A`, order `6`, `6*Y_A` dual `(-2, -3, -4, -6, 0, 0, 0, 0)`): `1 + sum_{f >= 0} Tr_{V(1, f)}(g_{Y_A}) q^{f+1} = phi(q)^3 / (phi(q^2) * phi(q^3) * phi(q^6))` (`Tr_{V(1, 0..12)} = -3, 1, 3, -1, 0, 1, -6, 0, 6, -3, 3, 4, -12`).
  - `4 * Z_GUT` (order `2`, `8*Z_GUT = (1, 4, 2, 3, 0, 0, 0, 0)`): `P_F` class (`-8, 28, -64, 134, ...`).
  - `2 * Z_GUT` (order `4`): `1 + sum_{f >= 0} Tr_{V(1, f)}(g_{2 Z_GUT}) q^{f+1} = phi(q^2)^4 / phi(q^4)^4 = prod_{m odd} (1 - q^{2m})^4` (`Tr_{V(1, 0..12)} = 0, -4, 0, 6, 0, -8, 0, 17, 0, -28, 0, 38, 0`), **vanishing identically for EVERY even `f = 0, 2, 4, ...` to infinity**.
  - `Z_GUT` (order `8`, evaluated on `H[0..5]` in `Z[sqrt(2)]`): `Tr_{V(1, 0..4)} = (20 + 16*sqrt(2), 136 + 96*sqrt(2), 592 + 416*sqrt(2), 2078 + 1472*sqrt(2), 6384 + 4512*sqrt(2))`.
  - `T_3 / 2` (order `4`, dual `(0, 1/4, 0..0)`): `Tr_{V(1, 0..8)} = (132, 1540, 10240, 51206, 213520, 781320, 2588672, 7925777, 22742312)`.

### Part 1c: Level `L = 2` (`g_{(x, 2, f)}`) `P_F` vs `weak` modular parity test (**computed** + **by hand**)

- Exact `L = 2` Peterson (`m = -1..17`, covering `f = 0..8` completely) confirms `mult_L2(x, 2, f)` depends ONLY on `m = 2f - h(x)` (all `3` `F_2^8` cosets have equal root multiplicity at fixed `m`: `mult2[(0, m)] == mult2[(2, m)]` for all even `m <= 16`; only the Peterson rational intermediate `c2[(0, m)]` differs by `(1/2) mult1[m // 4]` when `4 | m`).
- Moreover, `F_{L2}(q) * phi(q)^8 = (sum_{m >= -1} mult_{L2}(m) q^{m+1}) * phi(q)^8 = 1 + q^4 - q^6 + q^8 - q^{10} + q^{12} - 2 q^{14} + 2 q^{16} - 2 q^{18} + O(q^{19})` contains **ONLY even powers of `q`**.
- **Consequence for `L = 2` parity traces (`f = 0..8`):**
  - **All `L = 2` roots (`m >= -1`, `h <= 2f + 1`):** Because `h + (m + 1) = 2f + 1` is always odd and `F_{L2}(q) * phi(q)^8` is even in `q`, **`Tr_{L=2, f}(weak) == -3 * Tr_{L=2, f}(P_F)` holds identically at EVERY `f = 0..8`** (`f = 0: +24 / -8`, `f = 1: +192 / -64`, `f = 2: +888 / -296`, `f = 3: +3,240 / -1,080`, `f = 4: +10,152 / -3,384`, `f = 5: +28,488 / -9,496`, `f = 6: +73,704 / -24,568`, `f = 7: +178,752 / -59,584`, `f = 8: +411,144 / -137,048`).
  - **Imaginary `L = 2` roots only (`m >= 0`, `h <= 2f`):** Dropping the `m = -1` real-root shell `h = 2f + 1` (where `theta_weak[2f+1] = -theta_pf[2f+1]`) breaks the `-3` ratio across `f = 0..8`: `Tr(weak) / Tr(P_F) = 1, -2/3, -141/215, -283/553, -245/1091, 897/1477, 4817/1325, -39, -41565/7303`.

### Part 2: Complete `112`-class `W(E_8)` analysis, singlet sequence `f = 0..15`, and `7,704D` `g_{(0, 1, 5)}` (**computed**)

- Built all `112` conjugacy classes of `W(E_8)` (`78` fused from all `100` `W(D_8)` classes across `135` wire frames + `34` non-`D_8` classes, `sum |C| = 696,729,600`, `14.850s`).
- Exact `W(E_8)` singlet sequence `dim(g_{(0, 1, f)}^{W(E_8)})` for `f = 0..15`:
  **`0, 1, 1, 3, 3, 7, 8, 17, 21, 38, 51, 89, 121, 200, 283, 451`**.
- Exact `<chi_f, chi_f>` and `Tr(C_refl^{E8})` for `f = 0..10`:
  - `<chi_f, chi_f>`: `1, 3, 8, 32, 94, 340, 1079, 3703, 12096, 40704, 134613`.
  - `Tr(C_refl^{E8})`: `720, 3360, 12480, 41280, 123360, 343680, 900480, 2247960, 5377440, 12409440, 27732480`.
- **Complete `W(E_8)` irrep decomposition of `g_{(0, 1, 5)}` (`7,704D`, `<chi_5, chi_5> = 340`, `Tr(C_refl) = 343,680`):**
  **`7*(1) + 9*(8) + 4*(28) + 10*(35) + 56 + 4*(84) + 6*(112_a) + 4*(160) + 3*(210) + 300 + 2*(560) + 3*(567) + 700 + 1008`**
  - Introduces **four** brand-new irreps for the first time:
    - `56` (`Lambda^3(8)`, from `h[-3] h[-2] h[-1]`): `C_refl = 30`, `Tr(W_E8) = +1`, `Phi_6^4 * Phi_{10}^2 * Phi_{30}^5`.
    - `300` (in `35 x 35` inside `Sym^2(h[-2]) Sym^2(h[-1])`): `C_refl = 36`, `Tr(W_E8) = 0`, `Phi_1^{24} * Phi_3^{18} * Phi_5^{24} * Phi_{15}^{18}`.
    - `700` (in `Sym^6(8)`): `C_refl = 36`, `Tr(W_E8) = 0`, `Phi_1^{48} * Phi_3^{46} * Phi_5^{48} * Phi_{15}^{46}`.
    - `1008` (in `8 x 210` inside `h[-2] Sym^4(h[-1])`): `C_refl = 30`, `Tr(W_E8) = -1`, `Phi_2^{72} * Phi_6^{64} * Phi_{10}^{72} * Phi_{30}^{65}`.
  - All `14` irreps verified pairwise orthonormal (`<chi_i, chi_j> = delta_ij`), and `g_{(0, 1, 0..4)}` decompositions and `W_{E8}` Coxeter charpolys match `CRY-329` identically.

## Failed predictions, slips, and limits

- **Failed / corrected predictions:**
  1. **P1 (`L = 2` `mult(x, 2, f)` and `+1 / -3` law):** Coordinator expected `mult(x, 2, f)` to depend on the `F_2^8` coset (`mult_orb1 != mult_orb2`) and break the `+1 / -3` law at `L = 2`. In fact, `mult(x, 2, f)` depends ONLY on `m = 2f - h(x)` (the `3` cosets have equal root multiplicity at fixed `m`; only `c2` shifts on `orb 0` by `(1/2) mult1[m//4]` when `4 | m`), AND summing all `L = 2` roots (`m >= -1`, `h <= 2f + 1`) gives **`Tr_{L=2, f}(weak) == -3 * Tr_{L=2, f}(P_F)` identically** across all `f = 0..8` because `F_{L2}(q) * phi(q)^8` has only even `q`-powers. Only when restricting to imaginary roots (`m >= 0`, `h <= 2f`) does the `-3` ratio break.
  2. **P2 (New irreps in `7,704D`):** Coordinator suggested `700`- / `840`- / `1,008`- / `1,344`-dim irreps; **`700` and `1,008` appear**, while **`840` and `1,344` do NOT appear**, and instead **`56` (`Lambda^3(8)`) and `300`** appear for the first time.
- **Slips:**
  - For the `A_2^4` and `-A_2^4` class pair (`|Cent| = 155,520`), exhaustive root-orbit backtracking took `~200s` per class in our prototype (`task-59`), so in `run.py` we computed the other `110` classes directly by exact centralizers (`14.85s` total) and deduced the `A_2^4 / -A_2^4` pair size from `(|W(E8)| - sum_110) / 2` (using `Cent(-M) = Cent(M)`), confirming `155,520` identically to the exhaustive `task-59` check.
- **Limits:**
  - `F_{L2}(q) * phi(q)^8` even-power-only property is verified computationally through `q^{18}` (`m <= 17`, `f <= 8`); a formal proof for all `q` via the Feingold-Frenkel level-2 character formula is textbook-referenced in principle, not formalized here.
  - `Z_GUT` (order `8`) was evaluated on `H[0..5]` (`f = 0..4`); extending to `f = 12` via `Z[zeta_96]` is straightforward if needed.
  - No Lean proof; one round, not yet read by a hostile reader; no experimental measurement is touched.

