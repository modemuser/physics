# Run 1510 Lab Notes: Explicit 16D Faithful Representation of `2^{1+8}_+`, Torus Parities, and `W(E8)` Weil Action

Clean crystal ONLY (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/wires.py`, `sims/run1506/run.py`, `notes/atlas-stack-web/heisenberg-and-superalgebra-e10.md`). Exact pure Python 3.9 integer / Fraction / Gaussian-integer arithmetic.

**Searched first (carried from coordinator):**
1. "Heisenberg Clifford imaginary multiplicity Peterson node six": CRY-282, CRY-286 (on `L = 1`, lifted shifts mod `K_basis` form exact extraspecial group `2^{1+8}_+` of order `512` with unique 16D faithful irrep; `F8` and `G8` are complementary Lagrangian 4-spaces of size `16`; `P_F` splits the `240` shifts `112` commuting / `128` anticommuting).
2. "two ninths Lehmer reduced mass inside vector co-moving": CRY-265, CRY-270, CRY-272, CRY-285.

---

## Pre-run setup and what is put in

- **Put in:** `E8` Cartan matrix `C8` and node order (`1..8`), `C10`, the Tits double cover lift `tilde_W(E10)`, the bipartite polarization `F8 = {alpha_3, alpha_2, alpha_5, alpha_7}` (0-based indices `(2, 1, 4, 6)`) and `G8 = {alpha_1, alpha_4, alpha_6, alpha_8}` (0-based indices `(0, 3, 5, 7)`), and the tower's torus parities `P_F = n_2^2 * n_5^2`, `wires.UP[1] = n_2^2 * n_3^2`, and `weak = n_2^2`.
- **Two level-1 quotients to distinguish carefully before running:**
  1. `G_1 / K_basis` where `K_basis = < +(tilde_T_{alpha_i})^2 : i = 1..8 >` (from run 1506): each simple generator squares to `+I`, so `F8` and `G8` are maximal commuting `+I`-squared Lagrangian 4-spaces. In the `F8`-diagonal basis `|s>` (`s = (s_3, s_2, s_5, s_7) in F_2^4`), `F8` generators are diagonal `(-1)^{s_k}` and `G8` generators are pure permutations `|s> -> |s + col_l(M_FG)>`, giving an exact `16 x 16` integer representation `rho` of `2^{1+8}_+`.
  2. `G_1 / K_q` where `K_q = < -(tilde_T_{alpha_i})^2 : i = 1..8 >`: each simple generator squares to `-I`, and `g_q(c)^2 = (-1)^{q(c)} * I` where `q(c) = (c, c)/2 mod 2` (`136` `+I` cosets: `0` plus `135` square-4 cosets; `120` `-I` cosets: all `120` root cosets). Unlike `K_basis`, `K_q` IS normal under `n_1..n_8`, so `W(E8)` acts as exact group automorphisms on `G_1 / K_q`!

---

## Pre-run predictions (written before running `run.py`)

- **P1 (Invertible `F8 / G8` pairing matrix `M_FG`):** Over `Z`, `M_FG` has entries `(0..3 x 0..3)` with `det(M_FG) = +-1` (`1` mod 2), invertible over both `Z` and `F_2`. Thus `rho(bar{T}_{alpha_i})` for `i in F8` (`diag((-1)^{s_k})`) and `j in G8` (`|s> -> |s ^ col_l(M_FG)>`, pure permutations with no signs needed) satisfy all simple-generator relations of `G_1 / K_basis`.
- **P2 (Exact `16 x 16` integer basis of `Mat_16(R)`):** All `256` cosets `rho(g(c))` and all `240` root shifts `rho(bar{T}_u) = eps_u * rho(g(u mod 2))` are exact `16 x 16` signed permutation matrices satisfying `rho(bar{T}_u)^2 = (-1)^{1 + height(u)} * I`, `[rho(bar{T}_u), rho(bar{T}_w)] = (-1)^{pair8(u, w)} * I`, the exact `224 / 280` triangle signs on `504` root pairs, and `Tr(rho(g(c))^T * rho(g(c'))) = 16 * delta_{c, c'}`. Moreover, the `136` `+I` squares are symmetric (`Sym^2(R^16)`, dim `136`) and the `120` `-I` squares are skew-symmetric (`Lambda^2(R^16)`, dim `120`).
- **P3 (Clifford `Cl(8)` and `Gamma_9 = P_F`):** Both `Cl(8, 0)` (8 mutually anticommuting elements squaring to `+I`) and `Cl(0, 8)` (8 mutually anticommuting elements squaring to `-I`) embed inside `2^{1+8}_+`, and we can choose `Gamma_1..Gamma_8` so that `Gamma_9 = Gamma_1 * ... * Gamma_8` equals `+- rho(bar{T}_{alpha_2 + alpha_5})` (`P_F`), with `Gamma_9^2 = +I`, `Tr(Gamma_9) = 0`, and eigenvalues `8` of `+1`, `8` of `-1`.
- **P4 (Simultaneous diagonalization of `P_F`, `wires.UP[1]`, `weak`, and `bar{T}_{alpha_7}`):** Because `{alpha_2 + alpha_5, alpha_2 + alpha_3, alpha_2, alpha_7}` spans `F8`, all three torus parities (`P_F`, `wires.UP[1]`, `weak`) plus `bar{T}_{alpha_7}` are simultaneously diagonal in the `F8` basis `|s>`, uniquely labelling the 16 states by `4` binary quantum numbers `(s_3, s_2, s_5, s_7)` (`P_F = (-1)^{s_2 + s_5}`, `UP1 = (-1)^{s_2 + s_3}`, `weak = (-1)^{s_2}`, `a7 = (-1)^{s_7}`).
- **P5 (`K_basis` vs `K_q` under `W(E8)` and the Weil matrices `U_1..U_8`):**
  - `K_basis` is NOT `W(E8)`-invariant: when `C8[j][i] = -1`, `n_j (tilde_T_{alpha_i})^2 n_j^{-1} = -(tilde_T_{alpha_i})^2 (tilde_T_{alpha_j})^2`, which lies in `- K_basis`. Thus `n_j` cannot act as an automorphism of `G_1 / K_basis` (it maps `+I`-square roots to `-I`-square roots), and requires the `i`-twist `hat{T}_{alpha_i} = i * rho(bar{T}_{alpha_i})` (moving from `K_basis` to `K_q`).
  - `K_q = < -(tilde_T_{alpha_i})^2 : i = 1..8 >` IS `W(E8)`-invariant (`n_j K_q n_j^{-1} = K_q` for all `j = 1..8`), so `n_1..n_8` act as exact automorphisms of `G_1 / K_q ~ 2^{1+8}_+`.
  - In the `q`-polarized real basis `rho_q` (from a `q`-Lagrangian 4-space of `16` cosets with `q = 0`), `rho_q` consists of integer signed permutations and ALL `U_1..U_8` are REAL orthogonal matrices with `sqrt(2) * U_j` integer (`O(16)`). In the `(F8, G8)` basis `|s>` (with `hat{T}_{alpha_i} = i * rho(bar{T}_{alpha_i})`), `sqrt(2) * U_j` has exact entries in `{0, +-1, +-i}` (`U(16)`).
- **P6 (`8 + 8` preservation by `U_1..U_5, U_7, U_8` and mixing by `U_6`):** In both bases, `U_1..U_5, U_7, U_8` preserve the `8 + 8` eigenspace split of `P_F` (more generally, `U_r` preserves `8 + 8` for all `112` roots `r` in the `D_8` subalgebra commuting with `P_F`), while ONLY `U_6` (and the `128` spinor root reflections) mixes the two `8`-dimensional halves (`P_F = +1` and `P_F = -1`).
- **P7 (Lifted Coxeter element `U_W = U_G8 * U_F8`):** Because `W_8^{15} = -I_8` on `E8`, `W_8^{15} = +I_8 mod 2` on `E8 / 2 E8`, so `U_W^{15}` maps `hat{T}_u` to `+- hat{T}_{-u} = -+ hat{T}_u`, meaning `U_W^{15}` is either a scalar or a coset element `rho_q(g_q(c_0))`, and `U_W` has finite order dividing `60` (likely `30` or `60`).
- **P8 (Honest comparison with E8's `16` matter roots):** On any single copy of `16` matter roots in `tower/standard_model.py`, `P_F` is constant (`-1` on all `16` roots) and `pair_8(v, alpha_7) mod 2` is constant on all `16` roots (because `(v[5], v[6], v[7])` is fixed per copy), whereas `wires.UP[1]` and `weak` split the `16` into `4 + 4 + 4 + 4`. By contrast, the 16D Heisenberg space has `8` states with `P_F = +1` and `8` with `P_F = -1`, matching the Dirac spinor `8_s + 8_c` of `Cl(8)` / `Spin(8)` (`D_8` preservation / `U_6` chirality flip), NOT a single chiral `16` of `Spin(10)`.

---

## Results (`15.176s`, Python `3.9.6`, exact integers / Fractions / Gaussian integers)

### 1. `(F8, G8)` polarization and exact `16 x 16` integer representation `rho` of `G_1 / K_basis = 2^{1+8}_+` (**computed**)
- `F8 = {alpha_3, alpha_2, alpha_5, alpha_7}` (0-based `(2, 1, 4, 6)`), `G8 = {alpha_1, alpha_4, alpha_6, alpha_8}` (0-based `(0, 3, 5, 7)`).
- Pairing matrix `M_FG` (`C8` restricted to `F8 x G8`):
  `M_FG_int = [[-1, -1, 0, 0], [0, -1, 0, 0], [0, -1, -1, 0], [0, 0, -1, -1]]`, `det(M_FG) = +1`.
  `M_FG_mod2 = [[1, 1, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]]`, inverse over `F_2`: `[[1, 1, 0, 0], [0, 1, 0, 0], [0, 1, 1, 0], [0, 1, 1, 1]]`.
- Indexing the `16` basis states `|s>` by `s = (s_3, s_2, s_5, s_7) in F_2^4` (`idx = 8*s_3 + 4*s_2 + 2*s_5 + s_7`):
  * `rho(bar{T}_{alpha_i}) |s> = (-1)^{s_k} |s>` for `i = F8[k]`.
  * `rho(bar{T}_{alpha_j}) |s> = |s ^ col_l(M_FG_mod2)>` for `j = G8[l]` (pure permutation matrices; no minus signs needed on simple generators).
- Exact verification across all `256` cosets `g(c)` and all `240` E8 roots `bar{T}_u = eps_u * g(u mod 2)` (with `eps_u in {+1, -1}` extracted directly from `tilde_W(E10)` on `p(0)`):
  * `256/256` cosets satisfy `rho(g(c))^2 = (-1)^{sum_{i<j} c_i c_j C8[i][j]} * I`: **`136` symmetric (`+I`, `Sym^2(R^16)`)** and **`120` skew-symmetric (`-I`, `Lambda^2(R^16)`)**.
  * `256 x 256` orthogonality: `Tr(rho(g(c))^T * rho(g(c'))) = 16 * delta_{c, c'}` (`65,536/65,536`).
  * `240/240` roots satisfy `rho(bar{T}_{-u}) = - rho(bar{T}_u)` and `rho(bar{T}_u)^2 = (-1)^{1 + height(u)} * I` (`128` `+I`, `112` `-I`).
  * `240 x 240` commutators: `[rho(bar{T}_u), rho(bar{T}_w)] = (-1)^{pair_8(u, w)} * I` (`57,600/57,600`).
  * Root triangles `rho(bar{T}_u) * rho(bar{T}_w) * rho(bar{T}_{u+w})^{-1}` (`pair_8(u, w) = -1`): `504/504` anchor pairs (`224` `+I`, `280` `-I`) and all `13,440/13,440` pairs (`6,720` `+I`, `6,720` `-I`) match `tilde_W(E10)` on `L = 1`.

### 2. Clifford `Cl(8)` / `Spin(8)` and simultaneous diagonalization of torus parities (**computed**)
- Found explicit `8` mutually anticommuting cosets for **both `Cl(8, 0)` (`+I` squares)** and **`Cl(0, 8)` (`-I` squares)** whose product `Gamma_9 = Gamma_1 * ... * Gamma_8` equals **`+ rho(bar{T}_{alpha_2 + alpha_5}) = P_F`** (`Gamma_9^2 = +I`, `Tr(Gamma_9) = 0`, `8` `+1` and `8` `-1` eigenvalues, commuting with all `28` bivectors `Gamma_a * Gamma_b`).
- Also found `8` mutually anticommuting **pure E8 root shifts** `rho(bar{T}_{u_a})` (`5` with `+I` square, `3` with `-I` square; product `Gamma_9^2 = -I`, `Tr = 0`).
- In the `F8` basis `|s>`, all three torus parities plus `bar{T}_{alpha_7}` are simultaneously diagonal, uniquely labelling the `16` states by `(s_3, s_2, s_5, s_7)`:
  `P_F = (-1)^{s_2 + s_5}`, `wires.UP[1] = (-1)^{s_2 + s_3}`, `weak = (-1)^{s_2}`, `alpha_7 = (-1)^{s_7}`.

### 3. `K_basis` vs `K_q`, real vs complex Weil matrices `U_1..U_8`, and lifted Coxeter `U_W` (**computed**)
- `K_basis` conjugation by `n_j` gives `-1` relative to `K_basis` on all `14` adjacent ordered pairs `(j, i)` (`C8[j][i] = -1`), so `K_basis` is NOT `W(E8)`-invariant.
- `K_q = < -(tilde_T_{alpha_i})^2 : i = 1..8 >` IS `W(E8)`-invariant (`64/64` conjugations give `+1`), and in `G_1 / K_q`, `(hat{T}_u)^2 = -I` for all `240` E8 roots `u`.
- Solved uniquely (up to `+-1`) for `U_1..U_8` in both:
  * **Basis A** (`F8/G8` basis with `hat{T}_{alpha_i} = i * rho(bar{T}_{alpha_i})`, `sqrt(2) * U_j` in `Z[i]`): `det(U_j) = +1`.
  * **Basis B** (real `q`-Lagrangian basis `L_q = [(0,1,0,0,1,0,0,0), (0,1,1,0,0,0,0,0), (0,1,0,0,0,0,1,0), (0,0,0,1,0,0,0,1)]`, dual `M_q = [(0,0,0,1,0,1,0,0), (1,1,1,0,0,0,0,0), (0,1,0,1,0,0,1,0), (0,1,0,1,1,0,1,1)]`, where `rho_B` is `16 x 16` integer signed permutations and `sqrt(2) * U_j` is purely integer in `{0, +-1}` in `SO(16)`): `det(U_j) = +1`.
- For all `j = 1..8`, `U_j` conjugates `rho_q(hat{T}_u)` to `eps_tilde(j, u) * rho_q(hat{T}_{s_j(u)})` across all `240/240` roots `u`:
  * `G8` (`j = 1, 4, 6, 8`): `v_j = 0`, `U_j = (I + hat{T}_{alpha_j}) / sqrt(2)`, `Tr(sqrt(2)*U_j) = +16`, `U_j^2 = +rho_q(hat{T}_{alpha_j})`.
  * `F8` (`j = 2, 3, 5, 7`): `v_j = alpha_j`, `U_j = (-I + hat{T}_{alpha_j}) / sqrt(2)`, `Tr(sqrt(2)*U_j) = -16`, `U_j^2 = -rho_q(hat{T}_{alpha_j})`.
  * All `8` satisfy **`U_j^4 = -I`** and **`U_j^8 = +I`**.
  * `21/21` non-adjacent pairs commute (`+1`); `7/7` adjacent pairs satisfy `U_i U_j U_i = - U_j U_i U_j` (sign `-1` solely from the `F8` minus sign; negating `U_j` on `F8` makes all `7` braids `+1` without changing `U_W`).
- **`P_F` `8 + 8` split:** `U_1..U_5, U_7, U_8` preserve `8 + 8` (`pp = mm = 16`, `pm = mp = 0`), while ONLY `U_6` mixes the two halves equally (`pp = pm = mp = mm = 8`). Across all `240` root reflections `U_r`, all `112` `D_8` roots preserve `8 + 8` and all `128` spinor roots mix `8 + 8` equally.
- **Lifted Coxeter element `U_W = U_G8 * U_F8`:** `16 * U_W` is an integer matrix in Basis B with entries in `{0, +8, -8}` (so `U_W` has entries in `{0, +1/2, -1/2}`). Exact order is **`15`** (`U_W^{15} = +I`, `U_W^{30} = +I`), `Tr(U_W^k) = 1` for `k = 1..14` and `16` for `k = 15`, and characteristic polynomial `x^{16} - x^{15} - x + 1 = (x - 1)(x^{15} - 1) = Phi_1^2 * Phi_3 * Phi_5 * Phi_15` (`1` with multiplicity `2`, and each nontrivial 15th root of unity with multiplicity `1`).

### 4. Comparison with one copy of `16` matter roots in `tower/standard_model.py` (**computed**)
- On every matter copy (`(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)`): `P_F = -1` on all `16` roots (`+1`: `0`, `-1`: `16`), `alpha_7` is constant per copy (`-1` on first two, `+1` on last two), and `(wires.UP[1], weak)` splits the `16` into `4 + 4 + 4 + 4` (`4` distinct joint `F8`-parity classes of size `4` each). The full `16` of a copy requires `weak x block x four` (including nodes `1, 4 in G8`).
- Thus the 16D Heisenberg representation (`8 + 8` under `P_F`) matches `Cl(8)` / `Spin(8)` (`8_s + 8_c`), NOT a single chiral `16` of `Spin(10)`.

---

## Failed predictions, nuances, slips, and limits

- **Nuance on triangle count (`P2`):** `run1506` checked `504` triangles (`9` anchors times `56`, giving `224` `+I` and `280` `-I`); across all `240 x 56 = 13,440` root pairs `(u, w)` with `pair_8(u, w) = -1`, the split is `6,720` `+I` and `6,720` `-I` (`100%` match with `tilde_W(E10)`).
- **Refinement on `U_j` order (`P5`):** Because `hat{T}_{alpha_j}^2 = -I` in `G_1 / K_q` and `U_j^2 = +- rho_q(hat{T}_{alpha_j})`, we get `U_j^4 = -I` and **`U_j^8 = +I`** (not `U_j^4 = +I`).
- **Slips fixed before final run:** (1) Asserted `13,440` triangles equaled `504`, fixed by tracking both the `504` anchor subset and all `13,440` pairs. (2) Used nonexistent `r["v"]` and `r["copy"]` keys on `SM["rows"]`, fixed by using `SM["COPY"]` and `SM["BLOCK"]`. (3) Removed one dead line `g9_r @ g9_r` before first execution.
- **Limits:** Exact pure Python integers, Fractions, and Gaussian integers only; level-1 real root shifts and `G_1 / K_basis`, `G_1 / K_q` only (higher levels `L >= 2` and imaginary root spaces not treated); one round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.

