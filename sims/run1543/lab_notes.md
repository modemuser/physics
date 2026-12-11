# Run 1543 Lab Notes: `16D` Weil-Twisted Bloch / Dirac Dispersion (`A_3` and `E_8`) and Complete `<J(o)>` Group Anatomy

Date: 28 Nov 2026
Clean crystal only (`tower/`, `sims/run1506`, `sims/run1512`, `sims/run1519`, `sims/run1523`, `sims/run1526`, `sims/run1538`). Pure Python 3.9 stdlib only (`int`, `Fraction`, `math`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`).

---

## Searched first (carried from coordinator)
1. `"Weil Dirac dispersion A_9 level decomposition billiard entropy"` -> 0 records.
2. `"E11 Siegel mass rank 10 E21 entry 130 Poincare E12"` -> 0 records.
(Prior crystal records to build on: `CRY-301` / `run 1519`, `CRY-311` / `run 1526`, `CRY-319` / `Weil16.lean`, `CRY-322` / `run 1535`, `CRY-326` / `run 1538`, `CRY-327` / `run 1541`.)

---

## What is put in
1. **Clean crystal scaffolding (`tower/` and `run 1512` / `run 1519`):**
   - `E_8` root system (`240` roots in simple-root coordinates, `THETA = (2,3,4,6,5,4,3,2)`), `tower/charges.py` (`electric`, `weak`, `hyper_A`, `q3`, `colour`), `tower/standard_model.py` (`LAB`, `g`, `blk`), `tower/sixteen.py` (`A1, B1, A2, B2` mass-pairing roots).
   - `build_basis_B_and_U1_to_8()` (`run 1512`) and `build_U1_to_U9()` (`run 1519`): exact `16 x 16` signed-permutation matrices `rho_B_q_root[r]` (`hatT(r)` in `2^{1+8}_+ <= O(16)`) for all `240` `E_8` roots, `rho_B_q_coset[c]` for all `256` cosets in `F_2^8`, and `U_1..U_9` in `G_E8 <= SO(16)`.
   - `build_tensor_basis_D5_x_A3()` (`run 1519`): exact unitary `16 x 16` Tensor-Basis matrix `P` ordering states `|pf, a_0, a_1, b>` (`pf, a_0, a_1, b in {0, 1}`, ordered `(P_F, D_{5,0}, D_{5,1}, A_3)`), with `P_F = ZIII`.
2. **Part 1 (`3D` `A_3` and `8D` `E_8` Bloch / Dirac operators, `shape, not a result`):**
   - Canonical `3D` `A_3` subsystem `span(alpha_7, alpha_8, -THETA)` (`12` roots, `6` positive roots `A_3^+` in the `{alpha_7, alpha_8, -THETA}` simple basis), mapped isometrically to `3D` FCC lattice vectors `(+-1, +-1, 0), (+-1, 0, +-1), (0, +-1, +-1)`.
   - Exact `16 x 16` `U_r` operators obtained by conjugating `U_7, U_8, U_9^T` in `G_E8`, plus `hatT(r)` on all `240` `E_8` roots.
   - `D_{A3}(k) = i * sum_{r in A_3^+} sin(k . r) * hatT(r)` and `H_{A3}^U(k) = sum_{r in A_3^+} (e^{i k.r} U_r + e^{-i k.r} U_r^T) / sqrt(2)` along FCC high-symmetry path `Gamma -> X -> W -> L -> K -> Gamma`.
   - `D_{E8}(k) = i * sum_{r in E_8^+} sin(k . r) * hatT(r)` (`120` positive `E_8` roots), split into `D_{gauge}(k)` (`56` roots with `r[5]` even, `P_F = +1`) and `D_{matter}(k)` (`64` roots with `r[5]` odd, `P_F = -1`).
3. **Part 2 (`<J(o)>` group anatomy and actions):**
   - All `256` half-day involutions `J(o) = U_W9(o)^{15}` (`111` distinct, `54` neutral `o_2 == o_3`, `57` charged `o_2 != o_3`), generating `G_all` (`24,576`), `G_neut` (`1,536`), and `G_chg` (`1,536`), represented exactly in `(sgn, ci, q_idx)` coordinates (`K_all x Q_all` with exact BFS Schreier cocycle table verified against `16 x 16` `Q(sqrt(2))` matrices).
   - Actions of `K_neutral`, `K_charged`, `K_all` (and `G_neut`, `G_chg`, `G_all`) on the `16` Tensor-Basis states `|pf, a_0, a_1, b>` and on the `240` `E_8` roots via conjugation of `hatT(r)`.

---

## Pre-run predictions (recorded before computing)
- **P1 (Weil-twisted Bloch / Dirac dispersion, `shape, not a result`):**
  - **P1a (`U_r` and `hatT(r)` properties):** Every `hatT(r)` (`r in E_8`) is real skew-symmetric (`hatT(r)^T = -hatT(r)`) with `hatT(r)^2 = -I`, while `U_r` in `G_E8` has `U_r^4 = -I` (`U_r^2 = +-hatT(r)`), NOT `U_r^2 = I`, and `U_{-r}` matches `+-U_r^T` (or `+-U_r` up to sign; check exact `hatT(-r)` vs `-hatT(r)` on all `240` roots!).
  - **P1b (`A_3` Dirac & Wilson-Dirac operator):** Since `THETA mod 2 = c_PF + alpha_7`, every `hatT(r)` for `r in A_3` commutes with `P_F = ZIII` and acts trivially (`I_4`) on `D_5`. Hence `[D_{A3}(k), P_F] = 0`, splitting `D_{A3}(k)` into `8 + 8` chiral blocks `I_4 tensor D_+^{(2)}(k)` and `I_4 tensor D_-^{(2)}(k)`, with closed-form eigenvalues `+-sqrt(f_+(k))` (`4`-fold) on `V_+` and `+-sqrt(f_-(k))` (`4`-fold) on `V_-`, where `f_+(k)` and `f_-(k)` differ on generic `k` because `c_PF` flips the relative sign of `-THETA` roots between `V_+` and `V_-`. Dirac nodes occur at `Gamma` and BZ boundary points where all `sin(k . r) = 0`. Also `H_{A3}(k) = sum_{r in A_3^+} cos(k.r) I + D_{A3}(k)` when `U_r = (I + hatT(r))/sqrt(2)`.
  - **P1c (`E_8` `240`-root Dirac operator):** `D_{gauge}(k)` (`56` roots, `r[5]` even) strictly commutes with `P_F`, while `D_{matter}(k)` (`64` roots, `r[5]` odd) strictly anticommutes with `P_F` (`{D_{matter}(k), P_F} = 0`). At generic `k`, `D_{E8}(k)^2`, `D_{gauge}(k)^2`, and `D_{matter}(k)^2` are NOT proportional to `I_16` (nontrivial splitting, with exact `E <-> -E` symmetry); at `k = (pi/2) w_6`, `D_{gauge} = 0` and `D_{E8} = D_{matter}` has an exact integer spectrum.
- **P2 (Group anatomy of `<J(o)>` and `K` actions):**
  - **P2a (Solvability and centers):** All three groups (`G_all`, `G_neut`, `G_chg`) are solvable. Because `c_PF = ZIII` lies in `K_all^\perp \subset K_all` and `P_F` commutes with all `J(o)`, `Z(G)` contains `{+-I, +-ZIII}` (order at least `4`, NOT `{+-I}`!).
  - **P2b (Split vs non-split over `K`):** Test Coxeter relations on `K * rep(s_i)` exhaustively: predict `G_neut` splits over `K_neut` (`G_neut = K_neut : S_4`) while `G_all` is non-split over `K_all`.
  - **P2c (Action on `16` Tensor-Basis states and `240` roots):** `K_neut` decomposes the `16` Tensor-Basis states into `8` two-element `A_3`-doublet orbits (fixed `(pf, a_0, a_1)`) and `8` `2`-dim irreps (`<chi, chi> = 8`); `K_chg` mixes `(a_0, a_1)` in pairs to give `4` four-element orbits (fixed `(pf, a_0 ^ a_1)`) while splitting `C^{16}` into `8` `2`-dim Bell-basis irreps (`<chi, chi> = 8`); `K_all` gives `4` four-element orbits and `4` `4`-dim irreps (`<chi, chi> = 4`). On the `240` `E_8` roots, `hatT(r)` is fixed (`+1` under all `k in K`) iff `r mod 2 in K^\perp`, which selects a small mod-2 subset (4 `q=1` cosets for `K_neut`, NOT all `Q = 0` or `Z_GUT = 0` roots).

---

## Results (`computed`, `run 1543`, `39.921s`)

### Part 1: `hatT(r)`, `U_r`, `3D` `A_3`, and `8D` `E_8` Dirac dispersion (`shape, not a result`)
1. **`hatT(-r)` vs `hatT(r)` on all `240` roots and `U_r` on `12` `A_3` roots (`computed`):**
   - Every `hatT(r)` (`r in E_8`) satisfies `hatT(r)^T = -hatT(r)` and `hatT(r)^2 = -I_{16}`. Across all `240` roots, `128` (`64` `PF=+1`, `64` `PF=-1`) have `hatT(-r) = +hatT(r)` and `112` (`48` `PF=+1`, `64` `PF=-1`) have `hatT(-r) = -hatT(r)`.
   - `v_1..v_9` coset integers in `U_j = rho(v_j)(I + hatT(r_j))/sqrt(2)` are `[0, 2, 4, 0, 16, 0, 64, 0, 0]`: `U_8 = (I + hatT(alpha_8))/sqrt(2)`, `U_9 = (I + hatT(THETA))/sqrt(2) = (I + hatT(-THETA))/sqrt(2)`, while `v_7 = 64 = alpha_7` gives `U_7 = rho(alpha_7)(I + hatT(alpha_7))/sqrt(2) = -(I - hatT(alpha_7))/sqrt(2)`.
   - `<U_7, U_8, U_9>` in `G_E8` has exact order `384`. Conjugating `U_7, U_8, U_9^T` across all `12` roots of `A_3 = span(alpha_7, alpha_8, -THETA)` gives `U_r^4 = -I` (`U_r^2 = +-hatT(r)`) and `U_{-r} = +U_r` on all `6` pairs `{r, -r}` (because `s_r(r) = -r` conjugates `U_r` by itself).
2. **`3D` `A_3` Dirac & Wilson-Dirac dispersion (`computed`, `by hand`; `shape, not a result`):**
   - In the Tensor Basis, `i hatT(r)` for the `6` positive roots `A_3^+` maps to:
     - `alpha_7` (`fcc=(0,1,-1)`): `IIIZ` -> `-Z` on `V_+` and `-Z` on `V_-`
     - `alpha_8` (`fcc=(1,-1,0)`): `IIIY` -> `+Y` on `V_+` and `+Y` on `V_-`
     - `-THETA` (`fcc=(0,1,1)`): `ZIIZ` -> `+Z` on `V_+` and `-Z` on `V_-`
     - `alpha_7+alpha_8` (`fcc=(1,0,-1)`): `IIIX` -> `+X` on `V_+` and `+X` on `V_-`
     - `alpha_8-THETA` (`fcc=(1,0,1)`): `ZIIX` -> `-X` on `V_+` and `+X` on `V_-`
     - `alpha_7+alpha_8-THETA` (`fcc=(1,1,0)`): `ZIIY` -> `+Y` on `V_+` and `-Y` on `V_-`
   - Thus `D_{A3}(k)` commutes with `P_F` and splits into `I_4 tensor D_+^{(2)}(k)` on `V_+` (`4`-fold) and `I_4 tensor D_-^{(2)}(k)` on `V_-` (`4`-fold), with exact closed-form dispersion:
     - `f_+(k) = 4 (cos^2 k_x sin^2 k_z + sin^2 k_x cos^2 k_y + cos^2 k_y sin^2 k_z)`
     - `f_-(k) = 4 (sin^2 k_x cos^2 k_z + cos^2 k_x sin^2 k_y + sin^2 k_y cos^2 k_z)`
     - Verified against `16 x 16` eigenvalues to `2.2e-16`.
   - **`V_+` vs `V_-` chiral splitting:** At `Gamma=(0,0,0)`, `X=(pi,0,0)`, `L=(pi/2,pi/2,pi/2)`, `E_+ = E_- = 0` (`eps0 = 6, -2, 0`). At `W = (pi, pi/2, 0)`, **`E_+(W) = 0` (`V_+`-only Dirac node along nodal line `X -> W`!) while `E_-(W) = 2 sqrt(2)` (gapped)**. At `K = (3pi/4, 3pi/4, 0)`, `E_+ = 1`, `E_- = sqrt(5) = 2.236068`. On the `16 x 16 x 16` BZ grid, both `f_+(k)` and `f_-(k)` vanish at `176` grid points (shifted nodal lines).
   - **Conjugated `U_r` operator `H_{A3}^U(k)`:** Because `U_7` carries `rho(alpha_7)` and `hatT(-r) = +hatT(r)` on two `THETA` roots, `H_{A3}^U(k)` has `sgn_I = -1` on `b_1, b_1+b_2, b_1+b_2+b_3` and `sgn_T = -1` on `b_1, b_3, b_2+b_3, b_1+b_2+b_3`, giving `eps_U(Gamma) = 0` and symmetric bands `E_U+(k) = E_U-(k) = 2 sqrt(sin^2 k_x + sin^2 k_y + sin^2 k_z - sin^2 k_x sin^2 k_y - sin^2 k_y sin^2 k_z - sin^2 k_z sin^2 k_x)` (`2` at `W`, `sqrt(3)` at `K`).
3. **`8D` `E_8` (`240`-root) Dirac dispersion (`computed`; `shape, not a result`):**
   - `D_{gauge}(k)` (`56` positive roots, `r[5]` even) commutes with `P_F` on all `56` roots; `D_{matter}(k)` (`64` positive roots, `r[5]` odd) anticommutes with `P_F` on all `64` roots.
   - At generic `k_rand = (0.37, 0.71, 1.13, 0.29, 0.83, 0.59, 0.41, 0.97)`:
     - `D_{E8}(k_rand)^2`: `8` pairs of `2`-fold degenerate eigenvalues (`[8.6473, 16.2046, 26.4666, 36.1676, 65.3891, 76.3408, 117.7337, 152.2460]`).
     - `D_{gauge}(k_rand)^2`: `8` pairs of `2`-fold degenerate eigenvalues (`[0.2106, ..., 84.2479]`).
     - `D_{matter}(k_rand)^2`: **`4` quadruplets of `4`-fold degenerate eigenvalues** (`[6.4638, 10.7896, 37.8462, 80.6319]`, i.e., `2`-fold on `V_+` and `2`-fold on `V_-`). Checked at a second generic `k_2` (also `4`-fold) while `64` random coefficients give `8` distinct eigenvalues in `B^T B` (`Commutant_R({BTB(k)}) = {c I_8}`). Also `BTB_{sin}(k) - BTB_{cos}(k) = (-sum_{r in matter} cos(2 k.r)) * I_8` identically!
   - At `k = (pi/2)*w_6`: `D_{gauge} = 0` (`16`-fold `0`), and `D_{E8}^2 = D_{matter}^2 = 64 * I_{16}` (exact eigenvalues `-8` mult `8`, `+8` mult `8`). Across all `16` high-symmetry points `(pi/2)*w_i`, `(pi/2)*alpha_i`: `D_{matter}^2` is scalar (`32 * I_{16}` at `12` points, `64 * I_{16}` at `w_6`) at `13/16` points, splitting (`4`-fold) only at `w_2, w_5, alpha_6`.

### Part 2: Complete group anatomy of `<J(o)>` and `K` actions (`computed`, `by hand`)
1. **Group invariants of `G_all` (`24,576`), `G_neutral` (`1,536`), `G_charged` (`1,536`):**
   - `G_all` (`24,576 = 128 * 192`): `|Z(G_all)| = 4` (`{+-IIII, +-ZIII} = <-I, P_F>`), `|[G,G]| = 3,072`, `G/[G,G] = (Z/2)^3` (order `8`), solvable of derived length `4` (`24576 -> 3072 -> 1024 -> 16 -> 1`, quotients `(Z/2)^3, Z/3, (Z/2)^6, (Z/2)^4`), `<chi, chi>_{C16} = 2` (`V_+` and `V_-` are two inequivalent `8`-dim irreps: `<chi_+, chi_+> = <chi_-, chi_-> = 1`, `<chi_+, chi_-> = 0`).
   - `G_neutral` (`1,536 = 64 * 24`): `|Z(G_neutral)| = 8` (`{+-IIII, +-ZIII, +-IZII, +-ZZII} = <-I, Z_{PF}, Z_{D50}>`), `|[G,G]| = 192`, `G/[G,G] = (Z/2)^3` (order `8`), solvable of derived length `4` (`1536 -> 192 -> 64 -> 4 -> 1`, quotients `(Z/2)^3, Z/3, (Z/2)^4, (Z/2)^2`), `<chi, chi>_{C16} = 4` (`2 + 2` `4`-dim irreps on `V_+` and `V_-`).
   - `G_charged` (`1,536 = 64 * 24`): `|Z(G_charged)| = 8` (`{+-IIII, +-ZIII, +-IYYI, +-ZYYI} = <-I, Z_{PF}, Y_{D50} Y_{D51}>`), `|[G,G]| = 192`, `G/[G,G] = (Z/2)^3` (order `8`), solvable of derived length `4` (`1536 -> 192 -> 64 -> 4 -> 1`), `<chi, chi>_{C16} = 4` (`2 + 2` `4`-dim irreps on `V_+` and `V_-`).
2. **Non-splitting over `K`:** Exhaustive Coxeter-relation search over all involutions in `K * rep(s_i)` found **`0`** complements for `G_all` (`W(D_4)`), `G_neutral` (`S_4`), and `G_charged` (`S_4`). All three extensions are **non-split**.
3. **Action of `K` on the `16` Tensor-Basis states `|pf, a_0, a_1, b>`:**
   - `K_neutral` (`64`): `8` orbits of size `2` (fixed `(pf, a_0, a_1)`, ray stab `32`, vec stab `8`), `<chi, chi> = 8` (`8` `2`-dim irreps).
   - `K_charged` (`64`): `4` orbits of size `4` (fixed `(pf, a_0 ^ a_1)`, ray stab `16`, vec stab `4`), `<chi, chi> = 8` (`8` `2`-dim Bell-basis irreps).
   - `K_all` (`128`): `4` orbits of size `4` (fixed `(pf, a_0 ^ a_1)`, ray stab `32`, vec stab `8`), `<chi, chi> = 4` (`4` `4`-dim irreps).
4. **Action of `K` on the `240` `E_8` roots via conjugation of `hatT(r)`:**
   - `K_neutral` fixes `8` roots (all `P_F = +1`): **`+-A1, +-B1, +-A2, +-B2`**, the exact `4` orthogonal storey-5 mass-pairing roots of `tower/sixteen.py` (`Q in {-4/3, -2/3, 0, 2/3, 4/3}`, `Z_GUT in {-1/4, 0, 1/4}`, `Q0_fixed = 2/46`, `ZGUT0_fixed = 4/32`), and flips `232` roots across `29` sign characters (`28` of size `8`, `1` trivial of size `8`? Wait: `28 * 8 + 16 = 240`, so `1` character of size `16` and `28` of size `8`!).
   - `K_charged` fixes `8` roots (all `P_F = +1`): `+-A1, +-B1, +-(0,1,0,1,0,0,0,0), +-(0,0,0,1,1,0,0,0)` (`Q in {-2/3, -1/3, 0, 1/3, 2/3}`, `Q0_fixed = 2/46`, `ZGUT0_fixed = 2/32`).
   - `K_all` fixes `4` roots (all `P_F = +1`): `+-A1, +-B1` (`Q in {-2/3, 0, 2/3}`, `Q0_fixed = 2/46`, `ZGUT0_fixed = 2/32`).

---

## Failed predictions (reported plainly)
1. **P2b failed on `G_neutral`:** Predicted `G_neutral` splits over `K_neutral`; in fact ALL THREE groups (`G_all`, `G_neutral`, `G_charged`) have `0` Coxeter complements and are **non-split extensions**.
2. **P1b sub-prediction failed on conjugated `H_{A3}^U(k)`:** Predicted `H_{A3}(k) = sum cos(k.r) I + D_{A3}(k)` directly from the conjugated `U_r` in `G_E8`. In fact `U_7` carries `v_7 = alpha_7` (`-(I - hatT(alpha_7))/sqrt(2)`) and `hatT(-r) = +hatT(r)` on `-THETA` and `alpha_7+alpha_8-THETA`, so `H_{A3}^U(k)` has flipped signs yielding `eps_U(Gamma) = 0` and `E_U+(k) == E_U-(k)` (no chiral splitting in magnitude), whereas canonical `(I + hatT(r))/sqrt(2)` gives `eps0(k) I + D_{A3}(k)` with chiral splitting `E_+(W) = 0 != E_-(W) = 2 sqrt(2)`.
3. **P1a surprise on `hatT(-r)`:** `hatT(-r) != -hatT(r)` across `128` of the `240` roots (`hatT(-r) = +hatT(r)` on `128` roots, `-hatT(r)` on `112` roots), and `U_{-r} = +U_r` on all `6` pairs of `A_3`.

---

## Slips and limits
- **Slips fixed before final run:**
  1. Initial `run.py` hit `KeyError: 'block'` (`tower/standard_model.py` uses `'blk'` and `'g'`) and `TypeError` sorting mixed `int`/`str` keys from `fr(...)` (fixed with `str(fr(...))`).
  2. Initial `jacobi_sym_eigs` used `max_sweeps=60` doing `60` single Givens rotations rather than full convergence (`32 x 32` had `rem_off` nonzero, giving `+-7.70` instead of `+-8.0` at `(pi/2)*w_6`). Fixed to `max_rotations=10000` (`30000` for `32 x 32`) with `assert rem_off < 1e-9` and exact cross-check between `16 x 16` `D^2` and `32 x 32` `[[0, -M], [M, 0]]`.
- **Limits:** Exact pure Python 3.9 arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`) for all group theory, `2^{1+8}_+` conjugation, `A_3` Pauli decomposition, and integer `E_8` high-symmetry `D(k)^2` matrices; pure-Python Jacobi float diagonalization (`tol < 1e-9`) for numerical spectra at generic `k` and `charpoly` eigenvalues; the algebraic cause of `D_{matter}(k)^2`'s generic `4`-fold degeneracy (`Commutant_R({BTB(k)}) = {c I_8}` yet `2`-fold on `V_+` and `V_-` for `sin(k.r)`, `cos(k.r)`, and `k.r`) is observed and verified at multiple `k`, with full structural proof left open; one round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
