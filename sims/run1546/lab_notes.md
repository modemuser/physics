# Run 1546 Lab Notes: Kramers / Pauli Mechanism for `D_{matter}(k)^2` `4`-Fold Degeneracy and `3D` `A_3` Chiral Nodal Topology

Date: 28 Nov 2026
Clean crystal only (`tower/`, `sims/run1512`, `sims/run1519`, `sims/run1523`, `sims/run1526`, `sims/run1543`). Pure Python 3.9 stdlib only (`int`, `Fraction`, `math`, `cmath`, `collections`, `itertools`, `json`).

---

## Searched first (carried from coordinator)
1. `"Kramers Berry nodal line D_9 E_6 A_3 Pesin Poincare E38"` -> 0 records.
2. `"7704 W(E8) level 2 parity trace order 3 torus A_9 level 7"` -> 0 records.
(Prior crystal records built on: `CRY-301` / `run 1519`, `CRY-311` / `run 1526`, `CRY-319` / `Weil16.lean`, `CRY-332` / `run 1543`.)

---

## What is put in
1. **Clean crystal scaffolding (`tower/` and `run 1512` / `run 1519` / `run 1543`):**
   - `E_8` root system (`240` roots in simple-root coordinates), `hatT(r)` (`rho_B_q_root[r]` in `2^{1+8}_+ <= O(16)`), `c_PF`, and the exact `16 x 16` Tensor Basis `P` ordering states `|pf, a_0, a_1, b>` (`(P_F, D_{5,0}, D_{5,1}, A_3)`), with `P_F = ZIII`.
   - From `run 1543`, the `64` positive `P_F = -1` (`r[5]` odd) matter roots `matter^+` give `D_{matter}(k) = i sum_{r in matter^+} sin(k . r) hatT(r)`, which strictly anticommutes with `P_F`. In the `P_F = +-1` block basis `[[0, B(k)], [B(k)^dagger, 0]]`, `B(k)` is `8 x 8` (real `8 x 8` `M(k) = sum sin(k.r) M_r` in Basis B, or `B_{TB}(k)` in the Tensor Basis).
   - Canonical `3D` `A_3` subsystem `span(alpha_7, alpha_8, -THETA)` mapped isometrically to `3D` FCC lattice vectors, giving `D_{A3}(k)` splitting into `I_4 tensor D_+^{(2)}(k)` on `V_+` and `I_4 tensor D_-^{(2)}(k)` on `V_-`, with `d_+(k) = (-2 cos k_x sin k_z, 2 sin k_x cos k_y, 2 cos k_y sin k_z)` and `d_-(k) = (2 sin k_x cos k_z, -2 cos k_x sin k_y, -2 sin k_y cos k_z)`.
   - Mass-pairing roots `A1, B1, A2, B2` (`tower/sixteen.py`), scalar/Wilson-Dirac `cos(k.r)` terms, `P_F`, and matter roots for perturbation checks.

---

## Pre-run predictions (recorded before computing)
- **P1 (Mechanism of the `CRY-332` `D_{matter}(k)^2` `4`-fold degeneracy; `shape, not a result`):**
  - **P1a (Which weight functions `f(k . r)` preserve `2`-fold degeneracy of `B(k)^T B(k)`):** Testing `f(x) = sin(x)`, `cos(x)`, `x`, `x^3`, `exp(x)`, `sin(x) + 0.3 sin(2x)`, and random `c_r`: we predict `sin(x)`, `cos(x)`, and `x` yield `4` eigenvalues of multiplicity `2` each in `B(k)^T B(k)`, while `x^3` and `sin(x) + 0.3 sin(2x)` break the degeneracy to `8` distinct eigenvalues (testing `exp(x)` as well to distinguish `r_1 + r_2` vs `r_1 - r_2` cancellations!).
  - **P1b (`64`-Pauli expansion of `B(k)^T B(k)` in `(D_{5,0}, D_{5,1}, A_3)`):** Expanding `B_{TB}(k)^\dagger B_{TB}(k)` in the `64` `3`-qubit Paulis `(D_{5,0}, D_{5,1}, A_3)` will reveal that for `c_r = sin(k.r)` (and `cos(k.r)`, `k.r`), ALL Paulis outside a strict subalgebra (or subset) cancel identically via `E_8` root-pair identities `r_1 +- r_2 = r_3 +- r_4`, whereas random `c_r` populates all (or far more) of the `64` Paulis.
  - **P1c (`k`-dependent Kramers / skew-square / quaternionic structure):** Because `Commutant_R({B(k)^T B(k)}) = {c I_8}` (`run 1543`) and random `c_r` breaks the degeneracy, no fixed `k`-independent matrix `J` can make `J M_r` skew-symmetric for all `64` roots. Instead, the Pauli cancellation in `B(k)^T B(k)` will reveal the exact structural reason (such as a `k`-dependent antiunitary `T(k)` with `T(k)^2 = -I_8` commuting with `B(k)^T B(k)` or a Clifford/quaternion reduction of the surviving Paulis).

- **P2 (Topology of `3D` `A_3` chiral nodal lines and Nielsen-Ninomiya check; `shape, not a result`):**
  - **P2a (Exact zero locus of `f_+(k)` and `f_-(k)`):** In `[0, 2*pi)^3`, `f_+(k) = 0` consists of exactly `12` straight `1D` nodal lines (`4` along `k_y` at `(0 or pi, t, 0 or pi)`, `4` along `k_x` at `(t, pi/2 or 3pi/2, 0 or pi)`, `4` along `k_z` at `(pi/2 or 3pi/2, pi/2 or 3pi/2, t)`), intersecting at `16` crossing points (`8` `k_x`-`k_y` crossings and `8` `k_x`-`k_z` crossings), matching the `176` grid points of `run 1543` (`192 - 16 = 176`). `f_-(k) = 0` is the exact shift `d_-(k) = d_+(k - (pi/2, pi/2, pi/2))`. (Modulo `(pi, pi, pi)` in the primitive FCC Brillouin zone, these pair up to `6` straight nodal lines per chirality.)
  - **P2b (Berry phase of every nodal line):** Every one of the `12` nodal lines of `V_+` (and `12` of `V_-`), encircled by a small loop in the `2D` normal plane away from the `16` intersections, carries an exact Berry phase `gamma_B = +- pi (mod 2*pi)` (winding number `+-1` of `d_+(k)` in its normal plane, a `Z_2` topological nodal line, NOT `2*pi`).
  - **P2c (Perturbations and Nielsen-Ninomiya `CRY-108` shape check):** Adding `cos(k.r) I`, `M * P_F`, or `K_neutral`'s storey-5 `D_5` mass-pairing roots `A1, B1, A2, B2` shifts bands in energy without splitting `d_+(k)` into isolated Weyl points; by contrast, perturbing `d_+(k)` with a generic small `A_3` vector `delta = (delta_x, delta_y, delta_z)` (or `P_F`-breaking matter term; test both!) gaps or splits the nodal lines into isolated `0D` Weyl/Dirac points (or gaps completely), and summing the chiral charges `sign(det J)` over all Weyl points in the primitive FCC BZ (and `[0, 2*pi)^3`) gives exact total chirality `0` (Nielsen-Ninomiya).

---

## Results (`computed`, `by hand`; `run 1546`, `16.244s`)

### Part 1: Complete solution to the `CRY-332` (`run 1543`) `D_{matter}(k)^2` `4`-fold degeneracy mystery (`computed`, `by hand`; `shape, not a result`)
1. **No fixed `J`, `(U, V)`, or `3`-qubit Pauli subalgebra explains the degeneracy (`computed`):**
   - All `64` positive matter roots `matter^+` (`r[5]` odd, `height > 0`) lie in `64` distinct mod-2 cosets (`28` with `P_F`-qubit `X` and `36` with `Y` in Tensor Basis `(P_F, D_{5,0}, D_{5,1}, A_3)`), and `B(k)` itself populates all `64` `3`-qubit Paulis for every weight function tested.
   - Exact rational linear-algebra solves give `fixed_J_skew_dim = 0` (no nonzero `8 x 8` `J` makes `J M_r` skew-symmetric for all `64` roots), `fixed_UV_dim = 0` (no nonzero `(U, V)` satisfies `U M_r + M_r^T V = 0` for all `64` roots), `kramers_pauli_U_for_sin = []`, and `Commutant_R({M(k)^T M(k)}) = {c I_8}` (`dim = 1`).
2. **Weight-function sweep and `3`-qubit Pauli counts (`computed`):**
   - `sin(k.r)`: `mult = [2, 2, 2, 2]`, `27` Paulis (`III` + `26` Paulis), `MTM_sin_real_span_dim = 27`.
   - `cos(k.r)`: `mult = [2, 2, 2, 2]`, same `27` Paulis (and identical `26` non-identity Pauli coefficients to `sin(k.r)`!).
   - `k.r` (`linear`): `mult = [2, 2, 2, 2]`, same `27` Paulis.
   - **`exp(0.25 * k.r)`**: **`mult = [8]` (scalar `c(k) * I_8`), ONLY `1` Pauli (`III`)!**
   - `square` (`(k.r)^2`), `cube` (`(k.r)^3`), `sin(k.r) + 0.3 sin(2 k.r)`, and `random_64`: ALL give **`mult = [1, 1, 1, 1, 1, 1, 1, 1]`** (`8` distinct eigenvalues) and populate all **`36`** Paulis corresponding to `Sym_8(R)`!
   - A random linear combination of ONLY the `26` surviving `sin` Paulis ALSO gives `8` distinct eigenvalues `[1^8]` (`[-3.7348, ..., 4.4312]`), and the associative algebra generated by those `26` Paulis is all `64` `3`-qubit Paulis! Thus the `27`-vs-`36` Pauli reduction (`9` symmetric Paulis `{IY, XX, ZY} x {X, Y, Z}` cancelling in both `r + s` and `r - s`) is NOT by itself the cause of the `2`-fold degeneracy.
3. **The exact algebraic mechanism: `Z(z; k)^T Z(z; k) = alpha(z; k) I_8` (`O(8, C)` theorem) (`computed`, `by hand`):**
   - Grouping the `2016` unordered pairs `{r, s}` (`r < s` in `matter^+`) by root sum `w = r + s` yields `1041` distinct sums `w` (bucket sizes: `608` of size `1`, `240` of size `2`, `160` of size `4`, `30` of size `8`, `3` of size `16`). Across ALL `400` buckets with nonzero individual `M_r^T M_s + M_s^T M_r`, **every single bucket sums to exact integer zero** (`surviving_sum_terms_count = {}`):
     `sum_{r + s = w, r != s} (M_r^T M_s + M_s^T M_r) == 0` AND `sum_{r + s = w, r != s} (M_r M_s^T + M_s M_r^T) == 0`.
   - Consequently, for the exponential family `Z(z; k) = sum_{r in matter^+} e^{z (k . r)} M_r` (`z in C`), all `r != s` cross-terms vanish identically:
     `Z(z; k)^T Z(z; k) = alpha(z; k) I_8` and `Z(z; k) Z(z; k)^T = alpha(z; k) I_8`, where `alpha(z; k) = sum_{r in matter^+} e^{2 z (k . r)}`.
   - For real `z` (`exp` weight), this immediately explains `B^T B = alpha * I_8` (`mult = [8]`, `1` Pauli `III`).
   - For `z = i`, `Z(k) = C(k) + i S(k)` (where `C(k) = sum cos(k.r) M_r` and `S(k) = sum sin(k.r) M_r`) satisfies `Z(k)^T Z(k) = Z(k) Z(k)^T = alpha(k) I_8` (`ztz_err <= 5.7e-14`, `zzt_err <= 6.0e-14`). At generic `k` (`alpha(k) != 0`), normalizing `W(k) = alpha(k)^{-1/2} Z(k) = C'(k) + i S'(k)` puts **`W(k)` in the complex orthogonal group `O(8, C)`** (`W(k)^T W(k) = W(k) W(k)^T = I_8`):
     - Imaginary part of `W^T W = I_8`: `A(k) := C'(k)^T S'(k)` is **real `8 x 8` skew-symmetric** (`A(k)^T = -A(k)`, verified to `5.3e-15` at `k_1`, `2.1e-14` at `k_2`).
     - Real part of `W W^T = I_8`: `C'(k) C'(k)^T = I_8 + S'(k) S'(k)^T`.
     - Multiplying `A(k)^T A(k) = -A(k)^2` gives the exact matrix quadratic identity for `X(k) := S'(k)^T S'(k) >= 0`:
       **`X(k) + X(k)^2 = -A(k)^2`** (verified to `7.1e-14` at `k_1`, `4.5e-13` at `k_2`).
     - Because `A(k)` is real `8 x 8` skew-symmetric, `-A(k)^2` has `4` eigenvalues `mu_1^2, ..., mu_4^2` of multiplicity `2` each (`[0.2755, 1.7578, 32.7639, 158.2844]` at `k_1`); because `lambda -> lambda + lambda^2` is strictly monotone on `lambda >= 0`, `X(k)` has `4` eigenvalues `(-1 + sqrt(1 + 4 mu_j^2)) / 2` of multiplicity `2` each (matched to `2.7e-15` at `k_1`, `7.1e-15` at `k_2`).
     - Finally, `S(k)^T S(k) = |alpha(k)| (sin^2(phi(k)) I_8 + X(k))` (where `alpha(k) = |alpha(k)| e^{2 i phi(k)}` and the cross-term `S'^T C' + C'^T S' = A^T + A = 0` vanishes identically!), and `C(k)^T C(k) = |alpha(k)| (cos^2(phi(k)) I_8 + X(k))` (matched to `1.4e-14` at `k_1`, `2.8e-14` at `k_2`). Thus **every eigenvalue of `S(k)^T S(k)` and `C(k)^T C(k)` is guaranteed `2`-fold degenerate** (`4` quadruplets in `D_{matter}(k)^2`), with an explicit **`k`-dependent Kramers skew operator** `A(k) = C'(k)^T S'(k)` (or `K(k) = C(k)^T S(k) - (1/2) Im(alpha(k)) I_8`) that varies with `k`, reconciling `[2, 2, 2, 2]` degeneracy with `Commutant_R = {c I_8}`!
   - **Linear `t -> 0` limit (`k . r`):** `M_0 = sum_{r in matter^+} M_r` satisfies `M_0^T M_0 = M_0 M_0^T = 64 I_8` (`U_0 = M_0 / 8 in O(8)`, exact integer check), and `U_0^T M_{lin}(k) = c(k) I_8 + A_1(k)` where `c(k) = (1/8) sum_r (k.r)` (`54.08` at `k_1`) and `A_1(k)` is real skew-symmetric (`skew_err = 1.4e-14`), giving `M_{lin}^T M_{lin} = c(k)^2 I_8 - A_1(k)^2` (`err = 1.8e-12`).

### Part 2: `3D` `A_3` Chiral Nodal Topology & Nielsen-Ninomiya Check (`computed`, `by hand`; `shape, not a result`)
1. **Exact zero loci of `f_+(k)` and `f_-(k)` (`computed`, `by hand`):**
   - `f_+(k) = 0` in `[0, 2*pi)^3` consists of **exact `12` straight `1D` nodal lines** (`4` along `k_y` at `(0/pi, t, 0/pi)`, `4` along `k_x` at `(t, pi/2 or 3pi/2, 0/pi)`, `4` along `k_z` at `(pi/2 or 3pi/2, pi/2 or 3pi/2, t)`), intersecting at **`16` crossing points** (`8` `k_y`-`k_x` and `8` `k_x`-`k_z`). Verified exhaustively on the `32 x 32 x 32` grid (`368` zeros matching analytic union identically).
   - `d_-(k) = d_+(k - (pi/2, pi/2, pi/2))` identically (`max_err = 4.44e-16`), giving `12` shifted nodal lines (`368` zeros on `32^3`). Modulo `(pi, pi, pi)` in the true primitive FCC Brillouin zone `R^3 / (2*pi * BCC)`, this reduces to **`6` straight nodal lines and `8` crossings per chirality**.
2. **Exact Berry phase `gamma_B` of all `12 + 12` nodal lines (`computed`, `by hand`):**
   - Encircling every one of the `12` `V_+` lines and `12` `V_-` lines at `t = 0.37` and `t = 1.9` (`eps = 0.02` and cross-checked at `eps = 0.005`, `N = 200`) gives **`|gamma_B| = 3.14159265` (`+- pi mod 2*pi`)** and **`winding = +1`** in the `2D` normal plane on all `24` lines (`Z_2` topological nodal lines, NOT `2*pi`).
3. **Perturbations and Nielsen-Ninomiya check (`computed`, `by hand`; `shape, not a result`):**
   - **Storey-5 mass-pairing roots (`A1, B1, A2, B2`):** All four are orthogonal to `A_3` (`orthogonal_to_A3 = True`) and act as `I_2` on the `A_3` qubit in Tensor Basis (`A1 -> -i IZZI`, `B1 -> -i ZZZI`, `A2 -> +i IIZI`, `B2 -> +i ZIZI`), shifting `D_5` energy sectors without splitting `d_+(k)` into Weyl points.
   - **`A_3` constant shift `d_+(k) + delta = 0` (`4 dy_0^2 u^4 - 4 dz_0^2 u^2 + dx_0^2 dz_0^2 = 0`, `u = sin k_z`):**
     - For `delta = (0.17, 0.23, 0.31)` (`|dz_0| > |dy_0|`): **`0` Weyl points** (`grid32_min_gap = 0.184909`), **completely gapping** `D_+^{(2)}(k)` into a `3D` insulator phase.
     - For `delta = (0.17, 0.45, 0.23)` (`|dy_0| > max(|dx_0|, |dz_0|)`): the nodal-line web splits into **`8` isolated Weyl points in `[0, 2*pi)^3`** (`4` in the primitive FCC BZ), with exact Jacobian chiralities `detJ = +-0.72968766` (`chi = +-1`) matching the lower-band sphere Chern flux (`sphere_chern_lower_band = -chi` on all `4` tested points), summing to **`sum chi = 0`** in both `[0, 2*pi)^3` (`4` `+1` and `4` `-1`) and the primitive FCC BZ (`2` `+1` and `2` `-1`) (Nielsen-Ninomiya obeyed).
   - **`P_F`-breaking matter perturbations `D_{A3}(k) + m (i hatT(r_matter))` (`m = 0.25`):** Tested for representative matter roots with `A_3` Pauli factors `I` (`YZII`), `X` (`XIIX`), `Y` (`XIIY`), and `Z` (`XIIZ`). Every case gives the exact same seesaw spectrum: `0.25` at `Gamma, X, L` (where `E_+ = E_- = 0`) and `0.021927` (`(sqrt(8 + 4 m^2) - sqrt(8))/2`) at `W` (where `E_+ = 0, E_- = 2 sqrt(2)`), completely gapping all nodal lines (`grid8_min_gap = 0.021927`).

---

## Failed predictions (reported plainly)
1. **P1a surprise on `exp(0.25 * k.r)`:** Predicted `B^T B` degeneracy only for `sin`, `cos`, `linear`; in fact `exp(0.25 * k.r)` is **even more degenerate** (`mult = [8]`, exact scalar `c(k) * I_8`, `1` Pauli `III`), which immediately exposed the root-sum cancellation `sum_{r+s=w} (M_r^T M_s + M_s^T M_r) = 0` and the `O(8, C)` complex orthogonal theorem!
2. **P2c surprise on `delta = (0.17, 0.23, 0.31)`:** Predicted a generic small `delta` shift splits `d_+(k)` into Weyl points; in fact `delta = (0.17, 0.23, 0.31)` (`|dz_0| > |dy_0|`) yields **`0` Weyl points** (full `3D` gap `0.184909`), whereas `delta = (0.17, 0.45, 0.23)` (`|dy_0| > max(|dx_0|, |dz_0|)`) yields `8` Weyl points in `[0, 2*pi)^3` (`4` in primitive FCC BZ) with `sum chi = 0`. Also, single `P_F`-breaking matter roots `i hatT(r_matter)` gap all nodal lines completely (`min |E| = 0.021927` at `W`) rather than creating Weyl points.

---

## Slips and limits
- **Slips fixed before final run:**
  1. Missing import `build_basis_B_and_U1_to_8` in initial draft of `run.py`.
  2. Absolute threshold `1e-11` in `pauli3_expand_complex` failed on large-scale `(k.r)^3` entries (`~10^8`), fixed to relative threshold `1e-11 * max(1.0, max_entry)`.
  3. Initial `float_rank` hit `ValueError: max() arg is an empty sequence` when `r == m`, fixed with `if r >= m: break`.
  4. Initial `STS_eig_match_err` omitted the `sin^2(phi)` shift in `S(k)^T S(k) = |alpha(k)| (sin^2(phi) I_8 + X(k))` (`phi = (1/2) arg(alpha(k))`), fixed and verified to `2.8e-14`.
- **Limits:** Exact integer / `Q(sqrt(2), i)` / `Fraction` arithmetic for all `M_r`, `B_r`, `M_0^T M_0 = 64 I_8`, `fixed_J_skew_dim`, `fixed_UV_dim`, all `1041` root-sum buckets `w = r + s`, and `4q` Pauli decompositions; double-precision `float` / `complex` arithmetic (`1e-12` to `1e-15` verified) for `O(8, C)` spectrum checks, Berry loops, Weyl points, and sphere Chern fluxes; one round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
