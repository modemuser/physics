# WalkersByStorey (`J2`): Simplex Geometry, Storeys `d = 1..8`, `E16` Octonion Exploration, and Scattering Walks

## Searched first
- `.venv/bin/python scripts/registry.py find "CRY-532 null links simplex"` -> 0 hits (prefix `CRY-532` filtered out); `.venv/bin/python scripts/registry.py find "null links simplex"` -> 0 hits; `.venv/bin/python scripts/seen.py "null links simplex"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "reversal law"` -> 11 records (`CRY-064`, `CRY-611`, `CRY-613`, `CRY-614`, `CRY-617`, `CRY-621`, `CRY-636`, `CRY-673`, `CRY-680`, `CRY-692`, `CRY-697`).
- `.venv/bin/python scripts/seen.py "reversal law"` -> 13 lines including `sims/run1654/lab_notes.md`, `sims/run1657/lab_notes.md`, `sims/run1662/lab_notes.md`, `sims/run1691/lab_notes.md`, `sims/run1692/lab_notes.md`, `sims/run1693/lab_notes.md`.
- `.venv/bin/python scripts/registry.py show CRY-532 CRY-541 CRY-608 CRY-609 CRY-613 CRY-575` -> inspected all 6 records.
- `ls -la sims/batch4/ notes/batch4/` -> confirmed `sims/batch4/WalkersByStorey` and `notes/batch4/WalkersByStorey.md` did not exist.
- Read `the working rules`, `notes/batch4/QUEUE.md` (Part J background and J2, lines 161–200), `spine/two-walks.md`, `Physics/SpaceTime/CombinedTick.lean`, `Physics/SpaceTime/NullLinksAllStoreys.lean`, `notes/batch4/SpaceTimeNullLinks.md`, `notes/batch4/FrozenBands.md`, `sims/run1653/lab_notes.md`, `sims/run1654/lab_notes.md`.

## What is tested and why
Part J2 investigates across storeys `E_{9+d}` for `d = 1..8` (`q = d + 1` forward null links, `2(d + 1)` total links):
1. **Simplex geometry & axes (`d = 1..8`)**: explicit construction of the `d + 1` null links of `E_{9+d}` (Cartan matrix `cartanE(9+d)`, `E8^\perp` Gram `1 - J`), their regular `d`-simplex space parts `s_j = n_j - w/(d+1)`, and what "one unit per direction of space" means on the simplex (`d = 1`, `d = 3`, `d = 7` via balanced Walsh/Fano partitions, and obstruction for `d = 2, 4, 5, 6, 8`).
2. **(a) `d = 1` (`E10`, 4 links, complex)**: exact construction of `V_1*(k)`, reversal-law search over backward blocks, exact dispersion and eigenspaces, and comparison with the standard `1 + 1` Dirac / 1D split-step walk.
3. **(b) `d = 3` (`E12`, 8 links, quaternions)**: exact reproduction of `V*(k)` (annihilating polynomial, characteristic polynomial, bands, light cone `c = 1/2`) as a benchmark sanity check.
4. **(c) `d = 7` (`E16`, 16 links, octonions — EXPLORATION: leads, not results)**:
   - Construct the 7 real `8×8` left-multiplication matrices `L_a` (`a = 1..7`) and verify `L_a^2 = -1`, `L_a L_b = -L_b L_a` (`a != b`).
   - Build `A(k) = prod_{a=1}^7 F_a(k_a)` (`F_a = c_a - s_a L_a`) across factor orders and test backward blocks `B` (`A(-k)^T`, `A(-k)`, `A(k)^T`, `A(k)`, right multiplications `R_a`, `-L_a`, sign flips) for unitarity and the reversal law `S_{16} V(-k) S_{16} = V(k)^{-1}` (and `T1`, `INV`).
   - Compute characteristic / minimal / annihilating polynomials, band structure, small-`k` cone and spinor/Clifford content, and test explicitly whether the spectrum and `O(k^2)`, `O(k^3)` behaviour depend on factor order (non-associativity / associator).
5. **(d) `d = 2, 4, 5, 6, 8`**: prove/verify the exact obstruction to `d` pairwise anticommuting complex structures on `R^{d+1}`, and construct the pure scattering walk `W_d(p) = Rev D(p) S_{2(d+1)}` with `S_{2(d+1)} = (1/(d+1)) J_{2(d+1)} - I_{2(d+1)}`, computing its exact characteristic polynomial, bands, flat-band multiplicities `(d, d)`, and isotropic simplex speed.

## Predictions (written BEFORE running any code)
- **P1 (Simplex geometry & axes):**
  - For all `d = 1..8`, `E8^\perp` in `E_{9+d}` has `q = d + 1` forward null links `n_0..n_d` with Gram `1 - J` (`det = -d`), `w = sum n_j` with `w^2 = -d(d+1)`, and space parts `s_j = n_j - w/(d+1)` satisfying `s_j^2 = d/(d+1)`, `s_j . s_l = -1/(d+1)` (`j != l`), and `sum_j s_j (x) s_j = I_d` on `w^\perp cap E8^\perp`.
  - Balanced `(q/2, q/2)` splits give mutually orthogonal axis vectors `x_a = sum_j u_{a,j} s_j` (`x_a . x_b = q delta_{ab}`) for `d = 1` (`1` split), `d = 3` (`3` cube axes from `H_4`), and `d = 7` (`7` Fano/Walsh `(4, 4)` splits from `H_8` — mutually orthogonal and equal length `sqrt(8)` in the `1 - J` metric).
  - For `d in {2, 4, 6, 8}` (`q` odd) no balanced split exists; for `d = 5` (`q = 6`) `(3, 3)` splits exist (`10` pairs) but no two are orthogonal (`x_a . x_b in {+-2, +-6}`).
- **P2 (`d = 1`, `E10` walk):**
  - `V_1*(k) = Rev diag(F_1(k), F_1(k)) S_4` (`B(k) = A(-k)^T = F_1(k)`) is orthogonal and satisfies `S_4 V_1*(-k) S_4 = V_1*(k)^{-1}` (as well as T1 and INV since `d = 1` has one factor).
  - Exact characteristic polynomial: `(lambda - 1)(lambda + 1)(lambda^2 - 2 cos(k/2) lambda + 1)`: two frozen flat bands (`omega = 0, pi`) and two moving massless bands `omega = +-k/2` (speed `c = 1/2`, matching the massless `1 + 1` Weyl/Dirac walk inside the `Rev = -1` block; no mass gap).
- **P3 (`d = 3`, `E12` benchmark):**
  - Reproduces `V*(k)` exactly: characteristic polynomial `(lambda - 1)(lambda + 1)(lambda^2 - 2 C lambda + 1)(lambda^4 - 2 Pi lambda^2 + 1)`, annihilator `(V^2 - 1)(W - 2C)(W^2 - 2(1 + Pi)) = 0`, 2 frozen bands (`0, pi`), 6 moving bands (`+-omega, +-theta, +-(pi - theta)`), isotropic leading speed `c = 1/2`.
- **P4 (`d = 7`, `E16` octonions — EXPLORATION):**
  - Left multiplications `L_1..L_7` satisfy `L_a^2 = -I_8` and `L_a L_b = -L_b L_a` (`a != b`).
  - `S_{16} V(-k) S_{16} = V(k)^{-1}` holds if and only if `B(k) = A(-k)^T` (reverse order, same sign of `k`, left turns `L_a`); right turns `R_a` on `B` fail T2 (unless `A` also uses `R_a`).
  - **Order dependence:** Unlike `d = 3` (where all 6 orders give the same `V*` spectrum), `PSL(2, 7)` (order 168) is smaller than `S_7` (order 5040) and octonions are non-associative, so different orders `pi in S_7` will produce **different** spectra for `V_{16}*(k)` at higher order in `k` (e.g. `O(k^3)` or `O(k^4)`), splitting `S_7` into multiple spectral classes depending on how `pi` orders Fano vs non-Fano triples.
  - At `k = 0`, `V_{16}*(0) = Rev S_{16}` has `+1` (dim 9) and `-1` (dim 7); at generic `k`, we predict fewer flat bands (possibly 0 or 2) and linear dispersion near `k = 0` with speed `c = 1/2` (or split speeds depending on `A(k)`).
- **P5 (`d = 2, 4, 5, 6, 8` obstruction and scattering walk):**
  - Exact obstruction for `d in {2, 4, 5, 6, 8}` (odd `d+1` determinant parity; `d+1 = 6` commuting `P = L_1..L_5` complex structure on `C^3`).
  - Pure scattering walk `W_d(p) = Rev D(p) S_{2(d+1)}` has exact characteristic polynomial `(lambda - 1)^d (lambda + 1)^d (lambda^2 - 2 F_d(p) lambda + 1)` with `F_d(p) = (1/(d+1)) sum_{j=0}^d cos p_j`: `d` flat bands at `0`, `d` flat bands at `pi`, and `2` scalar moving bands with isotropic simplex speed `c_d = 1/sqrt(d + 1)`.

## Results (computed & verified)
Scripts and outputs in `sims/batch4/WalkersByStorey/`:
- [part1_simplex_axes.py](file://<local-path>) -> [simplex_results.json](file://<local-path>)
- [part2_d1_d3_walks.py](file://<local-path>) -> [d1_d3_results.json](file://<local-path>)
- [part3_d7_octonions.py](file://<local-path>) -> [d7_results.json](file://<local-path>)
- [part3b_d7_deep.py](file://<local-path>) -> [d7_deep_results.json](file://<local-path>)
- [part3c_verify_annihilator.py](file://<local-path>) -> [d7_annihilator_results.json](file://<local-path>)
- [part4_obstruction_scattering.py](file://<local-path>) -> [scattering_results.json](file://<local-path>)

### Predictions scored
- **P1 (Simplex geometry & axes): CONFIRMED.**
  - All `d = 1..8` verified symbolically: `det(1 - J) = -d`, `w^2 = -d(d+1)`, `s_j^2 = d/(d+1)`, `s_j . s_l = -1/(d+1)`, completeness `sum_j s_j (x) s_j = I_d`.
  - `d = 7` Walsh-Hadamard `(4,4)` splits `H_8[1..7]` give `axis_gram == 8 * I_7` (mutually orthogonal, equal squared length `8`, orthonormal unit axes `x_a / sqrt(8)`, `s_j = (1/8) sum_{a=1}^7 H_8[a, j] x_a`, `|s_j|^2 = 7/8`). Each `H_8[a, :]` is a `Z_2`-grading involutive automorphism of the octonions (`+1` on a quaternion subalgebra `{1, e_b, e_c, e_d}` and `-1` on its 4D complement), whereas `-L_a R_a` is a `(2, 6)` split (`+1` on `{1, e_a}` only).
  - `d in {2, 4, 6, 8}` have odd `q`, hence no balanced splits; `d = 5` (`q = 6`) has `10` `(3,3)` splits with pairwise inner product in `{-2, +2}` (`0` orthogonal pairs).
- **P2 (`d = 1`, `E10`): PARTLY CONFIRMED, ONE SUB-PREDICTION FAILED.**
  - Confirmed: `V_1*(k) = Rev diag(F_1(k), F_1(k)) S_4` obeys T2 (`S_4 V_1*(-k) S_4 = V_1*(k)^{-1}`), has exact characteristic polynomial `-(lam - 1)(lam + 1)(lam^2 - 2 cos(k/2) lam + 1)`: `2` flat bands (`0, pi`, mult 1 each) and `2` massless moving bands `omega = +-k/2` (speed `1/2`, `Rev = -1` block is literally `exp(i (k/2) sigma_y)`). Also verified that `W_1(k/2, -k/2)` has the identical characteristic polynomial.
  - **Failed sub-prediction:** P2 claimed `B = A(-k)^T = A(k)` would *also* satisfy T1 and INV. False: `F_1(k)^T = F_1(-k) != F_1(k)`, so `B = A(k)` satisfies **only** T2 (`T1=False, INV=False`), whereas `B = A(-k) = A(k)^T` satisfies T1 and INV (`T2=False`).
- **P3 (`d = 3`, `E12` benchmark): CONFIRMED.**
  - Exact annihilator `(V^2 - 1)(W - 2C)(W^2 - 2(1 + Pi)) = 0` verified symbolically (`0` matrix); characteristic polynomial `(lam - 1)(lam + 1)(lam^2 - 2C lam + 1)(lam^4 - 2 Pi lam^2 + 1)` verified to `2.22e-15`; all 6 moving bands isotropic at `c = 1/2`.
- **P4 (`d = 7`, `E16` octonions — EXPLORATION / LEAD): CONFIRMED ON REVERSAL & ORDER-DEPENDENCE; REFINED ON SCALAR PAIR & SPECTRUM.**
  - Confirmed: `L_a^2 = -I_8`, `L_a L_b = -L_b L_a` (`a != b`), `[L_a, R_b] != 0` on `42` of `49` pairs. T2 holds uniquely for `B(k) = A(-k)^T` (`1` of `128` sign choices on `B`; `R_a`, `-L_a`, `A(-k)`, `A(k)^T`, `A(k)` fail when `A` uses `L_a`; `BOTH_R_rev_T2` satisfies T2 with a different `cos(alpha)`).
  - **Major structural finding:** For ALL `5040` orders `pi in S_7` (and for `R_a` as well), `14` of the `16` eigenvalues are universal: `2` flat bands (`0, pi`, mult `1` each) and `3` copies of the quartet `(+-theta, +-(pi - theta))` with `cos(2 theta) = Pi = prod_{a=1}^7 cos k_a` (max error `8.88e-16` across all `5040` orders). ONLY the single pair `+-alpha_pi(k)` depends on factor order, given by `cos(alpha_pi) = (1/2) tr(V_pi*) = (1/2)(u_8^T A_pi(k) u_8 + u_8^T A_pi(-k) u_8) = prod c_a + sum_{4-subsets} sigma_pi (u_8^T L_a L_b L_c L_d u_8) (prod_{m notin 4} c_m) s_a s_b s_c s_d`, where `28` of `35` four-subsets have coefficient `+-1/2` and the `7` Fano-line complements vanish.
  - Consequently, `S_7` splits into **`2520` joint spectral classes of size `2`** (`{pi, pi[::-1]}`), NONE (`0/2517`) keep the `d=3` scalar pair `prod c_a`, `0/2517` are even in each `k_a` separately (because `s_a s_b s_c s_d` flips sign when one `k_a` flips), while `2517/2517` are even under `k -> -k`.
  - Matrix difference scales as `O(k^2)` and spectral difference scales as `O(k^3)` (ratio `8.00x` per halving of `eps`, matching `O(k^4)` order-dependence in `cos(alpha_pi)`).
  - Small-`k` (`O(k)`) content: all `14` moving bands have isotropic leading speed `c = 1/2`. At `k = 0`, the `+1` (`9`D) cluster splits as `1` flat + `8`D `Spin(7)` spinor (`n.G` eigenvalues `[-1/2 (x4), 0, +1/2 (x4)]`, Casimir `sum G_a^2 = 7/4`, Lie algebra `so(8)` dim `28`), and the `-1` (`7`D) cluster is the `7`D fundamental `SO(7)` vector (`n.G` eigenvalues `[-1/2 (x3), 0, +1/2 (x3)]`, Casimir `3/2`, Lie algebra `so(7)` dim `21`), with `1` longitudinal flat state at `pi` and `6` transverse moving states.
- **P5 (`d = 2, 4, 5, 6, 8` obstruction and scattering walk): CONFIRMED.**
  - Exact Radon-Hurwitz obstructions verified; exact symbolic characteristic polynomials `(lam - 1)^d (lam + 1)^d (lam^2 - 2 F_d(p) lam + 1)` proved via `DomainMatrix` for `d = 1..8`; isotropic simplex speed `c_d = 1/sqrt(d + 1)` verified to `< 6e-11`.

## Slips, bugs fixed during development, and limits
- **Slip 1 (Octonion Fano line orientations):** First draft of `part3_d7_octonions.py` used three mis-oriented Fano triples `(1,6,7), (2,7,5), (3,5,6)` instead of the Cayley-Dickson orientation `(1,7,6), (2,5,7), (3,6,5)`, failing `L_a L_b = -L_b L_a` on initialization. Fixed against direct Cayley-Dickson multiplication before any `d=7` runs completed.
- **Slip 2 (`dB/dk` sign at `k=0` in `part3_d7_octonions.py`):** First run set `dM[8:, 8:] = +0.5 * L[a]` instead of `-0.5 * L[a]` (forgetting `F_a(-k)^T = F_a(k)` has the same `-0.5 * L_a` derivative as `A(k)`), causing `G` at `k=0` to miss the `6+6` moving bands (`dim so(7) = 0` instead of `21`). Caught immediately by cross-checking `n.G` eigenvalues against `small_k_speeds` and corrected.
- **Slip 3 (`part2_d1_d3_walks.py` nullspace & `part3b` `sort_complex`):** SymPy's `(V - I).nullspace()` over `Q(c, s)` without substituting `c^2 + s^2 = 1` returned 0 for `d=1` flat bands; fixed by testing `c^2 + s^2 = 1` numerically and checking `V_walsh`. In `part3b_d7_deep.py`, `np.sort_complex` swapped conjugate pairs separated by `1e-16` in real part; fixed by comparing sorted eigenangles `np.angle`.
- **Limits:**
  - `d = 7` (`E16`) is an **exploration / lead**, not a result on the map.
  - `d = 7` characteristic and annihilating polynomials were verified across all `5040` orders numerically (`<= 2.4e-15`) rather than by symbolic `16×16` determinant expansion in 7 variables.
  - No Lean files, `lake`, `git`, or `LOG.md` were touched.
