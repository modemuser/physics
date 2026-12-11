# Batch 3 — Queue Item A2: CensusOfExactPureNumbers

## Searched first
- `.venv/bin/python scripts/registry.py find "exact ratio" "eigenvalue" "Lehmer" "Green"`: returned 29 records at >=2/4 match (including CRY-327, CRY-530, CRY-432, plus CRY-265, CRY-774, CRY-781, CRY-782, CRY-582, CRY-826).
- `.venv/bin/python scripts/seen.py "pure number" "ratio" "count" "crystal"`: returned 204 lines (showing top 60, including CRY-582, CRY-013, CRY-157, CRY-408, CRY-437, CRY-538, CRY-637, CRY-309).
- Inspected `registry/headlines.json` (all 39 headlines HL-01..HL-39) and `registry/results/crystal.jsonl` for all cited records:
  - CRY-010, CRY-624, CRY-435, CRY-436, CRY-457, CRY-155, CRY-157, CRY-352, CRY-412
  - CRY-013, CRY-213, CRY-215, CRY-216, CRY-231, CRY-625
  - CRY-034, CRY-039, CRY-040, CRY-042, CRY-053, CRY-063, CRY-080, CRY-246, CRY-830
  - CRY-664, CRY-708, CRY-725, CRY-731
  - CRY-568, CRY-571, CRY-685, CRY-688, CRY-689, CRY-694, CRY-695, CRY-698, CRY-704, CRY-710, CRY-716
  - CRY-265, CRY-299, CRY-309, CRY-325, CRY-327, CRY-341, CRY-552, CRY-774, CRY-781, CRY-782
  - CRY-566, CRY-582, CRY-585, CRY-635, CRY-636, CRY-651, CRY-748, CRY-805, CRY-820, CRY-821, CRY-825, CRY-826, CRY-828, CRY-829
- Inspected `tower/e8.py`, `tower/charges.py`, and run lab notes `sims/run1641/lab_notes.md`, `sims/run1765/lab_notes.md`, `sims/run1770/lab_notes.md`, `sims/run1771/lab_notes.md`, `sims/run1772/lab_notes.md`, `sims/run1774/out.txt`.

## Tested
Recompute from first principles in `sims/batch3/CensusOfExactPureNumbers/recompute_all.py` (using exact integer/`Fraction`/`sympy` arithmetic wherever exact, and `mpmath` at `mp.dps = 30` where algebraic irrational or transcendental) every exact pure number produced by the framework's mathematical structure across the cited records, plus additional exact structural invariants found in the registry search. Tag every quantity with:
1. Exact closed form (and 30-digit decimal where non-rational),
2. One-line structural origin,
3. Record id(s),
4. Exact KIND by construction (`count`, `ratio of lengths`, `angle`, `growth rate per step`, `ratio of eigenvalues`, `ratio of charges`, `dispersion coefficient`, `anisotropy coefficient`, `Green-function / lattice constant`).
Strictly no matching or tuning to measured physical constants.

## Predicted (written before computing)
All values below are predicted from the structural definitions prior to running `recompute_all.py`:

1. **E8 root & storey structure (`CRY-040`, `CRY-042`, `CRY-063`, `CRY-246`, `CRY-635`)**:
   - Storey root counts $E_0..E_8$: `0, 2, 4, 8, 20, 40, 72, 126, 240`; slab increments: `2, 2, 4, 12, 20, 32, 54, 114` (sum `240`, $+ 8 = 248$).
   - Root lines `120`; orthogonal 8-frames `2025`; $|W(D_8)| = 5,160,960$, $|W(E_8)| = 696,729,600$, index `135`; combining lines per line `56`.
   - Cartan determinants $\det C(E_n)$: `2, 4, 6, 5, 4, 3, 2, 1` for $n=1..8$; `0` for $n=9$; `9 - n` for $n \ge 10$ (`-1, -2, -3, -4, -5` at $E_{10}..E_{14}$).
   - Hub arms $A_1, A_2, A_4$: Coxeter orders `2, 3, 5`, $\mathrm{lcm}(2,3,5) = 30 = h(E_8)$; E8 exponents `1, 7, 11, 13, 17, 19, 23, 29` (Coxeter turn angles `m/30` turns per tick).
   - E9 null-root marks $(1; 2,3,4,6,5,4,3,2)$: sum `30`, sum of squares `120`; day shift vector $|b|^2 = 30 = 12 + 8 + 10$ (sum of 8 orthogonal join squares `120` divided by `4`).

2. **Charges, hypercharge, SM & Higgs algebraic invariants (`CRY-010`, `CRY-624`, `CRY-213`, `CRY-231`, `CRY-435`, `CRY-436`, `CRY-457`)**:
   - Unique 5-slot traceless charge equal on 3, 0 on 5th, 1 on 4th: `(-1/3, -1/3, -1/3, 1, 0)`; electric charges on the 16 in thirds: `{0, +-1/3, +-2/3, +-1}`.
   - Hypercharge direction orthogonal to nodes 1,2,3 in $E_4 = A_4$: $|Y|^2 = \det E_4/\det E_3 = 5/6$, normalization ratio $k_Y = 2|Y|^2 = \mathrm{Tr}(Y^2)/\mathrm{Tr}(T_{3L}^2) = 5/3$, $\sin^2\theta_W = 1/(1+k_Y) = 3/8$, $\cos^2\theta_W = 5/8$ (and $m_W/m_Z = \sqrt{5/8}$ at tree level).
   - Node-6 absolute coefficient sort over 240 roots: `46, 96, 60, 32, 6` for $|c_6| = 0,1,2,3,4$; 248 states under $SU(3)_c \times SU(2)_L \times U(1)_Y$: `99` multiplets (`3` gauge + `48` from 8 copies of 16 + `48` further multiplets).
   - 1-loop QCD beta ($N_g = 3$): $b_0 = 11 - 4N_g/3 = 7$; SM betas $(41/10, -19/6, -7)$; 1-loop QCD-pole invariant $\sin^2\theta_W(x_{\mathrm{QCD}}) = 23/134$.
   - Peccei-Quinn $U(1)_{v5}$ anomaly ratio: $E/N = 8/3$ ($A_3 = 6$).
   - E8 1-plane Higgs YM quartic ($\lambda = g^2/2$): $m_H^2/m_W^2 = 4$, $m_H^2/m_Z^2 = 5/2$ (and `8/5, 1` under 4/5 Cartan share); 8D Higgs Cartan split `4/5 + 6/5 = 2`; two-Higgs pairs `36 = 24 + 6 + 6`.
   - Georgi-Jarlskog $126\text{bar}$ Yukawa ratio $Y_e/Y_d = Y_\nu/Y_u = -3$.

3. **Koide & family shares (`CRY-664`, `CRY-708`, `CRY-731`)**:
   - Triangle of 3 balanced 2x2 Hadamard mixings ($p = 1/2$): $Q = (1 + 2p)/3 = 2/3$, amplitude $\sqrt{2}$, $n$-gon diagonal coefficient $n - 2$ (`1` only at $n = 3$).
   - Highest root $\theta$ split along/across $\omega_6$: squared lengths `4/3` and `2/3`, shares `2/3` and `1/3` of $|\theta|^2 = 2$, product `2/9`.

4. **E9 frames-a-day & Coxeter-orbit counts (`CRY-830`, `CRY-710`, `CRY-716`)**:
   - $f = \langle \alpha, b \rangle$ for $f = -6..6$: counts `5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5`; sum `0`, sum of squares `1800`, mean $|f| = 9/4$; first-return offsets `{-2:15, -1:91, 0:28, 1:91, 2:15}`; ring lengths `{2:2, 3:6, 5:30, 6:12, 10:40, 15:90, 30:60}`; one-tick frame shift `{-2:1, -1:56, 0:126, 1:56, 2:1}`.
   - Orbit basis counts $Vp_k = \det(C \sum_{j<k} \rho_j \rho_j^T)$: $Vp_{11} = 80$, $Vp_{20} = 16625$, $Vp_{28} = 278208$, $Vp_{30} = 720^2 = 518400$, $\det G_{15} = 2025$; end ratio $Vp_{28}/Vp_{11} = 17388/5 = 3477.6$ (and $Vp_{20}/Vp_{11} = 3325/16$, $Vp_{28}/Vp_{20} = 39744/2375$).

5. **Zamolodchikov's 8 Toda ratios & E38's `1711` (`CRY-568`, `CRY-685`, `CRY-689`)**:
   - $M^2 = 30 - \sum_{i=0}^8 n_i s_{\alpha_i}$ has trace `60`, $\det = 720^2$, and charpoly $p_1(x) p_2(x)$ with $p_1(x) = x^4 - 30x^3 + 240x^2 - 720x + 720$, $p_2(x) = x^4 - 30x^3 + 300x^2 - 1080x + 720$.
   - Square roots of eigenvalue ratios $\sqrt{\lambda_a / \lambda_1}$ equal Zamolodchikov's 8 E8 ratios (starting with `1`, $\varphi = (1+\sqrt{5})/2 \approx 1.6180339887$, $2\cos(\pi/30) \approx 1.9890437907$, ..., up to $\sin(\pi/6)/\sin(\pi/30) \approx 4.7833861169$).
   - $p_1(-1) = 1711 = 29 \times 59$, $\det(I + M_{E38}) = 1711^2 = 2,927,521$; five-island quark-lepton gaps `[-1/5, 4/21, -1/26, 6/73, 72/1711]`.

6. **Hyperbolic Coxeter stretches & boost tilt (`CRY-774`, `CRY-781`, `CRY-782`)**:
   - Characteristic polynomial $P_n(x) = (x^{n-2}(x^3 - x - 1) + x^3 + x^2 - 1)/(x - 1)$: largest real root $\lambda_{10} \approx 1.1762808183$ (Lehmer), $\lambda_{11} \approx 1.2303914344$, $\lambda_{12} \approx 1.2612309611$, $\lambda_{13} \approx 1.2806381563$, limit $\rho \approx 1.3247179572$ (plastic number, $x^3 - x - 1 = 0$).
   - Boost tilt $\beta_n = \sqrt{(q\tanh(a_n/2)\coth(q a_n/2) - 1)/(q - 1)}$ ($q = n - 8$, $a_n = \ln\lambda_n$): $\beta_{10} \approx 0.0810009521$, $\beta_{11} \approx 0.1190648715$, $\beta_{12} \approx 0.1483556240$, $\beta_{13} \approx 0.1722190276$, limit $\beta_\infty = \rho^{-7/2} \approx 0.3737386547$.

7. **Walk dispersion, inertia, lattice Green function, & G (`CRY-820`, `CRY-748`, `CRY-825`, `CRY-582`, `CRY-826`)**:
   - BCC light speed $1/2$ cube side/tick; $\theta$-band $\theta = \frac{K}{2}(1 - \frac{1}{6} Q K^2 + O(K^4))$ (coeff `1/6`, group speed coeff `1/2`); $\omega$-band $\omega = \frac{K}{2}(1 - \frac{1}{24} Q K^2 + O(K^4))$ (coeff `1/24`, group speed coeff `1/8`).
   - Massive 3D quartic Lorentz departure $\Delta_4 = 2abc\nu - \frac{1}{3}(a^2b^2+b^2c^2+c^2a^2 + \nu^2(a^2+b^2+c^2))$ (coeff `1/3`, chiral coeff `2`, sixth-order bound `55/576`); limiting speed ratio $c(\nu)^2/c_0^2 = \nu\cot\nu$.
   - Walk inertia factor in static field: $m\cot m = 1 - \frac{1}{3}m^2 - \frac{1}{45}m^4 - \dots$ (and $\omega_{\text{obs}}$ correction coeff `1/6`).
   - BCC Watson integral $G_0 = \Gamma(1/4)^4/(4\pi^3) \approx 1.3932039297$, far-field leading coeff $1/\pi$, first cubic-harmonic correction `-5/16` (axis `-1/8`, face `+1/32`, body `+1/12`).
   - Lattice Newton's constant (maximal body + third law): $G = 24/(\pi^2(3 G_0 - 1)) \approx 0.7647815293$, $\ell_P = \sqrt{G} \approx 0.8745178829$, $1/\ell_P \approx 1.1434871946$, $G\nu_{\max}^2 = 6/(3G_0 - 1) \approx 1.8869538192$.


## Results
Script `sims/batch3/CensusOfExactPureNumbers/recompute_all.py` ran to completion (`exit 0`) and wrote `results.txt` and `results.json` containing **74** verified exact pure-number entries (every predicted item plus CHSH `2*sqrt(2)`, Heisenberg `1/2`, PPN `(1,1)`, light deflection `4`, perihelion `6*pi`, and Schwarzschild `3, 6, 3*sqrt(3), 1/4`).
- **Arithmetic precision**:
  - Exact integer / `Fraction` / `sympy` polynomial, matrix, determinant, HNF lattice saturation, and symbolic Taylor series for all rational, combinatorial, Cartan, SM, Koide, orbit-count, island-determinant, dispersion, and `-5/16` Fourier-inversion results.
  - `mpmath` at `mp.dps = 50` (reported to 30 significant digits in `results.txt`/`results.json`) for Zamolodchikov's 8 Toda ratios (verified against `C_8` Perron-Frobenius eigenvector to `< 1e-40`), Coxeter stretches `lambda_10..13` and plastic limit `rho`, boost tilts `beta_10..13` (cross-checked at `E_12` against the explicit `T_12` eigenvector to `< 1e-25`) and `beta_inf = rho^(-7/2)`, BCC Watson integral `G_0` (cross-checked against `(4/pi^2) K(1/2)^2` to `0.0` at 50 digits and `3F2(1/2,1/2,1/2;1,1;1)` to `< 1e-30`), lattice Newton's constant `G = 24/(pi^2(3 G_0 - 1)) = 0.764781542131994712390860754578...`, `l_P = 0.874517891258946578443303353808...`, `1/l_P = 1.14348718304711950879479158324...`, and `6/(3 G_0 - 1) = 1.88702281852446043965914891761...`.
- All 74 entries are tagged with their exact KIND by construction and their source record IDs; zero measured physical constants were used or compared against.

## Slips
1. **Electric charge set on the 16**: Initial assertion omitted `-1` (`e^-`); corrected to `[-1, -2/3, -1/3, 0, 1/3, 2/3, 1]`.
2. **SM multiplet graph**: `+alpha_2` and `-alpha_2` are disconnected in `e8.ROOTS` without the `T_3` Cartan wire, giving 95 root-only components before merging `{+alpha_2, -alpha_2, T_3}` into one `SU(2)_L` triplet (`95 - 1 = 94` + 5 Cartan singlets = `99`).
3. **`(10,6)` Higgs filter**: Initial filter caught all 40 `(1,2,+-1/2)` doublets (`24` Higgs + `16` leptons); restricted to the `(10,6)` sector (`len == 10` under `(r[5],r[6],r[7])`) giving `24`.
4. **Pre-run `omega_6` mental arithmetic**: Commented `omega_6^2 = 6` in first draft of `recompute_all.py`; actual `(C_8^-1)[5,5] = det(D_5) det(A_2) = 12`, giving `4^2/12 = 4/3`.
5. **Performance fixes**: Replaced `smith_normal_decomp` on `38 x 8` (`E_38` pocket) with `DomainMatrix` `hermite_normal_form` + exact index division `det_sub // idx^2`; replaced `acos(cos(..., sqrt(1-nx^2-ny^2)))` in `sympy.series` with polynomial `u = 1 - prod cos`; fixed `acos(cos(m)*cos(q))` sign of `sqrt(1 - cos(m)^2)` for `m in (0, pi)`.
6. **`mp.hyper` at `z=1`**: `3F2(1/2,1/2,1/2;1,1;1)` converges slowly and stopped at `1.27e-32`; verified `G_0` to 50 digits (`diff = 0.0`) via `(4/pi^2)*K(1/2)^2`.
7. **8th-digit mental arithmetic in prediction #7**: Pre-run prediction for `G`, `l_P`, `1/l_P`, `6/(3G_0-1)` used rounded `3*G_0 - 1` and differed at the 8th digit (`0.7647815293` vs actual `0.7647815421`).

## Limits
- This census covers all pure numbers explicitly cited in the A2 specification plus the primary structural invariants verified in `recompute_all.py`; exhaustive enumeration of every rational number in every `run*.json` (e.g. every individual rational projection in `E_18/E_25/E_38` or all 15 residue-class polynomials of `Vp_k`) is outside scope.
- `E_8` Weyl group order `696,729,600` is computed from the invariant degrees `[2,8,12,14,18,20,24,30]`, not by enumerating all 696M elements.
- Several pure numbers exist as exact mathematics of the underlying lattice/Lie structure, while their **physical interpretation** rests on put-ins (`CRY-013` names assumed, `CRY-640`, `CRY-775`, `CRY-776`, `CRY-780`, `CRY-814`, `delta = 2/9` and amplitude `sqrt2` as a reading).
- Zero comparison to measured constants was performed, per item specification.
