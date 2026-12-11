# Batch 3 B3: MixingFromTheJoiningWeights

## Searched first
Two searches run before any script:
1. `.venv/bin/python scripts/registry.py find mixing joining massPair circulant` (9 records >= 2/4: `MAT-094`, `CRY-647`, `CRY-824`, `CRY-827`, etc.) and `.venv/bin/python scripts/seen.py mixing CKM PMNS joining` (17 lines: `MAP.md`, `notes/KNOT-WAVE-3/4/6/7-RESULTS.md`, `notes/strategy-ledger-2026-12-01.md`, `CRY-403`, `sims/run1593`, `sims/run1594`, `sims/run1598`, `sims/run1745`).
2. `.venv/bin/python scripts/registry.py find copy matrix root e_4` (211 records >= 2/4: `CRY-252`, `CRY-275`, `CRY-654`..`CRY-725`) and `.venv/bin/python scripts/seen.py copy family triangle koide` (`CRY-661`, `CRY-664`, `CRY-725`, `sims/run1701`, `sims/run1713`, `sims/run1745`).

Read in full:
- Registry records `CRY-824`, `CRY-827`, `CRY-661`, `CRY-664`, `CRY-725`, `CRY-644`.
- Lean file `Physics/Matter/MassKeepsCharge.lean`.
- Tower modules `tower/e8.py`, `tower/sixteen.py`, `tower/standard_model.py`, `tower/wires.py`.
- Note `notes/two-ninths-dossier.md` (especially Section 7, Constraints 1–3).
- Run logs and scripts `sims/run1773/lab_notes.md`, `sims/run1773/sixlib.py`, `sims/run1773/c.py`, `sims/run1773/d.py`, `sims/run1685/run.py`, `sims/run1745/tD.py`, `sims/run1670/lib70.py`, `sims/run1670/b.py`, `sims/run1670/c.py`.

What is already established in those records:
- `CRY-827` (Lean): `massPair` is the unique colour-opposite, Q-keeping, hand-flipping pairing on the `16`. It flips slots `0..3` and keeps slot `4`, so `x(v) + x(massPair v) = 2 x_4(v) e_4 = +-e_4`.
- `CRY-824` (run 1773): Inside one `16`, `v + massPair(v)` is never a root. Across copies of the `16` (`LAB = [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]`), the 12 neutral colourless `(10,6)` roots (`x = +-e_4`) join each member in one copy to its conjugate partner in each of the 3 other copies: one sign (`x = +e_4` for `e_1 + e_2` or `-e_4`, to be fixed by exact convention check) for `(u, nu)` and the opposite sign for `(d, e)`. There are also 12 neutral colourless `SU(4)` room roots (`ones` in `A_3`) that carry each copy onto another preserving every `D_5` weight and member.
- `CRY-661`: `d` and `e` use the same joining roots and copy matrix, and `u` and `nu` likewise. On the family triangle (copies 1..3 cycled by `P = s_7 s_8`), the Koide circulant is `M(delta) = I + (u P + conj(u) P^-1)/sqrt(2)` (`u = exp(i delta)`, `delta = 2/9` and `A = sqrt(2)` taken as a stated reading). Copy 4 `(-3,-2,-1)` is copy 3 displaced by one link via the affine reflection `s_{n1 - theta}` (with E8 difference `theta`).
- `CRY-725` and `two-ninths-dossier.md` (Constraint 3): Two circulants in the same cycle `P` commute, so their mixing matrix is the identity. A non-circulant rest of 1.9% norm squared gives ~5% off-diagonal overlaps. Colour triangle (`A_2` on nodes 1, 3) as a second flux is marked "not tried".

## Tested
We will compute exactly over E8's 240 roots (using exact integer/rational Cartan form via `sympy` / `fractions`, and `mpmath` at `dps = 30` for transcendental angles/unitaries):
- **(a) Exact copy & joining-root matrices (`3 x 3` and `4 x 4`):**
  1. Enumerate the 240 E8 roots, `M+` (`4 x 16 = 64`), `M-` (`-M+`), `massPair` on all 4 copies, the 12 neutral colourless `(10,6)` roots (`x = +-e_4`), and the 12 `SU(4)` room carrier roots (`A_3`).
  2. Construct the exact `3 x 3` (copies 1..3) and `4 x 4` (copies 1..4) matrices for up-type `(u, nu)` and down-type `(d, e)` using:
     (i) the raw E8 inner product `<e_1(a), e_2(b)>` between member `m` in copy `a` and its `massPair` mate `m'` in copy `b`, and `<e_1(a), -e_2(b)>` (`M+ -> M-`);
     (ii) the root-incidence adjacency matrix `A_{ab} = 1` iff a neutral colourless joining root connects copy `a` to copy `b`;
     (iii) the Gram matrix of the joining roots themselves `<h_s(a,b), h_s(c,d)>` (6x6 for 4 copies, 3x3 for 3 copies, and copy-summed / trace contractions `G^{(s)}_{ab} = sum_{c != a,b} ...` or `M^{(s)}_{ac} = sum_b <h_s(a,b), h_s(b,c)>` where defined);
     (iv) the exact Frenkel-Kac signed copy matrices `S_{ab} = eps(e_1(a), e_2(b))` for each member pair `(u_L, u^c)`, `(d_L, d^c)`, `(e_L, e^c)`, `(nu_L, nu^c)` (and also testing all `2^11` gauge sign patterns of the 12 neutral `(10,6)` roots);
     (v) the `4 x 4` `A_3` room-carrier inner products `<r_{a->b}, r_{c->d}>`.
  3. Determine whether up-type and down-type matrices are identical, transposes, or different in each construction.
- **(b) Eigenbases and mixing unitaries (`V_CKM`, `U_PMNS`):**
  1. Compute the exact eigenbases and `V_CKM = U_u^dagger U_d`, `U_PMNS = U_e^dagger U_nu` for:
     - the raw E8 copy matrices from (a) (`3 x 3` and `4 x 4`, both unsigned and Frenkel-Kac signed);
     - the Koide circulant `M(delta) = I + (exp(i delta) P + exp(-i delta) P^-1)/sqrt(2)` on copies 1..3 (with `delta_l = 2/9`, and also testing fitted `delta_u, delta_d, delta_nu` or `delta_1 != delta_2`);
     - the cross-regime case where one sector is copy-diagonal (e.g. `I_3` or copy-4-coupled diagonal) and the other is `P`-circulant.
  2. Classify every resulting mixing matrix (identity, permutation, flat/democratic `|U_{ij}|^2 = 1/3`, tri-bimaximal, or definite non-trivial angles).
- **(c) Smallest E8 perturbation for non-trivial mixing:**
  1. **Fourth copy (`4 x 4` / `3+1`):** Test (i) exact E8 `4 x 4` signed conference matrix `S0` (and node-6 / copy-4 decoupling); (ii) the affine copy-3 <-> copy-4 reflection `s_{n1 - theta}` (`CRY-661`), which singles out copy 3 (`e_3 = (0,0,1)^T`) and yields a rank-1 / diagonal copy-3 perturbation `eps |3><3|` (Dirac or seesaw); (iii) exact node-4 vs node-6 asymmetry (Cartan/root projections onto `node 4` vs `node 6` across copies 1..4). Compute exact mixing angles (Cabibbo `theta_12`, `theta_23`, `theta_13`, Jarlskog `J`) as a function of perturbation strength `eps`, and find the minimal `eps` needed to match remembered CKM/PMNS targets.
  2. **Colour triangle (`A_2` on nodes 1, 3) as a second flux (dossier Constraint 2 & 3):** Test whether the colour Coxeter element `P_col = s_1 s_3` (order 3 on `3, 3bar`, trivial on `1`) or colour-triangle circulant `M_col` produces family mixing when (i) acting purely in colour space (tensor factor), (ii) shifting `(delta, A)` of quarks as a `P_fam`-circulant, or (iii) coupled to `P_fam` via E8's leptoquark / colour-triplet `(10, 6)` roots (`B_T`, 36/48 roots) or a `Z_3`-breaking off-diagonal colour-family flux. State exact counts `k` of candidate operators tested and what remains free vs fixed.

## Predicted (written before computing)
1. **Part (a) — Structure of the joining matrices:**
   - Because `D_5` (nodes 1..5) and `A_3` (`{-theta, node 8, node 7}`) are mutually orthogonal sublattices of `E_8`, any `(10, 6)` joining root decomposes orthogonally as `h = v_{D5} + v_{A3}` (`|v_{D5}|^2 = |v_{A3}|^2 = 1`).
   - Up-type (`u, nu`) and down-type (`d, e`) differ ONLY in the sign of `v_{D5} = +-e_4`, and share the exact same `v_{A3}` for every copy pair `(a, b)`.
   - Therefore, all E8 inner-product matrices built purely within one sector (`<e_1(a), e_2(b)> = -(J - I)`, adjacency `J - I`, and intra-sector joining-root Gram matrices) will be **IDENTICAL** (`M_up = M_down`, `M_e = M_nu`), symmetric, and identical across quarks and leptons (`d = e`, `u = nu`).
   - For the Frenkel-Kac signed `4 x 4` copy matrices `S_m(a, b) = eps(e_1(a), e_2(b))`: on copies `1..3`, every root has `v_5 = 1` and copy differences live solely on nodes `7, 8` (which are orthogonal to `D_5`), so `S_up` and `S_down` on copies `1..3` will agree up to an overall sign (or transpose/conjugate sign pattern); on `4 x 4` (including copy 4, where `theta` shifts `v_0..v_5`), `S_up` and `S_down` may differ at most by signs on copy 4, while remaining orthogonal (`S S^T = 3 I_4`, as `CRY-644` found `S_0 S_0^T = 3 I_{64}`).
2. **Part (b) — Mixing unitaries:**
   - Because `M_up = M_down` (for raw E8 copy matrices) and `[M(delta_1), M(delta_2)] = 0` (for any two Koide circulants in the same cycle `P`), BOTH `V_CKM` and `U_PMNS` will be **the identity `I_3`** (up to permutation of eigenmodes if eigenvalues reorder for different `delta`). Neither CKM angles nor PMNS angles emerge from the joining-root copy matrices or the Koide circulant alone (`DIFFERENT` — definite wrong answer: identity).
   - If one lepton sector (e.g. `e`) is diagonalized by `P`-Fourier modes and the other (`nu`) were forced copy-diagonal, `|U_PMNS|^2` would be the flat democratic matrix `(1/3) J_3` (not TBM, which has `0, 2/3, 1/6, 1/2`), but E8's own `J_3 - I_3` and `M(delta)` both give the Fourier basis (or degenerate subspace), NOT copy-diagonal.
3. **Part (c) — Smallest perturbation & E8 sources:**
   - **Fourth copy:** Any `P`-symmetric coupling to copy 4 (`v proportional to (1,1,1)^T`) preserves `[M_eff, P] = 0` and still gives `V = I_3`. The smallest non-trivial E8 symmetry-breaker is the affine link-step reflection `s_{n1 - theta}` (`CRY-661`), which singles out copy 3 (`|3><3|`). Adding `eps |3><3|` to `M(2/9)` will generate Cabibbo-sized mixing (`|V_{us}| ~ 0.225`) only when `eps` is comparable to the lightest-pair gap `sigma_1 - sigma_0` (`eps ~ 0.1` to `0.2`), and large PMNS-like mixing (`|U_{e2}|^2 ~ 0.30`) requires `eps` of order `O(1)` (`sigma_2 - sigma_1`), i.e., NOT a tiny perturbation unless the neutrino sector has a degenerate/flat baseline or seesaw hierarchy. Also, any `eps` magnitude is NOT fixed by E8 alone (`OUT OF REACH` for exact angles without a vacuum/scale rule).
   - **Colour triangle (`A_2` on nodes 1, 3):** Because `A_2` commutes with `A_3` (and acts trivially on colour singlets), a pure colour-triangle flux `I_fam (x) M_col` cannot mix generations (`V_CKM = I_3`), and shifting `(delta, A)` uniformly across copies also leaves `V_CKM = I_3`. Non-trivial CKM from the colour triangle requires coupling `A_2` (nodes 1, 3) to `A_3` (nodes 7, 8) (e.g. via the `36` colour-triplet `(10, 6)` roots `B_T` or a colour-dependent copy-breaking operator), which breaks `P`-symmetry in the quark sector while leaving leptons untouched.

## Results
Scripts: `sims/batch3/MixingFromTheJoiningWeights/e8_exact.py` (exact integer/rational E8 root arithmetic, `fractions.Fraction` / `sympy`), `sims/batch3/MixingFromTheJoiningWeights/run_mixing.py` (`sympy` + `mpmath` at `mp.dps = 30`). Outputs saved to `results.txt` and `results.json`.

### Part (a): Exact copy & joining-root matrices (`3 x 3` and `4 x 4`)
- **Four copies & `massPair`:** `M+` (`64` roots) splits into 4 copies of `16` at `(v[5], v[6], v[7])` = `(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)`. `P = s_7 s_8` cycles copies `1 -> 2 -> 3 -> 1` and fixes copy `4`. `massPair` (product of 4 orthogonal `D_5` mirrors in storey 5) flips `x_0..x_3` and keeps `x_4` on all `64` roots of `M+`, giving joining weight `x_D5(v) + x_D5(massPair v) = -e_4` for `(u, nu)` and `+e_4` for `(d, e)`.
- **12 neutral colourless `(10,6)` roots & 12 `SU(4)` room roots:**
  - The `12` `SU(4)` room roots (`A_3`, zero `D_5` weight) carry copy `a -> b` (`a != b`) preserving every `D_5` weight and member identically (completely blind to `+-e_4` and sector).
  - The `12` neutral colourless `(10,6)` roots split into `6` with `x_D5 = -e_4` (`(T_3, Y) = (+1/2, -1/2)`, linking `u_L <-> u^c` and `nu_L <-> nu^c` across the 6 unordered copy pairs) and `6` with `x_D5 = +e_4` (`(T_3, Y) = (-1/2, +1/2)`, linking `d_L <-> d^c` and `e_L <-> e^c`).
- **Relation between up-type and down-type copy matrices:**
  - **Raw E8 inner products & counts:** Identical across all 4 sectors `(u, d, nu, e)` and all 3 quark colours:
    - `<e_1(a), e_2(b)> = -(J_n - I_n)` (`M+ x M+`); `<e_1(a), -e_2(b)> = +(J_n - I_n)` (`M+ -> M-`); incidence `B = J_n - I_n` (`n = 3, 4`).
    - Intra-sector joining-root Gram `<h_u(a,b), h_u(c,d)> == <h_d(a,b), h_d(c,d)>` (`2 I_6 + ...`, `3x3` = `I_3 + J_3`); cross-sector `<h_u, h_d>` subtracts `2 J`; contracted `C_4 = 4 I_4 + 2 J_4`, `C_3 = 3 I_3 + J_3`; `A_3` copy-weight Gram `<t_a, t_b> = I_4 - (1/4) J_4`.
  - **Frenkel-Kac signed `S_m(a, b) = eps(e_1(a), e_2(b))`:** `S_nu == S_u` and `S_e == S_d` identically. However, `S_u` vs `S_d` is **cocycle- and colour-gauge-dependent**:
    - In Bourbaki `1..8` (and reversed `8..1`): `S_u3 = -S_d3` (negative on `3x3`), `S_u4 = S_d4^T` (transpose on `4x4`, `S_u4^T S_d4 / 3` is a non-diagonal signed orthogonal matrix).
    - In random simple-root order `[3,0,6,1,7,2,5,4]`: `S_u3 = S_d3` (equal on `3x3`) and `S_u4 != +-S_d4, +-S_d4^T` (different on `4x4`).
    - Across the 3 quark colours, `S_u4` and `S_d4` flip vertex signs (`cols_same = False`).
    - Over all `2^5 = 32` relative sign patterns of one sector's 6 joining roots, `M_3 M_3^T` ALWAYS has spectrum `(0, 3, 3)`, and `M_4 M_4^T` has only two spectra: `(3^4)` (8 patterns) and `((3 - 2 sqrt(2))^2, (3 + 2 sqrt(2))^2)` (24 patterns).

### Part (b): Exact eigenbases and mixing unitaries (`V_CKM`, `U_PMNS`)
- **Raw unsigned `J_n - I_n`:** `M_u = M_d = M_e = M_nu`, so `V_CKM = I_3` (`I_4`) and `U_PMNS = I_3` (`I_4`) in a common eigenbasis (with `O(2)`/`O(3)` degeneracy in the `-1` eigenspace).
- **Raw Frenkel-Kac `S_m` (Bourbaki `1..8`, gauge `+1`):** On `4x4`, `S_m S_m^T = 3 I_4` (completely degenerate singular values `sqrt(3)`, `O(4)` left-basis ambiguity). On `3x3`, `S_u3 S_u3^T = S_d3 S_d3^T` with eigenvalues `(0, 3, 3)` and `|U_{u3}^T U_{d3}|^2 = I_3`.
- **Koide circulant `M(delta)` on copies `1..3`:**
  - Exact eigenbasis is the Fourier matrix `F_{jk} = omega^{jk}/sqrt(3)` (`max |off-diag(F^H M F)| = 5.75e-31`).
  - Both sectors at `delta = 2/9, A = sqrt(2)`: `[M_1, M_2] = 0`, `|V|^2 = I_3`.
  - Dossier quark fit `(0.0745, sqrt(3.09))` vs `(0.110, sqrt(2.39))`: `[M_u, M_d] = 0`, `|V_CKM|^2 = I_3`.
  - Dossier lepton fit `(2/9, sqrt(2))` vs `(0.4783, sqrt(2))`: `[M_e, M_nu] = 0`, `|U_PMNS|^2 = I_3`.
  - Cross-regime (`P`-circulant vs copy-diagonal): `|U|^2 = (1/3) J_3` (flat democratic, NOT tri-bimaximal).

### Part (c): Smallest E8 perturbations (`k = 15` explicit candidates tested)
- **Node-4 vs Node-6 asymmetry:** Copies `1, 2, 3` have identical `v[3] in [0,1,2,3]` and `v[5] = 1`; asymmetry exists ONLY between `{1,2,3}` and copy `4` (`v[3] in [-6..-3]`, `v[5] = -3`).
- **Copy-4 mechanisms:**
  - `C1` (`P`-symmetric copy-4 vector `v = (1,1,1)^T/sqrt(3)`): `[v v^T, M_0] = 0`, `V = I_3` (no mixing).
  - `C2a..C2e` (affine copy-3 <-> copy-4 displacement `s_{n1 - theta}` -> `eps |3><3|`): because `|F_{3k}| = 1/sqrt(3)` flatly across all 3 Fourier modes, `|U_0^H |3><3| U_0|_{ij} = 1/3` identically. Reaching remembered `|V_{us}| = 0.225` requires `eps = +0.4322` (`17.6%` norm) or `-0.3700` (`15.1%`) on `M(2/9)`, `eps = 0.2491` (`4.4%` norm) on `M(2/9)^2`, `eps = 0.1858` for opposite `+-eps` on `u/d`, or `eps = 0.0887` on dossier quark circulants. In ALL cases `|V_{ub}|` (`0.0149` to `0.0658`) is **4x–18x larger** than remembered `0.0037`, and `J = 0` identically unless different copies are perturbed in `u` and `d` (`C2f`: `E_1(+0.20)` vs `E_3(-0.35)` gives `J = 3.87e-4`).
  - `C3` (`4x4` Dirac `M_4(+) + eps S_m4` with `M_44 = 10`): gives mixing already at `eps = 0.1` (`|V_{13}| = 0.094`), but is cocycle- and colour-gauge-dependent and leaves `(eps, M_44)` free.
- **Colour triangle (`A_2` on nodes 1, 3):**
  - `C4` (`I_fam (x) M_col`) and `C5` (uniform shift of `(delta, A)`): commute with `P_fam` -> `V_CKM = I_3`.
  - `C6`: Proved exact `6 x 6 = 36` Cartesian factorization `coltrip_36 = (6 of D_5) x (6 of A_3)`. Two-step operators `B_T B_T^T = 3 I_4 + 6 J_4` and `S_T S_T^T = 9 I_4` commute with `P_fam` and are identical on `u_L, d_L, e_L, nu_L`.
  - `C7a, C7b` (breaking one triangle edge `H_12`): `|V_{us}| = 0.225` at `eps = 0.1527` (`10.8%` norm) / `0.3203` (`13.1%`), still giving `|V_{ub}| = 0.0263` / `0.0202` and `J = 0`.
- **PMNS (`C8, C9`):** `M(2/9) + eps |3><3|` reaches at best `sin^2_12 = 0.202, sin^2_23 = 0.131, sin^2_13 = 0.086` at `eps = 2.0` (never large `sin^2_23 ~ 0.55` with small `sin^2_13 ~ 0.022`); `M(2/9) + eps s_8` gives `sin^2_12 = 0.295` at `eps = 0.6` but `sin^2_23 = sin^2_13 = 0` identically (since `s_8` fixes `(1,1,1)^T`). Type-I seesaw `M_0 diag(1, 1/2, 1/10) M_0^T` gives `< 1.3%` mixing (`sin^2_12 = 0.0013`).

## Slips
1. Initial `d5_wire_coords` in `e8_exact.py` had `x4 = (d1 - d4)/2` instead of `(d4 - d1)/2`; caught immediately by the assertion against `tower/wires.five_signs` on `Up`, fixed.
2. Initial `hyper_Y` in `e8_exact.py` had a wrong linear formula; caught by `assert len(neutral_12) == 12`, replaced with `tower/charges.hyper_A` (`F(v[4]) - F(5,6)*v[3]`), verified across all 240 roots.
3. Formatting `mpf` directly with `:.4f` in `C9` and serializing `sympy.Zero` to JSON failed on first run; fixed cleanly without changing math.

## Limits
- Not formalized in Lean (exact `sympy` / `fractions` over all 240 roots and `mpmath` at `dps = 30`).
- Remembered PDG CKM/PMNS targets are explicitly marked `'from memory, to be checked'` and used only as comparison guides, never fitted.
- E8 fixes the copy representation, joining roots, and `D_5 x A_3` orthogonality, NOT the vacuum magnitudes/phases `(delta, A, eps, M_44)`.
- The statement that `V_CKM = I_3` and `U_PMNS = I_3` holds for any uniform `P`-circulant or unsigned E8 copy matrix; non-trivial mixing requires adding a `P`-breaking operator outside the colour-blind joining-root copy matrix.
