# Lab Notes: Run 1594 (Wave 27B / Phase 3C, Pre-Registered Trial #22: Chiral Domain-Wall Coupling, Beyond-Tree-Level Yukawa Breaking, & E_10 Higher-Level 126 Search)

**Date:** 2026-11-28
**Script:** `sims/run1594/run.py` (system `python3` 3.9 stdlib only + `tower/` + clean-crystal `sims/` helpers; ZERO `numpy`/`scipy`/`sympy`, ZERO old-map imports or reads)
**Output:** `sims/run1594/results.json`
**Note file:** `notes/atlas-stack-web/chiral-domain-wall-and-higher-order-yukawas.md`

**Biggest Open Debt (Stated Plainly):**
**Open Debt #1:** The step from the One (`1`, `0`, whole ticks) to `E_8` (and `E_8 -> E_9 -> E_{10}`) is **NOT solid**; it is the biggest open debt of the entire project (`CRY-389`, `CRY-395`). Everything in Trial #22 starts inside the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/`), `16D Weil16`, `32D Spinor32`, and `TitsShift`.

**Anti-Numerology Promise & Standing Warning:**
1. Every chiral zero-mode count, localization exponent, 2-step `E_8` Yukawa matrix, Froggatt-Nielsen texture, singular-value ratio, Koide `Q`, mixing matrix, and `E_{10}` higher-level representation is computed purely from clean-crystal mathematics FIRST.
2. Zero parameters are fitted, tuned, or invented post-hoc (`pi`, `2`, `sqrt` fudge formulas) to chase PDG measurements.
3. Every physics label (`generation`, `chirality`, `mirror fermion`, `domain wall`, `Kaplan`, `Nielsen-Ninomiya`, `Higgs`, `Yukawa`, `Majorana`, `seesaw`, `Froggatt-Nielsen`, `Koide`, `CKM`, `PMNS`) denotes **`shape, not a result`**. Part 22c places ALL structural outputs in one honest blind scoreboard against PDG targets, reporting misses and hits together plainly.

---

## Searched First (Clean Crystal Context)

Two searches run before coding or predicting:
1. `python3 scripts/registry.py find chiral yukawa 126 domain` and `python3 scripts/seen.py chiral yukawa 126 domain`:
   - Found `CRY-403` (`run 1593`, Trial #21, `clean-crystal-generations-chirality-and-mass-spectrum.md`): proved `E_8 -> D_5 x A_3` and `E_6 x A_2`, proved the `Z^8` zero-sum Distler-Garibaldi mirror obstruction (`0` chiral `3+0` `Z_2`/linear cuts inside `E_8` `248`), proved basis-independent `Lambda^2` skew-symmetry (`(0, M, M)`, `Koide Q = 0.500`) of tree-level `16 x 16 x 10` Chevalley Yukawas, and uncovered `C1..C4 -> CCC/ACC/AAC/CAC` in `32D E_6 x A_3`.
   - Found `CRY-322` (`run 1535`, `halfday-weakpair-group-ghz-day-and-tits-spinor-signs.md`): half-day `W(D_4)`, `16D` `<J(o)>`, Tits lifts.
2. `python3 scripts/registry.py find "domain wall" kaplan "126" "Froggatt"` and `python3 scripts/seen.py "domain wall" kaplan "126" "Froggatt"`:
   - Found `MAT-107` (old-map record settled/redone by `MAT-122`, noting textbook Kaplan slab rule binds for `0 < m_0 < 2`, `|W| < m_0 < 2 - W`; NOT imported or built on).
   - `seen.py` returned `0` lines in clean-crystal `atlas-stack-web` on domain wall, `126` of `SO(10)`, or Froggatt-Nielsen `A_3` chains.
3. Checked `ls sims/run1594`: directory did not exist (free to use).
4. Built directly on clean-crystal records `CRY-368` (`run 1556`), `CRY-402` (`run 1592`), `CRY-403` (`run 1593` + Hostile Read AI `second-read-atlas-stack-web-ai.md`), `CRY-404` (`run 1591`), and `run 1547` / `run 1550` (`E_{10}` Peterson + Freudenthal infrastructure).

---

## What Is Put In (Pre-Run Ledger)

1. **Crystal scaffolding (`Open Debt #1`):** `E_8` (`tower/e8.py`), `E_9`, `E_{10}` (`tower/stack.py`), Standard Model root labels (`tower/standard_model.py`, `tower/charges.py`, `tower/sixteen.py`, `tower/wires.py`), `16D` `cl35Basis` & `32D` `Spinor32` (`T32, Z32, PF32, Vol_4, Vol_8 x J_2`), and `L = 1` `Q(E_8)/Q(D_5) = A_3^*` Wilson Laplacian `L_240(k_3)` (`CRY-404`).
2. **Part 22a Put-Ins (`4+1` Kaplan / Domain-Wall Chiral Fermion):**
   - Putting a `4+1` Dirac-Wilson lattice Hamiltonian `H_DW(k_3)` (constructed from clean-crystal `16D` `cl35Basis` `cl3[0..2], cl5[0], Gamma_5 = cl5[0] cl3[0] cl3[1] cl3[2] = -Vol_4` and lifted to `32D` `Vol_4 x I_2` / `Vol_8 x J_2` and `E_{10}` `T32` `Z_{32}`) on an extra slab coordinate `s in [0, L_s - 1]` (`L_s = 12, 16, 20, 24`, wall separation `W = L_s // 2`, tested under BOTH **open walls** and **periodic wall + anti-wall** boundary conditions).
   - Domain-wall mass profile `m(s) = -m_0` (`s < W`) vs `+m_0` (`s >= W`) (`r_s = 1`), spatial Wilson term `W(k_3) = r_W * L_240(k_3)` (`CRY-404`) vs `r_W = 0` (doubler check) vs cubic Wilson term `r_W * sum_a (1 - cos k_a)/2`, and discrete-time unitary walk check `U_DW = exp(-i dt H_DW)`.
   - Internal `E_8` `16 + 16bar` (`C1..C4` + `-C1..-C4`) coupling weights `w(r)`: (i) uniform `w(r) = +1`; (ii) `E_8`-native `v[5](r)` (`+1` on `C1..C3`, `-3` on `C4`, opposite on `16bar`) tested at `m_0 = 0.5` and `m_0 = 1.0`; (iii) `E_6 x A_3` `CCC/ACC/AAC/CAC` gap-weighted `w(r)` (unsigned AND `v[5]`-signed hybrid).
3. **Part 22b(1) Put-Ins (`2`-step `E_8` Chevalley Paths `r_1 + r_2 + h_1 + h_2 = 0`):**
   - Exact `E_8` Chevalley cocycle `eps_tits` (`TitsShift`-compatible) with verified `248 x 248` Jacobi identity and Killing-form pairing `B(E_a, E_{-a}) = c_a`.
   - True `D_5 x A_3`-equivariant tensor basis (`|r, i>` generated from `C1` by `e_7, e_8, -THETA`, incorporating Read AI's exact `diag(-1_L, +1_R)` sign fix on `C_4` and `SU(3)_c`-invariant colour contraction across the 3 colours).
   - All `2`-step paths `[E_{h_2}, [E_{h_1}, |r_1, i>]]` landing on `-r_2` across: `(10, 6) x (10, 6)`, `(10, 6)_{neutral} x (1, 15)_{A3}`, `(10, 6)_{all} x (45, 1)_{all}` (SM-neutral sum), `(10, 6)_{neutral} x (45, 1)_{Cartan}`, `(16bar, 4bar)_{nu^c_bar} x (16bar, 4bar)_{nu^c_bar}` (`Delta L = 2` Majorana + Type-I seesaw), and `(16 x 16bar) x (10 x 10)` Kähler metric, evaluated across canonical unweighted, `E_{13}_Phi_8`, `T_bip`, `T_hub`, and `slab` weights (`ZERO` fitted weights).
4. **Part 22b(2) Put-Ins (Froggatt-Nielsen `A_3` Chain Powers):**
   - Minimal `A_3` simple-ladder step distances `d(i, j)` between `{C1, C2, C3}` seeded from `{C3}` (`d_3 = (2, 1, 0)`), `{C3, C4}` (`h_{34}`), or `{C2, C3}` (`h_{23}`), evaluated ONLY with pre-existing clean-crystal invariants `eps in {1/30, 1/15, 3/8, 1/45, t_1(E_{10}), 3/64, 2/31}` (`ZERO` fitted `eps`).
5. **Part 22b(3) Put-Ins (`E_9` & `E_{10}` Higher-Level `D_5` `126` Search):**
   - Exact decomposition under `D_5 = nodes 1..5` of: (i) `E_9` affine levels, (ii) `E_{10}` `D_5 x A_4` (`l = v_6 = 0..10` via exact Peterson + Freudenthal), and (iii) `E_{10}` web shells `(L, f)` (`L = v_{10} = 0, 1, 2, 3`) and low `E_{10}` heights, checking exact `nrm10` (`2, 0, -2, -4`), Peterson multiplicities, and `16 x 16 -> 126bar` coupling.

---

## Pre-Registered Predictions (Stated Before Running `run.py`)

### Part 22a: Dynamical Chiral Mirror Decoupling vs Nielsen-Ninomiya Doubling
- **P22a-1 (Kaplan domain-wall localization & exponential mass splitting):**
  - On a periodic ring (`L_s = 12, 16, 20, 24`, `W = L_s // 2`, `m_0 = 0.6`, `k_3 = 0`): wall `+` (`s = W`, `-m_0 -> +m_0`) exponentially binds a `+` chiral mode (`<Gamma_5>_{wall} -> +1`), and anti-wall `-` (`s = 0`, `+m_0 -> -m_0`) binds a `-` chiral partner (`<Gamma_5>_{anti} -> -1`).
  - Residual mass splitting decays exponentially as `m_res(W) ~ exp(-alpha W)` with `alpha = ln((1 + m_0)/(1 - m_0)) = ln(4) = 1.3863` at `m_0 = 0.6` (`(1 - m_0)/(1 + m_0) = 1/4` per step on periodic ring, or `(1 - m_0)^W` on open slab). Exact global eigenstates of the periodic Hamiltonian pair wall and anti-wall modes so `<Gamma_5>_{global} == 0`.
- **P22a-2 (Spatial doublers: `r_W = 0` vs `E_8` `L_240` Wilson term):**
  - At `r_W = 0`, ALL `8 = 2^3` corners `{0, pi}^3` host zero modes on the SAME wall `+` (`4` positive + `4` negative `3D` Weyl chiralities, net `0` on wall `+`).
  - Turning on `E_8` `L = 1` Wilson term `r_W * L_240(k_3)` (`r_W = 1.5`) gaps all `7` nonzero `{0, pi}^3` corners (`|E_0| > 0.2`) while preserving the single massless Weyl cone at `k_3 = (0, 0, 0)`.
- **P22a-3 (`E_8` `16 + 16bar` coupling to the domain wall):**
  - Uniform `m(s)` gives `4 x 16_L + 4 x 16bar_L` on wall `+` (vectorlike, `N_{16,L} - N_{16bar,L} == 0`).
  - `v[5]`-weighted `m_r(s) = v[5](r) m(s)` at `m_0 = 0.5` (`3 m_0 = 1.5 < 2`) gives `3 x 16_L + 1 x 16bar_L` (`C_1, C_2, C_3, -C_4`) on wall `+` (obeying `Trial #21`'s `Z^8` zero-sum theorem); at `m_0 = 1.0` (`3 m_0 = 3 > 2`, outside `(0, 2)`!), `C_4` and `-C_4` are BOTH bulk-gapped (`|E_0| >= 1`), leaving **`3 x 16_L + 0 x 16bar_L` locally on wall `+`** while the periodic anti-wall `-` ALWAYS restores `3 x 16bar_L` (`N_{16,L} - N_{16bar,L} == 0` globally!).
  - Pure unsigned `E_6 x A_3` `CCC/ACC/AAC/CAC` gap-weighting treats `16` and `16bar` identically (`N_{16,L} - N_{16bar,L} == 0`).

### Part 22b: Breaking Tree-Level Antisymmetric `(0, M, M)` Yukawas
- **P22b-1 (`2`-step `E_8` paths `r_1 + r_2 + h_1 + h_2 = 0`):**
  - `16 x 16 x (10, 6) x (10, 6)` has **`0` paths** (`Z_4` coset obstruction `1 + 2 + 2 == 1 != 3 mod 4`).
  - `16_i x 16_j x (10, 6)_{neutral} x (1, 15)_{A3}` has nonzero paths and unlocks **SYMMETRIC `3 x 3` Yukawa matrices (`Y_{ii} != 0`, `Y_3^T = +Y_3`, rank `3`)**, breaking `(0, M, M)` and `Q = 0.500` across unweighted/`E_{13}_Phi_8`/`T_bip`/`T_hub` weights, while staying `O(1)` in singular-value ratios (no `1 : 207 : 3477`).
  - `16_i x 16_j x (10, 6)_{all} x (45, 1)_{all}` splits `u/d/e/nu` ratios (`|Y_e| != |Y_d|`), while staying `A_3`-skew-symmetric unless combined with `(1, 15)`.
  - `16_i x 16_j x (16bar, 4bar)_{nu^c_bar} x (16bar, 4bar)_{nu^c_bar}` unlocks nonzero symmetric **`Delta L = 2` Majorana `nu^c_i x nu^c_j` matrices (`M_R`)**.
- **P22b-2 (Froggatt-Nielsen `A_3` chain powers with zero tuning):**
  - Dressing `2`-step rank-3 / symmetric seeds on `{C_3}` (`d = (2, 1, 0)`) by `eps^{d(i)+d(j)}` (or single-step `eps^{|i-j|}`) yields hierarchical singular values `m_1 : m_2 : m_3 ~ eps^4 : eps^2 : 1` (or `eps^2 : eps : 1`). Among the `7` clean-crystal `eps` invariants, `eps = 1/15` (`1/dim A_3`) gives `1 : 15 : 225` / `1 : 225 : 50625`, `1/30` gives `1 : 900 : 810000`, `3/8` gives `1 : 7.1 : 50.6`, and `t_1(E_{10}) = 0.879` gives `O(1)`; none hits `(1 : 206.77 : 3477.23)` AND `Q = 2/3 = 0.666661` simultaneously without tuning.
- **P22b-3 (`E_9` & `E_{10}` higher-level `D_5` `126` search):**
  - `E_9` contains zero `126` at any level (`||x||^2 <= 2 < 5`).
  - `E_{10}` `D_5 x A_4` (`l = v_6`) contains zero `126` for `l = 0..8`, first admitting `(126, 1) + (126bar, 1)` at **`l = 10`** (`nrm10 = 0` null root).
  - `E_{10}` web levels `(L, f)` (`L = v_{10}`) first produce `126` (`[0,0,0,2,0]`) and `126bar` (`[0,0,0,0,2]`) as **REAL ROOTS (`nrm10 = +2`) at `(L = 1, f = 2)` and `(L = 2, f = 1)`** (`||x||^2 = 6 = 5 + 1`, paired with `6` of `A_3`), and as **IMAGINARY ROOTS at `(L = 2, f = 2)`** (`nrm10 = -2` for `||x||^2 = 6`, and `nrm10 = 0` null root for `||x||^2 = 8` diagonal `2 * 16`!). Coupling `16 x 16 -> 126bar` requires `L(16_i) + L(16_j) = L(126bar)` (so `L = 0` `E_8` fermions cannot couple to `L >= 1` `126bar`, whereas `L = 1` fermions couple directly to `L = 2` `126bar`).

### Part 22c: Blind Anti-Numerology Scoreboard
- **P22c-1:** Parts 22a and 22b resolve the **structural** obstructions from Trial #21 (local domain-wall chirality `3 x 16_L` at `m_0 = 1`; symmetric diagonal rank-3 Yukawas + Majorana `nu^c x nu^c` at 2-step `E_8` and `E_{10}` `L = 2` `126`), while **honestly failing** to predict PDG lepton/quark mass ratios, `Q_lep = 0.666661`, and CKM/PMNS angles without put-in parameters (`m_0`, `eps`, Higgs VEV directions).

---

## Results (Verified From Final Run: `elapsed = 51.638s`, Exit Code `0`)

### 1. Part 22a: 4+1 Kaplan / Domain-Wall Chiral Fermion & `E_8` Coupling
- **16D / 32D Dirac algebra (`Basis B`):** Verified exact `16 x 16` real symmetric `beta = cl5[0]`, `Gamma_5 = cl5[0] cl3[0] cl3[1] cl3[2]` (`= -Vol_4`), and real skew-symmetric `alpha_skew[a] = cl5[0] cl3[a]` (`alpha_skew[a]^2 = -I_16`; `alpha[a] = i * alpha_skew[a]` Hermitian with `alpha[a]^2 = +I_16`), lifted to `32D` (`Vol_4 x I_2`).
- **Open vs periodic slab (`m_0 = 0.6`, `k_3 = 0`, `W = L_s // 2`):**
  - Periodic (`L_s = 12, 16, 20, 24`): `|E_0| = 0.03042349, 0.01236483, 0.00490937, 0.00193068` (`|E_1| = 0.6885 -> 0.6227`), wall `+` `<Gamma_5>_wall = +0.9607 -> +0.9976`, anti-wall `<Gamma_5>_anti = -0.9607 -> -0.9976`, global `<Gamma_5> == 0.0`. Exponential decay fit gives `alpha_per = 0.459787` (governed by the slower `+m_0` decay branch `ln(1 + m_0) = 0.470004`, NOT the symmetric formula `ln((1+m_0)/(1-m_0)) = 1.386294`).
  - Open (`L_s = 12, 16, 20, 24`): `|E_0| = 0.00277581, 0.00044387, 7.10137e-05, 1.13621e-05`, `<Gamma_5>_wall = +0.9918 -> +0.999966`, anti-wall surface mode `<Gamma_5>_anti = -0.9563 -> -0.9975`, global `<Gamma_5> == 0.0`. Decay fit `alpha_open = 0.916396` matches `-ln(1 - m_0) = 0.916291`.
  - Full `16D` (`dim = 192` at `L_s = 12`, `k_3 = 0`) matches `1`-block `|E_0|` to `< 1e-8` with `8`-fold chirality degeneracy (`16` near-zero states, `herm_err = 0.0`); separately, on the `24 x 24` (`L_s = 12`) `1`-block matrix `H2_12`, spectral exponentiation `U_DW = exp(-i dt H_DW)` (`dt = 0.5`) has `unitary_walk_24x24_err = 6.44e-15`.
- **Nielsen-Ninomiya spatial doublers (`L_s = 16`, `m_0 = 0.8`, `{0, pi}^3` corners):**
  - At `r_W = 0`, all `8` corners stay near zero (`|E_0| = 0.00609717`) on wall `+`: `4` with 3D Weyl chirality `+1` and `4` with `-1` (net `0` on wall `+`).
  - Turning on `E_8` `L = 1` Wilson term `1.5 * L_240(k_3)` preserves `(0, 0, 0)` at `0.00609717` while gapping the `7` doublers: `0.469826` (`1` pi, `L_240 = 0.766667`), `0.702590` (`2` pi, `L_240 = 0.933333`), `0.845916` (`3` pi, `L_240 = 1.033333`). Full `16D` at `(pi, 0, 0)` confirms `min|E| = 0.019737 -> 0.520832` (`0` near-zero states).
- **`E_8` `16 + 16bar` (`C1..C4` + `-C1..-C4`) coupling on `L_s = 20` periodic wall:**
  1. `1_uniform_m(s)` (`m_0 = 0.6`): `4 x 16_L + 4 x 16bar_L` (`net_L = 0`) on wall `+`.
  2. `2_v5_weighted` (`m_0 = 0.5`, `m_eff = +-0.5, +-1.5`): `3 x 16_L + 1 x 16bar_L` (`net_L = 2`) on wall `+`, `1 x 16_R + 3 x 16bar_R`, global `net_L = 0`.
  3. `3_v5_weighted` (`m_0 = 1.0`, exact `1 - m_0 = 0` critical Kaplan point, `|3*m_0| = 3 > 2`): `C4` and `-C4` bulk-gap (`|E_0| = 1.063432`); wall `+` carries **`3 x 16_L + 0 x 16bar_L`** (`net_L = 3`) alongside CPT conjugate `3 x 16bar_R` (`-C1..-C3`, `Gamma_5 = -1`), while anti-wall restores `3 x 16bar_L` (global `net_L = 0`).
  4. `4_E6xA3_unsigned_gap` (`ACC/AAC = 1`, `CCC/CAC = 0`, `m_0 = 0.6`): `C1, C4, -C1, -C4` delocalize (`m_eff = 0`), wall `+` has `2 x 16_L + 2 x 16bar_L` (`net_L = 0`).
  5. `5_E6xA3_gap_plus_offset_unsigned` (`m_eff = 0.6, 0.907031`): `4 x 16_L + 4 x 16bar_L` (`net_L = 0`).
  6. `6_v5_signed_times_E6xA3_gap_m0=1.0` (`C1`: `m_eff = 1.0`, `E_0 = 0.000732`; `C2, C3`: `m_eff = 1.255859`, `E_0 = 0.000222`; `C4, -C4`: gapped): **`3 x 16_L + 0 x 16bar_L`** on wall `+` (global `net_L = 0`).

### 2. Part 22b(1): Exact `2`-Step `E_8` Chevalley Paths (`r_1 + r_2 + h_1 + h_2 = 0`)
- Verified `248 x 248` Jacobi identity and `D_5 x A_3`-equivariant tensor basis (Read AI `diag(-1_L, +1_R)` on `C_4`, `SU(3)_c` colour contraction), confirming `12/12` `1`-step matrices are strictly skew-symmetric (`Y_4^T = -Y_4`).
- **Channel A `(10, 6) x (10, 6)`:** `0` paths (`Z_4` coset sum `!= 3 mod 4`).
- **Channel B `(10, 6) x (1, 15)`:** Symmetrized contractions (`B1_sym`, `B2`, `B5_sym`, `B7`, `B8`, `B9_sym`) unlock **rank-3 symmetric Yukawas with nonzero diagonals** (breaking `(0, M, M)` and `Q = 0.500`), e.g.:
  - `B2_unweighted_all_A3_sym`: `u,d,e,nu` ratios `[1.0, 5.828427, 33.970563]`, `Q = 0.47759225` (exact `B2_u = [[3,6,-6],[6,9,-6],[-6,-6,3]]`).
  - `B5_T_bip_A2_sym`: `u` rank `3`, ratios `[1.0, 2.267082, 4.620485]`, `Q = 0.36396838`; `d` rank `3`, ratios `[1.0, 6.288128, 7.804930]`, `Q = 0.38011131`; `O(1)` `|V_CKM|`.
  - `B3_unweighted_A2_all_A2` (`S_b3_u = [[0,3,-3],[3,6,-3],[-3,-3,0]]`), `B4_E13_Phi8`, and ordered `B1, B5, B6, B9` remain `rank = 2` despite nonzero diagonals.
  - `1`-step + `c * 2`-step (`T_bip`): at `c = 1`, `u = [1.0, 3.2679, 6.5159]`, `d = [1.0, 7.3156, 9.0823]`; at `c = 1/30`, `u = [1.0, 13848.36, 14749.96]`, `Q = 0.4960` (tiny `m_1` with near-degenerate top pair `m_2 ~ m_3`, swapping top eigenvectors in `|V_CKM|`).
- **Channel C `(10, 6) x (45, 1)`:** Splits quarks vs leptons (`Cartan (B-L)/2 = +-1/6` vs `+-1/2`, `T_{3R} = 0, +-1/2`; `C2_10x45_all6_T_bip`: `u` sv `82.6559`, `d` `73.6478`, `e` `9.7980`, `nu` `12.6491`, ratio `d/e = 7.5166`, while staying `A_3`-skew `Koide Q = 0.5`).
- **Channel D `(16bar, 4bar)_{nu^c}^2` Majorana (`Delta L = 2`):**
  - Any single separable `(16bar, 4bar)` VEV `(sum w_a E_{nuc_a})^2` (`M1..M8`) yields strict **rank 1** (`M_R = -2 w_eff w_eff^T` where `w_eff[i] = xi[nu^c_i] w[i]` with `xi = (+1, -1, +1)` on `C1..C3`), and pure `-C_4` (`M1`) gives `M_R_3x3 == 0`.
  - Externally weighted non-factorized `2`-step `Sym^2(248)` diagonal `(126)` bilinears (`M9..M11`, `-2 c_a` via `sl_2`, not single-root `E_8` VEVs) give **rank-3** invertible `M_R = diag(-2 c_a)` (e.g. `M10_diag126_T_bip_A2 = diag(-32, -2, -18)`), enabling Type-I seesaw `M_nu = -M_D M_R^{-1} M_D^T` with `B5_nu`: `M_nu` ratios `[1.0, 9.235467, 183.497536]` and `O(1)` `|V_PMNS|`.

### 3. Part 22b(2): Froggatt-Nielsen `A_3` Chain Powers (Zero Fitted `eps`, `prec=70` Decimal SVD)
- `S_b3_u` and `h23` remain exact **rank 2** for all `eps`.
- Using exact rank-3 2-step `E_8` seeds `S_b2_u` / `S_b5_u` modulated by `eps^{d_i + d_j}` (`d = (2, 1, 0)` from `C_3`):
  - `eps = 1/30`: `B5` `[1, 1278.24, 650549.69]` (`Q = 0.9165`); `B2` `[1, 904.00, 817216.01]` (`Q = 0.9357`); linear `[1, 30.00, 900.04]` (`Q = 0.6997`).
  - `eps = 1/15`: `B5` `[1, 318.29, 41136.29]` (`Q = 0.8437`); `B2` `[1, 229.00, 52441.04]` (`Q = 0.8765`); linear `[1, 15.00, 225.08]` (`Q = 0.6103`).
  - `eps = 3/64`: `B5` `[1, 645.53, 166989.46]` (`Q = 0.8857`); linear `[1, 21.33, 455.16]` (`Q = 0.6573`).
  - `eps = 2/31`: `B5` `[1, 339.98, 46855.57]` (`Q = 0.8481`); linear `[1, 15.50, 240.33]` (`Q = 0.6148`).
  - `eps = 3/8`: `B5` `[1, 9.53, 60.15]` (`Q = 0.5040`); `t_1(E_{10}) = 0.87867382`: `B5` `[1, 2.48, 5.75]` (`Q = 0.3732`).
  - No invariant matches `1 : 206.77 : 3477.23` and `Q = 0.666661` simultaneously.

### 4. Part 22b(3): `E_9` & `E_{10}` Higher-Level `D_5` `126` Search
- **`E_9`:** Zero `126` at all affine levels (`DELTA` pairs `0` with `D_5`, `||x||^2 <= 2 < 5`).
- **`E_{10}` `D_5 x A_4` (`l = v_6 = 0..10`):** Zero `126` for `l = 0..9`. First appears at **`l = 10`** as **real roots (`nrm10 = +2`, `PF = 3024/0` each) in `1*(126, 24) + 1*(126bar, 24)`** (`[[0,0,0,2,0], [1,0,0,1]]` and `[[0,0,0,0,2], [1,0,0,1]]`, `SO(10)` order), NOT as `(126, 1)`! (`v10_126_l10` with `A_4 = 0` sits on null orbit `2*DELTA10` of multiplicity `8`, absorbed in `nrm = +2/0` irreps.)
- **`E_{10}` web shells `(L, f)` (`L = v_{10} = 0..3`, `f = -1..3`, full-shell `D_5` decomposition):**
  - `L = 0` (`f = 1`, `dim = 248`) and `(L=1, f=0)` and `(L=2, f=0)` and `(L=3, f=0)` (`dim = 248`), and `(L=1, f=1)` (`dim = 4124`): zero `126`.
  - **First `126 + 126bar` in web shells:** **`(L=1, f=2)` (`dim = 34752`) and `(L=2, f=1)` (`dim = 34752`)** as **`6*(126) + 6*(126bar)` REAL ROOTS (`nrm10 = +2`, `mult = 1`, `x_sq = 6`)**, paired with the `6` `A_3` weights `[+-1, 0, -+1], [+-1, -+1, +-1], [0, +-1, 0]` (`nu^c_1 + nu^c_2` explicitly verified `is_e10_real_root = True`, `peterson_mult = 1`).
  - **First `126` with `L = 2` and `f = 2` (and `L = 1, f = 3`, `L = 3, f = 1`):**
    - `(L=1, f=3)` and `(L=3, f=1)` (`dim = 213126`): `32*(126) + 32*(126bar)` across `nrm10 = +2` (`mult=1`, `8` `A_3` vectors) and `nrm10 = 0` (`mult=8`, `6` `A_3` vectors).
    - `(L=2, f=2)` (`dim = 1057752`): `352` `[0,0,0,2,0]` weight vectors (`24*1 + 8*8 + 6*44`) split into `206` inner weights (`6*2970` + `44*1728`) + **`146` genuine `126` irreps** (`24` at `nrm10 = +2`, `32` at `nrm10 = 0` i.e. `4/8` of `2*DELTA10` including diagonal `2*nu^c_1` with lowest weight `[0,0,0,0,-2]` of `126`, and `90` at `nrm10 = -2` i.e. `15/44` of `w_9` including `nu^c_1 + nu^c_2`), plus `146*(126bar)`.
  - Exact level conservation `L(16_i) + L(16_j) = L(126bar)` means `L = 0` `E_8` fermions cannot couple directly to `L >= 1` `126bar`, whereas `L = 1` fermions couple directly to `L = -2` `126bar` roots conjugate to `(L = 2, f = 2)`.

---

## Prediction Scorecard (Held vs Failed Plainly)

1. **`P22a-1` (Kaplan wall/anti-wall localization & exponential splitting):** **PARTIAL (LOCALIZATION HELD, PERIODIC EXPONENT FAILED).** Qualitative wall/anti-wall chiral localization (`<Gamma_5>_wall -> +1`, `<Gamma_5>_anti -> -1`, global `0`) and exponential decay held cleanly on open and periodic slabs, AND `alpha_open = 0.916396` matched `-ln(1 - m_0) = 0.916291`. However, the pre-registered periodic exponent prediction `alpha_per = ln((1+m_0)/(1-m_0)) = 1.386294` **FAILED** (`alpha_per = 0.459787` measured, `3x` smaller), because `r_s = 1` produces asymmetric bulk decay lengths (`1 - m_0 = 0.4` vs `1/(1 + m_0) = 0.625`), so periodic overlap is governed by the slower `+m_0` branch `ln(1 + m_0) = 0.470004`.
2. **`P22a-2` (Spatial doublers `r_W = 0` vs `E_8` `L_240`):** **HELD.** All `8` `{0, pi}^3` corners stay massless (`|E_0| = 0.006097`) with cancelling `4(+) + 4(-)` 3D chiralities at `r_W = 0`; `r_W = 1.5 L_240` gaps all `7` doublers (`0.470..0.846`) while keeping `(0,0,0)` massless.
3. **`P22a-3` (`E_8` `16 + 16bar` coupling to domain wall):** **HELD.** Uniform `m(s)` gives `4 + 4` (`net = 0`); `v[5]` at `m_0 = 0.5` gives `3 + 1` (`net = 2`); `v[5]` at `m_0 = 1.0` gaps `C_4, -C_4` to give **`3 x 16_L + 0 x 16bar_L`** locally on wall `+` while periodic anti-wall restores `3 x 16bar_L` (`global net == 0`); unsigned `E_6 x A_3` gaps stay vectorlike (`net == 0`).
4. **`P22b-1` (`2`-step `E_8` paths):** **HELD WITH REFINEMENT ON MAJORANA RANK.** `(10,6)^2` gives `0` paths; `(10,6) x (1,15)` yields rank-3 symmetric nonzero-diagonal Yukawas (`B2, B5_sym, B7, B8`) breaking `(0, M, M)` (`O(1)` ratios); `(10,6) x (45,1)` splits `d/e = 7.52`; `(16bar, 4bar)^2` opens symmetric Majorana `M_R`, with the sharp finding that ANY separable single-VEV `(16bar, 4bar)` gives strict **rank 1** (`M1..M8`), while non-factorized diagonal `(126)` bilinears (`M9..M11`) unlock rank-3 seesaw.
5. **`P22b-2` (Froggatt-Nielsen `A_3` powers):** **HELD.** None of the `7` clean-crystal `eps` invariants reproduces `(1 : 206.77 : 3477.23)` and `Q = 2/3` without tuning.
6. **`P22b-3` (`E_9` & `E_{10}` `126` search):** **HELD ON WEB SHELLS, REFINED/CORRECTED ON `D_5 x A_4` `l = 10` REP.** Web-shell `126 + 126bar` first appears at `(L=1, f=2)` / `(L=2, f=1)` (`nrm10 = +2`, `mult = 1`, `6` copies) and `(L=2, f=2)` (`nrm10 = 2, 0, -2`, `146` copies, `mult = 1, 8, 44`). In `D_5 x A_4`, `126 + 126bar` does first appear at `l = 10`, **not** as `(126, 1)` (`nrm = 0`) as pre-predicted, but as real roots **`1*(126, 24) + 1*(126bar, 24)` (`nrm10 = +2`)**.
7. **`P22c-1` (Blind anti-numerology verdict):** **HELD.** Structural obstructions (`N_gen = 3` locally with `m_0=1`, rank-3 symmetric `Y`, `d/e` split, Majorana `126bar`) unlock, while exact PDG fermion mass ratios, `Q = 2/3`, CKM, and PMNS fail without un-derived put-ins.

---

## Slips Fixed During Implementation

1. **Spinor ordering (`Weil16` vs clean-crystal `Basis B`) & `cl35` metric (`G^2 = +I` vs `-I`):** Initial draft used `Weil16` basis ordering for `hatT` and checked `G^2 = -I`; switched cleanly to `Basis B` (`sims.run1512.run.build_basis_B_and_U1_to_8`) and real symmetric `beta = cl5[0]`, `Gamma_5 = cl5[0] cl3[0] cl3[1] cl3[2]`, `alpha_skew[a] = cl5[0] cl3[a]`.
2. **`D_5` Dynkin order (`[0,2,3,1,4]` `SO(10)` vs `[0..4]` Bourbaki):** Corrected node permutation so `126 = [0,0,0,2,0]` (`SO(10)`) / `[0,2,0,0,0]` (Bourbaki).
3. **`E_{10}` Peterson `d`-multiples & full-shell `D_5` peeling:** Added `d = 2, 3` multiples of `nv = 2, m = 1` real roots in `vec_c_by_lf` and moved `decompose_x_set_under_d5` from `nrm10` slices (which split outer `||x||^2 = 4` weights from inner `||x||^2 = 2, 0` weights of `3875`) to full `(L, f)` root spaces.
4. **`1`-step `u/d` colour sum, `Decimal` SVD threshold, and `gap_class` 3-char slice:** Initial run summed only one unmatched `(u, u^c)` colour pair in `combined_1step_plus_2step` (making `Y1_u == 0`), truncated `eps^4` at `eps = 1/30, 1/45` under float Jacobi `tol_ev = 1e-11`, and matched 6-char `gap_class` against `"ACC"`. All three were fixed before the final run (`elapsed = 51.638s`).

---

## Limits

- **No dynamical derivation of put-ins:** Domain-wall mass profile `m(s)`, threshold `m_0 = 1.0`, Froggatt-Nielsen parameter `eps`, and `A_3` Higgs/flavon directions are all external put-ins, not dynamically derived from `One -> E_8`.
- **Nielsen-Ninomiya global obstruction stands:** Periodic `4+1` lattices ALWAYS restore `3 x 16bar_L` on the anti-wall (`global net_L == 0`); single-chirality `3 x 16_L` exists ONLY locally on one wall or with open boundary / infinite bulk separation.
- **No quantitative match to PDG fermion masses or mixings:** Neither `2`-step `E_8` paths (`O(1)` ratios) nor `A_3`-power FN scaling with any of the `7` clean-crystal invariants reproduces `(1 : 206.77 : 3477.23)`, `Q = 0.666661`, `m_t/m_c ~ 136`, `V_CKM`, or `V_PMNS`.

