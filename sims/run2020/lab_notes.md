# Run 2020 Lab Notes: Unified `old_label` Model (Native `E18, E25, E38, E38` Weights + `h_O` + `J_{13}` + Copy-4 Seesaw + Deductive Inversion)

**Date:** 2026-12-06  
**Folder:** `sims/run2020/` (`predictions.md`, `run.py`, `out.txt`, `results.json`, `lab_notes.md`, `draft_record.json`)  
**Script:** `PYTHONPATH=. .venv/bin/python sims/run2020/run.py` (`464.5 s`, exit `0`). Exact arithmetic in `sympy` Rationals, $\mathbb{Q}[u]/\langle u^8 - 7u^6 + 14u^4 - 8u^2 + 1\rangle$, $\mathbb{Q}(\varphi)$ ($\varphi^2 - \varphi - 1 = 0$, $\sqrt{5} = 2\varphi - 1$), Salem polynomials, and integer matrices; $70$-dps `mpmath` for complex Hermitian eigensystems, SVD, CKM, $J_{\text{CKM}}$, and verification of all `numpy`/`scipy` deductive-inversion candidates. `src/python/physics/` strictly read-only.

---

## 1. Searched First

1. **Registry & seen searches (twice with different words):**
   - `.venv/bin/python scripts/registry.py find "Copy-4 seesaw Tits E18 E25 E38"` and `.venv/bin/python scripts/seen.py "Copy-4 seesaw Tits E18 E25 E38"`; follow-up `E18 E25 E38` (`56` hits, `CRY-299`, `CRY-310`) and `seesaw copy 4`.
   - `.venv/bin/python scripts/registry.py find "Yukawa fermion mass ratio CKM Hermitian"` and `.venv/bin/python scripts/seen.py "Yukawa fermion mass ratio CKM Hermitian"`; follow-up `J_13 h_O Schur` (`CRY-342`, `CRY-1778`).
2. **Files read before computing:** `notes/wave-2026-12-07-brief.md`, `the working rules`, `SPINE-INDEX.md`, `registry/headlines.json`, `src/python/physics/labels.py`, `sims/run2016/run.py` & `lab_notes.md` (`CRY-1777`), `sims/run2015/run.py` & `lab_notes.md` (`CRY-1778`), `sims/run2008/run.py` & `lab_notes.md` (`CRY-1772`), `sims/run1996/run.py`, `sims/run1968/run.py`, `sims/run1926/pdg/*.json`, `notes/literature/pdg-ckm-2026.md`, and `sims/run1875/run.py` (`MZ_MEM`).
3. **`sims/run2020/predictions.md`** was written and closed **before** `run.py` was written or executed.

---

## 2. Labellings & Order Regimes Tested

- **Primary labelling (`physics.labels.old_label`):** Copies `1, 2, 3, 4` sit natively at storeys `6, 7, 8, 8` $\to$ mirrors `(E18, E25, E38, E38)` with **zero** arbitrary place choices (`5-2` `tick_frame_label` places `1,2,3,4,X` are NOT used in `run2020`, noted only to contrast `old_label`'s weak alignment $u_i - d_i = \alpha_2$ and $SU(5)$ assignment `u = (10 x 10)`, `d = (10 x 5bar)`, `e = (5bar x 10)`).
- **Coxeter reflection orders tested:**
  - `standard`: `(4,2,3,5,1,6,7,8)`
  - `bipartite_g8_tits`: `(2,3,5,7,1,4,6,8)` under the full Lie-algebra automorphism $\tilde{g}_8 \in \operatorname{Aut}(\mathfrak{e}_8)$ (conjugating roots by $g_8$, cocycle signs by $\eta(a)\eta(b)\eta(h)\varepsilon(g_8 a, g_8 b)\sigma(g_8 h)$, and $c_8, J, Q_N, J_{13}$ in bipartite order).
  - Control check on `bipartite_g8` without $\eta(h)$ signs (`0/33` match `standard`).
- **Four combined ingredients:**
  1. Native `(E18, E25, E38, E38)` tower profiles (`flat`, `dist_prod`, `dist_sqrt`, `dist_sq`, `lamN_m12`, `lamN_m9`, `lamN_m9_sqrt`, `lamN_cox`, `lam38_sto`, `lam38_mir`, `kappa_m_38`, `kappa_m_4`, plus per-root $n_{E_N}(r)$, $N_{E_N}(r)$, $e^{\pm \phi_{E_N}(r)}$, $1/\kappa_{\text{eff}}(r)$) in both **symmetric** ($S^{(10)} = S^{(\bar{5})}$) and **`10`-vs-`5bar` asymmetric** ($26$ weight profiles total).
  2. $11$ triangle pairings: `base` ($1$), $h_O(a,b) = \langle a, O b\rangle + i\langle a, O J b\rangle$ for $O \in \{I, K_8^{-1}, I-K_8^{-1}, Q_{18}, Q_{18,\text{skew}}, Q_{25}, Q_{25,\text{skew}}\}$, $E_{13}$ quarter turn `13_J13`, `I_plus_13J13`, and `K8inv_plus_13J13`.
  3. Heavy Copy-4 Schur seesaw $M_{\text{eff}} = M_{3\times 3} - M_{31} M_{44}^{-1} M_{13}$ (`only4_E12sgn` and `TH_3p1_E12`) across $\tilde{\Lambda}_4 \in \{1, 1711/370, \kappa_{\max}, \lambda_{38}^{15}, 1711, \lambda_{38}^{29}\}$ (`3,432` forward models in `standard`) + full $3\times 3$ CKM and $J_{\text{CKM}}$.
  4. Deductive inversion (`shared`, `asym_rel`, `asym_absL4`, `asym_free4`) solving for `(S_1, S_2, S_3, \Lambda_4)` against `full12` (8 mass ratios + 4 CKM), `within6_ckm` (6 within-sector ratios + 4 CKM), and `masses8` (all 9 fermion masses, no CKM), for both `PDG` and `MZ_MEM`, re-verified at 70-dps `mpmath` and expressed in units of $\ln\lambda_{18}, \ln\lambda_{25}, \ln\lambda_{38}$.

---

## 3. Failed Predictions Plainly First

Pre-committed predictions in `sims/run2020/predictions.md` had **three explicit failures/surprises**:

1. **P2 FAILED on forward double-hierarchy fraction (`14.8%` vs predicted `>= 25%`):**
   - Only `509 / 3,432` (`14.8%`) forward models achieve simultaneous double hierarchy ($m_2/m_1 \ge 10$ AND $m_3/m_2 \ge 10$) across all 3 sectors (`122/1716 = 7.1%` for `only4_E12sgn`; `387/1716 = 22.6%` for `TH_3p1_E12`), and `145` (`4.2%`) achieve both double hierarchy and hierarchical CKM. Profiles using `flat`, `lam38_sto`, `nEN`, `exp_pphi_EN`, or `kappa_m` alone are too shallow to clear `10x` on both steps in all 3 sectors. (Sub-prediction confirmed: `only4_E12sgn` collapses to `0/286` at $\tilde{\Lambda}_4 = 1711, \lambda_{38}^{29}$.)
2. **P2 FAILED on Schur $3\times 3$ vs $4\times 4$ bound for colour-traced quarks (`O(1)` gap vs predicted `O(1/Lambda_4^2)`):**
   - On single-colour sectors (`L` and single quark colour `U_c0`), Schur $3\times 3$ and full $4\times 4$ agree to $O(1/\Lambda_4^2)$ (`2.48e-7` on `base`, `1.25e-8` on `K8inv` at $\Lambda_4 = \lambda_{38}^{29}$).
   - **Unexpected structural effect on the colour trace:** When the 4th-column/row vectors $b_c / \Lambda_{4,c}$ vary across colours $c = 0, 1, 2$ (from $E_{12}$ diagonal signs, $h_O$, or $n_{E_{38}}(r)$), decoupling Copy 4 *before* summing colours ($\sum_c M_{\text{eff},c} M_{\text{eff},c}^\dagger$) vs summing $4\times 4$ *before* extracting light-3 eigenvalues ($\sum_c M_{4,c} M_{4,c}^\dagger$) differs by an **$\Lambda_4$-independent $O(1)$ residual** (`0.123` to `0.255` on `U_tr` at $\Lambda_4 = \lambda_{38}^{29}$, up to `1410` relative on near-zero modes across the checked slice) because $\sum_c b_c b_c^\dagger - (\sum_c \Lambda_{4,c}^* b_c)(\sum_c \Lambda_{4,c} b_c^\dagger)/\sum_c |\Lambda_{4,c}|^2 \neq 0$.
3. **P4 FAILED on `full12` `10`-vs-`5bar` inversion target (`2.93x` wall vs predicted `<= 2x`):**
   - Even with unconstrained `asym_free4` weights (`7` continuous parameters vs `12` targets), no pairing drops below **`2.927x`** (`PDG`, `Q18 TH_3p1_E12`) or **`2.948x`** ($M_Z$, `K8inv TH_3p1_E12`), and those `~2.93x` compromises also push `5bar` copy weights non-monotonically (`S_1^{(5bar)} > S_2^{(5bar)}` or `S_1^{(5bar)} \gg S_3^{(5bar)}`) so `diff_4x4 = 2.54..4.22`. By contrast, **`masses8` (masses alone)** succeeded far better than expected (`1.176x` PDG / `1.586x` $M_Z$ on `Q18_skew`, `1.039x` / `1.111x` on `base`).

---

## 4. Results — STRUCTURE First

1. **Exact constants & `old_label` verification:**
   - Salem rates: $\lambda_{18} = 1.3159144319$ ($\ln\lambda_{18} = 0.27453181$), $\lambda_{25} = 1.3235762016$ ($\ln\lambda_{25} = 0.28033732$), $\lambda_{38} = 1.3246889511$ ($\ln\lambda_{38} = 0.28117768$).
   - $K_8$ pocket eigenvalues: $\kappa_1 = 20.47936264$, $\kappa_{13} = 4.36815876$, $\kappa_7 = 5.92363730$, $\kappa_{11} = 3.22884130$.
   - Verified `old_label` native storeys `(6,7,8,8)` $\to$ mirrors `(E18, E25, E38, E38)`, $SU(5)$ reps `u = (10 x 10)`, `d = (10 x 5bar)`, `e = (5bar x 10)`, weak alignment $u_i - d_i = \alpha_2$, and $E_{12}$ diagonal signs `e = [-1,-1,-1,1]`, `d = [[1,1,1,-1], [-1,-1,-1,1], [-1,-1,-1,1]]`, `u = [[-1,-1,-1,1], [1,1,1,-1], [1,1,1,-1]]`.
2. **Exact $\tilde{g}_8$ order invariance:** `standard` and `bipartite_g8_tits` agree on **`1144 / 1144`** (`100%`) checked models across all operators, weights (including $n_{E_N}(r)$), Schur seesaw, CKM, and $J_{\text{CKM}}$ (while `bipartite_g8` without $\eta(h)$ matches `0/33`).
3. **Algebraic obstruction between `m_c/m_u` and `|V_us|` in `old_label`:**
   - Because $u_L$ and $d_L$ both sit in the `10`-plet ($u_i - d_i = \alpha_2$), leg-weighted $G_u = M_u M_u^\dagger = D_{10} (\tilde{M}_u D_{10}^2 \tilde{M}_u^\dagger) D_{10}$ and $G_d = M_d M_d^\dagger = D_{10} (\tilde{M}_d D_{\bar{5}}^2 \tilde{M}_d^\dagger) D_{10}$ share the **identical left prefactor** $D_{10} = \operatorname{diag}(S_1^{(10)}, S_2^{(10)}, S_3^{(10)})$.
   - Consequently, fitting $m_c/m_u \approx 500\text{--}589$ with monotonic $D_{10}$ forces $S_1^{(10)}/S_2^{(10)} \sim 0.008\text{--}0.04$, suppressing $|V_{us}| \sim O(S_1^{(10)}/S_2^{(10)})$ to `0.010` (`22x` below PDG `0.2252`); conversely, forcing $|V_{us}| \ge 0.12$ pulls `m_c/m_u` down to `165..256` and creates a `2.79x..2.95x` structural wall across `full12` and `within6_ckm`.
4. **Deductive inversion exponents in $(\ln\lambda_{18}, \ln\lambda_{25}, \ln\lambda_{38})$ (70-dps verified):**
   - **Shared weights (`sym`) fail:** `31.37x` PDG / `45.20x` $M_Z$ on `full12` (`b/t = 0.761` vs `0.0243` / `0.0168`); `6.10x` PDG / `5.87x` $M_Z$ even on `within6_ckm`.
   - **Masses-only (`masses8`, `10`-vs-`5bar`):**
     - `PDG` (`Q18_skew`, `TH_3p1_E12`, `asym_rel`, `maxF = 1.176x`): $\ln(S_3^{(10)}/S_1^{(10)}) = +7.924 = (+28.86\ln\lambda_{18}, +28.27\ln\lambda_{25}, +28.18\ln\lambda_{38})$, split into $\ln(S_3^{(10)}/S_2^{(10)}) = +10.97\ln\lambda_{38}$ and $\ln(S_2^{(10)}/S_1^{(10)}) = +17.22\ln\lambda_{38}$; `5bar` has $\ln(S_3^{(\bar{5})}/S_2^{(\bar{5})}) = +2.98\ln\lambda_{38}$ and inverted $\ln(S_2^{(\bar{5})}/S_1^{(\bar{5})}) = -9.65\ln\lambda_{38}$, with $\ln(r_3^{(10/\bar{5})}) = +16.05\ln\lambda_{38}$ and $\ln\tilde{\Lambda}_4 = +6.47\ln\lambda_{38}$ (`base` hits `1.039x` with `J=0`).
     - `MZ_MEM` (`Q18_skew`, `TH_3p1_E12`, `asym_rel`, `maxF = 1.586x`): $\ln(S_3^{(10)}/S_1^{(10)}) = +8.253 = (+30.06\ln\lambda_{18}, +29.44\ln\lambda_{25}, +29.35\ln\lambda_{38})$ (near `29 = 38 - 9`), split `+12.24` and `+17.12` in $\ln\lambda_{38}$; `5bar` steps `+2.68` and `-8.56` in $\ln\lambda_{38}$.
   - **Full `12`-target (`full12`, `10`-vs-`5bar`):**
     - `PDG` (`Q18`, `TH_3p1_E12`, `asym_rel`, `maxF = 2.927x`, `within = 2.82x`, `ckm = 1.85x`): `U=(253.4, 61.8)`, `D=(7.00, 51.3)`, `L=(207.6, 16.2)`, `|V|=(0.1214, 0.0594, 0.00311)`, `J=+1.90e-5`; `10`-exponents `(+22.54, +9.40, +13.14)` in $\ln\lambda_{38}$, `5bar` `(-12.44, +7.62, -20.06)`.
     - `MZ_MEM` (`K8inv`, `TH_3p1_E12`, `asym_absL4`, `maxF = 2.951x`, `ckm = 2.72x`): `U=(165.2, 100.8)`, `D=(9.98, 41.6)`, `L=(211.3, 45.9)`, `|V|=(0.1238, 0.0486, 0.00914)`, `J=+1.16e-5`; `10`-exponents `(+9.29, +20.54, -11.26)` in $\ln\lambda_{38}$.

---

## 5. Results — GUIDE Last (`sims/run1926/pdg/*.json`, `pdg-ckm-2026.md`, `MZ_MEM`)

- **Forward structural sweep (`3,432` models, `3,276` valid rank-3):**
  - **0 / 3,276** pass `6-ratios <= 1.3x`, `9-masses <= 1.3x`, or `9-masses+CKM <= 2.0x` at either `PDG` or `MZ_MEM`.
  - Closest forward 6-ratios: `5.37x` (`PDG`) / `5.48x` (`MZ_MEM`) on `base | asym|lamN_m9:half | only4_E12sgn | L4=1711/370` (`U=(138.3, 72.2), D=L=(38.5, 20.5)`).
  - Closest forward 9-masses: `7.60x` (`PDG`, `I | sym|dist_prod | TH_3p1_E12 | L4=lam38_15`) and `8.65x` (`MZ_MEM`, `ImK8inv | sym|lamN_m9 | TH_3p1_E12 | L4=lam38_29`).
  - Closest forward `9-masses + CKM`: `K8inv_plus_13J13 | sym|dist_prod*ephi | only4_E12sgn | L4=1` (`ckm = 2.23x`, `V=(0.1762, 0.0261, 0.00522)`, `J = -1.416e-5`, masses `ew9 = 8.78x` PDG / `11.55x` $M_Z$).

---

## 6. Slips, Limits, STRUCTURE vs READING, and Next Computation

- **Slips caught and fixed:** (1) Initial `rel_diff_4x4` check used denominator floor `1e-40`, amplifying $10^{-35}$ numerical noise on rank-2 matrices (`2.1e4`); fixed to `max(m_k, 1e-25 * m_3)` and verified exact per-colour agreement ($10^{-8}\text{--}10^{-7}$) vs genuine $O(1)$ colour-trace difference. (2) Missing `ln_S2_S1_5b` key in `verify_inversion_70dps` fixed before the clean `464.5 s` run. (3) First diagnostic command accidentally imported `run.py` directly and was cancelled immediately (`task-85`) without touching `out.txt`/`results.json`.
- **Limits:** Tested two Coxeter orders (`standard`, `bipartite_g8_tits`) rather than all `256` $E_9$ orientations; forward sweep restricted to $1D$ tower profiles (`dist_prod`, `lamN^m`, `kappa_m`, $n_{E_N}(r)$) rather than combining `old_label` with $2$-mirror Class C or non-diagonal Yukawa textures; `MZ_MEM` is an external memory reference from `sims/run1875/run.py`; not in Lean.
- **New relative to:** `CRY-1777` (`run2016`: `0/280` double hierarchy with flat Copies 1..3; here native `E18, E25, E38` copy weights yield `509/3,432` double-hierarchical models and `145` with hierarchical CKM, and explain the $O(1)$ quark colour-trace Schur vs $4\times 4$ difference); `CRY-1778` (`run2015`: extends `h_O` + `J13` + $\tilde{g}_8$ invariance to full `10`-vs-`5bar` Copy-4 seesaw); `CRY-1772` (`run2008`).
- **STRUCTURE:** Under $\tilde{g}_8 \in \operatorname{Aut}(\mathfrak{e}_8)$, all `old_label` `(E18, E25, E38, E38)` weights, `h_O`, `J13`, Copy-4 seesaw, CKM, and $J_{\text{CKM}}$ are `100%` order-invariant (`1144/1144`). Combining native tower weights with `h_O` + Copy-4 seesaw yields `509/3,432` double-hierarchical spectra and `145` with hierarchical CKM + $J_{\text{CKM}} \neq 0$. Shared `(S_1,S_2,S_3,\Lambda_4)` fails `full12` (`31.4x–45.2x`). Asymmetric `10`-vs-`5bar` hits all 9 fermion masses alone to `1.176x` (`Q18_skew`, `10`-exponent `~28.2–29.4 ln(lam_38)`) and `1.039x` (`base`), but hits a `~2.93x` structural wall once CKM is included because $G_u$ and $G_d$ share the same left `D_10` prefactor.
- **READING:** Pure copy-leg weighting on `old_label`'s `10 x 10` (`u`) and `10 x 5bar` (`d`) separates mass scales cleanly (`1.04x–1.18x` on all 9 fermions alone, with `10`-span $\approx \lambda_{38}^{29}$), yet the shared left `10`-plet prefactor between $u_L$ and $d_L$ creates a fundamental trade-off between $m_c/m_u \approx 589$ and $|V_{us}| \approx 0.225$. Overcoming this `~2.93x` wall requires either an **off-diagonal / place-dependent mechanism** that suppresses $u$ relative to $d$ without shrinking $|V_{us}|$ (such as `tick_frame_label` `5 - 2` antisymmetry $(r, r, 0)$ + Class C / $h_O$ lifting) OR a **multi-Higgs / $n_{E_N}$-coupled mixing** beyond diagonal leg scaling.
- **Next computation:** Combine `tick_frame_label`'s `5 - 2` Class C antisymmetry (`up` rank-2 lifted by $h_O$) with `E18, E25, E38` growth weights in `standard` vs `bipartite_g8_tits`, where $U_c$ antisymmetry suppresses $m_u/m_c$ independently of the left-handed $Q_d$ mixing angle $|V_{us}| \approx 0.225$.
