# Batch 4 Second Read: CRY-849 and CRY-850 (`sims/run1785` and `sims/run1786`)

Independent hostile second read of CRY-849 (`sims/run1785`) and CRY-850 (`sims/run1786`), plus the underlying scoring machinery in `sims/run1784/lib84.py` and `sims/run1783/lib83.py`. No code from `run1782..run1786` is imported or reused; all matrices, root systems, lattice forms, integrals, diagonalisations, and branch solves are implemented independently in `mpmath` / `numpy` / `sympy`.

## Searched first

- `.venv/bin/python scripts/registry.py find CKM mixing quark c_0`: 20 records at 3/4+ words (`CRY-350` open CKM target, `CRY-403`, `CRY-845`..`CRY-854`, etc.).
- `.venv/bin/python scripts/registry.py find CRY-849 CRY-850 mass ratio`: same cluster (`CRY-846`..`CRY-851`).
- `.venv/bin/python scripts/seen.py CKM mixing`: 29 lines (`MAP.md`, `CRY-350`, `H-097`, `CRY-849`, `CRY-850`, `run1784`, etc.).
- `.venv/bin/python scripts/seen.py CRY-849 CRY-850 c_0`: 13 lines (`CRY-849`, `CRY-850`, `CRY-851`, `CRY-860`, `notes/diamonds-sweep-2026-12-02.md`, `notes/BOXES.md`, `run1793`).
- `ls -la sims/batch4/CRY849_850 notes/batch4/CRY849_850.md notes/batch4/review/CRY849_850.md`: confirmed all three target paths did not exist prior to this check.
- Read in full: `the working rules`, `notes/HANDOVER.md`, `CRY-842`..`CRY-854` in `registry/results/crystal.jsonl`, `notes/literature/pdg-ckm-2026.md`, all files in `sims/run1785/` and `sims/run1786/`, `sims/run1784/lib84.py` and `lab_notes.md`, `sims/run1783/lib83.py`, `lab_notes.md`, `pdg/*.json`, `sims/run1782/lib.py`, `sims/run1780/base.py`.

## What is tested, and why

1. **Independent recomputation of CKM observables and $\chi^2$ for $h = 1 + c_0 F$** (`c_0 = (i/\sqrt{12}) e^{-i\pi/30}`, $F_u = (1,0,-1)$ on sides $(12),(13),(23)$, $F_d = (3,2,1)$):
   - Construct $M_u, M_d$ independently from scratch and compute eigenvalues/eigenvectors via both `mpmath` (50-digit Hermitian `eigh`/QR) and `numpy` (`svd` and `eigh(M)`).
   - Compare **exact-mass** solutions (4 mass ratios held identically at PDG mixed-scale values) against **polished** solutions (`lib84.py` floats $(s_u, \delta_u, s_d, \delta_d)$ jointly over all 9 residuals). Test whether the claim "masses held exactly" and "no fitted number beyond each quark sector's two mass ratios" holds without polishing.
   - Check the sign of $J$ directly (PDG 2026 has $J = +3.16\times 10^{-5} > 0$).

2. **Exhaustive enumeration of $(A, \delta)$ branches and permutations**:
   - Solve $S = \sum |z_b|^2$, $R = \operatorname{Re}(z_0 z_1 z_2)$ for ALL 4 sign branches $(\epsilon_1, \epsilon_2, \epsilon_3) \in \{(+++), (-++), (+-+), (--+)\}$ per sector ($4\times 4 = 16$ branch pairs), and ALL 6 roots $\delta \pmod{2\pi}$ per branch ($6\times 6 = 36$ pairs, 12 distinct modulo common $2\pi/3$ shifts), i.e. 192 distinct CKM configurations for fixed $c_0$.
   - Verify mathematically and numerically why $\delta \mapsto \delta + 2\pi/3$ shifts $U_X$ by left-multiplying by $\operatorname{diag}(1, \omega, \omega^2)$ (for $\omega = e^{2\pi i/3}$ and cyclic edges $(0,1),(1,2),(2,0)$) and therefore changes $V = U_u^\dagger U_d$ unless shifted identically in both sectors.
   - Test also: reversing cyclic edge orientation $(1,3)$ vs $(3,1)$ in $M(z)$, conjugating $c_0 \to \bar{c}_0$, permuting which copy is dropped (all 4 triangles of the 4 copies), and using right-handed vs left-handed mixing ($U_R$ vs $U_L$, which coincide up to sign when $M$ is Hermitian, vs $M_{\text{whole}}$ or linear-in-$\lambda$ mass assignment).

3. **Selectivity, sensitivity to $c_0$, and look-elsewhere**:
   - Re-check all 121 grid slopes in `run1785/check.py`, plus the 30 tick phases $e^{2\pi i m/30}/\sqrt{12}$, plus modulus variants.
   - Map the true acceptance region in the complex $c$-plane ($\mathrm{Re}\,c \in [-0.5, 0.5]$, $\mathrm{Im}\,c \in [-0.5, 0.5]$ and fine neighborhood of $c_0$) where $\max|\text{res}| < 2$, with and without polishing, to measure the genuine parameter-space fraction and island widths rather than the biased grid around the fit.
   - Check the 2-sigma pin on $\arg c$ and $|c|$.

4. **Sensitivity to quark mass scales (the uncounted scale choice)**:
   - Compare the mixed-scale ratios in `lib83.py` against:
     (i) Consistent $\overline{\text{MS}}$ masses at $\mu = M_Z$ ($m_u = 1.24\text{ MeV}, m_c = 0.620\text{ GeV}, m_t = 171.7\text{ GeV}$; $m_d = 2.69\text{ MeV}, m_s = 53.5\text{ MeV}, m_b = 2.86\text{ GeV}$);
     (ii) Consistent $\overline{\text{MS}}$ masses at $\mu = 2\text{ GeV}$ (PDG light quarks + evolved heavy ratios);
     (iii) Using $m_t^{\overline{\text{MS}}}(m_t) = 162.5\text{ GeV}$ (`Q007TP2` in `pdg/Q007.json`) instead of direct $172.60\text{ GeV}$;
     (iv) Using PDG matched-scale ratio $m_b/m_s = 53.88$ (`Q005A00` in `pdg/Q005.json`, giving $m_s/m_b = 0.01856$ instead of $0.02219$).

5. **Independent audit of CRY-850 claims**:
   - Recompute Part 0 (electron with $1 + c_0 F_d$: size 1, free $p$ on both `+++` and `-++`, free $(A_e, \delta_e)$, and whether a free quadratic $c_2$ fails to reconcile electron $(\sqrt{2}, 2/9)$ with quarks).
   - Independently construct the $E_8$ root system ($D_8 + S^+$ in $\mathbb{R}^8$) and verify Reading 1 (the 12 neutral Higgs-shaped roots: Gram eigenvalues, rank 4, $u \pm e_a$ decomposition, leading eigenvector $\pm 1/\sqrt{12}$), Reading 2 ($E_{12}$ tetrahedron $s_j$ and time vector $w$), Reading 3 (exact `sympy` integrals/covariances for uniform spread), Reading 4 (E8 Weyl vector $|\rho|^2 = 620$ and Coxeter eigenvalues vs $W$), Reading 5 ($E_{10}, E_{11}, E_{12}$ discriminant forms and Gauss sums), Reading 6 (Euler-Maclaurin ratio), and Section 9 (lepton mixing with $1 + c_0 F$).

## Predictions (written BEFORE running any code)

1. **Exact masses vs polished $\chi^2$ (`CRY-849`)**: Looking at `run1785/check_output.txt`, `lib84.py` returned a nonzero residual on the 4 quark mass ratios (`+0.083, +0.466, -0.176, -0.522` $\sigma$), meaning `chi2 = 0.60` came from **polishing** $(s_u, \delta_u, s_d, \delta_d)$ rather than holding the mass ratios strictly exact. Without polishing (exact mass ratios), the CKM observables will shift slightly and $\chi^2$ over the 5 CKM numbers will be slightly higher (~1.0–1.6 rather than 0.60, with largest residual ~0.7–1.0$\sigma$, still a hit). Also $J$ for $c_0$ will be $-3.18\times 10^{-5}$ (wrong sign relative to PDG $+3.16\times 10^{-5}$, though $\bar{c}_0$ gives $+3.18\times 10^{-5}$).
2. **Branches and discrete multiplicity**: Both sectors have all 4 sign branches $(+++), (-++), (+-+), (--+)$ with $|R|/(s^3|\prod \phi|) < 1$, giving 6 $\delta$ solutions per branch and $16 \times 12 = 192$ distinct CKM predictions (modulo common $2\pi/3$ shift). I predict **only 1 or at most a tiny handful** of these 192 discrete branch/root combinations hit PDG 2026 at $c_0$, specifically requiring the down sector on `-++` (negative lightest eigenvalue) and a specific $(\delta_u, \delta_d)$ pair, whereas `(+++, +++)` fails badly ($\chi^2 \gg 100$).
3. **Mass-scale sensitivity**: Switching from mixed-scale quark masses to consistent $\overline{\text{MS}}(M_Z)$ masses (where $m_c/m_t$ drops by a factor of ~2 and $m_s/m_b$ drops by ~16%) will break the $c_0$ fit strongly ($\chi^2 \gg 20$), showing that the "parameter-free" hit depends on the uncounted choice of mixed renormalization scales. Even switching just $m_b/m_s$ to PDG's matched ratio $53.88$ will noticeably degrade $\chi^2$.
4. **Selectivity & look-elsewhere**: The 14/121 rate in `run1785` is artificially inflated by centering the grid on the fit; over a broad box in $\mathbb{C}$ (and in the full $(A_u,\delta_u,A_d,\delta_d)$ branch space), the true hit area for $1 + c F$ is tiny ($\sim 10^{-5}$–$10^{-4}$ in the unit disk), confirming the island is sharp ($\pm 0.002$ rad in phase, $\pm 1.5\%$ in modulus), though $c_0$ itself was explicitly extracted post hoc from that island.
5. **CRY-850 exact identities and electron**: All exact algebraic/integral claims in Readings 1–6 (Gram spectrum $\{12, 4^3, 0^8\}$, $E_{12}$ Gauss sum $i\sqrt{3}$, $-\operatorname{Cov}(u, e^{-i\tau u}) = i e^{-i\pi/30} K$, Euler-Maclaurin phase $\pi/30$, $|\rho|^2 = 620$) will be confirmed identically. The electron incompatibility at $(\sqrt{2}, 2/9)$ will also be confirmed.

## Results

Scripts in `sims/batch4/CRY849_850/`: `verify_ckm.py` (outputs in `verify_ckm_output.txt`) and `verify_cry850.py` (outputs in `verify_cry850_output.txt`). All matrices, diagonalisations (`mpmath` 50-digit `eighe`, `numpy.linalg.svd`, `numpy.linalg.eigh`), E8 root constructions, lattice discriminant/Gauss sums, and `sympy` integrals were written from scratch without importing `run1780..run1786`.

### 1. Recomputed CKM observables and exact-mass vs polished $\chi^2$ (`CRY-849`)

- **With mass ratios genuinely held fixed (no polishing)** on the best of all 576 branch $\times$ root combinations (`u = +-+`, `d = +-+`, $\sigma_u = \sigma_d = +1$, $k_d - k_u \equiv 0 \pmod 3$), 50-digit `mpmath` and `numpy` SVD agree to $>10$ digits:
  - $|V_{us}| = 0.2185559154$ ($-9.86\sigma$ from PDG $0.22517 \pm 0.00068$),
  - $|V_{cb}| = 0.0417446914$ ($-0.21\sigma$),
  - $|V_{ub}| = 0.0040138363$ ($+2.79\sigma$),
  - $J = -3.2834453 \times 10^{-5}$ ($+0.95\sigma$ on $|J|$, opposite sign to PDG $+3.16\times 10^{-5}$),
  - $\delta = 1.1671397$ rad ($+0.53\sigma$).
  - **Total $\chi^2_{\text{exact}} = 106.185$** over the 5 CKM numbers ($\max|\text{res}| = 9.86\sigma$). Zero of the 192 distinct branch/root combinations hit PDG 2026 when mass ratios are held strictly exact!
- **Why `run1785` reported $\chi^2 = 0.60$:** `lib84.py` did **not** hold the mass ratios fixed; it ran `scipy.optimize.least_squares` polishing all 4 parameters $(s_u, \delta_u, s_d, \delta_d)$ against all 9 residuals using wide synthetic log tolerances `SIGQ = (0.20, 0.05, 0.10, 0.08)`:
  - Polishing reproduces `run1785`: $|V_{us}| = 0.225164$, $|V_{cb}| = 0.041945$, $|V_{ub}| = 0.003771$, $J = -3.1774\times 10^{-5}$, $\delta = 1.15901$, $\chi^2 = 0.599$, $\max|\text{res}| = 0.522$.
  - However, polishing achieves this by shifting $m_c/m_t$ by $+2.356\%$ ($+0.466$ in `SIGQ=5%`, but **$+6.09\sigma$** against PDG's real uncertainty $0.39\%$) and shifting $m_s/m_b$ by $-4.088\%$ ($-0.522$ in `SIGQ=8%`, but **$-18.33\sigma$** against PDG's real uncertainty $0.22\%$).
  - Polishing using real PDG mass-ratio uncertainties `(0.0324, 0.00387, 0.0150, 0.00767)` yields $\chi^2 = 29.53$, $\max|\text{res}| = 3.99\sigma$ ($m_s/m_b$ at $-3.99\sigma$, $|V_{us}|$ at $-2.64\sigma$, $m_d/m_b$ at $-2.08\sigma$).
  - Even optimizing $c \in \mathbb{C}$ directly with exact mass ratios gives a best possible $\chi^2_{\text{exact}} = 5.065$ at $c_{\text{ex}} = 0.031016 + 0.292217i$ (`|c| = 0.29386`, $\pi/2 - \arg c = 0.10574$).

### 2. Branch structure and factual error on the negative eigenvalue (`CRY-849`)

- All 4 sign branches $(+++), (-++), (+-+), (--+)$ exist with $|x| < 1$ in both sectors ($576/576$ valid exact-mass solves; $192$ distinct modulo common $2\pi/3$ shifts).
- **Factual error found in `CRY-849` / `run1785/lab_notes.md`:** Both records state *"The down type is on the branch with its lightest eigenvalue negative"* (`-++`). In fact, both `lib84.py` and `verify_ckm.py` sit on **`(+-+, +-+)`**: the eigenvalues are `u = [+0.01167, -0.28434, +3.27266]` and `d = [+0.11230, -0.49327, +3.38097]` (polished), i.e., **the second-lightest eigenvalue ($c$ and $s$) is negative in both sectors**, while the lightest eigenvalue ($u$ and $d$) is positive! On `(-++, -++)`, $\chi^2_{\text{exact}} = 28162.18$; on `(+++, -++)`, $\chi^2_{\text{exact}} = 31120.09$.

### 3. Uncounted free choices and quark mass scale sensitivity

- **Conjugate $c_0 \to \bar{c}_0$:** gives identical $\chi^2_{\text{exact}} = 106.185$ and $\chi^2_{\text{pol}} = 0.599$, flipping $J = -3.177\times 10^{-5} \to +3.177\times 10^{-5}$ (PDG 2026 has $J = +3.16\times 10^{-5} > 0$, so $c_0$ itself gives the opposite sign of $J$).
- **Copy-omission triangle choice:** 4 triangles exist from omitting one of the 4 copies; only `omit 4` ($F_u = (1,0,-1)$, $F_d = (3,2,1)$) hits ($\chi^2_{\text{pol}} = 0.60$), while `omit 1, 2, 3` give $\chi^2_{\text{pol}} = 7708, 13853, 10438$.
- **Edge orientation / hop convention / mass power:** Replacing cyclic $(2,0)$ edge orientation with $(0,2)$ gives $\chi^2_{\text{pol}} = 5072.88$; linear masses $m \propto |\lambda|$ give $\chi^2_{\text{exact}} = 19944$, $\chi^2_{\text{pol}} = 11.79$. Permuting the 3 edges simultaneously in both sectors leaves all eigenvalues/CKM invariant (6/6 identical).
- **Quark mass scale sensitivity:**
  - Mixed scales (`lib83/84`): $\chi^2_{\text{exact}} = 106.18$, $\chi^2_{\text{pol}} = 0.60$.
  - Replacing $m_t \to 162.50\text{ GeV}$ ($\overline{\text{MS}}(m_t)$) and $m_b/m_s \to 53.88$ (matched PDG): $\chi^2_{\text{exact}} = 605.75$ ($\max = 23.6\sigma$), $\chi^2_{\text{pol}} = 5.01$ ($\max = 2.06\sigma$).
  - Consistent $\overline{\text{MS}}(M_Z)$: $\chi^2_{\text{exact}} = 989.41$, $\chi^2_{\text{pol}} = 158.29$ ($\max = 10.26\sigma$); even refitting $c$ freely gives $\chi^2_{\text{pol}} = 150.03$.
  - Consistent $\overline{\text{MS}}(2\text{ GeV})$: $\chi^2_{\text{exact}} = 894.19$, $\chi^2_{\text{pol}} = 155.06$ ($\max = 10.14\sigma$).

### 4. Selectivity & look-elsewhere (`CRY-849`)

- Replicated `run1785`'s fit-centered 121-point grid across all 16 branches: `14/121` hits under `P` and `16/121` hits under `W` (the 2 extra `W` hits sit on branch `(--+, +-+)` at `m = 7/24`, `a = 1/9` and duplicate `2/9/2`, `max = 1.912`).
- Measured unclipped true 2-sigma island area on `(+-+, +-+)` in $(\mathrm{Re}\,c, \mathrm{Im}\,c)$ over `[0.024, 0.036] x [0.278, 0.298]` (step `2e-4`):
  - Polished (inflated `SIGQ`): `268` points, area $= 1.072 \times 10^{-5}$ (fraction $3.412 \times 10^{-6}$ of unit disk).
  - Exact masses: `36` points, area $= 1.440 \times 10^{-6}$ (fraction $4.584 \times 10^{-7}$ of unit disk), and $c_0$ is outside it.
- 1D 2-sigma windows at $c_0$ (polished): angle $\in [0.10340, 0.10620]$ (half-width $0.00140$ rad, tighter than `CRY-849`'s stated $\sim 0.002$ rad); modulus $\in [0.28280, 0.29500]$ (rel. half-width $\pm 2.11\%$, slightly wider than `CRY-849`'s stated $0.284$–$0.291$ / $\pm 1.5\%$).

### 5. Verification of `CRY-850`

- **Rewritings & 30 tick phases:** Verified $c_0 = e^{2\pi i \cdot 7/30}/\sqrt{12}$ and $c_0^2 = -(1/12) e^{-2\pi i/30}$. Among $m=0..29$, only $m=7$ and $m=23$ hit ($\chi^2_{\text{pol}} = 0.599$).
- **Electron (Part 0 & Section 8):** Confirmed all numbers: size 1 fails ($S = 2.2644, R = 0.4549, m_e = 13.86\text{ MeV}$); free $p$ fails on both `+++` ($p = 0.8139, m_e = 0.0124\text{ MeV}, m_\mu = 131.31\text{ MeV}$) and `-++` ($p = 0.8583, m_e = 1.118\text{ MeV}, m_\mu = 116.04\text{ MeV}$); free $(A_e, \delta_e) = (1.151024, 0.271921)$; quadratic $p(1 + c_0 F + c_2 F^2)$ joint fit gives quark $\chi^2 \ge 325.46$ (our scan found $325.46$ at $c_2 = +0.01166 - 0.01007i$, slightly lower than `run1786`'s $367.73$, still strongly excluded).
- **Readings 1–6 (exact):** Confirmed independently from constructed $E_8$ roots (240 roots, 12 neutral Higgs rank 4, eigenvalues $\{12:1, 4:3, 0:8\}$, not closed under reflections, eigenvector $\pm 1/\sqrt{12}$), $E_{12}$ tetrahedron ($s_1 \cdot \hat{s}_2 = -1/\sqrt{12}$), symbolic uniform covariance ($-\operatorname{Cov}(u, e^{-i\tau u}) = i e^{-i\tau/2} K$), Lie theory ($|\rho|^2 = 620$, $\sum f^2 = 1800$, E8 Coxeter thirtieths $\{\pm 1, \pm 7, \pm 11, \pm 13\}$), $E_{10}/E_{11}/E_{12}$ discriminant forms and Gauss sums ($\Gamma/(2|D|) = i/\sqrt{12}$ for $E_{12}$), Euler-Maclaurin ratio ($\arg = \pi/30$), and candidate scorings (`3a, 3b, 3e, 3h` fail; `3d, 6b, 3dd`, covariance form `K/sigma_A`, and `std(A)/tau` pass polished at $\chi^2_{\text{pol}} \approx 0.61$–$0.68$ but fail exact-mass at $\chi^2_{\text{exact}} = 84.7$–$130.3$).
- **Lepton mixing (Section 9):** Confirmed max $\sin^2\theta_{23} = 0.3664$ over the $36\times 121$ grid.

## Predictions scored

1. **Exact masses vs polished $\chi^2$:** **Failed in size — stronger discrepancy than predicted!** Predicted $\chi^2_{\text{exact}} \sim 1.0$–$1.6$; actual $\chi^2_{\text{exact}} = 106.185$ ($|V_{us}|$ off by $-9.86\sigma$). Polishing did not merely tweak an already-working exact-mass solution; it was essential to absorb a nearly $10\sigma$ tension in $|V_{us}|$ into inflated synthetic mass tolerances (`-18.3\sigma` in real PDG $m_s/m_b$ error). Predicted $J < 0$ at $c_0$ held ($-3.28\times 10^{-5}$ exact, $-3.18\times 10^{-5}$ polished).
2. **Branches:** Predicted 576 candidates / 192 distinct held. **Branch identity prediction failed** (because I initially trusted `CRY-849`'s text saying `-++`): the winning branch is `(+-+, +-+)` (charm and strange eigenvalues negative), NOT `-++`, and **zero** of the 192 exact-mass combinations hit PDG 2026!
3. **Mass-scale sensitivity:** **Held** ($\overline{\text{MS}}(M_Z)$ gives $\chi^2_{\text{exact}} = 989.41$, $\chi^2_{\text{pol}} = 158.29$, and even refitting $c$ fails at $\chi^2 = 150.03$; matched $m_b/m_s = 53.88$ with $m_t(m_t) = 162.5$ degrades $\chi^2_{\text{exact}}$ to $605.75$ and $\chi^2_{\text{pol}}$ to $5.01$).
4. **Selectivity & look-elsewhere:** **Held** (unclipped polished island area $1.072\times 10^{-5}$, exact-mass island $1.440\times 10^{-6}$).
5. **CRY-850 exact identities & electron:** **Held** completely.

## Limits & Slips

- Initial `verify_ckm.py` grid scan assumed `CRY-849`'s claim of `-++` was accurate and got 0 hits on the fine scan; immediately caught when checking `P['bu'], P['bd']` (`+-+, +-+`) and re-ran with `(+-+, +-+)`.
- Initial `verify_cry850.py` `sympy` trig comparison failed assertion on mixed `exp`/`sin` representation; rewritten symbolically over positive $\tau$, which passed cleanly.
- All `MS-bar` checks use standard textbook/PDG running values; the exact 2-loop QCD running from PDG thresholds would slightly refine $m_q(M_Z)$ by $\sim 1$–$2\%$, which does not alter the $\chi^2 \sim 150$ failure at $M_Z$.

