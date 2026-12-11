# Run 2121 Lab Notes: Where 1/137 Appears in the Refined Framework (and Whether It Appears)

Date: 2026-12-07 | Runtime: 24.83s (`OMP/OPENBLAS/MKL/VECLIB/NUMEXPR_NUM_THREADS=1`, pure float64) | Script: `sims/run2121/run.py` | Output: `sims/run2121/out.txt`, `sims/run2121/results.json`.

## Searched First (Firm Rule)
Two searches each with `.venv/bin/python scripts/registry.py find` and `.venv/bin/python scripts/seen.py`:
1. `registry.py find 137 alpha fine structure` and `seen.py 137 alpha fine structure`
2. `registry.py find coupling electromagnetic weinberg electric charge` and `seen.py coupling weinberg electric charge`
Plus `notes/core/BLANKS.md`, `paper/article.tex`, `notes/batch3/TheTopCoupling.md`, and recent runs `sims/run2114`, `sims/run2118`, `sims/run2120`.

What was found before running:
- `CRY-152` (open summit, fine-structure constant; `RG_scaling_degeneracy` leaves overall $a_0$ free).
- `CRY-010`, `CRY-206`, `CRY-402` (exact $E_8$ tree ratio $\sin^2\theta_W = 3/8$, $k_Y = 5/3$; blind scoreboard 0 non-accidental hits to $\alpha_{\mathrm{EM}}$).
- `CRY-837` and `notes/batch3/TheTopCoupling.md` (33 pre-tower framework numbers tested at 1-loop: 0/66 hits within 15%; SM requires $\alpha_U^{-1} \approx 41.5\text{--}42.4$; verdict `OUT OF REACH`).
- `run1777` (induced gauge coupling $1/\alpha(\Lambda)=0$ excluded for $SU(3)$ and $SU(2)$ under the PAIR rule).
- `CRY-1566` / `run1934` ("one dot in thirty" $\alpha_U = 1/30$ misses SM3 by $-29\%$, and with free $E_8$ content every integer $19\text{--}41$ fits; `B 47` and `B 48` remain open in `notes/core/BLANKS.md`).
- `CRY-1574` (`B 64`: Koide $2/9$ shortfall $7.88\times 10^{-7}$ vs post-hoc $2\alpha^3 = 7.77\times 10^{-7}$, 9–17% chance, no mechanism).
- **What is NEW relative to `CRY-837` / `CRY-1566`:** The Stage 1–4 zero-parameter mass identity (`run2113`–`run2120`), which introduces $\lambda_\infty = \rho$, $D(m)$, $\phi^2$, $B = 10/\cos\delta$ with $\delta = (g_2^2 + g_3^2)/8$, $w_d/w_\ell$, and the gravity-locked matching scale $\mu_{\mathrm{lock}} = M_{\mathrm{cell}}^8 / M_1 = 7.9225\times 10^{15}\text{ GeV}$ (which already inversely predicted $\alpha_s(M_Z) = 0.1180 \pm 0.0005$ in `run2118`).

## Tested
1. **Part A:** Exact 3-loop SM gauge couplings $(g_1, g_2, g_3)$, $(\alpha_1^{-1}, \alpha_2^{-1}, \alpha_3^{-1})$, $\alpha_{\mathrm{EM}}^{-1}$, $\sin^2\theta_W$, $\delta_0 = (g_2^2+g_3^2)/8$, $w_d/w_\ell$, and unification gaps across all refined-framework scales ($q^2=0$, $M_Z$, $M_t$, $M_{ss}$, $\mu_{12}$, $\mu_{13}$, $\mu_{\mathrm{lock}}$, $10^{16}$, $\mu_{23}$, $M_P^{\mathrm{red}}$, $M_{\mathrm{cell}}^8$, $M_P$), plus exact $D(m)$ values (`nl.DIST`).
2. **Part B:** Inverse Stage 1–4 solve at self-consistent $\mu_{\mathrm{lock}}$: (B.1) 1D scan and root-finding for $\alpha_{\mathrm{EM}}^{-1}(M_Z) \in [80, 180]$ converted to $\alpha_{\mathrm{EM}}^{-1}(0)$ at fixed $(\sin^2\theta_W(M_Z), \alpha_s(M_Z), M_t)$; (B.2) full 3D Jacobian and SVD wrt $(\ln\alpha_{\mathrm{EM}}^{-1}(M_Z), \ln\sin^2\theta_W(M_Z), \ln\alpha_s(M_Z))$ plus 2D profile over $(\alpha_{\mathrm{EM}}^{-1}(M_Z), \sin^2\theta_W(M_Z))$.
3. **Part C:** 1-loop $E_8$ threshold unification at $\mu_{\mathrm{lock}}$ and $M_{\mathrm{cell}}^8$ scanning $(n_D, n_T, n_X)$ across 8 named tower scales ($M_{ss}, \mu_{\mathrm{lock}}/B, \mu_{\mathrm{lock}}/M_2, \mu_{\mathrm{lock}}/D(25), \mu_{\mathrm{lock}}/D(38), \mu_{\mathrm{lock}}/M_1, M_{\mathrm{cell}}^8/M_1^2, v_H$) plus continuous threshold solve for exact $\alpha_1=\alpha_2=\alpha_3$.
4. **Part D:** Pre-registered anti-numerology audit of 32 framework invariants (77 candidate values including reciprocals) against 12 direct gauge targets (924 pairs) with look-elsewhere Poisson expectation, 1-loop and 3-loop SM propagation of UV candidates $\alpha_U^{-1} \in [15, 70]$ with $\sin^2\theta_W = 3/8$ from $\mu_{\mathrm{lock}}$ and $M_{\mathrm{cell}}^8$ to $q^2=0$, and PDG 2026 check of `CRY-1574`.

## Pre-Run Predictions & Audit
- **P1 (Part A):** At $\mu_{\mathrm{lock}}$, 3L SM gives $(\alpha_1^{-1}, \alpha_2^{-1}, \alpha_3^{-1}) \approx (37.9, 45.5, 44.8)$, $\alpha_{\mathrm{EM}}^{-1} \approx 108.6$, $\sin^2\theta_W \approx 0.419$; at $M_{\mathrm{cell}}^8$, $(33.2, 49.0, 52.7)$, $\alpha_{\mathrm{EM}}^{-1} \approx 104.4$. **PASSED** (`(37.875, 45.487, 44.760)`, `108.613`, `0.41880`; `(33.233, 49.017, 52.675)`, `104.404`).
- **P2 (Part B):** Freeing $\alpha_{\mathrm{EM}}^{-1}(M_Z)$ alone constrains $\alpha_{\mathrm{EM}}^{-1}(0)$ into $\sim 125\text{--}150$ via $\delta$ and $\kappa_0 = 3/5$, while freeing $(\alpha_{\mathrm{EM}}^{-1}(M_Z), \sin^2\theta_W(M_Z))$ exposes a near-flat direction (weak $g_1$ dependence). **PASSED** (1D $\chi^2_{16}$ min gives $132.573_{-2.336}^{+2.379}$, $\kappa_0 = 3/5$ gives $137.035$; 3D SVD mode 3 has $\sigma_{\mathrm{pull}} = 6.105$ vs $377.204$ and $\sigma_{\mathrm{lock}} = 0.0330$ vs $1.5090$, pointing along $(+0.374, -0.927, -0.036)$ with $-0.836$ along $\alpha_1^{-1}$).
- **P3 (Part C):** High-scale $E_8$ thresholds ($\ge \mu_{\mathrm{lock}}/M_1$) will NOT close the $7.6$-unit $\alpha_2^{-1}-\alpha_1^{-1}$ gap at $\mu_{\mathrm{lock}}$ with 1–2 extra doublets. **PASSED** (best named-scale spread is $17.31\%$ at $\mu_{\mathrm{lock}}/B$ with $n_D=6$; exact $\alpha_1=\alpha_2$ needs unphysical $M_D = 10^{-140}$ to $10^{-10}\text{ GeV}$).
- **P4 (Part D):** Direct and propagated invariant comparisons match look-elsewhere Poisson expectation and give 0 hits $< 0.2\%$ on $137.036$. **PASSED** ($0$ direct hits $< 1\%$ against $1.29$ expected; $0$ propagated hits $< 1\%$ — closest is $4\pi(3G_0-1) = 39.956$ giving $+1.05\%$ in 1L from $M_{\mathrm{cell}}^8$ and $-1.34\%$ in 3L from $\mu_{\mathrm{lock}}$, both failing $\sin^2\theta_W(M_Z)$ and $\alpha_s(M_Z)$).

## Key Results
1. **Part A (Scale Anatomy):**
   - PDG 2026: $\alpha_0^{-1} = 137.035999177 \to \alpha_{\overline{\mathrm{MS}}}^{-1}(M_Z) = 127.961218$ (QED shift $= 9.074781$).
   - $\mu_{\mathrm{lock}} = 7.9225\times 10^{15}\text{ GeV}$ ($\log_{10} = 15.899$): $(\alpha_1^{-1}, \alpha_2^{-1}, \alpha_3^{-1}) = (37.875, 45.487, 44.760)$, $\alpha_{\mathrm{EM}}^{-1} = 108.613$, $\sin^2\theta_W = 0.41880$, $\delta_0 = 0.06963$, $w_d/w_\ell = 1.3935$.
   - $M_{\mathrm{cell}}^8 = 9.3125\times 10^{18}\text{ GeV}$ ($\log_{10} = 18.969$): $(33.233, 49.017, 52.675)$, $\alpha_{\mathrm{EM}}^{-1} = 104.404$, $\sin^2\theta_W = 0.46949$, $\delta_0 = 0.06187$, $w_d/w_\ell = 1.2637$.
   - $\mu_{12}$ ($\alpha_1^{-1} = \alpha_2^{-1} = 42.203$, exact $\sin^2\theta_W = 3/8$) sits at $\log_{10} = 13.038$ ($1.09\times 10^{13}\text{ GeV}$), with $\alpha_3^{-1} = 37.376$ and $\alpha_{\mathrm{EM}}^{-1} = 112.541$.
   - Exact $D(m) = \prod_{j=13}^m \lambda_j$: $D(13) = 1.28063816$, $D(18) = 4.87584265$, $D(25) = 34.32150836$, $D(38) = 1324.51846309$.
2. **Part B (Stage 1–4 Inverse Constraint & Flat Direction):**
   - Holding $(\sin^2\theta_W(M_Z), \alpha_s(M_Z), M_t)$ fixed at PDG 2026 values:
     - $\min \chi^2_{16} = 24.47$: $\alpha_{\mathrm{EM}}^{-1}(0) = 132.573$ ($1\sigma$ $[130.237, 134.952]$, $-3.26\%$ vs $137.036$).
     - $\delta_0 = \delta_{\mathrm{opt}}$: $\alpha_{\mathrm{EM}}^{-1}(0) = 131.869$ ($-3.77\%$).
     - $\kappa_0 = 3/5$: $\alpha_{\mathrm{EM}}^{-1}(0) = 137.035$ ($-0.00\%$). This is the exact inverse of `run2118`'s $M_t(\mathrm{pole}) = 172.604\text{ GeV}$ prediction, i.e., one relation among $(\alpha_{\mathrm{EM}}, \sin^2\theta_W, \alpha_s, M_t)$, not an independent determination of $1/137$.
     - $\tan\beta_{\mathrm{opt}} = \pi$: $\alpha_{\mathrm{EM}}^{-1}(0) = 139.460$ ($+1.77\%$).
   - 2D profile over $(\alpha_{\mathrm{EM}}^{-1}(M_Z), \sin^2\theta_W(M_Z))$ confirms a flat valley of $\chi^2_{16} \approx 27\text{--}31$ along nearly constant $g_2$ ($\alpha_2^{-1} = \sin^2\theta_W \cdot \alpha_{\mathrm{EM}}^{-1} \approx 26\text{--}30$): e.g., $(145.0, 0.180) \to 28.11$, $(127.95, 0.210) \to 27.31$, $(127.95, 0.23122) \to 27.72$, $(110.0, 0.260) \to 30.66$. Stage 1–4 constrains $(g_3, g_2)$ strongly ($\sigma = 377.2, 62.5$) and leaves $g_1$ ($\sigma = 6.1$) 10–62x weaker.
3. **Part C (E8 Threshold Unification):**
   - At $\mu_{\mathrm{lock}}$ and $M_{\mathrm{cell}}^8$, no combination of $(n_D \le 6, n_T \le 6, n_X \le 1)$ at any named tower scale closes the $\alpha_2^{-1}-\alpha_1^{-1} = +7.61$ (or $+15.78$) gap; best spread is $17.31\%$ at $\mu_{\mathrm{lock}}$ and $39.99\%$ at $M_{\mathrm{cell}}^8$.
4. **Part D (Anti-Numerology & UV Propagation):**
   - Direct hits $< 1\%$: $0 / 924$ (expected $1.29$).
   - Propagated from $\mu_{\mathrm{lock}}$ with $\sin^2\theta_W = 3/8$: exact $\alpha_U^{-1}$ to hit $137.036$ is $40.6658$ (3L SM), which gives $\sin^2\theta_W(M_Z) = 0.19418$ and $\alpha_s(M_Z) = 0.2327$. Closest pre-registered candidates are $4\pi(3G_0-1) = 39.9562$ ($\alpha_0^{-1} = 135.193$, $-1.34\%$, $\sin^2\theta_W = 0.19157$, $\alpha_s = 0.2824$) and $\rho^{13} = 38.6905$ ($131.941$, $-3.72\%$). All candidates $\le 34.32$ ($D(25), 30, \rho^{12}, 8\pi, 24$, etc.) hit a QCD Landau pole above $M_Z$ in 3L SM.
   - `CRY-1574` Koide shortfall check (PDG 2026 $m_e, m_\mu$, $A=\sqrt{2}$): $\delta_{\mathrm{fit}} = 0.2222220471$, relative shortfall $7.8817\times 10^{-7}$ vs $2\alpha(0)^3 = 7.7719\times 10^{-7}$ ($+1.41\%$ difference; post-hoc lead, no mechanism).

## Slips & Debugging Notes
- First draft crashed in Part D.2 on `OverflowError` because $\alpha_U^{-1} \le 34.32$ hits the QCD Landau pole before reaching $M_Z$ in 3L SM running; fixed by computing exact 1-loop analytic EW running alongside guarded 3-loop SM running.
- Second draft hit a `brentq` bracket error on `CRY-1574`'s Koide phase because $1 + \sqrt{2}\cos(\delta + 2\pi/3)$ crosses zero at $\delta = \pi/12 = 0.2618$; narrowed bracket from `[0.15, 0.30]` to `[0.15, 0.25]`.

## Limits
- Part C uses 1-loop sharp thresholds only (2-loop threshold shifts are $\lesssim 1\%$ and cannot bridge a $17\%$–$40\%$ gap).
- Part B holds $M_t = 172.60\text{ GeV}$ and fermion/CKM inputs fixed at PDG 2026 central values when inverting $\alpha_{\mathrm{EM}}^{-1}(M_Z)$; if $M_t$ is also floated, the $\kappa_0 = 3/5$ relation becomes a surface relating $(\alpha_{\mathrm{EM}}^{-1}, \sin^2\theta_W, \alpha_s, M_t)$.
- Computed in float64; no Lean theorems claimed.

## Verdict
**Does $1/137$ appear in our refined framework? NO — not as an independent prediction.**
- **Where it would appear:** At three structural places: (1) UV normalization $\alpha_U^{-1}$ of the $E_8$ kinetic / link-turn action at $\mu_{\mathrm{lock}}$ or $M_{\mathrm{cell}}^8$ (`B 47`), (2) the UV-to-IR running from $\mu_{\mathrm{lock}}$ down to $M_Z$ and $q^2=0$ (`B 48`, which requires closing the $\alpha_2^{-1}-\alpha_1^{-1}=+7.61$ unification gap), and (3) the Stage 3 gauge-tilt $\delta = (g_2^2 + g_3^2)/8$ and $\kappa_0 = 3/5$ boundary condition at $\mu_{\mathrm{lock}}$.
- **What actually happens:** Stage 1–4 tightly constrains $g_3$ and $g_2$ (delivering $\alpha_s(M_Z) = 0.1180$ and one relation among $(\alpha_{\mathrm{EM}}, \sin^2\theta_W, \alpha_s, M_t)$ that hits $137.035$ when the other three are fixed), but has a flat valley along hypercharge $g_1$; $E_8$ thresholds at high tower scales cannot unify the couplings at $\mu_{\mathrm{lock}}$ or $M_{\mathrm{cell}}^8$; and 0/924 direct invariant pairs or propagated UV candidates reproduce $\alpha_0^{-1} = 137.036$ alongside $\sin^2\theta_W(M_Z)$ and $\alpha_s(M_Z)$. Two missing rules stand out clearly: an action-level normalization fixing $\alpha_U$ (or $g_1$) at the UV boundary (`B 47`), and the light-spectrum / threshold structure needed to bridge $E_8$'s $\sin^2\theta_W = 3/8$ to $M_Z$ (`B 48`).
