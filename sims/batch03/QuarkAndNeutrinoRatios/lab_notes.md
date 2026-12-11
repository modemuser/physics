# Lab Notes: B7 QuarkAndNeutrinoRatios

## Searched first
- `.venv/bin/python scripts/registry.py find quark koide neutrino` -> 27 records, including `CRY-648`, `CRY-670`, `CRY-725`, `CRY-728`, `MAT-090`.
- `.venv/bin/python scripts/seen.py quark mass ratio` -> hits in `registry/results/crystal.jsonl` (`CRY-348`, `CRY-406`, `CRY-435`, `CRY-436`, `CRY-648`, `CRY-670`, `CRY-725`, `CRY-728`) and `sims/run1593`, `sims/run1594`, `sims/run1604`.
- `.venv/bin/python scripts/registry.py find phase delta 2/9` -> 100 records, including `WAL-157`, `MAT-112`, `CRY-406`, `CRY-648`, `CRY-670`, `CRY-725`, `CRY-728`.
- `.venv/bin/python scripts/seen.py neutrino oscillation splitting` -> hits in `MAP.md` (`CRY-349`), `CRY-725`, `notes/hostile-read-2026-12-01-evening.md`, `sims/run1291/lab_notes.md`.
- Read in full: `CRY-725`, `CRY-728`, `CRY-670`, `CRY-348`, `CRY-349` from `registry/results/crystal.jsonl`; `notes/two-ninths-dossier.md` (especially Section 7); `notes/hostile-read-2026-12-01-evening.md`; and scripts `sims/run1745/tB.py`, `sims/run1745/tC.py`, `sims/run1747/runD.py`.

Key facts from prior records:
- `CRY-725` used mixed-scale masses (`u, d, s` at 2 GeV; `c(mc)`, `b(mb)`, `t(pole)`) and rough $M_Z$ masses from memory, giving up-type `Q = 0.849` (`0.889` at $M_Z$), `A^2 = 3.09`, `delta = 0.0745`, and down-type `Q = 0.731` (`0.746` at $M_Z$), `A^2 = 2.39`, `delta = 0.110`.
- `CRY-728` noted rough 1-loop running windows `p_down in [0.597, 0.618]` and `p_up in [0.773, 0.833]` (or `0.747` to `0.833` in `runD.py`), and tested 58 hop-share candidates, concluding that `p = 3/5` (down) and `p = 5/6` (up) and `delta = (2/9)*(1, 1/2, 1/3)` are at chance level.
- `CRY-725` and `hostile-read-2026-12-01-evening.md` note for neutrinos that `delta = 2/9` gives splitting ratio `0.0035` vs `0.0296`, normal ordering needs `delta = 0.4783` (one negative $\sigma_n$), and `2/9 + pi/12` gives `0.0308`.

## Tested
1. **Consistent MSbar QCD RG running (3-loop beta and gamma_m, 2-loop threshold matching at `m_c` and `m_b`)**:
   - Inputs (`from memory, to be checked`):
     - $m_u(2\,\text{GeV}) = 2.16^{+0.49}_{-0.26}$ MeV
     - $m_d(2\,\text{GeV}) = 4.70^{+0.48}_{-0.35}$ MeV
     - $m_s(2\,\text{GeV}) = 93.5 \pm 0.8$ MeV
     - $m_c(m_c) = 1.27 \pm 0.02$ GeV
     - $m_b(m_b) = 4.18 \pm 0.03$ GeV
     - $m_t(m_t) = 162.5 \pm 1.5$ GeV (also cross-checked against 3-loop pole-to-MSbar conversion from $m_t^{\text{pole}} = 172.57 \pm 0.29$ GeV)
     - $\alpha_s(M_Z) = 0.1180 \pm 0.0009$, $M_Z = 91.1876$ GeV, top scale $\mu_t = 172.6$ GeV.
   - Run all six MSbar quark masses consistently to the three common scales $\mu \in \{2\,\text{GeV}, M_Z = 91.1876\,\text{GeV}, 172.6\,\text{GeV}\}$, propagating asymmetric light-quark and symmetric heavy-quark + $\alpha_s$ uncertainties via Monte Carlo ($N = 100{,}000$) and comparing with 1-loop running and `CRY-725` mixed-scale inputs.
   - Note on $m_t$ below threshold: in pure QCD MSbar with $n_f=5$ between $m_b$ and $m_t$ and $n_f=4$ below $m_b$, running $m_t$ as a formal MSbar parameter (like an effective Yukawa $\times v/\sqrt{2}$ without EW running) keeps all ratios nearly scale-invariant across the three scales; we will also check the effect of SM top-Yukawa + EW running between $M_Z$ and $172.6$ GeV as a systematic cross-check.
2. **Koide circulant inversion and error bands**:
   - Exact 30-digit (`mpmath`) inversion of $\sqrt{m_j} \propto \sigma_j = 1 + A\cos(\delta + 2\pi j/3)$ for central values in the lepton ordering convention (`signs = (+1,+1,+1)`), plus MC 1-$\sigma$ (16th–84th percentile) and 2-$\sigma$ (2.5th–97.5th percentile) bands for $(Q, p = (3Q-1)/2, A, A^2, \delta)$ at each of the three scales. Also check the `(-1,+1,+1)` sign branch.
3. **Candidate testing and look-elsewhere / chance probability**:
   - Hop shares ($k_{\text{hop}} = 3$): $p \in \{1/2, 3/5, 5/6\}$ (i.e. $Q \in \{2/3, 11/15, 8/9\}$).
   - Phases ($k_{\text{phase}} = 3$ distinct values): $\delta \in \{2/9, 1/9, 2/27\}$ (noting $\delta = (2/9)\cdot(1, 1/2, 1/3)$ gives the exact same 3 values).
   - Check each candidate against 1-$\sigma$ and 2-$\sigma$ bands at every scale, one scale, or none, and evaluate both single-candidate and multi-candidate chance probabilities.
4. **Neutrino mass-squared splitting ratio**:
   - Test $\sqrt{m_n} \propto 1 + \sqrt{2}\cos(\delta + 2\pi n/3)$ (allowing signed $\sigma_n$ with $m_n \propto \sigma_n^2$) against remembered $r = \Delta m^2_{21} / |\Delta m^2_{31}| = 0.0296 \pm 0.0008$ (NO) and $0.0299 \pm 0.0008$ (IO) (`from memory, to be checked`).
   - Evaluate at $\delta = 2/9$ and $\delta = 2/9 + \pi/12$, find all exact $\delta \in [0, \pi/3]$ solutions (and symmetry copies in $[0, 2\pi)$) with 1-$\sigma$/2-$\sigma$ bands, predicted masses $(m_1, m_2, m_3)$ and $\sum m_\nu$, and compute candidate count $k$ and chance probability.

## Predicted (written before computing)
1. **Scale stability of common-scale MSbar quark ratios:** Because pure QCD running is flavour-blind (identical anomalous dimension $\gamma_m(\alpha_s, n_f)$ for all active quarks), running all six quarks consistently to a common MSbar scale $\mu \in \{2\,\text{GeV}, M_Z, 172.6\,\text{GeV}\}$ will yield nearly identical $(Q, p, A^2, \delta)$ at all three scales (varying only at the $\lesssim 0.2\%$ level from 2-loop threshold matching, or $\sim 1\%$ if SM top-Yukawa running is added between $M_Z$ and $m_t$). Specifically:
   - Down-type at all three common scales: $Q \approx 0.746\text{--}0.750$, $p \approx 0.619\text{--}0.625$, $A^2 \approx 2.48\text{--}2.50$, $\delta \approx 0.101\text{--}0.105$. (Higher $Q$ and lower $\delta$ than `CRY-725`'s mixed-scale `0.731, 0.110` because $m_b(\mu)/m_s(\mu)$ is $\sim 52\text{--}53$ at a common scale vs `4183/93.5 = 44.7` in mixed scales.)
   - Up-type at all three common scales: $Q \approx 0.888\text{--}0.892$, $p \approx 0.832\text{--}0.838$, $A^2 \approx 3.33\text{--}3.35$, $\delta \approx 0.056\text{--}0.060$. (Higher $Q$ and lower $\delta$ than `CRY-725`'s mixed-scale `0.849, 0.0745` because $m_t(\mu)/m_c(\mu)$ is $\sim 265\text{--}275$ at a common scale vs `172570/1273 = 135.6` in mixed scales.)
2. **Candidate tests against 1-sigma and 2-sigma bands:**
   - $p = 1/2$ ($Q = 2/3$): **none** (excluded by $>20\sigma$ at all three scales for both up and down).
   - $p = 3/5 = 0.600$ ($Q = 11/15 = 0.7333$) for down-type: **none** at common MSbar scales (will lie roughly $3\text{--}5\sigma$ below $p_{\text{down}} \approx 0.620 \pm 0.005$ at all three scales; it only matched the mixed-scale convention).
   - $p = 5/6 = 0.8333$ ($Q = 8/9 = 0.8889$) for up-type: **every scale** within 1-$\sigma$ (or very close to 1-$\sigma$, as $p_{\text{up}} \approx 0.834 \pm 0.006$ at all three scales).
   - $\delta = 2/9 = 0.2222$: **none** (excluded by $>15\sigma$ at all three scales for both up and down).
   - $\delta = 1/9 = 0.1111$: for down-type, **none** in 1-$\sigma$ (expected $\sim 1.3\sigma$ above $\delta_{\text{down}} \approx 0.103 \pm 0.006$, possibly inside 2-$\sigma$ at every scale).
   - $\delta = 2/27 = 0.0741$: for up-type, **none** in 1-$\sigma$ (expected $\sim 1.8\text{--}2.3\sigma$ above $\delta_{\text{up}} \approx 0.058 \pm 0.008$, borderline 2-$\sigma$ at every scale).
   - Furthermore, at $(p = 5/6, \delta = 2/27)$, $\sigma_{\text{light}} = 1 + \sqrt{10/3}\cos(2/27 + 2\pi/3) < 0$, so on the physical positive-root branch it does not even realize $Q = 8/9$.
   - Thus the apparent proximity of `(3/5, 1/9)` and `(5/6, 2/27)` in `CRY-725` is largely an artifact of mixing scales (`2 GeV`, `m_c`, `m_b`, `pole`), and even where $p = 5/6$ lands inside the band at all three common scales, it is indistinguishable from chance across the tested candidates.
3. **Neutrinos:**
   - $\delta = 2/9$: gives $r_{\text{NO}} \approx 0.00354$ (fails $0.0296 \pm 0.0008$ by $>30\sigma$).
   - $\delta = 2/9 + \pi/12 \approx 0.4840$: gives $r_{\text{NO}} \approx 0.0308$ (about $+1.5\sigma$ from $0.0296 \pm 0.0008$: outside 1-$\sigma$, inside 2-$\sigma$), with one negative $\sigma_n$ and $\sum m_\nu \approx 0.059$ eV.
   - Exact NO solution in $(0, \pi/3)$: $\delta_{\text{NO}} \approx 0.478 \pm 0.004$.
   - Exact IO solution in $(0, \pi/3)$: exists near $\delta_{\text{IO}} \approx \pi/3 - 0.005 \approx 1.042$ (with two large nearly degenerate masses $\sim 0.05$ eV and $\sum m_\nu \approx 0.10$ eV).
   - Neither named phase ($\delta = 2/9$ or post-hoc $2/9 + \pi/12$) falls inside 1-$\sigma$ (and $2/9 + \pi/12$ was discovered post-hoc in `CRY-725` anyway), so neutrinos are at best a weak post-hoc `LEAD` (or `DIFFERENT` for $\delta = 2/9$ itself).

## Results
- **Consistent 3-loop MSbar QCD running (`2 GeV`, `M_Z = 91.1876 GeV`, `m_t = 172.6 GeV`):**
  - $\alpha_s$: `0.30010` (`2 GeV`), `0.22434` (`m_b`), `0.11800` (`M_Z`), `0.10764` (`m_t`).
  - Up-type `(u, c, t)` in MeV: `(2.1600, 1095.59, 293800.4)` at `2 GeV`; `(1.2525, 635.30, 170368.1)` at `M_Z`; `(1.1891, 603.13, 161740.1)` at `m_t`.
  - Down-type `(d, s, b)` in MeV: `(4.7000, 93.500, 4941.39)` at `2 GeV`; `(2.7254, 54.219, 2865.40)` at `M_Z`; `(2.5874, 51.473, 2720.28)` at `m_t`.
  - Cross-checks: 3-loop pole-to-MSbar conversion of $m_t^{\text{pole}} = 172.57\,\text{GeV}$ gives $m_t(m_t) = 162.970\,\text{GeV}$ (within $0.3\sigma$ of $162.5 \pm 1.5\,\text{GeV}$, shifting $p_{\text{up}}$ to `0.83072`). SM 1-loop top-Yukawa running from $M_Z$ to $m_t$ shifts $m_t$ by $-0.53\%$, shifting $p_{\text{up}}$ to `0.83009` and $\delta_{\text{up}}$ to `0.05230`.
- **Koide parameters & $100{,}000$-sample MC bands (identical across all 3 pure-QCD common scales):**
  - Up-type (`(+1,+1,+1)`): $Q = 0.886989$ (`1s [0.88543, 0.88824]`, `2s [0.88403, 0.88968]`), $p = 0.830484$ (`1s [0.82814, 0.83236]`, `2s [0.82604, 0.83451]`), $A = 1.82262$, $A^2 = 3.32194$, $\delta = 0.052153$ (`1s [0.05126, 0.05286]`, `2s [0.05044, 0.05366]`, std `0.000804`).
  - Down-type (`(+1,+1,+1)`): $Q = 0.747076$ (`1s [0.74470, 0.74869]`, `2s [0.74266, 0.75057]`), $p = 0.620615$ (`1s [0.61705, 0.62303]`, `2s [0.61399, 0.62586]`), $A = 1.57558$, $A^2 = 2.48246$, $\delta = 0.100575$ (`1s [0.09887, 0.10171]`, `2s [0.09741, 0.10308]`, std `0.001421`).
  - Mixed-scale comparison (`CRY-725`): `up` gives `Q=0.84894, p=0.77341, A^2=3.0936, delta=0.07442`; `down` gives `Q=0.73122, p=0.59683, A^2=2.3873, delta=0.11016`.
- **Candidate evaluation (`k_hop = 3` values: `1/2, 3/5, 5/6`; `k_phase = 3` distinct values: `2/9, 1/9, 2/27`):**
  - Hop shares: `1/2` (`NONE`, $z = -156.2$ up, $-40.5$ down); `3/5` (`NONE`, $z = -108.9$ up, $-6.92$ down); `5/6` (`NONE` in 1$\sigma$, `EVERY` scale in 2$\sigma$ for up-type at $z = +1.35\sigma$, `NONE` for down at $+71.4\sigma$). Chance of $\ge 1$ 2$\sigma$ hit across 6 hop-share tests: `5.95%` on $[0, 1]$ (`11.6%` on $[1/2, 1]$).
  - Phases: `2/9` (`NONE`, $z = +211.5$ up, $+85.6$ down); `1/9` (`NONE`, $z = +73.3$ up, $+7.41$ down); `2/27` (`NONE`, $z = +27.26$ up, $-18.65$ down). Zero 1$\sigma$ or 2$\sigma$ hits out of 6 tests.
  - Joint `(p=5/6, delta=2/27)` gives negative $\sigma_{\text{light}} = -0.0274$, physical $Q = 0.85730 \neq 8/9$, and mass ratios `(56.95, 186.32)` vs M_Z `(507.22, 268.17)`.
- **Neutrinos (`A = sqrt(2)`, $m_n \propto \sigma_n^2$):**
  - `delta = 2/9`: $r_{\text{NO}} = 0.003535$ ($-32.58\sigma$), $r_{\text{IO}} = 0.996465$ ($+1208\sigma$).
  - `delta = 2/9 + pi/12 = 0.48402`: $r_{\text{NO}} = 0.030839$ ($+1.55\sigma$, outside 1$\sigma$, inside 2$\sigma$), masses `(0.000379, 0.008815, 0.050151)` eV, $\sum m_\nu = 0.05935$ eV; $r_{\text{IO}} = 0.96916$.
  - Exact NO solution in $[0, \pi/3]$: $\delta_{\text{NO}} = 0.478293$ (`1s [0.47448, 0.48202]`, `2s [0.47058, 0.48565]`), masses `(0.000361, 0.008636, 0.050151)` eV, $\sum m_\nu = 0.05915$ eV, $\sigma_1 = -0.1915 < 0$. Post-hoc proximity of $2/9 + \pi/12$ (`0.00573` rad) has chance `1.09%` (`2.18%` for $k=2$).
  - Exact IO solution in $[0, \pi/3]$: $\delta_{\text{IO}} = 1.041927$ (`1s [1.04178, 1.04207]`, `2s [1.04164, 1.04221]`), masses `(0.002925, 0.049314, 0.050066)` eV, $\sum m_\nu = 0.10230$ eV, $\sigma_1 = -0.4142 < 0$. Neither named candidate is close.

## Slips
- First script run had `p = A^2 / 2` instead of `p = A^2 / 4` (doubling `p` and corrupting `Q_signed`), and a non-vectorized MC loop; killed, fixed to `p = A^2 / 4` and vectorized with NumPy for `N = 100,000`.
- Initial IO chance probability print was unbounded (`1.0655`); clamped to `min(1.0, ...)`.
- Pre-run prediction for $\sigma(\delta_{\text{up}}) \sim 0.008$ and $\sigma(\delta_{\text{down}}) \sim 0.006$ was ~10x too wide (failed to account for the suppression by $\sigma_{\text{light}} \propto \sqrt{m_{\text{light}}/m_{\text{heavy}}}$); actual widths are `0.00080` and `0.00142`, cleanly excluding `2/27` (`+27.3s`) and `1/9` (`+7.4s`), whereas pre-run predicted borderline 2$\sigma$. Also `p = 5/6` sits at `+1.35s` (2$\sigma$, not 1$\sigma$).

## Limits
- Quark masses, $\alpha_s(M_Z)$, and neutrino oscillation splittings are `'from memory, to be checked'` and MC errors treat input errors as uncorrelated.
- Pure QCD 3-loop MSbar running is used at all three scales (`2 GeV`, `M_Z`, `m_t`); top-Yukawa running is only checked as a 1-loop systematic (`-0.53%` on $m_t$ from $M_Z$ to $m_t$). Evaluating $m_b, m_t$ at `2 GeV` is formal MSbar running below heavy-quark thresholds.
- Exact `mpmath` (30 digits) is used for central values and neutrino root-finding; `numpy` float64 + RK4 for `100,000`-sample MC propagation.
