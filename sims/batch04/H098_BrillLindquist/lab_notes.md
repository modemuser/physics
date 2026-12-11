# Batch 4, Part C4 — H-098: Brill-Lindquist at second order (`H098_BrillLindquist`)

Date: 2 Dec 2026.

## Searched first

Two independent searches of the registry and seen files before writing predictions or code:

1. `.venv/bin/python scripts/registry.py find Brill Lindquist interaction energy` and `.venv/bin/python scripts/seen.py Brill Lindquist interaction energy`:
   - `CRY-855` (run 1789): Brill-Lindquist data $\psi = 1 + m_1/(2r_1) + m_2/(2r_2)$ checked at leading order and expanded in end masses; noted that the tower's static metric ($N = (1-u)/(1+u)$, $\psi = 1+u$) has Komar integrand $\psi^2 \nabla N = -2\nabla u$, so it carries no interaction energy of its own; compared against the net's shortfall (run 1636 / `CRY-572` and `STA-049`), which has $+1/4$ at second order vs Brill-Lindquist's $+1/2$.
   - `MAT-015` / `EIN-048` (`TopDown/Einstein/EnergyEquationAtRest.lean`): old-map theorem for four of Einstein's equations at rest (Brill-Lindquist reading dropped).
   - `notes/diamonds-sweep-2026-12-02.md`: H-098 listed as `part` (with `CRY-793`, `CRY-775`, `CRY-855`), missing a definition of a body's own mass without throats (`CRY-739`) to compare at second order.
2. `.venv/bin/python scripts/registry.py find two bodies throat ADM` and `.venv/bin/python scripts/seen.py two bodies throat ADM`:
   - `CRY-739` (`Mixed/Gravity/GravityPremisesOnTheTower.lean`): the tower's shares never reach $\alpha = 0$ ($u = 1$, $U = 2$) with whole counts, so the tower has very dark objects, not black holes or throats.
   - `CRY-775`: put-in harmonic excess $U = M/\rho$ around a body at rest.
   - `CRY-793` (`Mixed/Gravity/StressOfTwoBodiesAtRest.lean`): two bodies at rest with superposed excess $U = M_1/r_1 + M_2/r_2$ have $G_{00} = G_{0i} = 0$, $\sum_i G_{ii} = 0$, and non-zero spatial stress $G_{ij} \ne 0$.
   - `CRY-818`, `CRY-822`, `CRY-833`: flux of $N\psi^2 G_{zz}/(8\pi) = M_1 M_2/d^2$ through every plane between the bodies (and every sphere around one body), exact to all orders.
   - `CRY-572` (run 1636), `STA-049` (`Archive/TwoStaticBodies.lean`), `TopDown/Statics/Bodies/TwoBodiesOwnRate.lean`, `ManyBodiesOwnRate.lean`: two-body shortfall laws on the net without throats.
3. `ls` confirmed `sims/batch4/H098_BrillLindquist` and `notes/batch4/H098_BrillLindquist.md` did not exist.

## What is tested

1. **Brill-Lindquist (1963) two-body data (exact in `sympy`):**
   With $\psi = 1 + \frac{M_1}{2 r_1} + \frac{M_2}{2 r_2}$, spatial metric $\psi^4 \delta$, and time symmetry ($K_{ij} = 0$):
   - Compute $M_{\text{ADM}}$ from the monopole at infinity.
   - Compute each body's throat-measured bare mass $m_i$ via inversion through $r_i = M_i/2$.
   - Compute $E_{\text{int}}^{\text{BL}} = M_{\text{ADM}} - (m_1 + m_2) = -\frac{M_1 M_2}{d}$, and invert $m_i = M_i(1 + M_j/(2d))$ perturbatively to express $E_{\text{int}}^{\text{BL}}$ in terms of $(m_1, m_2)$ through $O(1/d^2)$ and $O(1/d^3)$ (and closed form for equal masses).
2. **Tower metric and net without throats (`CRY-739`, `CRY-775`, `CRY-793`, `CRY-818`, `CRY-572`):**
   For $U = \frac{M_1}{r_1} + \frac{M_2}{r_2}$, $u = U/2$, $\psi = 1 + u$, $N = \frac{1-u}{1+u}$, $g = \mathrm{diag}(-N^2, \psi^4 \delta)$, total far mass $M_{\text{tot}} = M_1 + M_2$, and external background at body $i$ given by $u_i = \frac{M_j}{2d}$, $\psi_i = 1 + u_i$, $N_i = \frac{1-u_i}{1+u_i}$, $2\alpha_i = 1 - u_i$:
   List **all natural candidate definitions** of a body's own mass $m_i$ (anti-numerology rule: frozen before evaluation) and compute $E_{\text{int}} = M_{\text{tot}} - (m_1 + m_2)$ (or the stress-work integral) through $O(1/d^2)$ and $O(1/d^3)$, comparing term-by-term with Brill-Lindquist:
   - **C1 (Source parameter / local Komar mass):** $m_i = M_i$.
   - **C2 (Buffer-zone proper-ruler mass, $ds_3^2 \approx (1 + m_i/(2\tilde{r}_i))^4 d\tilde{\mathbf{x}}^2$ with $\tilde{r}_i = \psi_i^2 r_i$):** $m_i = M_i \psi_i = M_i (1 + M_j/(2d))$.
   - **C3 (Buffer-zone proper-clock redshift mass, $N/N_i \approx 1 - m_i/\tilde{r}_i$):** $m_i = M_i / N_i = M_i \frac{1 + M_j/(2d)}{1 - M_j/(2d)}$.
   - **C4 (Clock-weighted Komar-like energy):** $m_i = N_i M_i = M_i \frac{1 - M_j/(2d)}{1 + M_j/(2d)}$.
   - **C5 (Inverse-ruler-squared mass):** $m_i = M_i / \psi_i^2 = M_i / (1 + M_j/(2d))^2$.
   - **C6 (Inverse-ruler mass):** $m_i = M_i / \psi_i = M_i / (1 + M_j/(2d))$.
   - **C7a (Inverse root-clock mass):** $m_i = M_i / \sqrt{N_i} = M_i \sqrt{\frac{1 + M_j/(2d)}{1 - M_j/(2d)}}$.
   - **C7b (Root-clock mass):** $m_i = \sqrt{N_i} M_i = M_i \sqrt{\frac{1 - M_j/(2d)}{1 + M_j/(2d)}}$.
   - **C8 (Net marking-rate shielding, `CRY-572` / `STA-049`):** $M_i = m_i (1 - M_j/(2d))$, i.e., $m_i = M_i / (2\alpha_i) = M_i / (1 - M_j/(2d))$.
   - **C9 (Own-rate over ruler, `TwoBodiesOwnRate` with $u_i = M_j/(2d)$):** $M_i (1 + M_j/(2d))^2 = m_i$, i.e., $m_i = M_i \psi_i^2$.
   - **C10 (Stress-work integral of `CRY-818` at fixed $M_i = m_i$):** $E_{\text{work}} = -\int_d^\infty \frac{m_1 m_2}{s^2}\,ds$.
   - **C11 (Quasistatic stress-work integral with `CRY-572` / `STA-049` running $M_i(s)$):** $E_{\text{work}} = -\int_d^\infty \frac{M_1(s) M_2(s)}{s^2}\,ds$ with $M_i(s) = m_i (1 - M_j(s)/(2s))$.
   - **C12 (Quasistatic stress-work integral with BL-parameter running $M_i(s)$):** $E_{\text{work}} = -\int_d^\infty \frac{M_1(s) M_2(s)}{s^2}\,ds$ with $M_i(s)(1 + M_j(s)/(2s)) = m_i$.

## Predictions (written BEFORE running any code)

1. **Brill-Lindquist:**
   $M_{\text{ADM}} = M_1 + M_2$, $m_1 = M_1(1 + M_2/(2d))$, $m_2 = M_2(1 + M_1/(2d))$, $E_{\text{int}}^{\text{BL}} = -M_1 M_2/d$.
   Expanded in $(m_1, m_2)$:
   $$E_{\text{int}}^{\text{BL}} = -\frac{m_1 m_2}{d} + \frac{m_1 m_2 (m_1 + m_2)}{2 d^2} - \frac{m_1 m_2 (m_1^2 + 3 m_1 m_2 + m_2^2)}{4 d^3} + O\left(\frac{1}{d^4}\right).$$
2. **Tower metric identities:**
   Komar integrand $\psi^2 \nabla N = -2\nabla u$ identically, so $M_K(S_i) = M_i$ and $M_K(\infty) = M_{\text{ADM}} = M_1 + M_2$.
   In the buffer zone $M_i \ll r_i \ll d$ with $\tilde{r}_i = \psi_i^2 r_i$, the spatial metric gives monopole mass $M_i \psi_i$ (C2) while $N/N_i$ gives Newtonian redshift mass $M_i / N_i$ (C3); they disagree at $O(1/d)$ because the metric is not vacuum ($G_{ij} \ne 0$).
3. **Candidate comparison against Brill-Lindquist:**
   - **C1 ($M_i$):** $E_{\text{int}} = 0$ (no match at $O(1/d)$).
   - **C2 ($M_i \psi_i$):** Exact match to all orders: $-\frac{m_1 m_2}{d}$ at $O(1/d)$ and $+\frac{1}{2}\frac{m_1 m_2(m_1+m_2)}{d^2}$ at $O(1/d^2)$.
   - **C3 ($M_i / N_i$):** $-2 m_1 m_2 / d + O(1/d^2)$ (factor 2 too large at $O(1/d)$).
   - **C4 ($N_i M_i$):** $+2 m_1 m_2 / d + O(1/d^2)$ (wrong sign).
   - **C5 ($M_i / \psi_i^2$):** $+2 m_1 m_2 / d + O(1/d^2)$ (wrong sign).
   - **C6 ($M_i / \psi_i$):** $+m_1 m_2 / d + O(1/d^2)$ (wrong sign).
   - **C7a ($M_i / \sqrt{N_i}$):** Matches at $O(1/d)$ ($-m_1 m_2 / d$); predicted $O(1/d^2)$ coefficient is $+3/8$ of $\frac{m_1 m_2 (m_1 + m_2)}{d^2}$ (differs from $+1/2$).
   - **C7b ($\sqrt{N_i} M_i$):** $+m_1 m_2 / d + O(1/d^2)$ (wrong sign).
   - **C8 (`CRY-572` / `STA-049`, $M_i/(1 - M_j/(2d))$):** Matches at $O(1/d)$ ($-m_1 m_2 / d$); differs at $O(1/d^2)$ with coefficient $+1/4$ instead of $+1/2$.
   - **C9 (`TwoBodiesOwnRate`, $M_i \psi_i^2$):** $-2 m_1 m_2 / d + O(1/d^2)$ (factor 2 too large at $O(1/d)$).
   - **C10 (Stress-work, fixed $M_i = m_i$):** Exact $-m_1 m_2 / d$ (matches at $O(1/d)$, zero at $O(1/d^2)$).
   - **C11 (Stress-work, `STA-049` running $M_i(s)$):** Matches at $O(1/d)$ ($-m_1 m_2 / d$), gives $+1/4$ at $O(1/d^2)$ (differs from $+1/2$; expected to differ from C8 at $O(1/d^3)$).
   - **C12 (Stress-work, BL-parameter running $M_i(s)$):** Matches at $O(1/d)$ ($-m_1 m_2 / d$), gives $+1/4$ at $O(1/d^2)$ (differs from $+1/2$).

## Results (`h098_second_order.py`, `results.json`; exact `sympy`)

1. **Brill-Lindquist:**
   - $M_{\text{ADM}} = M_1 + M_2$, $m_1 = M_1(1 + M_2/(2d))$, $m_2 = M_2(1 + M_1/(2d))$, $E_{\text{int}}^{\text{BL}} = -M_1 M_2/d$.
   - In $(m_1, m_2)$:
     $$E_{\text{int}}^{\text{BL}} = -\frac{m_1 m_2}{d} + \frac{m_1 m_2 (m_1 + m_2)}{2 d^2} - \frac{m_1 m_2 (m_1^2 + 3 m_1 m_2 + m_2^2)}{4 d^3} + O\left(\frac{1}{d^4}\right).$$
   - Equal masses ($m_1 = m_2 = m$): $E_{\text{int}}^{\text{BL}} = 2\sqrt{d(d + 2m)} - 2d - 2m$.
2. **Tower metric identities:**
   - $\psi^2 \nabla N = -2\nabla u$ identically, so $M_K(S_i) = M_i$ and $M_K(\infty) = M_1 + M_2$.
   - Buffer zone ($\tilde{r}_i = \psi_i^2 r_i$, $M_i \ll r_i \ll d$):
     $$\frac{\psi}{\psi_i} = 1 + \frac{M_i(1 + M_j/(2d))}{2\tilde{r}_i} + O(\tilde{r}_i^{-2}), \qquad \frac{N}{N_i} = 1 - \frac{M_i \frac{1 + M_j/(2d)}{1 - M_j/(2d)}}{\tilde{r}_i} + O(\tilde{r}_i^{-2}).$$
3. **Candidate table (through $O(1/d^3)$, exact `sympy`):**
   - **Matches at both $O(1/d)$ and $O(1/d^2)$ (and all orders):** **C2** ($m_i = M_i \psi_i$, buffer-zone proper-ruler mass): $k_1 = 1$, $k_2 = 1/2$, $O(1/d^3)$ residual $= 0$.
   - **Matches at $O(1/d)$, differs at $O(1/d^2)$:**
     - **C7a** ($m_i = M_i/\sqrt{N_i}$): $k_1 = 1$, $k_2 = 3/8$.
     - **C8** (`CRY-572` / `STA-049`, $M_i = m_i(1 - M_j/(2d))$): $k_1 = 1$, $k_2 = 1/4$, $O(1/d^3)$ term $-\frac{m_1^2 m_2^2}{4 d^3}$.
     - **C11** (stress-work with `STA-049` running $M_i(s)$): $k_1 = 1$, $k_2 = 1/4$, $O(1/d^3)$ term $-\frac{m_1^2 m_2^2}{4 d^3}$. Exact identity verified in `sympy`: $\frac{d}{d\lambda}(M_1^{\text{C8}} + M_2^{\text{C8}}) + M_1^{\text{C8}} M_2^{\text{C8}} = 0$ to **all orders** in $\lambda = 1/d$, so **C11 = C8 identically**.
     - **C12** (stress-work with BL-parameter running $M_i(s)$): $k_1 = 1$, $k_2 = 1/4$, $O(1/d^3)$ term $-\frac{m_1 m_2(m_1^2 + 3 m_1 m_2 + m_2^2)}{12 d^3}$.
     - **C10** (stress-work at fixed $M_i = m_i$): $k_1 = 1$, $k_2 = 0$, $O(1/d^3)$ term $0$.
   - **Differs already at $O(1/d)$:** **C1** ($k_1 = 0$), **C3** ($k_1 = 2$, $k_2 = 3/2$), **C4** ($k_1 = -2$, $k_2 = 3/2$), **C5** ($k_1 = -2$, $k_2 = 5/4$), **C6** ($k_1 = -1$, $k_2 = 1/4$), **C7b** ($k_1 = -1$, $k_2 = 3/8$), **C9** (`TwoBodiesOwnRate`, $k_1 = 2$, $k_2 = 7/4$).

## Predictions against results

- All $O(1/d)$ and $O(1/d^2)$ predictions held, including C7a ($3/8$) and C8 ($1/4$).
- **Failed prediction (C11 vs C8 at $O(1/d^3)$):** I predicted that the quasistatic stress-work integral C11 with `STA-049` running $M_i(s)$ would differ from C8 (`STA-049`'s $M_{\text{tot}} - m_1 - m_2$) at $O(1/d^3)$. In fact, `sympy` showed they agree at $O(1/d^3)$ and satisfy the exact differential identity $\frac{d}{d\lambda}(M_1 + M_2) = -M_1 M_2$ identically to all orders in $\lambda = 1/d$.

## Slips and limits

- Slip in coding (fixed before final run): `sp.sympify` failed on stringified `'lambda'` (Python keyword); fixed by comparing `sympy` expressions directly in memory, and used `sp.limit` for the $\tilde{r}_1 \to \infty$ buffer-zone check.
- Limits: continuum point-source harmonic superposition (`CRY-775` put-in) and the working rules (`CRY-640` put-in) are assumed; the comparison with the BCC net's exact two-body solution uses `sims/run1636/resB.json` (read-only cross-check, where $q=1, d=32$ gives $(1 + \Delta M\, d / M_1^2)\, d / (2 M_1) \approx 0.2509 \approx 1/4$ and `M_tot` agrees with `STA-049` to $1.3 \times 10^{-6}$ vs BL's $1.0 \times 10^{-4}$). Not Lean.
