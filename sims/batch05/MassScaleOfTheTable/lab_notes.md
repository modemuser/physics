# Lab Notes: C3 `MassScaleOfTheTable`

**Status:** Loose-end verification (`CRY-861`).

## Searched first
- `.venv/bin/python scripts/registry.py find "mixing slope mass scale QCD"` -> `0 records hold at least half of: mixing slope mass scale qcd`.
- `.venv/bin/python scripts/registry.py find "tau 2 pi 30 quark"` -> `0 records hold at least half of: tau 2 pi 30 quark`.
- `.venv/bin/python scripts/seen.py "MassScaleOfTheTable"` -> `1` line; `.venv/bin/python scripts/seen.py "1/sqrt(12)"` -> `4` lines.
- Inspected `CRY-861` (`registry/results/crystal.jsonl`), `sims/run1783/lib83.py`, `sims/run1784/lib84.py`, `notes/literature/pdg-ckm-2026.md`, and `notes/batch4/MixingSlope.md`.
- `ls -la sims/batch5/MassScaleOfTheTable notes/batch5/MassScaleOfTheTable.md` -> directory has freshly fetched `pdg/`, `notes/batch5/MassScaleOfTheTable.md` is free.

## Inputs and exact formulas (fixed BEFORE running `analyze.py`)

### 1. PDG 2026 inputs from `https://pdgapi.lbl.gov/summaries/{Q123,Q004,Q005,Q007}` (fetched via plain GET on 2026-12-02)
- `Q123UM`: $m_u(2\text{ GeV}) = 2.16 \pm 0.07\text{ MeV}$
- `Q123DM`: $m_d(2\text{ GeV}) = 4.70 \pm 0.07\text{ MeV}$
- `Q123SM`: $m_s(2\text{ GeV}) = 92.9 \pm 0.7\text{ MeV}$
- `Q004M`: $m_c(m_c) = 1.2729 \pm 0.0045\text{ GeV}$ (and direct ratio `Q004MSR`: $m_c/m_s = 11.761 \pm 0.047$)
- `Q005M`: $m_b(m_b) = 4.186 \pm 0.006\text{ GeV}$ (and direct ratio `Q005A00`: $m_b/m_s = 53.88 \pm 0.12$)
- `Q007TP2`: $m_t(\overline{\text{MS}})$ from cross-section measurements $= 162.5^{+2.1}_{-1.5}\text{ GeV}$ (taken as $\overline{m}_t(\overline{m}_t)$ primary input; also test `Q007TP` direct pole mass $m_t^{\text{pole}} = 172.60 \pm 0.27\text{ GeV}$ converted to $\overline{\text{MS}}$ via 1-loop QCD $\overline{m}_t(\overline{m}_t) = m_t^{\text{pole}} / (1 + \frac{4\alpha_s(m_t)}{3\pi})$ as a sensitivity check).
- **CKM targets from `notes/literature/pdg-ckm-2026.md` (exact `lib84.py` values):**
  - $|V_{us}| = 0.22517 \pm 0.00068$
  - $|V_{cb}| = 0.04189^{+0.00081}_{-0.00069}$
  - $|V_{ub}| = 0.003763^{+0.000088}_{-0.000083}$
  - $J = (3.16^{+0.13}_{-0.11}) \times 10^{-5}$
  - $\delta = 1.154 \pm 0.025\text{ rad}$
- **External inputs NOT from PDG summaries (explicitly `"from memory"`):**
  - Strong coupling anchor: $\alpha_s(M_Z) = 0.1180$, $M_Z = 91.1876\text{ GeV}$ (**"from memory"**).
  - Higgs VEV for secondary SM Yukawa sensitivity test above $m_t$: $v = 246.22\text{ GeV}$, $\sin^2\theta_W = 0.2312$ (**"from memory"**).

### 2. Model formula (zero free/fitted parameters in `c`)
- $\tau = 2\pi / 30 = \pi / 15$, $c_a = \frac{1 - e^{-i\tau}}{\tau\sqrt{12}}$.
- Slope shapes in edge basis (`lib83.sides_to_edges`): $\phi_U(F) = 1 + c_a F$ on $F_U = (1, 0, -1)$; $\phi_D(F) = 1 + c_a F$ on $F_D = (3, 2, 1)$.
- Sector masses $(m_u/m_t, m_c/m_t)$ and $(m_d/m_b, m_s/m_b)$ are held **exact** by solving $(s_u, \delta_u)$ and $(s_d, \delta_d)$ per branch $(b_u, b_d) \in \{\text{+++}, \text{-++}, \text{+-+}, \text{--+}\}^2$ via `lib83.sector_solutions`, then evaluating all 5 CKM observables via `lib83.mix` and `lib84.ckm_delta`.

### 3. One-loop QCD RG running across thresholds ($\mu \in [1, 10^{16}]\text{ GeV}$)
- Between heavy-quark thresholds ($m_c, m_b, m_t$):
  $$\beta_0(n_f) = 11 - \frac{2}{3}n_f, \qquad \alpha_s(\mu) = \frac{\alpha_s(\mu_0)}{1 + \frac{\beta_0(n_f)}{2\pi}\,\alpha_s(\mu_0)\,\ln(\mu/\mu_0)}, \qquad \gamma_0 = 1, \qquad m_q(\mu) = m_q(\mu_0)\left(\frac{\alpha_s(\mu)}{\alpha_s(\mu_0)}\right)^{\frac{12}{33 - 2 n_f}}$$
  with continuous matching of $\alpha_s$ and all active running $\overline{\text{MS}}$ masses across $n_f = 3 \leftrightarrow 4 \leftrightarrow 5 \leftrightarrow 6$ at $\mu_c = m_c$, $\mu_b = m_b$, $\mu_t = \overline{m}_t(\overline{m}_t)$.
- *(Alternative 1-loop sensitivity, clearly separated: freezing heavy quarks below their own mass threshold for $\mu < m_q$, and 1-loop SM top-Yukawa running $\frac{d \ln(m_u,c/m_t)}{d\ln\mu}$ and $\frac{d\ln(m_d,s/m_b)}{d\ln\mu}$ above $m_t$.)*

## Predictions (written BEFORE writing or running `analyze.py`)
1. **Exact theorem on pure 1-loop QCD at ONE common scale $\mu$:** Because the 1-loop QCD anomalous dimension $\gamma_0 = 1$ is strictly flavor-blind, every pair $(m_i, m_j)$ evaluated at the **same** scale $\mu$ cancels its running factor $(\alpha_s(\mu)/\alpha_s(\mu_0))^{12/(33-2n_f)}$ identically — including across threshold steps once masses are evolved with continuous $\alpha_s$! Thus, **under pure 1-loop QCD at a single common scale $\mu \in [1, 10^{16}]\text{ GeV}$, the ratios $(m_u/m_t, m_c/m_t, m_d/m_b, m_s/m_b)$ are strictly constant (independent of $\mu$)!**
2. Because `CRY-861` showed that at common/mixed PDG values `(i/sqrt(12)) exp(-i pi/30)` gives $|V_{us}| \approx 0.2186$ (`10` standard deviations below $0.22517(68)$), AND running $m_u, m_d, m_s$ from $2\text{ GeV}$, $m_c$ from $m_c$, and $m_b$ from $m_b$ to ONE common scale moves $m_c/m_t$ and $m_s/m_b$ **even further from the mixed-scale window** (specifically $m_s(\mu)/m_b(\mu)$ shrinks relative to mixed $m_s(2)/m_b(m_b)$ and $m_c(\mu)/m_t(\mu)$ changes relative to $m_c(m_c)/m_t$), we predict:
   - **No $\mu \in [1, 10^{16}]\text{ GeV}$ under pure 1-loop QCD will bring all five PDG 2026 observables within $2\sigma$ (`max |res| >> 2` across all $\mu$, flat curve)!**
   - Let's also check whether adding 1-loop SM top-Yukawa running above $m_t$ shifts $m_{u,c}/m_t$ and $m_b$ enough to rescue $<2\sigma$ at any $\mu \in [m_t, 10^{16}]\text{ GeV}$, or whether the lead remains closed across ALL $\mu$!

## Results (computed via `analyze.py`, saved in `results.json`)
1. **Exact 1-loop QCD curve invariance ($\mu \in [1, 10^{16}]\text{ GeV}$):**
   - Verified `max_ratio_drift = < 1e-14` across all 49 log-spaced points $\mu \in [1, 10^{16}]\text{ GeV}$.
   - **Primary (`Q007TP2` $\overline{m}_t(\overline{m}_t) = 162.5\text{ GeV}$):** Constant ratios `(mu/mt, mc/mt, md/mb, ms/mb) = (8.396e-6, 0.0045496, 0.0010040, 0.019846)` give best branch `(+-+, +-+)` with **`max |z| = 19.06`** everywhere:
     `|V_us| = 0.21256 (-19.06 sigma)`, `|V_cb| = 0.04177 (-0.17 sigma)`, `|V_ub| = 0.004928 (+11.67 sigma)`, `J = 4.203e-5 (+7.07 sigma)`, `delta = 1.3903 rad (+9.45 sigma)`.
   - **Pole-mass converted (`Q007TP` $\to \overline{m}_t(\overline{m}_t) = 165.03\text{ GeV}$):** Constant ratios give **`max |z| = 20.27`** (`|V_us| = 0.21178 (-20.27 sigma)`).
   - **Direct PDG ratios (`Q004MSR`, `Q005A00`):** **`max |z| = 11.95`** (`|V_us| = 0.21970 (-8.14 sigma)`, `|V_ub| = 0.004882 (+11.27 sigma)`, `delta = 1.4528 (+11.95 sigma)`).
2. **Secondary sensitivity tests (also all fail $2\sigma$):**
   - **1-loop SM Yukawa running above $m_t$ ($\mu \in [m_t, 10^{16}]\text{ GeV}$):** Because $\frac{d\ln y_t}{dt}$ carries $\frac{9}{2} y_t^2$ vs $\frac{3}{2} y_t^2$ / $3 y_t^2$ for light quarks, $m_c/m_t$ shrinks from `0.00455` to `0.00406` (`ms/mb` rises slightly `0.01985 -> 0.02224`), driving **`max |z|` steadily worse from `19.06` at $m_t$ to `52.99` at $\sim 3.3\times 10^{15}\text{ GeV}$**.
   - **Frozen-below-threshold (`m_q(max(mu, m_q))`):** Best point near $\mu \approx 4.64\text{ GeV}$ still reaches **`max |z| = 4.87`** (`|V_us| = 0.22850 (+4.87 sigma)`, `delta = 1.2731 (+4.76 sigma)`).
3. **Verdict:** **NO $\mu \in [1, 10^{16}]\text{ GeV}$ puts all five CKM observables within $2\sigma$. The lead is closed at this level.**
4. **Comparison against pre-run predictions:** Both predictions (`constant 1-loop QCD ratios` and `max |z| >> 2 everywhere`) are confirmed, including confirming that SM Yukawa running moves ratios in the wrong direction (`max |z|` increases above $m_t$).
