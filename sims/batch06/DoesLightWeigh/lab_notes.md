# B8 `DoesLightWeigh` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "light steady count mark meeting"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "light bending field energy gravitate"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "marking net"` -> 2 hits (`CRY-916` in `MAP.md` and `registry/results/crystal.jsonl`).
- `.venv/bin/python scripts/seen.py "light in flight"` -> 0 hits.
- Inspected `CRY-572`, `CRY-634`, `CRY-649`, `CRY-660`, `CRY-662`, `CRY-826`, `CRY-829`, `CRY-873`, `CRY-912`, `CRY-916`, and `spine/light.md`.
- `ls sims/batch6/DoesLightWeigh notes/batch6/DoesLightWeigh.md`: both free.

## Tested, and why
Before A10 (`TheirLight`), test our 3 Dec proposal ("light in flight leaves no mark, but in a hot, dense, early universe light does not fly very far before leaving a mark and creating a new light") on our own world first:
(a) Record audit: what the records and Lean files say about the source of the steady count, whether light in flight ever sources a count, and what `CRY-873` puts in.
(b) Marking-net derivation (`CRY-572`): for a photon gas of energy density $\rho_\gamma$ and meeting (scattering) rate $\Gamma$ per tick, what steady count $u$ (effective gravitating mass/energy density $\rho_{\rm grav}$) does "a mark needs a meeting" source under each consistent reading of the marking net?
(c) Quantitative comparison against the 5 observations listed in B8(c) (all astronomical/cosmological numbers marked **from memory** with assumed form stated explicitly).
(d) Consequence for A10 (`TheirLight`): what of the other worlds' light is read here, and when.

## Predictions (written BEFORE computing)
1. **Records (a):** Every steady count in the records (`CRY-572`, `CRY-826`, `CRY-829`) is sourced by a stationary marking body turning arriving ticks into bits at a meeting (`m = q\,\mathrm{In}(B)`). No record has light in flight (`nu = 0` or a pair of $\chi$ meeting nowhere in between) sourcing a count; `CRY-634` explicitly showed light has $\nu = 0$ and needed the ruler `(2\omega)^2` to respond to gravity, and `CRY-873` puts in the Reissner-Nordström formulas `psi^2 = (1 + u)^2 - tau^2`, `N psi^2 = 1 - u^2 + tau^2` by definition (`Q^2/R^2` field energy gravitates by an assumed rule, not derived from passing light).
2. **Marking-net derivation (b):** In `CRY-572`, each mark per tick gives $M = \frac{12 m}{\pi T}$ (or in unit-normalized form $\Delta u = -4\pi G \rho_{\rm grav}$), and a body at rest with mass $M_{\rm body}$ has internal meetings at rate $\nu \propto M_{\rm body}$. For a crowd of light with photon number density $n_\gamma$, mean energy $\bar{E}_\gamma$, energy density $\rho_\gamma = n_\gamma \bar{E}_\gamma$, and scattering rate $\Gamma$ per tick:
   - *Reading R1 (only meetings mark; mark weight $\propto$ energy exchanged $\bar{E}_\gamma$ per scattering):* marks per volume per tick $\propto n_\gamma \bar{E}_\gamma \Gamma = \rho_\gamma \Gamma$. This scales as $\Gamma$ (linearly with scattering rate, diverging/exploding relative to $\rho_\gamma$ when $\Gamma$ is huge, unless normalized by a fixed reference rate $\Gamma_0$ or capped).
   - *Reading R2 (active/binary switch whenever $\Gamma > 0$ or $\Gamma \tau_{\rm exp} \gg 1$, i.e. "boiling churn" sources full $\rho_\gamma$ when coupled and $0$ when free):* $\rho_{\rm grav} = \rho_\gamma \cdot \Theta(\Gamma / H - 1)$ (or smooth $\rho_\gamma \frac{\Gamma/H}{1 + \Gamma/H}$).
   - *Reading R3 (time-fraction spent in meetings, duration $\tau_{\rm int}$ per collision):* duty cycle $f_{\rm meet} = \Gamma \tau_{\rm int} / (1 + \Gamma \tau_{\rm int}) \ll 1$ for perturbative QED Compton scattering ($\tau_{\rm int} \sim 1/\sqrt{s}$ or $\alpha/\sqrt{s}$), suppressing photon gravity by $\Gamma \tau_{\rm int} \ll 1$ even at BBN!
3. **Five observations (c):**
   - *(i) BBN (`T ~ 0.1 - 1 MeV`, from memory):* Compton scattering rate off $e^\pm$ is $\Gamma_C = n_e \sigma_T c \sim (T^3) (\alpha^2 / m_e^2) \sim 10^4\text{--}10^{11}\,\mathrm{s}^{-1}$, while $H \sim 1\,\mathrm{s}^{-1}$, so $\Gamma_C / H \gg 10^{10}$! Thus R2 gives full $\rho_\gamma$, R1 ($\propto \Gamma$) would fail catastrophically unless capped, and R3 ($\Gamma \tau_{\rm int} \sim \alpha^2 (T/m_e)^2$ or $\alpha^2 (T/m_e)$) gives $\ll 1$ at $T \lesssim 0.1\,\mathrm{MeV}$ (failing BBN!).
   - *(ii) Neutrinos:* Decouple at $T \sim 1\text{--}2\,\mathrm{MeV}$ ($t \sim 1\text{ s}$) and fly free thereafter, yet $N_{\rm eff} \approx 3.04$ counts their FULL relativistic energy $E_\nu = \gamma m_\nu$! If neutrinos are massive bodies with internal meetings at rest rate $\nu_0 \propto m_\nu$, time dilation gives meeting rate $\nu_0 / \gamma$, so counting *number of internal meetings per observer tick* gives $m_\nu / \gamma \propto 1/\gamma$ (tiny!), whereas counting *energy per meeting $\times$ rate* or the web's $E = \gamma m_\nu$ gives $E_\nu$ (only if a moving body's energy rather than rest-meeting rate sources gravity!).
   - *(iii) CMB after recombination (`z_rec ~ 1100`, `z_eq ~ 3400`, from memory):* Free-streaming photons carry $\sim 15\%$ of the cosmic energy density at recombination ($\rho_\gamma / \rho_{\rm tot} \approx (1+z_{\rm rec})/(1+z_{\rm eq}) \times \frac{1}{1 + 0.68} \approx 16\%$). If free light stops weighing ($\rho_{\rm grav,\gamma} \to 0$) at decoupling, the total gravitating energy density drops suddenly by $\sim 15\%$, $H(z_{\rm rec})$ drops by $\sim 7.5\%$, and the gravitational potential $\Phi$ drops sharply right at recombination, producing a huge Early Integrated Sachs-Wolfe (ISW) boost and shifting the sound horizon / angular scale — **ruling out "free light does not weigh"**!
   - *(iv) Mirror box:* Light bounces off walls ($\Gamma_{\rm wall} = c/L > 0$): R2 gives full $E/c^2$; R3 ($\tau_{\rm int}/(L/c)$) gives essentially zero unless walls hold the energy during bounce.
   - *(v) Free beam:* Never measured directly.
4. **Consequence for A10 (d):** At BBN ($T \sim 0.1\text{--}1\,\mathrm{MeV}$), the other worlds' photons scatter many Hubble times per expansion time ($\Gamma/H \gg 1$) just like ours. So "only meeting light weighs" **does NOT turn off** their radiation at BBN!

## Results (computed by `.venv/bin/python sims/batch6/DoesLightWeigh/run.py`)
- BBN (`T = 1.0 -> 0.07 MeV`, using `g_* = 10.75/3.36`, `M_Pl = 1.2209e19 GeV`, `eta_b = 6.1e-10` from memory): $\Gamma_C / H = 7.156\times 10^{17}$ down to $1.624\times 10^{15}$; QED duty cycle $\Gamma_C \tau_{\rm int} = 2.111\times 10^{-4}$ down to $3.413\times 10^{-9}$.
- Neutrinos (`m_nu = 0.05 eV`, `T_nu = (4/11)^{1/3} T_gamma`, `mean_E = 3.151 T_nu` from memory): $\gamma_\nu = 6.30\times 10^7$ ($1\,\mathrm{MeV}$), $4.50\times 10^6$ ($0.1\,\mathrm{MeV}$), $11.56$ ($z = 1090$).
- CMB recombination (`z_rec = 1090`, `z_eq = 3400`, `N_eff = 3.046`, `0.2271 N_eff` from memory): $\rho_r/\rho_{\rm tot} = 0.2427$, $\rho_\gamma/\rho_{\rm tot} = 0.1436$, sudden $\Delta H/H = -7.46\%$.

## Slips & limits
- Hand estimate in Prediction 3 gave $\sim 16\%$ for $\rho_\gamma/\rho_{\rm tot}$; exact script gives $14.36\%$.
- Record citations in `notes/batch6/DoesLightWeigh.md` corrected after independent review (`CRY-634` tested propagation, not sourcing; `spine/light.md` treats the $S_8 = -1$ band, while `the working rules` carries the pair-of-$\chi$ adoption).
- Background/leading-ISW calculation only; all cosmological numbers are from memory.
