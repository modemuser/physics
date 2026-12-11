# A8 `ThroughTheEons` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "CMB peaks sound horizon shadow worlds"` -> 0 hits; `"structure formation high redshift rotation"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "Ciarcelluti"` -> 0 hits; `.venv/bin/python scripts/seen.py "sound horizon"` -> 0 hits.
- Inspected `notes/literature/shadow-worlds-2026-12-03.md` (`arXiv:astro-ph/0409633` Ciarcelluti: $T'/T < 0.3$ required for mirror baryons to decouple before equality and mimic CDM).
- `ls sims/batch6/ThroughTheEons notes/batch6/ThroughTheEons.md`: both free.

## Tested, and why
Test our 3 Dec cosmological question against linear perturbation theory at $z \ge 1090$ (CMB peaks, Silk damping, structure growth) and $z \sim 1\text{--}2$ rotation curves. All cosmological parameters are **from memory** with assumed forms stated explicitly.

## Predictions (written BEFORE computing)
1. **Weight vs spread (a):** Under "the worlds begin alike and diverge chaotically, with $\sum w_n \approx 5.4$", the total weight $W$ is **constant** in time while the displacement spread $d_{\rm rms}(t)$ grows from $0$. Early dark pull sits directly on the ordinary matter (acting as a $(1 + W) = 6.4\times$ rescaling of gravity/baryon density when $d_{\rm rms} \ll L$); it spreads into extended halos only later as histories diverge. Growing $W(t)$ would require an unmotivated time-dependent coupling or empty worlds filling later.
2. **CMB acoustic peaks at $T' = T$ (b)(i):**
   - *Correlated/displaced worlds ($\delta_n(x) = \delta_b(x - d_n)$):* In linear theory, $\delta_{\rm dark}(k) = \hat{K}(k)\,\delta_b(k)$. Averaging helps only for $k\,d_{\rm rms} \gtrsim 1$. Comparing galactic halo displacements $d_{\rm rms} \sim 0.03\text{--}0.3\,\mathrm{Mpc}$ against the comoving sound horizon $r_s \approx 147\,\mathrm{Mpc}$ (from memory): at the first three CMB peaks ($k_m \approx m \pi / r_s \approx 0.021\text{--}0.064\,\mathrm{Mpc}^{-1}$), $k\,d_{\rm rms} \sim 10^{-3} \ll 1$, so $\hat{K}(k) \approx W = 5.4$! Thus the shadow oscillates **in phase** with our baryons and behaves as $6.4\,\Omega_b$ of collisional baryon-photon fluid (destroying peak ratios and Silk damping, NOT mimicking pressureless CDM). Even if $d_{\rm rms}$ were tuned to $\sim r_s$, $\hat{K}(k) \to 0$ damps the shadow perturbation to zero rather than turning an oscillating fluid into pressureless growing CDM.
   - *Uncorrelated/independent worlds:* $P_{\rm dark}(k) = (W^2 / N_{\rm eff})\,P_b(k) \to 0$ as $N_{\rm eff} \to \infty$ (smooth background with zero dark potential wells!).
   - Verdict: **DISAGREES / ENDS same-temperature assumption as it stands.**
3. **Structure growth (b)(ii):** Same-temperature shadow baryons remain coupled to their photons until $z_{\rm rec} \approx 1090$ (rather than decoupling before $z_{\rm eq} \approx 3400$), so modes below $r_s$ cannot grow during $z_{\rm eq} \to z_{\rm rec}$, suppressing growth by a factor $\sim (1 + z_{\rm eq})/(1 + z_{\rm rec}) \approx 3.1$ in linear amplitude ($>10\times$ in small-scale potential depth at recombination, plus Silk damping). Verdict: **DISAGREES.**
4. **High-$z$ falling rotation curves at $z \sim 1.5\text{--}2$ (~10 Gyr ago) (b)(iii):** If $d_{\rm rms}(t) \propto t^\alpha$ ($\alpha > 0$, e.g. $\alpha = 1/2$ diffusive or $\alpha = 1$ ballistic), at $t(z=2) \approx 3.3\,\mathrm{Gyr}$ vs $t_0 \approx 13.8\,\mathrm{Gyr}$ ($t/t_0 \approx 0.24$), $d_{\rm rms}$ is smaller by $2\times$--$4\times$, keeping shadow mass inside the optical disk and yielding baryon-dominated inner disks with Keplerian/falling outer curves. However, observations are contested (beam smearing / sample selection). Verdict: **UNDECIDED.**

## Results, slips, and limits
- Computed (`run.py`): $\hat{K}(k_{1..3}) = 5.400$ for $R=0.1\,\mathrm{Mpc}$ and $5.386\text{--}5.278$ for $R=10\,\mathrm{Mpc}$; 50% suppression at peak 1 requires comoving $R \ge 175.0\,\mathrm{Mpc}$ ($> r_s = 147\,\mathrm{Mpc}$); Meszaros CDM growth factor $z_{\rm eq}\to z_{\rm rec}$ is $5.68$.
- Slip: none. Limits: linear-theory analytic transfer proxies; cosmological inputs from memory.
