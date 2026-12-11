# A6 `KernelFromSPARC` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "SPARC 175 galaxies RAR BTFR kernel"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "radial acceleration relation baryonic Tully Fisher"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "BTFR"` -> 0 hits; `"RAR.mrt"` -> 0 hits.
- Inspected `notes/literature/sparc/README.md`, `SPARC_Lelli2016c.mrt` (175 galaxies), `RAR.mrt` (2,693 points), `BTFR_Lelli2019.mrt` (153 galaxies), and `sims/batch6/sparc_lib.py`.
- `ls sims/batch6/KernelFromSPARC notes/batch6/KernelFromSPARC.md`: both free.

## Tested, and why
Work backwards on all 175 SPARC galaxies (Lelli, McGaugh, Schombert):
- Fix stellar mass-to-light ratios ONCE for all galaxies: $\Upsilon_d = 0.5\,M_\odot/L_\odot$, $\Upsilon_b = 0.7\,M_\odot/L_\odot$ at $3.6\,\mu\mathrm{m}$ (from `notes/literature/sparc/README.md` and `BTFR_Lelli2019.mrt` Note 1), explicitly counted as **2 global free numbers**.
- Deprojection (`sparc_lib.py`): disk from `SBdisk`, bulge from `Vbul`, gas from `Vgas*|Vgas|` normalized to $1.33\,M_{\rm HI}$.
- Test (a) ONE universal linear kernel $K(d)$ across all 175 galaxies ($1/d^2$ on $[d_{\min}, R]$, Gaussian, exponential, cored $1/(d^2+d_0^2)$, power law); (b) galaxy-scaled kernels ($R$ scaling with $R_{\rm disk}$, $M_b^\alpha$, or $\sqrt{G M_b / a_*}$); (c) predictions vs `RAR.mrt` and `BTFR_Lelli2019.mrt`; (d) alphabetical half-split held-out test.

## Predictions (written BEFORE computing)
1. **Universal kernel (a):** **DEAD.** Any single fixed kernel $K(d)$ with total weight $W$ predicts $V_{\rm dark}^2 \propto M_b$ at fixed $r$, whereas SPARC spans $>3$ orders of magnitude in $M_b$ with $M_b \propto V_f^4$. Thus a single $(d_{\min}, R, W)$ fitted to the sample (median $M_b$) will produce huge $\chi^2/\mathrm{pt} \gg 10$: massive HSB spirals (`UGC02885`, `NGC2841`, etc.) will be drastically under-predicted if $R$ fits typical galaxies, or low-mass dwarfs (`DDO154`, `CamB`, `NGC3109`, etc.) will be vastly over- or under-predicted. Varying the shape (Gaussian, exponential, cored, power-law) will not rescue a fixed universal scale.
2. **Scaled kernels (b):**
   - Scaling $R \propto R_{\rm disk}$ will fail (or only partly help), because gas-rich dwarfs have compact stellar disks ($R_{\rm disk} < 1\,\mathrm{kpc}$) yet extended HI halos and low $M_b/R_d$ compared to massive spirals.
   - Scaling **$R = \sqrt{G M_b / a_*}$** (acceleration scaling, +1 counted parameter $a_*$) **WILL dramatically remove most of the $\chi^2$ failure** because $V_{\rm plat,dark}^2 = \frac{W G M_b}{R} = W\sqrt{G M_b a_*}$ immediately enforces $V_{\rm flat}^4 \propto M_b$ and $g_{\rm dark} \sim \sqrt{g_{\rm bar}\,a_0}$!
   - **Critical caveat on $W = 5.4$:** Because any linear convolution with total weight $W$ obeys $M_{\rm tot}(<r) \le (1+W) M_{b,\rm tot}$, galaxies where $V_{\rm obs}^2(r_{\max}) > 6.4\,G M_b / r_{\max}$ (extended dwarfs and LSB galaxies!) **cannot** be fitted even with acceleration scaling unless $W > 5.4$ (e.g. $W \sim 10\text{--}20$) OR $R$ is unbounded (an infinite $1/d^2$ kernel has infinite total weight!).
3. **`RAR.mrt` & `BTFR_Lelli2019.mrt` (c):**
   - Universal kernel predicts BTFR slope $\approx 2.0$ ($M_b \propto V_f^2$, refuted by BTFR's $\approx 3.85\text{--}4.0$) and a non-universal RAR (curves split by $M_b$ instead of collapsing to one tight $g_{\rm obs}(g_{\rm bar})$).
   - Acceleration-scaled kernel ($R = \sqrt{G M_b/a_*}$) predicts BTFR slope $4.0$ and a much tighter RAR, though sharp cutoff at $R$ introduces a Keplerian drop at $r > R$ unless $W$ is larger than $5.4$.
4. **Held-out validation (d):** Universal kernel fails similarly on both alphabetical halves ($\chi^2/\mathrm{pt} \gg 10$); acceleration-scaled kernel generalizes cleanly from Train half to Test half with minimal degradation.

## Results, slips, and limits
- `63 / 175` SPARC galaxies exceed $V_{\rm obs}^2 > 6.4\,G M_b / r_{\max}$ at their outer edge (impossible for any linear kernel with $W = 5.4$).
- Baseline baryons-only ($n_{\rm free}=2$: $\Upsilon_d=0.5, \Upsilon_b=0.7$): $\chi^2/\mathrm{pt} = 406.49$, median $\chi^2_\nu = 85.23$.
- Universal kernels (`M1a..M5`, $n_{\rm free}=4\text{--}6$): $\chi^2/\mathrm{pt} = 100.57\text{--}111.30$, median $32.9\text{--}38.4$; `M1b` gives RAR rms $0.365\,\mathrm{dex}$ (`-0.634 dex` bias at $\log g_{\rm bar}=-11.75$) and BTFR OLS slope $2.42$ (vs $3.49$ OLS / $3.75$ inv-OLS). **DEAD.**
- Scaled kernels: `S1` ($R \propto R_d$) gives $\chi^2/\mathrm{pt}=77.1$; `S2` ($R \propto M_b^\alpha$) picks $\alpha = 0.564$, $\chi^2/\mathrm{pt}=37.33$; `S3a` ($R = \sqrt{G M_b/a_*}, W=5.4$) gives $\chi^2/\mathrm{pt}=39.75$, $a_* = 4.39\times 10^{-12}\,\mathrm{m/s}^2$ ($W^2 a_* = 1.28\times 10^{-10}\,\mathrm{m/s}^2$); `S3b` ($W$ free) gives $W=19.49$, $a_* = 3.15\times 10^{-13}\,\mathrm{m/s}^2$ ($W^2 a_* = 1.20\times 10^{-10}\,\mathrm{m/s}^2$), $\chi^2/\mathrm{pt}=38.51$ (med $10.99$), RAR rms $0.203\,\mathrm{dex}$, BTFR OLS slope $3.49$, $V_f$ scatter $0.058\,\mathrm{dex}$; `S3c` ($d_{\min} = 0.235 R_d$) gives $\chi^2/\mathrm{pt}=37.52$ (med $9.88$).
- Held-out alphabetical halves: `M1b` train/test $94.1/112.1$ and $106.8/97.0$; `S3b` train/test $35.0/45.2$ and $39.9/38.0$.
- Slips: initial `S3b` run clamped `a_star >= 100` (which missed $a_* = a_0/W^2 \approx 10$) and `M1b` hit a local minimum; unclamped to `[0.01, 50000]` and added `Powell` polish. Note `M4` still hit a slightly higher local minimum (`111.3`) than nested `M1b` (`101.3`).
- Limits: sphericalized baryon deprojection (`sparc_lib.py`); fixed $\Upsilon_d=0.5, \Upsilon_b=0.7$ without per-galaxy distance/inclination variation.
