# A2 `TheKernel` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "convolution kernel 1/d^2 flat rotation curve"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "random walk power law stack displacement"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "TheKernel"` -> 0 hits; `"A/d^2"` -> 0 hits.
- Inspected `sims/batch6/sparc_lib.py` and SPARC profiles `NGC3198`, `DDO154` (Lelli, McGaugh, Schombert).
- `ls sims/batch6/TheKernel notes/batch6/TheKernel.md`: both free.

## Tested, and why
Work backwards from a flat rotation curve to the 3D displacement kernel $K(d)$:
(a) Exact power-law relation between $V_{\rm dark}(r) \propto r^\alpha$ and $K(d)$, plus the general deconvolution statement.
(b) Real-galaxy convolution on SPARC `NGC3198` and `DDO154` for $K(d) = A/d^2$ on $[d_{\min}, R]$ with $4\pi A(R - d_{\min}) = 5.4$ across a grid of $(d_{\min}, R)$, measuring the halo core size, outer slope, and rotation curve.
(c) Exact family of stack laws $(w_n, d_n)$ producing $K_{\rm 3D}(d) \propto 1/d^2$ (linear drift, random walk, general $n^\beta$ drift).

## Predictions (written BEFORE computing)
1. **(a) Power-law & general law:** Outside the ordinary matter, $M_{\rm dark}(<r) \propto r V_{\rm dark}^2(r) \propto r^{2\alpha+1}$, so $\rho_{\rm dark}(r) = \frac{1}{4\pi r^2}\frac{dM_{\rm dark}}{dr} \propto r^{2\alpha-2}$, requiring $K_{\rm 3D}(d) \propto d^{2\alpha-2}$ (for $\alpha > -1/2$). Flat curve ($\alpha = 0$) requires $K(d) \propto 1/d^2$.
2. **(b) Core, outer profile, and rotation curve on SPARC (`NGC3198`, `DDO154`):**
   - For $d_{\min} \ll R_{\rm bar}$ (e.g. $d_{\min} = 0.2\,\mathrm{kpc}$), convolving $1/d^2$ with $\rho_{\rm bar}$ gives a **core equal to the size of the ordinary galaxy** ($\sim 1\text{--}2\,R_d$) where $\rho_{\rm dark}(r)$ flattens, transitioning to $1/r^2$ on $[R_{\rm bar}, R]$ and dropping to $0$ beyond $R + R_{\rm bar}$ (with $V_{\rm dark} \propto r^{-1/2}$ Keplerian outside $R$).
   - For $d_{\min} \gg R_{\rm bar}$ (e.g. $d_{\min} = 5\text{--}10\,\mathrm{kpc}$), the halo forms a constant-density or depleted inner cavity of radius $\sim d_{\min}$, pushing the rotation curve rise outward.
   - For $W = 5.4$ (from memory), the plateau speed is $V_{\rm flat,dark} \approx \sqrt{\frac{5.4\,G M_b}{R - d_{\min}}}$, so `NGC3198` ($M_b \approx 3.4\times 10^{10}\,M_\odot$, $V_{\rm flat} \approx 150\,\mathrm{km/s}$) matches at $R \approx 35\,\mathrm{kpc}$, whereas `DDO154` ($M_b \approx 3.9\times 10^8\,M_\odot$, $V_{\rm flat} \approx 47\,\mathrm{km/s}$) requires $R \approx 4\,\mathrm{kpc}$ (so a single $(d_{\min}, R)$ cannot match both!).
3. **(c) $(w_n, d_n)$ family:** For 1D stack drift $d_n \propto n^\beta$ and weight $w_n \propto n^{-\gamma}$ (isotropized over direction): $K(d) \propto d^{-2}$ holds iff **$\gamma = 1 - \beta$** ($w_n \propto d d_n / dn$):
   - Linear drift $d_n \propto n$ ($\beta = 1$) $\implies$ **constant weights $w_n = w_0$** ($\gamma = 0$).
   - 3D random walk $d_n \propto n^{1/2}$ ($\beta = 1/2$) $\implies$ **$w_n \propto n^{-1/2}$** ($\gamma = 1/2$), verified both by scaling and exact 3D Gaussian integral $\int_0^\infty n^{-\gamma}(2\pi n \sigma^2)^{-3/2}e^{-d^2/(2n\sigma^2)}dn \propto d^{-1-2\gamma}$. (Constant weights on a 3D random walk give $K \propto 1/d$, too shallow!)

## Results, slips, and limits
- Exact SymPy: $V_{\rm dark}(r)\propto r^\alpha \implies \rho_{\rm dark}(r) \propto r^{2\alpha-2}$, so $\alpha=0$ needs $K_{\rm 3D}(d) \propto 1/d^2$. Random-walk integral $\int_0^\infty n^{-\gamma} p_n(d)\,dn$: $\gamma=0 \implies \frac{1}{2\pi d \sigma^2}$, $\gamma=1/2 \implies \frac{\sqrt{2}}{2\pi^{3/2} d^2 \sigma}$.
- SPARC `NGC3198` ($R_d = 3.14\,\mathrm{kpc}$, $r_{50,b} = 10.34\,\mathrm{kpc}$ including extended HI): at $(d_{\min}, R)=(0.2, 30)\,\mathrm{kpc}$, $r_{\rm core} = 1.24\,\mathrm{kpc}$, $\chi^2/\mathrm{pt} = 5.20$, $V_{\rm plat}=161.6\,\mathrm{km/s}$; at $(d_{\min}, R)=(5, 50)\,\mathrm{kpc}$, density peaks off-centre at $r=5.6\,\mathrm{kpc}$ ($\chi^2/\mathrm{pt}=171.9$).
- SPARC `DDO154` ($R_d = 0.37\,\mathrm{kpc}$, $R_{\rm ideal}=4.13\,\mathrm{kpc}$): $(0.2, 30)\,\mathrm{kpc}$ gives $V_{\rm plat}=17.5\,\mathrm{km/s}$ ($\chi^2/\mathrm{pt}=349.4$); $(0.2, 5.0)\,\mathrm{kpc}$ gives $43.6\,\mathrm{km/s}$ ($\chi^2/\mathrm{pt}=26.28$).
- Slip: none. Limits: $W = 5.4$ from memory; SPARC profiles from Lelli, McGaugh, Schombert.
