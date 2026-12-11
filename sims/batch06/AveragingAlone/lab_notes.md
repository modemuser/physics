# A1 `AveragingAlone` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "SPARC rotation curve disk averaging"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "flat rotation curve exponential disk"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "SPARC"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "AveragingAlone"` -> 0 hits.
- Inspected `notes/literature/sparc/README.md`, `SPARC_Lelli2016c.mrt`, `NGC3198_rotmod.dat`, `NGC2403_rotmod.dat`.
- `ls sims/batch6/AveragingAlone notes/batch6/AveragingAlone.md`: both free.

## Tested, and why
Test our first question: if $N \in \{7, 15, 100, 1000\}$ worlds share the same galaxy centre and radial profile on average with equal weights summing to $W = 5.4$ (from memory), differing only by independent random 3D disk orientations and small-scale clumping/spiral structure, (a) how smooth is the summed halo ($\sigma_\rho / \bar{\rho}$ vs $N$), and (b) what is its rotation curve out to $10\,R_d$ against our galaxy's own rotation curve and SPARC observations (`NGC3198`, `NGC2403`, plus a textbook exponential disk)?

## Predictions (written BEFORE computing)
1. **Smoothness (a):** For $N$ independent worlds with equal weights $w_n = 5.4 / N$ and single-world contrast $\sigma_1 / \bar{\rho}$ (where a thin disk of aspect ratio $h_z / R_d \sim 0.1$ plus clumping has huge single-world angular/local contrast $\sigma_1/\bar{\rho} \gtrsim 2\text{--}3$ at random 3D angle):
   - By the central limit theorem / independence, the rms fractional density contrast scales exactly as $\sigma_N / \bar{\rho}_N = (\sigma_1 / \bar{\rho}_1) / \sqrt{N}$!
   - Thus for $N = 7, 15, 100, 1000$: contrast drops as $1/\sqrt{7} = 0.378$, $1/\sqrt{15} = 0.258$, $0.100$, $0.0316$ of the single-world contrast (still noticeably clumpy/anisotropic at $N=7$ and $15$, smooth to $\sim 5\%$ by $N=1000$).
2. **Rotation curve to $10\,R_d$ (b):** Averaging at fixed centre **smooths and sphericalizes** the halo ($\langle \rho_{\rm disk}(\vec{r}) \rangle_{\rm SO(3)} = \frac{\Sigma(r)}{2 r}$ for a thin disk!), **but does NOT spread mass radially**. Every world's mass inside radius $r$ stays inside $r$:
   $$M_{\rm dark}(<r) = 5.4\,M_{\rm bar}(<r) \implies V_{\rm dark}^2(r) = 5.4\,\frac{G M_{\rm bar}(<r)}{r} \approx 5.4\,V_{\rm bar,sph}^2(r)$$
   (slightly modified inside $2\,R_d$ by sphericalizing the disk). Beyond $r \sim 3\text{--}4\,R_d$, where $M_{\rm bar}(<r)$ saturates, $V_{\rm dark}(r) \propto r^{-1/2}$ declines in a **Keplerian falloff**, failing SPARC's flat rotation curves (at $10\,R_d$, $V_{\rm tot}/V_{\rm obs} \sim 0.5\text{--}0.6$ for `NGC3198` and `NGC2403`) for **every** $N$.

## Results, slips, and limits
- Smoothness (NGC 3198 shell at $r = 2 R_d$, $h_z = 0.2 R_d$, 75% smooth disk + 25% 25 clumps): single-world rms contrast $1.841$; for $N = 7, 15, 100, 1000$ the contrast drops as $0.720, 0.468, 0.184, 0.0535$, matching $(\sigma_1/\bar\rho_1)/\sqrt{N}$ ($0.696, 0.475, 0.184, 0.0582$).
- Rotation curves: NGC 3198 peaks at $226.0\,\mathrm{km/s}$ ($2.2 R_d$) and falls to $156.9\,\mathrm{km/s}$ ($10 R_d$, ratio $0.694$, $\chi^2/\mathrm{pt} = 846.5$ against SPARC `Vobs`); NGC 2403 peaks at $176.5$ and falls to $132.3\,\mathrm{km/s}$ (ratio $0.750$, $\chi^2/\mathrm{pt} = 1587.2$). Pure exponential disk falls by $0.508$.
- Slip: none in qualitative prediction; the extended HI gas in SPARC softens the $10 R_d/2.2 R_d$ drop from $0.508$ (pure stellar disk) to $0.69\text{--}0.75$ while still badly overpredicting inner speeds and declining outward.
- Limits: sphericalized enclosed-mass curve at large $N$; $W = 5.4$ and $h_z/R_d = 0.2$ from memory; SPARC profiles from Lelli, McGaugh, Schombert.
