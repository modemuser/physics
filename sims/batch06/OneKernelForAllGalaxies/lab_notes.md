# A3 `OneKernelForAllGalaxies` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "baryonic Tully Fisher acceleration dwarfs clusters"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "OneKernel"` -> 0 hits; `"galaxy clusters dark matter"` -> 0 hits.
- Inspected `notes/batch6/KernelFromSPARC.md`, `notes/literature/sparc/RAR.mrt`, `BTFR_Lelli2019.mrt`, `SPARC_Lelli2016c.mrt`.
- `ls sims/batch6/OneKernelForAllGalaxies notes/batch6/OneKernelForAllGalaxies.md`: both free.

## Tested, and why
Synthesize the exact predictions of a universal linear kernel $K$ (and what modifications the starting assumption would allow) for:
(a) Baryonic Tully-Fisher relation ($M_b$ vs $V_f$, tested against `BTFR_Lelli2019.mrt` and the textbook $V^4 \propto M_b$ relation from memory);
(b) Radial Acceleration Relation ($g_{\rm obs}$ vs $g_{\rm bar}$, tested against `RAR.mrt`);
(c) Dwarf galaxies (SPARC dwarfs + ultra-faints from memory) and galaxy clusters (baryon/dark budget and cluster RAR offset from memory).

## Predictions (written BEFORE computing)
1. **(a) BTFR ($M_b$ vs $V_f$):** Any fixed linear kernel $K(d)$ satisfies $V_{\rm dark}^2 = M_b \cdot \mathcal{F}_K[\hat{\rho}_{\rm bar}]$, so at fixed galaxy shape $v^2 \propto M_b$ (slope $2$, compared against $2.42$ on SPARC `M1b` with empirical size variation). Observed `BTFR_Lelli2019.mrt` ($123$ galaxies) has slope $\sim 3.5\text{--}3.8$ (and textbook $V^4 \propto M_b$, from memory). No fixed $K$ can yield $V^4 \propto M_b$; only a galaxy-dependent cutoff $R(M_b) \propto \sqrt{M_b}$ (not contained in the linear starting assumption) gives $V^4 \propto M_b$. **Verdict: DISAGREES** for one kernel.
2. **(b) RAR ($g_{\rm obs}$ vs $g_{\rm bar}$):** Fixed $K$ splits galaxies vertically by $M_b$ (`M1b` RMS $0.365\,\mathrm{dex}$, `-0.634 dex` at low $g_{\rm bar}$). Even $R = \sqrt{G M_b / a_*}$ (`S3b`, `0.203 dex`) still leaves linear high-$g_{\rm bar}$ overshoot (`+0.059 dex`) unless suppressed at $g_{\rm bar} > a_0$. **Verdict: DISAGREES.**
3. **(c) Dwarfs and clusters:**
   - *Dwarfs:* $W = 5.4$ fails `63/175` SPARC outer points and ultra-faints ($M_{\rm dyn}/M_* \sim 10^2\text{--}10^3$, from memory). **Verdict: DISAGREES.**
   - *Clusters:* Global cluster ratio $M_{\rm dark}/M_b \approx 5.4\text{--}6$ (from memory) matches $W \approx 5.4$ globally, **but** galaxy-calibrated acceleration scaling ($W=19.5, a_* = 3.15\times 10^{-13}\,\mathrm{m/s}^2$) predicts $R_{\rm cl} = \sqrt{G M_{\rm cl}/a_*} \sim 6\text{--}8\,\mathrm{Mpc}$ for $M_{\rm cl} = 10^{14}\,M_\odot$ (from memory), over-diluting cluster cores ($r \sim 0.3\text{--}1\,\mathrm{Mpc}$) where observed clusters actually lie *above* the galaxy RAR (from memory) — and **NEEDS DATA** (radial X-ray gas + weak/strong lensing profiles of clusters, absent from SPARC).

## Results, slips, and limits
- `BTFR_Lelli2019.mrt` (`N=123` with `Vf>0`): observed slope `3.49` (OLS `log Mb` on `log Vf`), `3.75` (inverse OLS), `3.67` (error-weighted). `M1b` universal kernel gives `2.42` (`Vf` rms error `0.188 dex`), whereas `S3b` acceleration-scaled gives `3.49` (`0.058 dex`).
- `RAR.mrt` (`N=2693`): `M1b` gives `0.365 dex` RMS and `-0.634 dex` low-$g_{\rm bar}$ bias; `S3b` improves to `0.203 dex` (`-0.145 dex` at $-11.75$, `+0.059 dex` at $-9.25$).
- Dwarfs: `63 / 175` SPARC galaxies exceed $V_{\rm obs}^2 > 6.4 G M_b / r_{\max}$ at outer edge; ultra-faints ($M_{\rm dyn}/M_* \sim 100\text{--}1000$ from memory) far exceed `6.4`.
- Clusters ($M_b \sim 10^{14}\,M_\odot$, $r_{\rm core} \sim 500\,\mathrm{kpc}$, $M_{\rm dark}/M_b \sim 5.4\text{--}6$ from memory): galaxy-calibrated `S3a/S3b` gives $R_{\rm cl} = 1782\text{--}6654\,\mathrm{kpc}$, enclosing only $M_{\rm dark}/M_b(500\,\mathrm{kpc}) = 1.46\text{--}1.51$; exact radial profile test needs cluster X-ray + lensing data.
- Slip: none. Limits: cluster numbers and ultra-faints from memory; SPARC tables from Lelli, McGaugh, Schombert.
