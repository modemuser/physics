# A9 `GalaxiesWithoutShadows` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "galaxies without dark matter empty halos"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "DF2"` -> 0 hits.
- Inspected `notes/literature/sparc/SPARC_Lelli2016c.mrt` (for empirical $V_{\rm obs}^2/V_{\rm bar}^2$ vs $M_b$ mass trend across SPARC) and `notes/batch6/QUEUE.md` item A9.
- `ls sims/batch6/GalaxiesWithoutShadows notes/batch6/GalaxiesWithoutShadows.md`: both free.

## Tested, and why
Quantify the predictions of our starting assumption (divergent histories across $N_{\rm eff}$ worlds) for:
(1) **Shadowless galaxies** (galaxies in our world with little/no dark pull; e.g. NGC 1052-DF2/DF4, from memory, contested) and **empty shadows** (dark pulls with no visible galaxy in our world), as a function of kernel width $R$, effective sample count $N_{\rm eff}$, and formation epoch / correlation $r$;
(2) The **mass trend**: whether small galaxies (forming late / more stochastic) should have *weaker* dark pull than massive early-forming galaxies, tested directly against observation (from memory) and the 175 SPARC galaxies!

## Predictions (written BEFORE computing)
1. **Occurrence rates vs $N_{\rm eff}$ and correlation:** If conditional on our galaxy existing, each other world forms a matching galaxy inside kernel radius $R$ with probability $p_{\rm cond}(M, R) \in (0, 1)$, then the shadow mass ratio $W_{\rm eff} = \sum_{n=1}^{N_{\rm eff}} w_n I_n$ has mean $W p_{\rm cond}$ and standard deviation $W\sqrt{p_{\rm cond}(1-p_{\rm cond})/N_{\rm eff}}$.
   - For **$N_{\rm eff} = 15$**: if $p_{\rm cond} = 0.5$, shadowless galaxies ($W_{\rm eff} < 0.2 W$) have probability $\sim 1.8\%$, and strictly $0$ shadow has $(1-p_{\rm cond})^{15} \approx 3\times 10^{-5}$.
   - For **$N_{\rm eff} \ge 10^3$** (A7 stack sampling): $\sigma / \mu \propto 1/\sqrt{N_{\rm eff}} \to 0$, so purely random world-to-world stochasticity produces **essentially zero** shadowless galaxies! Only a spatially wide kernel ($R \gg R_{\rm gal}$, diluting surface density within $R_{\rm gal}$ as $(R_{\rm gal}/R)$ for $1/d^2$) or an asymmetric world history can reduce the inner pull.
2. **Empty shadows:** When our world fails a local star-formation threshold (probability $1 - p_0$) while fraction $p_0$ of other worlds succeed, a dark pull of expected mass $W p_0 M_{\rm halo}$ appears with no galaxy in our world — *more* common than shadowless galaxies whenever $p_0 < 0.5$, though smeared by kernel width $R$ (peak surface density suppressed by $\sim (R_{\rm gal}/R)^2$).
3. **Sharp failure on the mass trend:** Early-forming massive galaxies sit on high-$\sigma$ primordial density peaks ($\nu \gg 1$, high cross-world correlation $r \to 1 \implies p_{\rm cond} \to 1$), whereas small dwarfs form late from low-$\sigma$, environmentally sensitive / feedback-vulnerable peaks ($p_{\rm cond}$ smaller). Hence the starting assumption predicts **$M_{\rm dark}/M_b$ should DECREASE toward small dwarfs** (small galaxies should be the ones *without* shadows!). Observation (from memory, plus SPARC) shows the exact **opposite**: dwarfs are the *most* dark-matter-dominated galaxies ($M_{\rm dark}/M_b$ increases toward low $M_b$)! Verdict: **DISAGREES.**

## Results, slips, and limits
- Peak-threshold model ($W = 5.4$ from memory): conditional twin probability drops with correlation $r_{\rm corr}$ (`Massive r=0.90`: $E[M_d/M_b]=3.55$, $P(<0.2W)=3.8\times 10^{-4}$ at $N=15$, $7.8\times 10^{-194}$ at $N=1000$; `Small dwarf r=0.25`: $E[M_d/M_b]=2.23$, $P(<0.2W)=0.075$ at $N=15$; `Ultra-faint r=0.10`: $E[M_d/M_b]=1.89$, $P(<0.2W)=0.174$ at $N=15$).
- SPARC empirical check (`Lelli, McGaugh, Schombert`): `35` dwarfs ($\log M_b < 9$) vs `50` giants ($\log M_b > 10.5$) give median $M_{\rm dark}/M_b$ at $2.2 R_d$ = `2.09` (dwarfs) vs `0.74` (giants), slope `-0.227`; and median $M_{\rm dyn}(r_{\max})/M_*$ = `21.28` (dwarfs) vs `4.94` (giants), slope `-0.241` — opposite to the stochastic model!
- Slip: initial check at outer HI edge `r_max` showed nearly flat `M_dark(r_max)/M_b` (`3.36` vs `3.16`) because outer gas extends further in spirals; optical-disk `2.2 R_d` and `M_dyn/M_*` reveal the steep negative mass trend directly in SPARC.
- Limits: idealized Gaussian peak-threshold model; ultra-faint and DF2/DF4 claims are from memory.

- **Reviewer-caught fix applied:** Replaced independent `binom.cdf` approximation with exact numerical integration over `z_shared` posterior (`correlated_rates`): $P(<0.2W)$ at $N=15 \to 14.8\%\text{--}27.3\%$ ($9.1\%\text{--}21.3\%$ at $N=1000$); $P(\text{empty}>0.3W)$ at $N=15, z_{\rm th}=0.5 \to 37.2\%\text{--}44.3\%$.
