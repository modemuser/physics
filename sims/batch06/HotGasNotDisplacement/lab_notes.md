# A11 `HotGasNotDisplacement` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "hot diffuse gas isothermal sphere flat curve"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "circumgalactic medium baryon fraction"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "HotGas"` -> 0 hits; `"isothermal"` -> 13 lines (all `CRY-116` thermodynamic Maxwell's demon, unrelated to galactic gas).
- Inspected `notes/literature/shadow-worlds-2026-12-03.md` (Foot 2004/2014 isothermal mirror gas halo at ~200 eV, heated by supernovae via photon mixing) and `sims/batch6/sparc_lib.py`.
- `ls sims/batch6/HotGasNotDisplacement notes/batch6/HotGasNotDisplacement.md`: both free.

## Tested, and why
Test the alternative from the mirror-matter literature (`shadow-worlds-2026-12-03.md`, Lesson 4): instead of displacing the stellar+cold-gas disk via a kernel $K(d)$, what if what we read from the other worlds is their **matter as it is**, dominated by a hot diffuse circumgalactic / intergalactic gas halo in hydrostatic/isothermal balance?
(a) Textbook CGM/cosmic baryon picture (marked **from memory**, assumed forms written out).
(b) Quantitative test against all 175 SPARC galaxies (`Upsilon_d = 0.5, Upsilon_b = 0.7`, 2 global numbers) with **ONLY the total reading weight $W$ free** (one more counted number: 3 total), fixing the hot-gas halo distribution from each galaxy's observed baryons via one stated textbook scaling (never tuning $T_{\rm gas}$ per galaxy, which would add 175 free parameters = no test).
(c) Compare free-parameter count and $\chi^2/\mathrm{pt}$ against A6's kernel fits.

## Predictions (written BEFORE computing)
1. **Textbook hot gas budget (a, from memory):** Globally, cosmic baryons have $\Omega_b \approx 0.049$ while stars + cold HI/H$_2$ in galaxies account for only $\sim 10\text{--}20\%$ of cosmic baryons ($\Omega_{\rm *,cold} / \Omega_b \sim 0.1\text{--}0.2$, from memory); the remaining $\sim 80\text{--}90\%$ is warm-hot diffuse gas (WHIM and circumgalactic medium, CGM, $T \sim 10^6\,\mathrm{K}$ around $L_*$ galaxies like the Milky Way, with $\beta$-model or cored isothermal profile $\rho_{\rm gas,hot}(r) = \frac{\rho_0}{1 + (r/r_c)^2}$, $M_{\rm hot}(<r_{\rm vir}) \sim 2\text{--}5\,M_{\rm *,cold}$).
2. **Against SPARC with ONLY $W$ free (b):**
   - *Model H1 (isothermal CGM fixed at Milky-Way-like scale $v_c = 220\,\mathrm{km/s}$, $r_c = 5\,\mathrm{kpc}$, no galaxy scaling):* Like A6's fixed universal kernel, this has ONLY 1 free number $W$ (+ 2 $\Upsilon$), and **fails SPARC badly** ($\chi^2/\mathrm{pt} \gg 100$) because dwarfs ($V_f \sim 30\text{--}70\,\mathrm{km/s}$) get a $200\,\mathrm{km/s}$ halo!
   - *Model H2 (textbook stellar-feedback-cooled CGM where $M_{\rm hot}$ scales with $M_{\rm disk+cold}$ and $T_{\rm hot}$ tracks galaxy virial speed — wait: in our own world, does a dwarf have a hot virial gas halo at $T_{\rm vir} \sim 10^4\text{--}10^5\,\mathrm{K}$?)* Even if a dwarf's hot gas is scaled only by a universal baryon-to-virial-mass law (no per-galaxy free parameter, only $W$ free!), in a **linear** $W$-weighted shadow of "worlds like ours", $V_{\rm dark}^2(r)$ at fixed virial mass fraction $f_{\rm hot}$ still scales as $M_b / r_{\rm vir}$, so keeping $V_f^4 \propto M_b$ STILL requires $r_{\rm vir} \propto \sqrt{M_b}$ (the same acceleration scaling as A6 S3!). Worse: in our own world, low-mass dwarfs lose their hot gas via supernova feedback and photoionization, AND if other worlds' CGM is hot diffuse gas in *their* galaxies' potential well, in worlds *like ours* their halo potential well IS already dominated by $5.4\times$ dark matter — wait: in pure baryonic worlds without pre-existing CDM, a self-gravitating hot gas of mass $M_{\rm hot} \sim 5\,M_{\rm gal}$ at $T_{\rm vir}$ has $V_{\rm hot}^2 \sim G M_{\rm hot}/R_{\rm vir}$, which only reaches SPARC dwarf velocities if $R_{\rm vir}$ is small or $M_{\rm hot}/M_b$ is much larger in dwarfs ($\sim 20\text{--}100$, NOT constant $W$)!
   - Thus with **only $W$ free** (fixed $f_{\rm hot}$ and fixed $r_c/R_{\rm disk}$ or fixed virial $T$), H1/H2 will have **much worse $\chi^2/\mathrm{pt}$ than A6's acceleration-scaled kernel S3** (and if H3 uses $r_{\rm vir} \propto \sqrt{M_b}$, it simply reproduces the same scaling as S3 with the same free-number count!).
3. **Comparison with A6 (c):** Foot's isothermal gas model achieves flat curves in individual galaxies by adjusting $T_{\rm gas}$ and $r_c$ per galaxy (2 free numbers per galaxy = 350 parameters on SPARC), OR by adding supernova heating proportional to $L_*$; with only $W$ free and worlds strictly like ours, SPARC distinguishes them via the $M_b \propto V_f^4$ scaling and dwarf mass-to-light ratios.

## Results, slips, and limits
- `H1_fixed_MW_isothermal` ($n_{\rm free}=3$): $W_{\rm best} = 2.94$, $\chi^2/\mathrm{pt} = 109.17$, med $= 17.79$.
- `H2_Rdisk_isothermal` ($n_{\rm free}=3$): $W_{\rm best} = 28.23$, $\chi^2/\mathrm{pt} = 89.51$, med $= 23.36$.
- `H3_cosmic_R200_isothermal` ($n_{\rm free}=3$, $R_{200} \propto M_b^{1/3}$): $W_{\rm best} = 24.81$, $\chi^2/\mathrm{pt} = 64.53$, med $= 16.76$. At $W = 5.4$ fixed ($n_{\rm free}=2$), $\chi^2/\mathrm{pt} = 240.51$.
- Slip: none. Limits: textbook CGM parameters and $\rho_{\rm crit} = 136\,M_\odot/\mathrm{kpc}^3$ from memory; SPARC data from Lelli, McGaugh, Schombert.
