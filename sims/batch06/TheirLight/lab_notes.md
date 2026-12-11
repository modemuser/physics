# A10 `TheirLight` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "extra radiation BBN mirror temperature"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "CMB peaks sound horizon shadow worlds"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "N_eff"` -> 27 lines (`CRY-445..447`, `LightBendingAndShapiro.lean`, `CRY-085`, `CRY-086` — where `n_eff` means refractive index, not neutrino species).
- `.venv/bin/python scripts/seen.py "Ciarcelluti"` -> 0 hits.
- Inspected `notes/literature/shadow-worlds-2026-12-03.md` (Ciarcelluti `arXiv:astro-ph/0409633` bound $T'/T < 0.64$ for one copy; Manyfold Universe `arXiv:hep-ph/9911386`) and Batch 6 B8 `DoesLightWeigh`.
- `ls sims/batch6/TheirLight notes/batch6/TheirLight.md`: both free.

## Tested, and why
Compute the exact extra relativistic energy density ($\Delta N_{\rm eff}$) during BBN and CMB from the other worlds' radiation under our starting assumption ($T' = T$, total reading weight $W = 5.4$), test against the published bound ($T'/T < 0.64$ for 1 copy from `shadow-worlds-2026-12-03.md`, plus modern $\Delta N_{\rm eff} < 0.3$ from memory), and combine with B8 (`DoesLightWeigh`) to settle whether light being unread or meeting-only rescues the starting assumption.

## Predictions (written BEFORE computing)
1. **Before $e^\pm$ annihilation ($T \sim 1\,\mathrm{MeV}$):** One SM world has $g_* = 2 + \frac{7}{8}(4 + 6) = 10.75$, while one active neutrino species has $g_{\nu,1} = \frac{7}{8}\cdot 2 = 1.75$. Thus 1 copy at $T'=T$ gives $\Delta N_{\rm eff} = 10.75/1.75 \approx 6.14$. Ciarcelluti's 1-copy bound $T'/T < 0.64$ corresponds to $\Delta N_{\rm eff} < 6.143 \times 0.64^4 \approx 1.03$. With total weight $W = 5.4$:
   - Full SM radiation ($\gamma, e^\pm, 3\nu$): $\Delta N_{\rm eff} = 5.4 \times 6.143 \approx 33.2$ ($32\times$ the Ciarcelluti bound, $>100\times$ modern $\Delta N_{\rm eff} \lesssim 0.3$).
   - Photons alone (if $e^\pm$ are already read as matter/meetings or excluded): $\Delta N_{\rm eff} = 5.4 \times 2/1.75 \approx 6.17$ ($6\times$ the Ciarcelluti bound).
2. **After $e^\pm$ annihilation ($T \lesssim 0.1\,\mathrm{MeV}$ to CMB):** $T_\nu = (4/11)^{1/3} T_\gamma$, so $g_{\nu,1}^{\rm after} = 1.75 \times (4/11)^{4/3} \approx 0.454$. Photons alone give $\Delta N_{\rm eff} = 5.4 \times 2 / 0.454 \approx 23.8$, and $\gamma + 3\nu$ gives $\Delta N_{\rm eff} \approx 40.0$.
3. **Temperature bound for $W = 5.4$:** Rescuing BBN by lowering $T'/T$ requires $T'/T \lesssim (1.03/33.2)^{1/4} \approx 0.42$ (Ciarcelluti) or $T'/T \lesssim (0.3/33.2)^{1/4} \approx 0.31$ (modern bound).
4. **Effect of B8 (`DoesLightWeigh`):** Because photons at BBN scatter $\Gamma/H > 10^{15}$ times per Hubble time, "only meeting light weighs" STILL gives $\Delta N_{\rm eff} = 6.2\text{--}33.2$ at BBN! And denying gravity to light altogether (even free light) fails the CMB on our own world (B8(c)(iii)). Thus **A10 ends our starting assumption ($T' = T$, light read with weight $5.4$) as it stands.**

## Results, slips, and limits
- Computed (`run.py`): at $W=5.4$, $T'=T$, $\Delta N_{\rm eff} = 33.17$ (1 MeV full SM; $32.2\times$ Ciarcelluti), $6.17$ (1 MeV photons only), $23.78$ (post-$e^\pm$ photons only), $39.98$ (post-$e^\pm$ full). Required $T'/T < 0.420$ (Ciarcelluti) or $< 0.308$ (modern $\Delta N_{\rm eff} < 0.30$ from memory).
- Slip: none. Limits: sharp $e^\pm$ decoupling approximation.
