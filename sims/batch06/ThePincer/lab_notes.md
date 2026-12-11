# A4 `ThePincer` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "Bullet Cluster microlensing compact bodies"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "cluster collision stars gas shadow"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "microlensing"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "Bullet"` -> 1 unrelated hit (`notes/tower-doublings-2026-11-26.md`).
- Inspected `notes/literature/shadow-worlds-2026-12-03.md` (`Manyfold Universe` 3.2/3.3 flagging dark stars vs wide halos).
- `ls sims/batch6/ThePincer notes/batch6/ThePincer.md`: both free.

## Tested, and why
Put the two observational jaws against one another under A2's kernel $K(d)$ and our starting assumption ($W = 5.4$, worlds like ours, all astrophysical numbers marked **from memory** with assumed forms written explicitly):
(a) Cluster collision (Bullet Cluster: $f_{\rm gas} \approx 0.85$ stopped at center, $f_{\rm gal} \approx 0.15$ offset by $\pm x_{\rm gal} \approx 350\,\mathrm{kpc}$, from memory): compute the shadow mass surface density $\Sigma_{\rm dark}(x, y)$ both for synchronized collisions and for collisions displaced by $d_n$.
(b) Microlensing of stars in the Milky Way halo (LMC/M31 lines of sight, from memory): compute optical depth $\tau$, Einstein radius $R_E(w_n M_*)$, crossing time $t_E(w_n M_*)$, and finite-source threshold $R_E \lesssim R_{\rm source}$ as a function of reading weight $w_n$ per world.
(c) Search the full $(N, f_{\rm gas}, R_{\rm kernel})$ space for any surviving region.

## Predictions (written BEFORE computing)
1. **Cluster collision (a):** Because $K(d) \ge 0$ is a radial convolution with $\int K\,d^3 d = W = 5.4$, for ANY synchronized collision with $f_{\rm gas} > 0.5$ (in clusters $f_{\rm gas} \approx 0.85 \gg f_{\rm gal} \approx 0.15$, from memory), the shadow mass is $5.4\times$ a smoothed copy of $(0.85\,\rho_{\rm gas} + 0.15\,\rho_{\rm gal})$. Thus **the lensing/dark peak ALWAYS sits on the stopped X-ray gas at $x = 0$, NOT on the offset galaxies**, for any kernel width $R$ (a broad kernel $R \gg x_{\rm gal}$ spreads the peak into a wider plateau still centered at $x = 0$, never creating two bimodal peaks centered on the galaxies!). Displacing the other worlds' collisions by $d_n$ only blurs the same central gas peak further (or shifts it by $\langle d_n \rangle$ if biased, never locking onto the galaxies).
2. **Microlensing (b):** Let shadow stars have typical mass $M_* \approx 0.5\,M_\odot$ and mass fraction $f_* \approx 0.2\text{--}1.0$ of the halo, read with weight $w_n = W / N_{\rm eff}$ per world. Because the Schwarzschild lensing mass of a star in world $n$ is $M_{\rm eff} = w_n M_*$, its Einstein radius scales as $R_E \propto \sqrt{w_n M_*}$, so its cross section $\pi R_E^2 \propto w_n M_*$. Summing over $N_{\rm eff}$ worlds, the **total microlensing optical depth** is
   $$\tau_{\rm tot} = N_{\rm eff}\,\tau_1(w_n M_*) \propto N_{\rm eff} \cdot w_n M_* = W M_* \sim 5.4\,\tau_{\rm MACHO} \approx 2.7 \times 10^{-6}$$
   — **independent of $N_{\rm eff}$** in the point-source regime! For $N_{\rm eff} = 15$ ($w_n = 0.36$, $M_{\rm eff} = 0.18\,M_\odot$), EROS/OGLE bounds ($f_{\rm MACHO} < 0.08$ at $0.1\text{--}1\,M_\odot$, from memory) **rule out** stellar shadow halos if $f_* \gtrsim 0.015$. However, for $N_{\rm eff} \gtrsim 10^{11}$ (A7 stack sampling, $w_n \lesssim 5\times 10^{-11}$, $M_{\rm eff} \lesssim 3\times 10^{-11}\,M_\odot$), $R_E$ drops below the projected stellar radius $R_{\rm src}(D_L/D_S)$ of source stars in M31/LMC, suppressing point-source magnification by finite-source smearing and opening the microlensing jaw!
3. **Combined pincer (c):** At $N_{\rm eff} = 15$, **both jaws close (dead)**. At $N_{\rm eff} \gg 10^{11}$ (stack sampling), microlensing is evaded by finite-source suppression, **but the Bullet Cluster jaw STILL kills "worlds like ours"**: as long as cluster baryons are predominantly collisional gas ($f_{\rm gas} \approx 0.85$), the shadow of a cluster collision cannot follow the galaxies! Escaping both requires both $N_{\rm eff} \gg 10^{11}$ AND abandoning "worlds like ours" in clusters ($f_{\rm gas} < 0.5$, i.e. mostly collisionless stars/compact bodies).

## Results, slips, and limits
- Cluster collision (`f_gas = 0.85, f_gal = 0.15`, `x_gal = 350 kpc`): for all `R_max in {100, 300, 600, 1000} kpc`, total mass peak stays at `x = 0.0 kpc` (stopped gas), with `Sigma_tot(gal)/Sigma_tot(0) = 0.237` to `0.394`. Sweep at `R=300 kpc`: peak jumps to the galaxies (`-328 kpc` on the 64^3 grid) only when `f_gas <= 0.30` (fails for `f_gas >= 0.50`).
- Microlensing (`M_* = 0.5 M_sun`): `t_E = 33.7 d` (`M_eff = 0.18 M_sun`) at `N = 15`; finite-source suppression (`rho_src > 1`) occurs only for `N_eff >= 10^{10}` (`rho_M31 = 3.72`, `rho_LMC = 14.0`).
- Slip: none in predictions. Limits: 64^3 grid resolution `dx = 46.9 kpc` (which is why galaxy peak sits at `-328 kpc` vs `350 kpc`), all astrophysical numbers from memory.
