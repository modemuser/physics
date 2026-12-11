# Run 2065 Pre-Run Predictions (Closed Before Running `run.py`)

**Date:** 2026-12-06  
**Labelling & Orders:** Uses `tick_frame_label` (`{1,2,3,4,X}`, `P0 = {4,X}`, `Pc = {1,2,3}`, `Pcp = {(1,2),(1,3),(2,3)}`) as primary frame matching `sims/run2054`–`run2061`, while also testing `physics.tick.LITERAL_ORDER` vs `STANDARD_ORDER` and noting `old_label` correspondence (`copies 1..4`) on root-attached quantities.  
**Notation:** $\varphi = \sqrt{5}$ (golden ratio $\phi = (1 + \varphi)/2$).

## Numbered Questions & Predictions

1. **(a) Exact Observable Sensitivity & Jacobian at `5p_A`:**
   - **P1a:** In `J_ph[i, f] = d(pull_i)/d(a_f)`, $a_\ell$ (`+0.21770\pi`) is pinned primarily (`> 80\%` of Fisher information) by the `0.05%` charged-lepton ratios $\mu/e$ and $\tau/\mu$; $a_u$ (`-0.52073\pi`) is pinned primarily by $t/c$ (`0.5%`), $b/t$ (`0.6%`), $V_{us}$ (`0.3%`), and $\delta_{\text{CKM}}$; $a_d$ (`+0.30303\pi`) is pinned primarily by $V_{us}$, $b/s$ (`0.9%`), $\tau/b$ (`0.5%`), and $\delta_{\text{CKM}}$.
   - **P1b:** Relaxing $a_u + a_d + a_\ell = 0$ to `6p_A` (three independent phases) is NOT a gauge/rephasing redundancy of $Y_u, Y_d, Y_\ell$, so `chi2_6p` will drop slightly below `2.714` (`\Delta \chi^2 \in [0.05, 1.5]`), with fitted $a_u + a_d + a_\ell$ consistent with $0$ within $1\text{–}2\sigma$.
   - **P1c (Reflection-order check):** Switching `tick_frame_label` construction from `STANDARD_ORDER` to `LITERAL_ORDER` (or conjugate order) leaves the `5p_A` spectrum, `chi2`, and phase Jacobian invariant up to unitary basis conjugation.

2. **(b) Single-Phase Framework Generators (removing hand-tuned `exp(i a_f)`):**
   - **P2 (`c25 = |c25| e^{i theta}`):** Making $c_{25}$ complex in $H_\nu$ (`B0, Mss`) alone induces complex eigenvectors $v_0, v_8$ in $G_{10}$, giving non-zero effective Schur phases, but will NOT simultaneously hit $(a_u, a_d, a_\ell) \approx (-0.52, +0.30, +0.22)\pi$; predict `chi2_4p > 50`. Coupling $e^{i\theta}$ to $H_d$ and $H_u$ subleading pockets may reduce $\chi^2$, but likely still leaves `chi2_4p > 30`.
   - **P3 (Complex structure rotation `J -> cos(theta)*J` and `H_f = Re + e^{i theta} (i Im)`):** `Re + e^{i theta} (i Im)` breaks Hermiticity and rotates the relative phase between `Re` and `i Im`, outperforming `J -> cos(theta)*J` (`chi2_4p` lower for `Re + e^{i theta} i Im`). We do not know beforehand whether it hits `chi2_4p < 20` or stalls at `chi2_4p > 50` because $a_u < 0$ vs $a_d, a_\ell > 0$ have opposite signs.
   - **P4 (`E8` hypercharge/day-sum `exp(i c f theta)` and Coxeter tick phase `exp(i theta t)` on `h` vs legs):** By matrix algebra, any purely separable diagonal leg phase $\exp(i\theta (q_L(a) + q_R(b)))$ cancels identically in $M_{3\times 3} - M_{\text{sch}}$ (`chi2_4p > 1000`). Only phases depending on the joining root $h$ (e.g. heavy-place count $n_{\text{heavy}}(h) \in \{0,1,2\}$, $u_{\text{orb}}(h)$, or $W$-tick phase of $h$) or non-separable $(a,b)$ phases shift the relative Schur phases. We predict `h`-attached phases give much lower $\chi^2$ than leg-only phases, though we do not know whether any single `h`-phase reaches `chi2_4p < 20`.

3. **(c) Koide $Q_L$ & $2\pi/9$ Bridge + 20-Trial Null Calibration:**
   - **P5 (Koide bridge):** The SM-evolved PDG leptons already have $Q_{\text{target}}(M_t) \approx 0.66793$ (`Q_pole_PDG = 0.6666645` plus QED running shift $\Delta Q_{\text{QED}} \approx +0.00126$). Hence forcing $Q_L(M_t) = 2/3$ will **conflict** with the `0.05%` $\mu/e, \tau/\mu$ targets (`chi2 > 10`) and push $a_\ell$ away from $0.2177\pi$, whereas $Q_L(\text{pole}) = 2/3$ sits near $5p_A$ (`~0.218\pi`, between $2/3\text{ rad} = 0.2122\pi$ and $2\pi/9 = 0.2222\pi$).
   - **P6 (`20`-trial random-universe null calibration):** Across 20 fake universes with independent $\pm 15\%$ uniform multiplicative perturbations on the 17 observables (with fixed `SIGMA17_PDG`), `0/20` (at most `1/20`) will achieve `chi2_3p(2*pi/9, 3*pi/10) <= 4.330` or `chi2_0p <= 5.081`, and median fake `chi2_5p` will exceed `50`.
