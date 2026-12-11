# A5 `WhatDiffersBetweenWorlds` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "chaos decorrelation nbody"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "WhatDiffersBetweenWorlds"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "world history diverge halo"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "decorrelation"` -> 0 hits.
- `ls sims/batch6/WhatDiffersBetweenWorlds notes/batch6/WhatDiffersBetweenWorlds.md` -> both free.

## Tested, and why
Test with a softened symplectic leapfrog N-body toy (`N = 120` equal-mass Plummer particles per world, $a = 1$, $\epsilon = 0.25$, $G = 1$, $M_{\rm world} = 1$, $W \in \{2, 4, 8\}$ worlds, self-weight $1$, cross-weight $w \in \{0.0, 0.05, 0.20, 0.36, 1.0\}$, identical virialized initial conditions up to $\sigma_x = 10^{-4}$ position perturbation, plus an explicit initial CM velocity-kick test $\delta v_{\rm CM} = 0.05 v_{\rm rms}$) how much two or more coupled worlds diverge in:
(a) small-scale particle/substructure trajectories ($\delta r(t)$, Lyapunov rate $\lambda$ in $t_{\rm dyn}^{-1}$, saturation time $t_{\rm sat}$);
(b) centre-of-mass separation $\Delta R_{\rm CM}(t)$ vs $t$ and $w$ (zero initial kick vs small initial kick $\delta v_{\rm CM}$);
(c) the radial extent ($r_{50}$, $r_{90}$) of the summed $W$-world density compared to one world alone.

## Predictions (written BEFORE computing)
1. **(a) Fast chaotic decorrelation:** In any softened $N$-body system ($N = 200$, $\epsilon = 0.25$), orbital chaos / $N$-body relaxation amplifies small trajectory differences exponentially at $\lambda \sim O(0.5\text{--}2)\,t_{\rm dyn}^{-1}$, so an initial $10^{-4}$ perturbation reaches order unity ($\delta r \sim r_{50}$) within $t_{\rm sat} \sim \frac{\ln(10^4)}{\lambda} \approx 5\text{--}15\,t_{\rm dyn}$, **even if** the total macroscopic potential is held close to fixed (because chaos persists at $w = 0$ as well as $w > 0$, and coupling slightly alters the chaos rate via $N_{\rm eff}$ vs shared potential).
2. **(b) Centres of mass stay bound for $w > 0$, wander only at $w = 0$:** With symmetric cross-weight $w > 0$, mutual gravity between overlapping worlds acts as an attractive restoring spring of frequency $\omega_{\rm CM} \sim \sqrt{W w G \bar{\rho}} \propto \sqrt{W w}\,t_{\rm dyn}^{-1}$ (relative to single-world $t_{\rm dyn}$). Therefore:
   - At $w = 0$, a small initial offset/kick $\delta v_{\rm CM}$ grows linearly ($\Delta R_{\rm CM} \propto t$) and internal fluctuations wander monotonically;
   - For $w > 0$ (e.g. $w = 0.36, W = 4$), two or more worlds' centres **remain tightly bound** around the global CM (with saturation/oscillation amplitude shrinking as $\sim (W w)^{-1/2}$, well below $r_{50}$ once $W w \gtrsim 1$).
3. **(c) Summed extent ($r_{50}, r_{90}$):** When each world starts virialized in the combined $M_{\rm eff} = 1 + (W - 1)w$ potential and CMs stay bound ($\Delta R_{\rm CM} \ll r_{50}$), **chaotic decorrelation of particle phases alone will NOT substantially puff up $r_{50}$ or $r_{90}$** of the summed density compared to a single world! (Only weak two-body relaxation over $20\,t_{\rm dyn}$ or $w=0$ CM drift can broaden the sum; a wide halo requires displaced histories/halos from the start or external/lattice displacement $d_n$, not gravitational chaos in a shared well.)

## Results, slips, and limits
- **Energy conservation across all 11 runs:** `max |dE/E0| = 1.23e-5` (`r_h0 = 1.2960`, `dt = 0.015 t_dyn`, `T = 20 t_dyn`, `N = 120` per world).
- **FAILED PREDICTION on (a) Lyapunov speed and `w`-trend:**
  - Prediction 1 expected $\lambda \sim 0.5\text{--}2 / t_{\rm dyn}$ and saturation `delta_r ~ r_50` within `5-15 t_dyn`. With softened Plummer cores ($\epsilon = 0.25 a$, $N = 120$), measured chaos is much slower: at `w = 0.00`, $\lambda = 0.227 / t_{\rm dyn}$ (`dr_fin = 0.00594 r_h`, unsaturated at $20\,t_{\rm dyn}$).
  - Crucially, **increasing the cross-world coupling $w$ suppresses trajectory divergence instead of leaving it $O(1)$:** for $W = 4$, $\lambda$ drops monotonically from `0.266 / tdyn` (`w = 0.05`) to `0.170` (`w = 0.20`), **`0.0472` (`w = 0.36`)**, and **`0.0292` (`w = 1.00`)**, and increasing $W$ at `w = 0.36` drops $\lambda$ further (`0.161` at $W=2$, `0.0472` at $W=4$, `0.0380` at $W=8$). At $w = 0.36, W = 4$, `delta_r` only reaches `0.000266 r_h` by $20\,t_{\rm dyn}$ (vs `0.000191` initially), because every world shares a single smooth potential dominated by the coupled ensemble and experiences $1/W$-suppressed differential two-body scattering plus short-range mutual attraction between paired particles $i$ across worlds.
- **(b) Centre-of-mass separation:** Prediction 2 confirmed cleanly.
  - Zero initial kick: CMs stay locked within `< 1.0e-4 r_h` (`1.64e-5 r_h` at `w = 0.36, W = 4`).
  - Small initial opposite kick (`cm_kick = 0.05 v_rms`, $W = 4$): at $w = 0.00$, worlds wander freely apart (`cm_max = 0.9871 r_h`, `cm_fin = 0.7936 r_h`, broadening `r50_sum/one` to `1.1011`). For $w > 0$, mutual gravity binds the CMs cleanly (`cm_max = 0.1057, cm_fin = 0.0519 r_h` at `w = 0.05`; `cm_max = 0.0504, cm_fin = 0.0213 r_h` at `w = 0.36`).
- **(c) Summed density profile vs single world:** Prediction 3 confirmed cleanly. For every coupled run ($w \ge 0.05$, both zero kick and $0.05\,v_{\rm rms}$ kick), `r50_sum / r50_one = 0.9917 - 1.0014` and `r90_sum / r90_one = 1.0000 - 1.0138`. Shared-well gravitational chaos does NOT generate a broader dark halo than a single world.
- **Optimization / script slip recorded:** Initial `N = 200` 3D-tensor `einsum` run exceeded `100 s`; cancelled and vectorized via 2D BLAS (`pos @ pos.T`, `weights @ pos`) with `N = 120`, finishing in `46.55 s` (`OPENBLAS_NUM_THREADS=1`).
- **Limits:** Small-`N` (`120`) softened collisionless toy without gas physics, star formation feedback, cosmological expansion, or external satellite encounters; testing a rougher clumpy merger / galaxy-formation collapse could shorten `t_sat` toward a few `t_dyn`, though symmetric CM binding (`w > 0`) still holds at the mean-field level.
