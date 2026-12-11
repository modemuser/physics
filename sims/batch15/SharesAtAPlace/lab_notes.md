# Lab notes — B10 `SharesAtAPlace`

**Date:** 2026-12-04  
**Question:** On the tick-walk at `E_12`, compute properly at each vertex `x` and tick `t`, among the wires `(label, link, hand)` present there, the share whose tick carries a bit (`g != 0`) weighted by the state's probability: `alpha(x)` (`g = 0` share), `omega(x)` (`g != 0` share), and `u(x) = omega(x) - alpha(x)`, for:
1. One walker at rest of each kind (Reading A & B / 23 `W`-rings, both at a single tick `t` and averaged over a `30`-tick day, evolved on a 1D `E_12` lattice walk).
2. A pair of walkers (conjugate pair `(r, -r)`, doublet pair `(nu, e)` / `(u, d)`, and two separated walkers).
3. A uniform background of all `240` root kinds (`16` wires per root per vertex).
Check:
- Does a body carry an excess `Delta u(x) = u(x) - u_bg` around it that falls off with distance (radial profile)?
- Does `N = alpha / omega` at the walker's location relate to its lagged rest frequency (`eig(W_lag(q = 0))`)?

**Searches run first:**
1. `scripts/registry.py find shares gravity alpha omega E12` -> `CRY-1112/1139` (`g = <W a, theta>`), `CRY-640/646/676/738`.
2. `scripts/seen.py shares place walker E12 gravity` -> `sims/run1737/lab_notes.md` (whether body's `alpha, omega` and place's `alpha, omega` are the same shares), Batch 14 B7 (`TheSharesAndGravity`).

**Pre-registered predictions (before running):**
1. **Uniform background of all `240` kinds (16 wires each):** At every vertex `x` and every tick `t`, `W^t` permutes the `240` roots bijectively, so `alpha_bg(x, t) = 126/240 = 21/40 = 0.525`, `omega_bg(x, t) = 114/240 = 19/40 = 0.475`, `u_bg = -1/20 = -0.05`, and `N_bg = 21/19 = 1.10526` identically everywhere (not `1/2`, unless one restricts to the `6` `alpha=omega=1/2` rings `(X, L, Lbar)`!).
2. **One walker at rest of each kind on the `E_12` lattice walk:** At `q = 0`, the spatial shift `exp(+- i g q)` reduces to identity (`1`), wait — NO! Look carefully at the `E_12` tick-walk `U_L(g q)` (`Wlag` of B1/B6/B7)! When `g = 0`, the walker does NOT hop spatially EVEN AT `q != 0` (`U_L(0) = Rev S_8 = U_scat(0)` is purely local at `x`!). When `g != 0`, `U_L(g q)` hops to nearest neighbours `x ± g * dx_wire` (and with mass mixing `cos m I - i sin m X_16` mixes `L <-> R` locally!). Wait: what if `q = 0` (at rest!)? In position space, a **point walker at rest** initialized as a delta at `x_0` (`psi(x_0) = e_{rest}(q=0)`, which is a **plane wave** at `q=0`, uniform everywhere!) vs a **localized resting wavepacket** (`q = 0` coin eigenstate modulated by a narrow Gaussian `exp(-x^2/(2 sigma^2))` or single-site state):
   - A single-site walker evolved on the lattice spread only by `±|g| <= 2` sites per tick (ballistic/Zitterbewegung within the causal cone or trapped around `x_0` when `m` is large!). Outside the support of the walker's wavefunction `rho_w(x) = |psi_w(x)|^2`, **`rho_w(x) == 0` identically**, so adding it (incoherent density or orthogonal packet) on top of the uniform background leaves **`alpha(x) = alpha_bg, omega(x) = omega_bg, u(x) = u_bg` EXACTLY (`Delta u(x) = 0`) everywhere `rho_w(x) = 0`!**
   - There is **NO Poisson `1/r` tail** in `(alpha(x), omega(x), u(x))` outside the walker: the excess `Delta u(x) = (rho_w(x) / (rho_bg + rho_w(x))) * (u_w(x) - u_bg)` is **strictly concentrated on the walker itself** and zero elsewhere!
3. **`N = alpha / omega` vs lagged rest frequency:** At `q = 0` (`U_L(0) = Rev S_8`, `U_R(0) = S_8 Rev S_8 ...`), the `16 x 16` rest walk unitary `W_lag(k=0)` has rest frequencies `omega_rest` (`angle(eig(W_lag(0)))`) that depend ONLY on `m` and the `16 x 16` coin (`S_8, Rev, T_1, X_16`), completely **independent of `g` (`alpha, omega`)**! Across all `23` `W`-rings (kinds), `N = alpha / omega` spans `(0?, 1/4, 1/3, 1/2, 1, 2, 3, inf)`, bearing **zero** functional relationship to the lagged rest frequency (which is fixed solely by `m` at `q = 0` — or `d` at `q -> 0` where curvature is weighted by `g^2`, not `alpha/omega`!).
4. **Conclusion prediction:** Therefore, if confirmed, we must state plainly that **the turn's bit `g != 0` is NOT the gravity chapter's share without a further rule** (e.g., an equation linking background wire weights to presence of a body via discrete Poisson/wave equation or non-local metric rule).
