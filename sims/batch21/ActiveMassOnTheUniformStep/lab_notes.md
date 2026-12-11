# W8 `ActiveMassOnTheUniformStep`: Lab Notes

**New relative to:** `RestFromScatter`, `BOD-067..070`, `run 1667`, `W1 NoClockInTheStep`.
**Spine section:** `Gravity: active mass and marks`.

## Predictions (Written Before Running)
1. **1D W1 chain (`L = 120`, outer boundary at vacuum):**
   - A body at $x = 0$ creating marks/places at chance $q$ per bounce feeds conserved diffusive flux in 1D. Because the 1D harmonic Green's function is **linear** ($|x|$), NOT $1/|x|$, the steady excess place profile is linear $\Delta n(x) \propto q (L - |x|)$, **NOT** $\psi^2 = (1 + M/(2|x|))^2$! (We will report this 1D vs 3D dimensional difference plainly.)
2. **3D BCC lattice (`49^3` box, outer boundary vacuum $u = 0$ at $r = 22$):**
   - With uniform BCC field scattering (`8` nearest neighbors) from a marking source at $(0,0,0)$ adding places at chance $q$:
     - By the 3D discrete Laplace equation, steady mark excess follows $u(r) = \frac{M(q)}{2}\left(\frac{1}{r} - \frac{1}{R_{\max}}\right)$, so $\psi^2(r) = (1 + u(r))^2$ forms spontaneously around the marking body with **$M(q) \propto q$ linearly** at weak $q$ (with saturation $\propto q / (1 + c q)$ if re-absorption/flux limit occurs).
     - Including ruler conduction feedback ($D_{\text{link}} \propto 1/\psi^2$ as in `run 1667`) shifts the radial law from harmonic $u$ to harmonic $1/\psi$.
     - **Conservative body ($q = 0$, no mark):** zero flux emitted, so $u(r) \equiv 0$, $\psi^2(r) \equiv 1$, **$M(0) = 0$ identically**.

## Actual Outcomes (Plain Report)
- **1D W1 chain (`L = 80`):** As predicted, the 1D harmonic profile is linear (`rms_linear = 1.93e-5` at `q=0.05`, `2.06e-6` at `q=0.20`), NOT $1/x$ (`rms_inv_x = 7.46e-2`, `8.80e-2`). Thus `(1 + M/(2x))^2` does **not** form in 1D alone.
- **3D BCC uniform-step marking field (`47^3` box, `r ∈ [3, 15]`):**
  - Conservative body (`q = 0.00`): $u(r) \equiv 0$, **$M = 0.00000$ identically**.
  - Active marking body (`q = 0.02, 0.05, 0.10, 0.20, 0.40`): $M = 0.01287, 0.03183, 0.06254, 0.12084, 0.22634$ (`M/q = 0.6435 .. 0.5659` with mild horizon saturation $0.5 - u(0)$), matching $(1+u)^2$ with `rel_rms_u = 2.265e-2` and `rms_psi2 = 1.415e-5 .. 2.528e-4`.
- **With ruler `1/psi^2` conduction feedback:** `q = 0 -> M = 0`; `q = 0.10 -> M = 0.05806`; `q = 0.40 -> M = 0.17967` (`rel_rms_u = 2.23e-2`).
