# Lab Notes — Batch 7 D2: `TwoElectrons3D`

## Searches Before Computing
Ran two distinct searches before writing or running code:
1. `.venv/bin/python scripts/registry.py find "1803" "3D" "electron"` and `.venv/bin/python scripts/registry.py find "packet" "deflection" "lattice"`:
   - Hits: `CRY-642` (quaternion `chi` limits walk to `d <= 3`; `d = 3` largest), `CRY-566` (3D BCC walk kinematics `|v| <= 1/2`), `CRY-947` (run 1803 3D electron packet).
2. `.venv/bin/python scripts/seen.py two electron repulsion deflection` and `.venv/bin/python scripts/seen.py 1803 3D electron`:
   - Hits: `CRY-945` (run 1802: `e-` and `e-` `<alpha, beta> = 2`, 3/4 photon, 1/20 Z, 6/5 room; `e-` and `nu_e` photon part 0), `CRY-947` (run 1803 3D packet). No prior 3D two-electron simulation exists in `sims/`.

## Lattice Size & Memory Budget (Computed BEFORE Running)
To observe finite-impact-parameter 3D deflection cleanly without periodic box wrap-around:
- Wavepacket width per coordinate: $\sigma \ge 2.5$ grid hops ($99\%$ width $\approx 4\sigma = 10$ hops).
- Impact parameter $b \ge 2.5\sigma \approx 6$ hops along a transverse axis ($y$), longitudinal separation $d_0 \ge 12$ hops along $x$, requiring periodic cube $N \ge 24$ (ideally $N = 24\text{–}32$).

Memory per single `complex128` (16 bytes) state vector in the **fixed total momentum $\vec P = 0$** relative-coordinate reduction:
- **$\mathcal{F}_3$ (dynamical traveling wire, 2 relative 3D coordinates $(\vec r_{12}, \vec r_3) \in \mathbb{Z}_N^3 \times \mathbb{Z}_N^3$):**
  - Full 16-wire $\times$ 16-wire $\times$ 8-wire ($2048\,N^6$ entries):
    - $N = 16$: $3.44 \times 10^{10}$ entries = **$550\text{ GB}$**
    - $N = 24$: $3.91 \times 10^{11}$ entries = **$6.26\text{ TB}$**
  - Minimal reduced 2-spinor $\times$ 2-spinor $\times$ 2-chirality photon ($8\,N^6$ entries):
    - $N = 8$: $2.10 \times 10^6$ entries = **$33.6\text{ MB}$** (too small for finite-$b$ separated packets: $b=6$ wraps past $N/2 = 4$)
    - $N = 16$: $1.34 \times 10^8$ entries = **$2.15\text{ GB}$** (still $b=6$ has $N-b=10$ with $\sigma=2.5$; working FFT buffers $> 8\text{ GB}$ and $6$-D FFT + vertex evolution per tick too slow)
    - $N = 24$: $1.53 \times 10^9$ entries = **$24.46\text{ GB}$** per state vector (**$> 80\text{ GB}$** working set for FFTs/Split-step)
    - $N = 32$: $8.59 \times 10^9$ entries = **$137.44\text{ GB}$** per state vector
  - **Verdict on 3D $\mathcal{F}_3$:** **OUT OF REACH — STOP** for dynamical $\mathcal{F}_3$ in 3D, as instructed in `QUEUE.md`. (Furthermore, B3 already established `NOT FOUND` for dynamical Coulomb repulsion in 1D $\mathcal{F}_3$.)
- **$\mathcal{F}_2$ (Candidate (i) local $\vec r = \vec 0$ contact at fixed $\vec P = 0$, 1 relative 3D coordinate $\vec r \in \mathbb{Z}_N^3$):**
  - Full $16 \times 16 = 256$ internal components ($256\,N^3$ entries):
    - $N = 16$: $1.05 \times 10^6$ entries = **$16.78\text{ MB}$**
    - $N = 20$: $2.05 \times 10^6$ entries = **$32.77\text{ MB}$**
    - $N = 24$: $3.54 \times 10^6$ entries = **$56.62\text{ MB}$**
  - Easily within reach (seconds on $N = 16$).

## Predictions (Written Before Running Exact $\mathcal{F}_2$ Contact Check on $N = 16$)
1. **Unitarity & exact zero control:** On `N = 16`, evolving relative `(16, 16, N, N, N)` state under exact free `Ub(q, m_e) (x) Ub(-q, m_e)` + contact phase `exp(-i g_c O_E8)` at `r = (0, 0, 0)` (with `chirality_op = I` as in B3/B4) is unitary to `< 1e-13`, and `e_1 + nu_1` (photon-only `O_ph = 0`) gives exact zero scattering (`||psi_int - psi_free|| = 0.0`).
2. **Head-on (`b = 0`) vs finite impact parameter (`b = 6`):**
   - At `b = 0` (`sigma = 2.0`, `x0_rel = (-6, 0, 0)`, colliding along `x`), `e_1 + e_1` with `g_c = +0.5` (`O_all = 2`, so contact phase angle `-1.0` rad at `r = 0`) produces a nonzero scattered wave `||psi_int - psi_free||` of order `1e-3`–`1e-2` and nonzero transverse momentum spread `Delta <k_perp^2> > 0` (`s`-wave / spherical scattering off the point origin `r = 0`), with opposite forward transmission phase `delta_T` between `g_c = +0.5` (`< 0`) and `g_c = -0.5` (`> 0`).
   - At finite impact parameter `b = 6` hops along `y` (`x0_rel = (-6, 6, 0)`, `sigma = 2.0`), the initial overlap at `r = 0` is suppressed by `~ exp(-6^2 / (4 * 2^2)) = exp(-2.25) ~ 0.1` in density (`~ 1e-2`–`1e-3` relative to `b = 0`? Actually wait: for Gaussian width `sig_r = sqrt(2) * 2.0 = 2.83` in relative coordinate if each packet has `sigma = 2.0`, `exp(-(6/2)^2 / (2 * 2^2))` — wait: let's track `||psi_int - psi_free||^2` at `b = 0`, `b = 4`, `b = 6`!), so at `b = 6` the scattered weight drops by orders of magnitude (`> 20x` smaller than `b = 0`), directly confirming that a local `r = 0` contact cannot mediate long-range finite-`b` deflection in 3D without the out-of-reach traveling-carrier `F_3` / field sector.

## Observed Results & Outcome Against Predictions
Stopped 3D $\mathcal{F}_3$ per `QUEUE.md` (`24.46 GB` reduced / `6,262 GB` full at $N=24$, `>80 GB` working set).
Ran exact fixed-$\vec P = 0$ $\mathcal{F}_2$ contact check on $N = 20^3$ (`sigma = 2.0, m_e = 0.25, T = 14`, runtime `30.18 s`, `results.json`):
1. **Prediction 1 CONFIRMED:** Unitarity err `6.66e-16` (1-step), norm dev `<= 5.77e-15` (14 ticks); `e1 + nu1` photon-only gives exact `0.0` scattering at every $b$.
2. **Prediction 2 PARTIALLY CONFIRMED / DIFFRACTION REFINED:**
   - Head-on (`b = 0`) scatters spherically into 3D wide angles (`wide = 0.956`, `Delta k_perp^2 = +0.0204`, `scattered_norm_sq = 3.07e-3` for `g_c = +0.5`, and `1.98e-3` surviving Pauli opposite-helicity antisymmetrization), with opposite transmission phase signs (`delta_T = -0.00296` for `g_c = +0.5` vs `+0.00374` for `g_c = -0.5`).
   - However, our prediction of a `> 20x` drop at finite `b` was **too strong for `sigma = 2.0` on `N = 20`**: quantum transverse diffraction (`Delta k_perp ~ 1/sigma` spreads the relative packet transversely over the `T = 7` tick approach) leaves `peak_r0_free_density = 4.47e-4` ($b=0$) $\to$ `2.03e-4` ($b=5$) $\to$ `1.60e-4` ($b=8$) and `scattered_norm_sq = 3.07e-3 -> 1.64e-3 -> 1.32e-3` (monotonic `2.3x` suppression rather than `>20x`). Keeping two beams transversely collimated (`Delta y_spread << b`) over collision time needs $\sigma \ge 4\text{–}5$, $b \ge 12$, $N \ge 32\text{–}48$, reinforcing the `OUT OF REACH` verdict for dynamical 3D $\mathcal{F}_3$.
