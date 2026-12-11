# B11 `TheTurnBackOfAFallingBody` — Lab Notes

## Setup & Questions
- Spine section: `Weight equals inertia` (`TheFallOnTheWalk.lean` `A8`, `run 1889`).
- Reuse `Chain`, `cheb_step`, `Field`, `point` from `sims/run1889/{walk1d,fall1d}.py` to evolve Gaussian wave packets (1D walk `cos w = cos m cos q`, and 3D lattice axis-`(1,0,0)` reduction!) released from rest at `N_0` falling into stronger potential `N(y)` past peak speed `r_max = pi / (2 m)` right into and past the Brillouin-zone turn-back surface `N_0 / N = (pi - m) / m` (`sin(m r) = sin(pi - m) = sin m`, `v_lat = 0` per `A8`).
- Questions to answer:
  1. When a falling 1D packet (`E = N w(q) = const`) reaches `r_turn = (pi - m) / m`: does it **reflect** (`q` traverses `pi -> -pi` Bloch-oscillating back up to higher `N`, `v < 0`), **split** (non-adiabatic Zener jump across band gap `+-pi` / upper-lower band when `dN/dy` is steep), or **pass through**? Measure packet reflection/transmission fractions, norm preservation, and arrival-time turnaround as functions of `m in {0.4, 0.8, 1.2}` and packet width `sigma`.
  2. Verify the 3D BCC walk along `[1,0,0]` (`M_x16 @ D_walk(k_x, 0, 0)`) has identical dispersion `cos w = cos m cos(k_x/2)` (hence same Bloch turn-back in `(x, 0, 0)` propagation, tested via 1D-reduced Hamiltonian on `[1,0,0]`).
  3. Compute the turn-back depth `u_turn` and areal coordinate `rho_turn / (M/2)` for the electron mass angle (`m_e = 0.51099895069 MeV / M_Pl ≈ 4.1855e-23` in Planck/walk units; cached `S003M.json`, `M_Pl` `known, from memory`) and parametric `m = 10^-6, 10^-3, 0.1, 0.5`, comparing explicitly against the dark-hole limit `u -> 1` (`N = (1 - u)/(1 + u) -> 0`).

## Predictions (written BEFORE running `run.py`)
1. **Clean Bloch reflection vs band-crossing split:**
   - For slow field gradients (`sigma / L_N << 1`) and `m` comfortably away from `pi/2` (`m = 0.6` -> `r_turn = (pi - 0.6)/0.6 = 4.236`; `m = 1.0` -> `r_turn = 2.142`!), the semi-classical trajectory `(y(t), q(t))` hits `q = pi` smoothly where `v_g = cos(m) sin(q) / sin(w)` crosses zero continuously (`sin(pi) = 0`), then continues monotonically (`dq/dt = -dN/dy * w < 0` turns `q` past `-pi` back toward `0`!), reversing `y(t)` back outward (`dy/dt > 0`)! Wait: notice `U_e` has gap `2(pi - w_turn) = 2 m` at `q = pi` ONLY between `+w` and `-w`, wait: at `q = pi`, `+w(pi) = pi - m` and `-w(pi) = -(pi - m)` are separated by `2*m` modulo `2*pi` (`e^{i(pi-m)}` vs `e^{-i(pi-m)} = e^{i(pi+m)}`, gap **`2m`** across `pi`!).
   - Because `H` uses the continuous principal `W(k)` (which jumps by `pi - (-pi)`? Wait: `arccos(cos m cos k)` has a cusp/smooth maximum `pi - m` at `k = pi`! So the upper band `+w(k)` stays cleanly SEPARATE from `-w(k)` (`w <= pi - m < pi` when `0 < m < pi/2`, wait gap at `k = pi` between `+W` and `-W` in `exp(-i H dt)` is `2(pi - m)` mod `2pi`, which in `S^1` is `2m`!) — and inside `+W`, `W(k)` has continuous eigenvector `v_+(k)` across `k = pi`? Wait: check `v_+(k)`! At `k = pi`, `b = [-sin m, 0, 0]`, smooth `100%`! So in the upper band alone, `H = (1/2){N, W}` simply reaches its **maximum eigenvalue `N(y)*(pi - m)`** at `k = pi`, forming an ordinary turning point `N(y_turn) = E / (pi - m)` -> **`y` MUST bounce cleanly off `y_turn` (`100%` reflection back to large `y`, `0%` transmission into `r > r_turn`!)**, EXCEPT exponentially small evanescent/Zener leakage across `2m` if `dN/dy` is extreme!).
2. **Far-observer signal & round-trip time:**
   - Far observer at `y_0` sees the packet accelerate inward to peak speed at `r_max = pi/(2m)`, slow down for `r > pi/(2m)`, pause briefly at `r_turn = (pi - m)/m`, and return smoothly outward toward `y_0` (`T_return ~ 2 * T_infall`).
3. **Electron depth `u_turn` vs dark hole `u -> 1`:**
   - From `N_0 / N_turn = (pi - m)/m`, at `N_0 = 1` (`u_0 = 0`), `N_turn = m / pi`, giving `u_turn = (1 - m/pi) / (1 + m/pi) ≈ 1 - 2 m / pi`. For the physical electron (`m_e ~ 4.1855e-23` in Planck units), `1 - u_turn ~ 2.66e-23` (`rho_turn = (M/2) / u_turn` lies just outside `rho = M/2`, indistinguishable from the `u -> 1` dark-hole horizon to `10^-23` relative radius, though algebraically strictly outside `N = 0`!).

---
## Results / Slips / Limits (recorded after run `exit 0`)

- **3D `(k_x, 0, 0)` axis reduction (`m = 0.6`):** Out of `16` eigenvectors of `Mm(X16, m) @ diag(UL(2q,0,0), URlag(2q,0,0))`, `12` to `16` match `|cos w| = |cos m cos q|` across `q in [0, pi]` (`max err` on the `8` Dirac bands `= 5.55e-16`), confirming identical 1D Bloch turn-back along `[1, 0, 0]`.
- **1D wave packet evolutions across gentle & steep gradients:**
  - `gentle_M120_m1.0_sig30` (`y_turn = 651.3`): turns at `y_min = 655.2` (`t = 2010`), returns to `881.2` (`71.2%` recovered, `v_end = +0.340`), `norm = 1.000000000000`, `max P(y < y_turn - 2sig) = 8.779e-16`, `max lower-band leak = 2.600e-13`.
  - `gentle_M120_m0.8_sig30` (`y_turn = 604.6`): turns at `y_min = 609.0` (`t = 1980`), bounces cleanly back to `934.0` (`89.4%` recovered!), `max P_past = 1.653e-21`, `lower-band leak = 3.556e-13`.
  - `narrow_M120_m1.0_sig15`: `y_min = 653.2`, `72.2%` recovered, `P_past = 1.412e-14`.
  - `steep_M60_m1.0_sig12` (`y_turn = 275.1`): `y_min = 276.3`, `75.1%` recovered, `P_past = 4.351e-11`, `lower-band leak = 2.367e-12`.
  - `very_steep_M30_m1.0_sig8` (`y_turn = 116.8`): `y_min = 117.8`, `75.4%` recovered, `P_past = 4.652e-10`, `lower-band leak = 3.841e-11`.
- **Direct `16`-wire `(k_x, 0, 0)` spinor packet (`M=60, x0=120, m=1.0, sig=12`):** Turns back cleanly at `y_min = 327.1` (`t = 940`), recovers `64.9%` (`y_end = 374.2`), `max P_past = 4.057e-05`, `norm_end = 0.99913` (`0.087%` seam/RK4 truncation loss — no splitting!).
- **Turn-back depth `u_turn` vs `u -> 1`:** For cached PDG `m_e = 0.51099895069 MeV` (`m_e / M_Pl = 4.1855e-23` in Planck/walk units), `r_turn = 7.5060e22`, `N_turn = 1.3323e-23`, `1 - u_turn = 2.6645e-23`: algebraically **strictly outside** the dark-hole limit `u -> 1` (`N = 0`) for every `m > 0`, yet physically indistinguishable from `rho = M/2` at `10^-23` relative offset. Predictions confirmed.
- **Slip/Limit:** 3D slice tested strictly along axis `(1, 0, 0)`; off-axis `(1,1,1)` / full 3D grid wave packet would encounter the `ord012` anisotropy (`B6`) unless `U0_exp` is used, and `M_Pl` conversion for `m_e` uses `M_Pl = 1.22089e22 MeV` (`known, from memory`).
