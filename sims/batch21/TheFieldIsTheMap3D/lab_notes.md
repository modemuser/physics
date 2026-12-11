# W2 `TheFieldIsTheMap3D`: Lab Notes

**New relative to:** `W1 NoClockInTheStep`, `CRY-409` (run 1595 BCC), `CRY-634` (run 1664), `CRY-637` (run 1667).
**Spine section:** `Gravity: the two counts as clock and ruler` / `Classical gravity from the walk`.

## Setup
Two complementary calculations on the 3D BCC Weyl/Dirac lattice walk (`TopDown/Dynamics/Body/DiracWalk.lean`, `weyl(p) = qx(p_0) qy(p_1) qz(p_2)` moving every vertex `(x,y,z)` to `(x ± 1, y ± 1, z ± 1)` with uniform speed `c = 1` to `O(p^2)`):
1. **Direct 3D BCC unitary FIFO delay-line walk** (`56 x 40 x 24` box, `< 100 MB` RAM):
   - Every vertex `(x,y,z)` uses the exact same uniform 2-component BCC Weyl step `S_z S_y S_x` upon exit of its local FIFO shift register `D(x,y,z) ∈ Z_{≥ 1}`.
   - Two local delay profiles: (i) **clock-only** `D ~ scale / N(r)`, (ii) **clock + ruler (`W1-B1`)** `D ~ scale * psi^2(r) / N(r)`.
   - Control: flat lattice `D = scale` everywhere; measure norm drift, Shapiro delay `Δt`, and transverse wavepacket deflection `θ` vs `K · 2M/b` (`K = 1` vs `K = 2`).
2. **Exact 3D BCC Dispersion Ray & Orbit Integration** (`b ∈ {30, 50, 80, 120, 160, 200}`, `M = 0.05` so `M/b ≤ 1.67e-3`):
   - Integrate Hamilton's equations for the actual discrete BCC dispersion `H_light(x, p) = arccos(r_weyl(p)) * N(r) / psi^2(r)` along `(1,0,0)` and `(1,1,0)` (and massive `H_m(x, p)` with rest `E = m N(r)` and effective speed `N(r)/psi^2(r)`).
   - Measure: deflection angle `α(b)` vs `4M/b` (`K = α / (2M/b)`), Shapiro excess time `Δt(b)` vs isotropic Schwarzschild & Newtonian clock-only control, and circular orbit period `T(r)` at `r ∈ {40, 80, 150}` against Kepler `2π r^{3/2} / sqrt(M)` and relativistic isotropic Schwarzschild correction.

## Predictions (Written Before Running)
1. **Direct 3D BCC Unitary Walk:**
   - Unitarity exact (`||ψ|| - 1 < 1e-13`).
   - Free flat packet (`M = 0`): straight-line speed `|v| ≈ 1.00 / scale`, zero transverse deflection (`|θ| < 1e-4`).
   - With mass (`M > 0`, finite box `b ~ 11`): `clock-only` (`1/N`) should show `K ≈ 1` deflection and `~1×` Shapiro delay; `clock + ruler` (`ψ^2/N`) should show roughly **double** the deflection (`K ≈ 2`) and double Shapiro delay, modulo finite-box diffraction (`σ/b ~ 0.3`) and Sturmian dither scatter (`O(5-15%)`).
2. **3D BCC Eikonal (`b = 30..200`, `M = 0.05`):**
   - Light deflection: `α(b) = (4M/b)(1 + O(M/b, (ka)^2))`, so `K = α / (2M/b)` will sit within `~0.5%` of `2.000` across `b = 30..200`, vs `1.000` for the clock-only control.
   - Shapiro delay: relative excess Δt `(B1) / Δt(clock-only)` will sit near `2.00` (`4M ln(...)` vs `2M ln(...)`).
   - Circular orbit period in isotropic Schwarzschild metric `ds^2 = N^2 dt^2 - ψ^4 dr^2`: coordinate angular velocity `dφ/dt = sqrt(g_{tt}' / (-g_{φφ}'))` gives `T / T_Kepler ≈ 1 + (3/2)(M/r)`, matching exact Schwarzschild `2π R_areal^{3/2}/sqrt(M)`.

## Actual Outcomes (Plain Report)
1. **BCC Weyl Speed Isotropy (`E/|k|`, flat):**
   - Along `(100)`: `1.000000`; `(110)`: `0.999999` (`k=0.005`) .. `0.999896` (`k=0.05`); `(111)`: `0.999036` .. `0.990191`.
2. **Direct 3D BCC Unitary FIFO Walk (`64x64x40`, `b=12`, `M=0.55`, `scale=6`, `144` ticks):**
   - Exact unitarity: `norm_err = 2.22e-16` for `flat`, `clock_only`, and `B1 (N/psi2)`.
   - Zero boundary wrap in `flat` (`dx=21.8919`, `my=30.0067` from `y0=30`).
   - Slowdown (`delay` vs `flat`): `clock_only` delayed `8.114` ticks, `B1` delayed `41.913` ticks.
   - **Honest fail on small-box refractive bending:** `dy_inward` is negative (`-0.582` for `clock_only`, `-2.878` for `B1`), and also stays negative at `scale=12, k0=0.18` (`-1.277` clock-only, `-0.937` B1). At box impact `b=12` with integer delay jumps `D=6->7->...`, discrete spherical step-walls produce Fresnel/Bragg back-and-outward scattering off the dense core rather than smooth refractive bending.
3. **3D BCC Eikonal Rays (`b = 30..200`, `M = 0.05`, `X_span = 4000`):**
   - On cube axis (`0 deg`): `K = 2.00977` (`b=30`), `2.00570` (`50`), `2.00324` (`80`), `2.00151` (`120`), `2.00019` (`160`), `1.99893` (`200`) vs `clock_only` `1.00259 .. 0.99913`. `B1/clk` Shapiro delay ratio = `2.0784` (`b=30`) down to `2.0029` (`b=200`).
   - **Genuine lattice finding off-axis (`22.5 deg`):** Raw unsymmetrized `qx qy qz` (`cos px cos py cos pz + sin px sin py sin pz`) has an `O(p)` `sin px sin py` transverse drift along `z` (`z -> -40` over `X=4000` at `p0=0.02`), pulling `K` down to `1.0626` at `b=30` (`1.8979` at `b=120`, `1.9609` at `b=200`). Using the Strang-symmetrized dispersion (`cos px cos py cos pz`, canceling the `sin px sin py sin pz` term) immediately restores **`K = 2.01882` (`b=30`), `2.00377` (`120`), `2.00030` (`200`)** and `delay_ratio = 1.0812 .. 1.0030`.
4. **Circular Orbit Period (`M = 0.05`, `r = 40..200`):**
   - `T_walk / T_Kep = 1.001876` (`r=40`, `1+3M/2r=1.001875`), `1.000938` (`80`), `1.000500` (`150`), `1.000375` (`200`), matching exact isotropic Schwarzschild (`T_walk / T_exact_Schwarzschild_areal = 1.0000000000` at all radii).
