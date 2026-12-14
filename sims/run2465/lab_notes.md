# Run 2465: Newtonian limits of temperature, entropy and light

Searched first:
- `python3 scripts/registry.py find "light bending"` (18 records; `CRY-086` `4M/b` vs clock-alone `2M/b`, `STA-041`).
- `python3 scripts/registry.py find "weak field"` (`WAL-106`, `WAL-111`, `QUA-081`).
- `python3 scripts/seen.py bending_isotropic` (0 lines).
- `python3 scripts/seen.py light_bends_twice_newton` (`CRY-086`, `CRY-736`).

Predictions written before running:
1. Temperature (Newtonian):
   - Expanding `1/T = ln((1 - u)/(1 + u))` around `u = 0` gives `-2u + O(u^3)` (at `u = M/(2 rho)`, `-M/rho`).
   - Expanding Tolman `T(rho) = T_inf (2 rho + M)/(2 rho - M)` around `M = 0` gives `T_inf (1 + M/rho) + O(M^2)`.
2. Entropy (Newtonian):
   - Expanding binary entropy `h((1 + u)/2)` around `u = 0` gives `ln 2 - u^2/2 + O(u^4)` (identical to `h(y) = ln(2 cosh y) - y tanh y` to `O(y^4)`).
   - At `u = 0`, `dh/du = 0` and `dh/domega = 2 dh/du = -2u = 1/T + O(u^3)`, matching `dE = T dS`.
3. Light (Newtonian):
   - Clock-only refractive index `n_clk = 1/N = (2 rho + M)/(2 rho - M) = 1 + M/rho + O(M^2)` (half the `2M/rho` excess of isotropic `psi^2/N`).
   - Straight-line eikonal integral of the transverse gradient gives `2M/b`, and Gauss-Legendre ray quadrature (`gravity.bending_clock_only`) gives `2M/b` (half of `gravity.bending_isotropic` = `4M/b`).

Results (all 3 Newtonian tests passed after initial `AttributeError`s):
- `test_CRY_NEW_270_temperature_newtonian`: `sympy` series `ln((1-u)/(1+u)) = -2u + O(u^3)` and Tolman `T_inf(2 rho + M)/(2 rho - M) = T_inf(1 + M/rho) + O(M^2)`, verified numerically against `dictionary.inverse_temperature` and `gravity.clock`.
- `test_CRY_NEW_271_entropy_newtonian`: `sympy` series `h((1+u)/2) = ln 2 - u^2/2 + O(u^4)` and `h(y) = ln 2 - y^2/2 + O(y^4)`, verified numerically against `information.binary_entropy` and `information.first_law` + `implied_temperature`.
- `test_CRY_NEW_272_light_newtonian`: `sympy` series `1/N = 1 + M/rho + O(M^2)` vs `psi^2/N = 1 + 2M/rho + O(M^2)`, straight-line eikonal integral `2M/b`, exact `Fraction` `clock_index = 1/clock`, and Gauss-Legendre ray quadrature `bending_clock_only(1.0, 500.0)` matching `2M/b` (half of `bending_isotropic` = `4M/b`).
- `tests/test_sides.py` and `tests/laws/test_laws.py` (39 passed, 0 failed): ok.
- Classification: all three cells are derived series/eikonal limits of the column to their left (and for `light/newton`, `law_geodesic_metric`).
