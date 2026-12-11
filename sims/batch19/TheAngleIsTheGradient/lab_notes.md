# Run T1: TheAngleIsTheGradient

**Spine section:** `The observer's angle`
**Searched first:** `registry.py find "Gudermannian Mercator observer angle period"`, `seen.py "Mercator period imaginary time"` (0 hits), `registry.py find "inversion"` (38 hits, none on Gudermannian/Mercator), plus `BOT-126`, `BOT-245`, `CRY-1258`, `CRY-1259`.

## What is tested (predictions before running)
- P1: All identities on `0 <= u < 1` (`alpha`, `omega`, `tau = cos theta`, `N = tan^2(pi/4 - theta/2) = exp(-2 phi)`, `psi = 1 + sin theta`, `alpha*omega = cos^2(theta)/4`, `sin theta = tanh phi`, `d theta / d phi = cos theta`) hold symbolically (or to `1e-16` where SymPy leaves trig/hyperbolic forms unsimplified) and numerically.
- P2: Endpoints `theta = 0 <=> u = 0 <=> alpha = omega <=> N = 1` and `theta -> pi/2 <=> alpha -> 0`.
- P3: Whole-count exact formula `pi/2 - theta_k = 2 * arcsin(sqrt(k / B))` holds for `0 <= k <= B/2`, giving spacing `Delta theta_k ~ (sqrt(k) - sqrt(k-1)) * 2 / sqrt(B) ~ 1 / sqrt(k * B)` near `k << B`.

## Limits
Symbolic + numerical checks on the smooth profile formulas and whole-count algebraic discretization; no lattice dynamics.
