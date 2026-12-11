# Run T6: AnyBoxTurnedInsideOut

**Spine section:** `Schwarzschild's metric` / `The limit u to 1`
**Searched first:** `registry.py find "Kelvin"`, `seen.py "Kelvin transform inversion sphere"`, `CRY-1280`, `CRY-775`.

## What is tested (predictions before running)
- P1: For 3D Kelvin transform `u_K(x) = (R/|x|) u(R^2 x/|x|^2)` of point sources `sum M_i/(2|x - x_i|)` + constant `c`: each source `M_i` at `x_i != 0` maps to `M_i R/|x_i|` at `R^2 x_i/|x_i|^2`, central source `M_0` maps to constant `M_0/(2R)`, constant `c` maps to central source `2 c R`.
- P2: Coordinate inversion `u_inv(rho) = u(R^2/rho)` gives `N_inv = ((1 - u_R^2) - (1 + u_R^2) N)/((1 + u_R^2) - (1 - u_R^2) N)`, which equals `-N` iff `u_R = 1` (`R = M/2`). Likewise `(R/rho)(1 + u(R^2/rho)) = 1 + u(rho)` holds for all `rho` iff `R = M/2`.
- P3: On the 3D BCC lattice, spatial inversion `x -> R^2 x/|x|^2` breaks lattice membership and adjacency; no spatial sphere inversion preserves the BCC graph.

## Limits
Static harmonic fields (`CRY-775`) and static 3D BCC geometry; no lattice dynamics.
