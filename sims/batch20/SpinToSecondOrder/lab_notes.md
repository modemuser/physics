# Lab Notes — J4 `SpinToSecondOrder`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/seen.py Kerr spin Strang anisotropy bounce` -> 0 lines.
2. `.venv/bin/python scripts/registry.py find Kerr ISCO Strang anisotropy merger entropy` -> 0 records.
3. Also reviewed Batch 19 `B9` (`Rotation`: weak-field `O(J)` solenoidal mark current on 3D BCC giving `Omega_LT = 2 J / r^3`, while strong-field `O(a^2)` Kerr features recorded `not found`).

## Goal
Quantitative audit of spinning black-hole geometry to second order in `chi = a / M in [0, 0.9]`, comparing:
1. **Exact Kerr geometry (`from memory`, standard Boyer–Lindquist formulae):** event horizon `r_+ = M(1 + sqrt(1 - chi^2))`, ergosphere `r_erg(theta) = M(1 + sqrt(1 - chi^2 cos^2 theta))`, equatorial prograde/retrograde photon rings `R_ph^-`, `R_ph^+`, equatorial ISCO `R_ISCO^-`, `R_ISCO^+`, and horizon Gaussian curvature / oblateness ratio `K_pole / K_eq`.
2. **Present two-rules + linear solenoidal mark-current metric:** `ds^2 = -(1-u)^2/(1+u)^2 dt^2 + 2 g_{0phi} dt dphi + psi^4 (drho^2 + rho^2 dOmega^2)` with `g_{0phi} = -2 J sin^2(theta) / r_eff(rho)` (`w = -4`, `EIN-077`, `EIN-079`). Compute exact equatorial light-ring splitting `R_ph^+-` from `O(a)` frame dragging (`g_{0phi}` only!) vs exact Kerr `O(a^2)`.
3. **Determine whether `O(a^2)` Kerr is found or `not found`** from linear mark current + conformally flat spatial metric (`psi^4 delta_{ij}`), and explicitly quantify the `O(chi^2)` quadrupole/metric deficit.

## Predictions (written BEFORE running `run.py`)
- **P1 (`O(a)` splitting ALREADY appears in `g_{0phi}` ray tracing):** Even with conformally flat space `psi^4 delta_{ij}` and diagonal `g_{00} = -N^2`, including `g_{0phi} = -2 J / R` splits the prograde/retrograde photon orbits to first order (`R_ph^- = 3M - (2/sqrt 3) a + O(a^2)`, `R_ph^+ = 3M + (2/sqrt 3) a + O(a^2)`) — reproducing Kerr at `O(a)`!
- **P2 (`O(a^2)` Kerr features are `NOT FOUND`):** At `chi >= 0.3..0.9`:
  - **Ergosphere (`g_{00} = 0`)**: Kerr shifts `R_erg(eq) = 2M` while shrinking `r_+` to `M(1 + sqrt(1-chi^2))`, opening an ergoregion of area `> 0`; the two-rules scalar metric keeps `g_{00} = 0` glued strictly to `u = 1` (`R = 2M`) everywhere (`0` ergosphere thickness!).
  - **Oblateness**: Kerr's horizon Gaussian curvature ratio `K_pole / K_eq` rises steeply from `1` (`chi=0`) to negative values at pole for `chi > sqrt(3)/2` (`r_+^2 < 3 a^2`), whereas `psi^4 delta_{ij}` keeps `A(theta) = const` identically (`oblateness = 0`).
  - **`O(a^2)` shifts of `R_ph^+-` & `R_ISCO^+-`**: Pure `O(a)` `g_{0phi}` diverges from exact Kerr at `O(chi^2)` (e.g., at `chi = 0.7`, prograde `R_ph^-` and `R_ISCO^-` err by `O(10-30%)` because `O(a^2)` scalar/quadrupole metric potentials `delta g_{00}, delta g_{ij}` are absent).
- **P3 (Verdict):** Linear `J_mark` suffices for Lense–Thirring `O(J)` and first-order prograde/retrograde splitting; **`O(a^2)` Kerr remains `not found`** without nonlinear `O(J^2)` tensor stress (`CRY-1204` + nonlinear `EIN-060`) breaking spatial conformal flatness.
