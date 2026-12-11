# Lab Notes — P5 `TheCoulombReading`

- **Searched first:** `registry.py find "Coulomb" "Sommerfeld"`, `seen.py "Coulomb" "Sommerfeld"`, `sims/batch9/LeftFromBefore` (`CRY-963` static vs dynamical 2-walker setup).
- **Tested:** Coupled dynamical system with ZERO static `1/r` potential or energy formula put in:
  - One scalar `chi` phase field `A_0(x, y, z, t)` evolved tick-by-tick via the 3D 7-pt wave equation `(d_t^2 - nabla^2) A_0 = g (q_1 |psi_1|^2 + q_2 |psi_2|^2)` on a `117 x 41 x 41` Sommerfeld box (`A_0(t=0) = 0`).
  - Two rest (`k=0`, positive-band, `m=0.30`) 1D Dirac walkers at `x = -5, +5` kicked per tick by `exp(-i q_a A_0(x, 0, 0, t))`.
  - Measured `<x_1>(t), <x_2>(t)`, separation `d(t)`, centroid acceleration `d^2 d / dt^2`, and emergent radial `A_0(r)` exponent for `(+,+)`, `(-,-)`, `(+,-)`, and `(+,0)`.
- **Predicted BEFORE running:**
  - `A_0(r)` spreads dynamically as `~ r^{-1.0}` without putting `1/r` in.
  - `(+,+)` and `(-,-)` move apart (`delta_d > 0`, equal to machine precision), `(+,-)` move together (`delta_d < 0`), and `(+,0)` neutral walker `q_2 = 0` shows `0` deflection.
