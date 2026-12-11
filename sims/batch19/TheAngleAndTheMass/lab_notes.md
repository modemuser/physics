# Run T7: TheAngleAndTheMass

**Spine section:** `The observer's angle` / `The mass shell`
**Searched first:** `seen.py "mass angle"`, `sims/run1679/lab_notes.md`, `BOT-126`, `BOT-119`, `CRY-726`, `CRY-734`, `CRY-1205`.

## What is tested (predictions before running)
- P1: Spherical Pythagoras `cos w = cos m cos varphi` gives `w^2 = m^2 + varphi^2 + O(eps^4)` and `(t, T)` proper-time speed `dT/dt = sin m cos varphi / sin w`, which equals `1` at rest (`varphi = 0`, `m > 0`) and `0` for light (`m = 0`), giving angle `pi/4` in `(t, T)` independent of `m > 0`.
- P2: Gravitational share latitude `theta = arcsin(omega - alpha)` vanishes in flat space (`theta = 0`) for all `m`, while `m` is nonzero in flat space and constant along a trajectory: they are distinct angles on distinct spheres.
- P3: At a place of latitude `theta`, a body at rest has far frequency `m * N(theta) = m * tan^2(pi/4 - theta/2) = m * exp(-2 phi)`, while local frequency stays `m`.

## Limits
Exact algebraic comparison of definitions on file (`BOT-245`, `CRY-726`, `CRY-1205`, `run 1679`).
