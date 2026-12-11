# Lab Notes — K4 `LatitudesAgain`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find Mercator area "two-trees" ring sky pitch` + `WAL-194 conformal Koide boost latitude horizon` + `Batch 19 U4 RingsAsLatitudes` (`sims/run1892/results.json`).

## Goal
Extend Batch 19 `U4` (`RingsAsLatitudes`, all 23 W-rings of E8 in `sims/run1892/results.json`, plain and `g^2` mean-square shares, readings A and B) onto H1–H3 (`ThreeCoordinates.Hinge`): compute the **membrane coordinate `lambda_r`** (`lambda = theta/2 + pi/4`, `(cos lambda_r, sin lambda_r) = (sqrt alpha_r, sqrt omega_r)`) and the **amplitude vector `(sqrt alpha_r, sqrt omega_r)`**, the **2-to-1 square angle `2 lambda_r - pi/2 = theta_r`**, and re-run tests `(a)` (`alpha*omega = 2/9`), `(b)` (Koide at `lambda = arccos(1/sqrt 3)`), `(c)` (mass ordering vs T7), plus the null test against `d != 3` BCC simplex cosine `-1/d`.

## Predictions (written BEFORE running `run.py`)
- **P1 (Membrane coordinates on all 23 rings):**
  - `L=2` (`W` in reading A, `omega=1`): `lambda = pi/2`, amplitude `(0, 1)`, pole `theta = +pi/2`, `phi = +inf`.
  - `L=3` (`gluon` in reading A, `omega=2/3`): `lambda = arccos(1/sqrt 3) = 0.95532 rad` (`54.736 deg`, exact magic/tetrahedral half-angle!), amplitude `(1/sqrt 3, sqrt(2/3))`, `theta = arcsin(1/3) = +0.33984 rad` (`19.471 deg`).
  - `L=6, L=10` (`L, X`, `omega=1/2`): `lambda = pi/4 = 0.78540 rad` (`45.0 deg`), balanced `(1/sqrt 2, 1/sqrt 2)`, `theta = 0`.
  - `L=30` (`Q`, `omega_pl=8/15`, `omega_ms=19/30`): `lambda_pl = 0.8188 rad`, `lambda_ms = 0.9209 rad` (`ms` sits closer to `L=3` than `L=30` plain!).
  - `L=5` (`e^c` at `omega=1/5`): `lambda = 0.46365 rad` (`arcsin(1/sqrt 5)`), amplitude `(2/sqrt 5, 1/sqrt 5)`, `theta = -0.64350 rad`.
- **P2 (Same null test and T7 mass-ordering verdict):** Adding `lambda_r` clarifies that `L=3`'s `cos(2 lambda) = -1/3` comes strictly from 2-of-3 nonzero `g` ticks on E8's `W` order-3 cycle, unrelated to 3D simplex cosine `-1/d`; and `lambda_r` still does NOT order fermion masses or split the 3 generations.
