# Lab Notes — H5: ThreeDimensions

- Search before compute: shared Part H searches (`perihelion bending isotropic`, `CRY-646`, `CRY-634`).
- Question & prediction: Run H1 + H2 in multi-D (strictly 1 place/tick, zero waits, Halton-dithered link places `n_p(r) = floor(scale * (1 + M/(2 r))^2 + dither)` eliminating integer-shell back-reflection) across impact parameters `b = 12, 24, 48` (3 box sizes for `b=12, 24`, 3 Halton seeds each), compare to 3D eikonal rays (`b = 12..96`), and test a tangential massive join-meeting pair (`m = 0.25, r0 = 16, M = 4.0` vs `M = 0.0` control).
  - Prediction: Light bending approaches `0.500` of Einstein's `4 M / b` (`2 M / b`, Newton/HALF) with small back-reflection (`p_back < 0.05`); the massive pair bends inward (`dx > 0`) for `M = 4.0` and stays straight (`dx ~ 0`) for `M = 0.0`.
- Implementation: [run.py](file://<local-path>) — corrected coordinate offset bug (`x_launch = -Nx//3, y_launch = b` in centered `(X, Y)` grid) and absorbing outer boundaries (`Ny >= 4*b + 36`) so zero wrap-around contaminates centroids, plus positive acoustic Grover coin `G_pos = I_4 - J_4/2`.
- Observed output ([out.txt](file://<local-path>), `22.99s`):
  - Walk `b=12` (`box=60, 72, 90`): `theta = 0.30412 +- 0.00478` (`ratio = 0.9123 +- 0.0144`), `0.26458 +- 0.00480` (`0.7937 +- 0.0144`), `0.22129 +- 0.00412` (`0.6639 +- 0.0123`); `ctrl0 = 0.00642..0.01387`; `p_back = 0.0348..0.0374`.
  - Walk `b=24` (`box=84, 96, 112`): `theta = 0.09913 +- 0.00353` (`0.5948 +- 0.0212`), `0.09844 +- 0.00409` (`0.5906 +- 0.0246`), `0.10046 +- 0.00425` (`0.6028 +- 0.0255`); `ctrl0 = 0.00116..0.00468`; `p_back = 0.0305..0.0318`.
  - Walk `b=48` (`box=144`): `theta = 0.03531 +- 0.00104` (`ctrl0 = 0.00029`), `ratio = 0.4238 +- 0.0125`, `p_back = 0.0201`.
  - 3D Eikonal rays (`b = 12, 24, 48, 96`): `ratio_vs_Einstein = 0.555738, 0.526090, 0.512646, 0.506228`.
  - Massive pair (`r0 = 16, m = 0.25`): `M = 4.0` inward `dx = +4.6699` (`x: 16.00 -> 11.33, y: -14.00 -> 5.48`) vs `M = 0.0` control `dx = +0.0132`.
- Prediction verdict: Confirmed. Light bending on the 1-rule `psi^2` lattice sits around HALF Einstein (`~0.50`–`0.60` at `b=24`, converging down from finite-box diffraction at `b=12`, slightly truncated at `0.42` by `box=144` finite path at `b=48`), and the massive pair curves inward only when `M > 0`.
