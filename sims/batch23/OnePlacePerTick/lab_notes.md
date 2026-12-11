# Lab Notes — H1: OnePlacePerTick

- Search before compute: `.venv/bin/python scripts/registry.py find ruler places link scattering` (`CRY-634`, `CRY-640`, `CRY-646`) and `.venv/bin/python scripts/seen.py ruler places link scattering` (`CRY-634` isotropic ruler `psi^2`, `CRY-646` half light bending).
- Question & prediction: On a 1D chain where every walker steps **1 place per tick** with **no waits and no queues** and link `j` has `n_p(j) = round(S * (1 + M/(2*(r_0 + j)))^2)` places (`S=8, M=20, r_0=20`), (a) massless light traverses links at coordinate speed `c(x) = 1/psi^2(x)` with zero static frequency shift `1+z = 1.000`; (b) a massive coin `C(m)` applied uniformly at every place does NOT fall, whereas `C(m)` placed only at link joins (vertices) breaks translational invariance in place-number and falls inward (`dx < 0`).
- Implementation: [run.py](file://<local-path>) (`M=20, S=8, L=200`). Strict 1 place/tick unitary update: internal link shift `i -> i+1`, vertex coin at `offsets[j+1]-1 -> offsets[j+-1]`.
- Observed output ([out.txt](file://<local-path>), `0.17s`):
  - Massless (`m=0`): `c_meas_norm / (1/psi^2) = 0.99777` (`x0=50`), `0.99496` (`x0=90`), `1.00604` (`x0=150`). Static CW emission `w_em = 0.2500 -> w_rec = 0.2513`, `1+z = 0.99472` (~1.000).
  - Massive (`m=0.25, x0=80, 2400 ticks`): `[every_place]` gives `dx = +0.02933, dj = +0.0022, norm_err = 1.13e-13`; `[joins_only]` gives `dx = -11.82746, dj = -130.3794, a_coord = -2.31194e-6, norm_err = 1.05e-14`.
- Prediction verdict: Confirmed on all three points. Putting `C(m)` on every place suppresses falling completely; placing the meeting coin strictly at link joins yields clean inward fall with 1 place/tick and zero waits.
