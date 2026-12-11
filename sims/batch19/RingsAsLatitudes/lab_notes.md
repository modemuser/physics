# Run U4: RingsAsLatitudes

**Spine section:** `The observer's angle` / `Counts along the orbit`
**Assumes from Part T:** T1 (`theta = arcsin(omega - alpha)`, `N = alpha/omega`, `phi = artanh(omega - alpha)`).
**Searched first:** `CRY-1208`, `CRY-1171`, `sims/run1892/out.txt`, `sims/run1892/results.json`.

## What is tested (predictions before running)
- P1: All 23 rings of `W` in `run 1892` get exact rational `(alpha, omega, u = sin theta, N, alpha*omega)` and numerical `(theta, phi)` for both plain nonzero-bit share and mean-square `g^2` share (`ms`), in both label readings A and B.
- P2: `alpha*omega = 2/9 <=> sin theta = +-1/3`; among individual rings, only the two `L = 3` gluon rings (reading A) sit at `sin theta = +1/3` (`omega = 2/3`), while `L = 5` sits at `sin theta = -1/3` only when all 6 `L = 5` rings are averaged together (`omega = 1/3`, individual rings `1/5` and `2/5`). Marked after the fact with null against BCC link cosine `+-1/3`.
- P3: `omega/alpha = 1/N = 2` holds at the exact same latitude `sin theta = 1/3` (`theta = 0.339837 rad`) where `alpha*omega = 2/9`.
- P4: Ring latitudes do NOT order particle masses in reading A (`e^c` at `omega = 1/5` has smaller `omega` than `Q` at `8/15`, and all 3 generations share one ring) and are mixed across kinds in reading B.

## Limits
Uses exact 23-ring partition from `sims/run1892/results.json`; no comparison with measured particle masses beyond checking ordering consistency.
