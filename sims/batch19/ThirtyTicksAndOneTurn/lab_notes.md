# Run U12: ThirtyTicksAndOneTurn

**Spine section:** `Counts along the orbit`
**Assumes from Part T:** T8 (`C_8` eigenvalues `exp(2 pi i m_j / 30)`).
**Searched first:** `CRY-1171`, `CRY-784`, `CRY-1208`, `sims/run1892/results.json`.

## What is tested (predictions before running)
- P1: Exact rational table of `alpha*omega`, `L * alpha*omega`, and `30 * alpha*omega` across all 23 rings (`plain` and `ms`), compared against `E_8`'s Coxeter angles `2 pi m_j / 30` (`m_j in {1,7,11,13,17,19,23,29}`) and `2 pi`.
- P2: By `CRY-784` (Lindemann-Weierstrass), a rational radian count `alpha*omega * L` or `30 * alpha*omega` CANNOT equal a rational multiple of `2 pi`; numerical proximities (`30 * (2/9) = 20/3 = 6.6667` vs `2 pi = 6.2832`, `+6.1%`) are checked and marked strictly as a guide with a null test.

## Limits
Pure exact rational arithmetic on the 23 `E_8` rings; no dynamical tie between `alpha*omega` and `2 pi`.
