# Run U3: WholeCountsOnTheChart

**Spine section:** `The limit u to 1`
**Assumes from Part T:** T1 (`theta_k = arcsin((B-2k)/B)`), T2 (`t(phi)` chart).
**Searched first:** `CRY-1259`, `CRY-1261`, `CRY-1269`, `Batch18/CanAPlaceBecomeFull.md`.

## What is tested (predictions before running)
- P1: Exact staircase `theta_k`, `phi_k = (1/2) ln((B-k)/k)`, `t_k = t(phi_k)` for `k = 1..B/2`; `k = 1 -> 0` jumps from `phi_1 = (1/2) ln(B-1)` to `+inf` on the chart, while on the sphere it is one finite step `2 arcsin(1/sqrt B) ~ 2/sqrt B`.
- P2: Under steady arrival rate `lambda` slowed by the local clock `N_k = k/(B-k)`, the mean inter-mark time from `k` to `k-1` is `(B-k)/(lambda k)`, summing to `(B/lambda) H_{B/2} - B/(2 lambda) < inf` (finite in the machine's ticks, vs infinite on the smooth coordinate chart).

## Limits
Single-place birth-mark staircase under `rate_k = lambda N_k`; lattice feedback is tested in B1.
