# Run U10: TheMarkOnTheChart

**Spine section:** `What never returns` / `The limit u to 1`
**Assumes from Part T:** T1 (`theta_k`, `phi_k`), T5 (quarter-turn mirror, time reversed).
**Searched first:** `P4` (`the working rules`), `CRY-1258`, `CRY-1259`.

## What is tested (predictions before running)
- P1: A single mark (`k -> k - 1`) shifts `theta_k` up by `Delta theta_k = arcsin((B - 2k + 2)/B) - arcsin((B - 2k)/B)` (`~ 2/sqrt(B) * (sqrt(k) - sqrt(k-1))`) and shifts chart height by `Delta phi_k = (1/2) ln((B - k + 1)k / ((B - k)(k - 1)))` (`+inf` at `k = 1 -> 0`).
- P2: Under T5 (`phi -> phi + i pi/2`, `N -> -N`, time reversed), a forward mark `k -> k - 1` (`Delta Q = +1`) on side 1 corresponds to a taking-back (`Delta Q = -1` in forward time, or `Delta Q' = +1` in reversed time `t' = -t`) on side 2 (`P4`), so "a mark is not undone" holds on one side only.

## Limits
Single-place discrete kinematics (`[whole counts]`); merger books tested dynamically in B3.
