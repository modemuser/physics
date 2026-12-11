# Lab Notes — R5 `TheMarkInTheRule`

- **Searched first:** `registry.py find "hand" "backward"` (`CRY-1311`, `CRY-1338`), `seen.py "anomaly" "three"`.
- **Tested:** Evaluated both reduced maps induced by keeping/observing one half against Batch 20's mark rule ("losing the phase"):
  1. **Direct-sum reduction to hand L (`P_L U P_L`):** checked singular values and `||A_L^dag A_L - I||` for `m in [0, pi/2]`.
  2. **Tensor-product partial trace (`Tr_spin` on `Hand x Spin`):** computed exact 4x4 Choi matrix, Kraus rank, purity, and L-R relative coherence over 1 and 10 steps at `p = [0.35, -0.20, 0.15]` and `p = 0`.
- **Predicted BEFORE running:**
  - `P_L U P_L` is unitary iff `m = 0`; for `m > 0`, singular values shrink to `cos(m)` (`def = sin^2(m)`).
  - Under partial trace `Tr_spin` at `p != 0`, `W_strang(p) != W_strang_rev(p)` gives Kraus rank > 1 and exponential loss of relative L-R phase across repeated steps.
