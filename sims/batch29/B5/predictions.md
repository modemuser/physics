# Predictions for B5: The walk's mass

Written BEFORE `run.py` or any execution.

1. **Candidates for `m` (or `sin m`, `cos m`) from A2:**
   - In `A2`, every scalar bit quantity of a joined pair `(a_L, b_R)` was **constant** per channel `(e, d, u)` and blind to generation!
   - Specifically:
     - `C_1 = |Σ g_t(a_L) g_t(b_R)| / 30`: `e: 3/30 = 1/10`, `d: 9/30 = 3/10`, `u: 8/30 = 4/15`.
     - `C_2 = |Σ g_t(a_L) g_t(b_R)| / √(Σ g_L^2 · Σ g_R^2)` (normalized bit cosine):
       - `e`: `3 / √(15 · 6) = 3 / √90 = 1/√10 ≈ 0.3162`.
       - `d`: `9 / √(19 · 14) = 9 / √266 ≈ 0.5518` (since `Q` has `Σ g^2 = 19`, `d^c` has `14`).
       - `u`: `8 / √(19 · 12) = 8 / √228 = 4 / √57 ≈ 0.5298`.
     - `C_3 = |f_L - f_R| / 30`: `e: 3/10`, `d: 1/30`, `u: 1/6`.
     - `C_4 = |r_L - r_R|`: `e: 33/100`, `d: 17/100`, `u: 1/4`.
     - `C_5 = c_max / 30` (peak overlap): `e: 1/10`, `d: 7/30`, `u: 4/15`.
     - `C_6 = Q(a_L - b_R) / 30`: `e: 3/5`, `d: 11/15`, `u: 7/10`.
   - None of these depends on the pair of places (generations), so `tan m` is constant per kind and gives **zero** generation splitting!
2. **Units and limits `m = π/2` and `m → 0`:**
   - In `sin^2 ω = sin^2 m + cos^2 m (1 - cos k_x cos k_y cos k_z)/2` (`CRY-088`), `m` is dimensionless radians per step (1 link a step; at `k = 0`, `ω = ±m`, so `m` is the rest frequency / mass per step in units of `1/step` with `c = 1/2` cube side per step).
   - `m → 0`: massless Weyl limit (`sin^2 ω = (1 - cos k_x cos k_y cos k_z)/2`, group speed `1/2` cube side/step).
   - `m = π/2`: `sin^2 m = 1, cos m = 0`, so `ω = ±π/2` independent of `k` (flat band, zero group velocity `∂ω/∂k = 0`: a particle that never hops, stuck at one place!).
