# Lab Notes — R8 `TheNineMinusN` (`[AFTER THE FACT — GUIDE WITH NULL]`)

- **Searched first:** `seen.py "anomaly" "three"`, `ThreePlacesAreAnomalyFree.lean` (Batch 14), `SevensTurnKeepsThree.lean` (Batch 15, exact `set81` list).
- **Tested:**
  1. Cartan determinants `det(C_{E_n})` for `n = 6..12`.
  2. Exact `E6` centre `Z/3Z` triality cosets `(a_1 - a_3 + a_5 - a_6) mod 3` across all `240` `E8` roots, across all `10` anomaly-free triples `T` (`Gen_q` of Batch 14), and across `set81` (`Batch 15`) + each SM multiplet `{Q, uc, ec, dc, L, ...}`.
  3. 10,000-trial random `81`-root null drawn without replacement from the `240` roots.
- **Predicted BEFORE running:**
  - `det(E_n) = 9 - n` (`3, 2, 1, 0, -1, -2, -3`), and all `240` roots split as `78 + 81 + 81` (`Z/3Z` cosets `0, 1, 2`).
  - Because `fiveCT` / `W_7` generations mix roots across nodes `{1..8}` rather than aligning with `{7,8}`'s `SU(3)` centre, the 3 generations (`Gen_q` and `set81`) will split across `Z/3Z` cosets rather than sitting cleanly 1 generation per coset (`p`-value non-extreme or merely reflecting root choice).
