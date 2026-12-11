# Lab Notes — B3 `TheBooksOfAMerger`

**Goal:** Compute the merger books (`marks fed` vs `surface places` vs `interior bits` vs `M_far`) when two full `u = 1` shells merge on a 3D BCC lattice (`L = 32`, `B = 30`), testing `pass_on` vs `clip` vs `refuse`, and determine whether a merger requires un-writing marks (`T5`'s time-reversed partner `U10`).

**Predictions (written BEFORE running):**
- **P1 (`pass_on` far mass and area):** Under flux-conserving `pass_on`, two initially separated supercritical cores (`M_1 = M_2`) merge into a single spherical core with **`M_far = M_1 + M_2` exactly** (0% radiated away because static steady `pass_on` conserves Gauss flux), while surface places (~ proper area `A`) grow toward `(2 M)^2 = 4 M^2 > 2 M^2` (roughly doubling sum of areas).
- **P2 (Three books comparison if `M_f = (1 - f_rad)(M_1 + M_2)` radiates `3..5%` like observed mergers):**
  - Surface places book (`S ~ M^2`): even with 5% mass loss, `(1.90)^2 = 3.61 > 2 * 1^2 = 2.00` (grows by `+80%` -> **NO mark un-written**).
  - Interior bits book (`B_int ~ M^3`): `(1.90)^3 = 6.86 > 2 * 1^3 = 2.00` (**NO mark un-written**).
  - Linear marks-fed book (`M_marks ~ M`): if total active mass `M` IS linear in marks fed (`Batch 18 B11`) and total marks are additive, reducing `M_far` from `M_1 + M_2` to `0.95 (M_1 + M_2)` **MUST un-write ~5% of marks** (via T5/U10's time-reversed un-marking), OR emit active-mass-carrying waves that carry `0.05 (M_1 + M_2)` away from the bound system.
- **P3 (`clip` and `refuse` caps):** When overlapping cores are merged from `d = 12` to `d = 0` under `clip`/`refuse`, `M_far` drops relative to separated linear flux (effective binding-deficit loss) ONLY because non-conserving cap rules silently destroy flux at the `u = 1` boundary.
