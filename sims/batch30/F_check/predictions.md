# Predictions for Part F verification run (`sims/batch30/F_check/`)

Written and closed before writing or executing `run.py`.

1. **F1 (Sheddings):** Across `physics.frame.ROOTS` (240 roots), using `physics.frame.frame(r)`:
   - 608 ordered pairs `(a, b)` differ on exactly one link `j`, always by `±4`.
   - 144 ordered pairs go between two time-like frames (`m² > 0`) with `m²(b) < m²(a)`, 36 on each link.
   - 64 ordered pairs go from `|T| = 6` (`m² = 22`) to `|T| = 2` (`m² = -2`), 16 on each link, with `c = +4` when `T = 6 → 2` (32 pairs) and `c = -4` when `T = -6 → -2` (32 pairs).
2. **F2 (Ladder & 22 values):** The 128 ladder roots (`v[5] % 2 != 0`) have `|T| ∈ {2, 6, 10, 14, 18}` with counts `(32, 32, 32, 16, 16)` and `m² ∈ {-2, 22, 70, 142, 238}`; across all 240 roots, `m²` takes exactly 22 distinct values (182 time-like, 56 space-like, 2 zero).
3. **F3 (Own time as a charge):** Using `physics.labels.old_label(r)` on the 128 ladder roots:
   - `6 * oldY(r) = 6 * r[4] - 5 * r[3]` (matching `LabelsCarried.sixOldY`).
   - `2 * oldT3(r) = 2 * r[1] - r[3]` (matching `LabelsCarried.twoOldT3`).
   - `w1 + w2 = p1Of(r) + p3Of(r) = r[0] + r[2] - r[3]`.
   - `3 * (B - L)(r) = 3 * r[5] - 2 * r[3]` (or `2 * r[3] - 3 * r[5]`: predicted up to sign, will check against `old_label.kind`!). Wait — let's predict the exact sign from `T = -8 r_0 - 12 r_1 - 8 r_2 + 24 r_3 - 4 r_4 - 10 r_5`:
     `-(4Y + 12T3 + 8(w1+w2) + 10(B-L)) = -(4(r4 - 5/6 r3) + 12(r1 - r3/2) + 8(r0 + r2 - r3) + 10(B-L)) = -8 r0 - 12 r1 - 8 r2 + (10/3 + 6 + 8) r3 - 4 r4 - 10(B-L) = -8 r0 - 12 r1 - 8 r2 + (52/3) r3 - 4 r4 - 10(B-L)`.
     Setting this equal to `T = -8 r0 - 12 r1 - 8 r2 + 24 r3 - 4 r4 - 10 r5` forces `10(B-L) = (52/3 - 24) r3 + 10 r5 = -(20/3) r3 + 10 r5`, so **`3(B - L) = 3 r5 - 2 r3`**!
4. **F4 (Spatial parts):** The 128 matter roots have 8 spatial parts `4 f_i - T`, 16 roots each: the 4 cyclic shifts of `(-6, -2, 2, 6)` and their 4 negatives. Expressed in `xVec, yVec, zVec`, the 4 positive ones match CRY-1737's `(0, 2, 4), (4, -2, 0), (0, 2, -4), (-4, -2, 0)` (up to sign/axis choice) with pairwise products `-1` and `-3` against squared length `5`.
5. **F6 (Three quarks by content):** `isOddN6 r` and `oldColourClass (oldColour r) == 3` (wait: does `oldColourClass` give `3` for all 48 `u, d, -u^c, -d^c` or `-3` for `-u^c, -d^c`? Let's predict: `-u^c, -d^c` are conjugates of `u^c, d^c` (`3bar`), so they transform in the `3` representation and hence have `oldColourClass == 3`!). Total 4096 triples: 3428 time-like, 668 space-like; within one generation `u u u` has `m² = 630`, `u u d` has `198`, `u d d` and `d d d` have `-18`.
