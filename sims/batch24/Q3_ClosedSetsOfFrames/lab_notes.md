# Q3: Closed Sets of Frames (Machine side, E8 only)

- **Searched first:** `registry.py find "ring of frames"`, `"closed triple"`; `seen.py "ring of frames"`, `"closed triple"`.
- **Tested:** Every unordered closed triple `{α, β, γ}` of E8 roots (`α + β + γ = 0`, i.e., `2240` unordered closed triangles from `E8Storeys.triangles_card`, equivalently `13,440` ordered triples) under `latchFrame`:
  1. Linearity `latchFrame (α + β) = latchFrame α + latchFrame β`, hence `latchFrame α + latchFrame β + latchFrame γ = 0`.
  2. Opposite pair vanishing `latchFrame α + latchFrame (-α) = 0`.
  3. Whether any closed triple has three nonzero distinct frames vs degenerate `(F, 0, -F)` or `(0, 0, 0)` frames.
- **Predictions (before running):**
  1. `latchFrame` is a `ℤ`-linear map `E8 → ℤ⁴` (`4` inner products with fixed `b_j`), so `latchFrame (α + β + γ) = 0` holds identically on all `2240` closed triples (`13,440` ordered).
  2. Out of `2240` triangles, most have three nonzero frames (whose entrywise sum in `ℤ⁴` is `(0,0,0,0)`), with smaller subsets having a `0`-frame vertex or a repeated frame.
- **Results (verified):**
  - `triangles_count = 2240` (`ordered_closed_triples = 13440`); `all_triangles_frame_sum_zero = True`; `all_opposite_pairs_sum_zero = True`.
  - `zero_frame_vertices_per_triangle = {0: 2128, 1: 112}` (`0` triangles have all three frames zero).
  - `distinct_frames_per_triangle = {2: 44, 3: 2196}` (most have 3 distinct frames; `44` have repeated nonzero frame `(f, f, -2f)` or `(0, f, -f)` wait—no, `0` has `112` distinct zero vertices, wait let's check: zero-vertex triangles have `(0, f, -f)` which has `3` distinct frames when `f ≠ 0`, while `44` have two equal nonzero frames `(f, f, -2f)`!).
- **Slips & limits:** None.
