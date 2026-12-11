# F7: The Triple Is Not Singled Out (Machine side, E8 only)

- **Searched first:** `registry.py find "quaternion"`, `"E7 order four"`; `seen.py "quaternion"`, `"triple"`; `sims/run1906/run.py`.
- **Tested:** Interaction between `W` (outward Coxeter element of `TickIsThreeClocks`) and the quaternion triple `(I, J, K)` from `F6`, plus full `W(E8)` conjugacy class of ordered pairs `(I, J)` via BFS under conjugation by `s₀..s₇`.
- **Predictions (before running):**
  1. For the `F6` triple `(I, J, K)`: `W` does not commute with `I, J, K`, `W M W⁻¹ ∉ {±I, ±J, ±K}`, and `W` does not map `span(dayVec, I dayVec, J dayVec, K dayVec)` to itself (ranks `> 4`).
  2. Conjugacy class size of `(I, J)` under `W(E8)` is exactly `362,880` (`= 696,729,600 / 1,920`).
  3. Across all `362,880` triples, the algebraic `(sum, e2)` histograms take `16` distinct distributions (`e2 = sum_{i<j} q_i q_j`), and `0` triples have `W` fixing `(I dayVec, J dayVec, K dayVec)`.
- **Results:** All three predictions held (`out.txt`): `W` (outward `[4,2,3,5,1,6,7,8,0]`) does not commute with any of `I, J, K`, does not permute `{±I, ±J, ±K}`, and expands `V4` from rank `4` to `7`. BFS gave `362,880` triples in the `W(E8)` class, yielding `16` distinct `(sum, e2)` histograms (`[34560×6, 17280×8, 11520, 5760]`), and across ALL `362,880` triples, `0` have `W` mapping `V4` to itself, `0` fix `(I b, J b, K b)`, and `0` commute with `(I, J)`.
- **Slips & limits:** `W` in `L2` is the 9-reflection outward Coxeter element `STD = [4,2,3,5,1,6,7,8,0]` (first attempt failed because an 8-reflection product was used).
