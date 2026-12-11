# Predictions for A8: Sums of roots that are not roots

Written BEFORE `run.py` or any execution.

1. **Sums of subsets of the five `χ_1..χ_5` (`e^c`):**
   - For `k` of the 5 `χ` (`k = 1, 2, 3, 4, 5`), all mutual products are `+1`, so:
     - Squared length: `k(k + 1) = 2, 6, 12, 20, 30` (10 pairs: `6`; 10 triples: `12`; 5 fours: `20`; all 5: `30`).
     - Day sum: `f = -6k = -6, -12, -18, -24, -30`.
     - `(E, Q)` of the summed bit string `G_t = Σ_{j∈S} g_t(χ_j)`: because each `χ_k` has 6 nonzero bits of `-1` at `t ≡ k' (mod 5)` (disjoint mod 5 for distinct `χ`! Wait: check whether the 6 ticks of `χ_1` and `χ_2` are completely disjoint mod 5!), for `k` of the 5 `χ`, the nonzero ticks are disjoint! So `E = 30 - 6k`, `Q = 6k`: `(24, 6), (18, 12), (12, 18), (6, 24), (0, 30)`! Wait: let's check if all 6 ticks of `χ_k` sit on a SINGLE residue mod 5 (we saw in `note.tex` line 210: `one bit every five ticks`) — YES! If each `χ_k` fires on its own residue mod 5, then `G_t` is `-1` on `6k` ticks and `0` on `30 - 6k` ticks! That predicts `(E, Q)` of the sum's bits is literally `(30 - 6k, 6k)` for `k = 1..5`, AND `r = (4/25, 6/25, 6/25, 4/25, 0)`!
2. **`χ_1` with one root `α` it meets (`⟨χ_1, α⟩ = -1`, and compare `+1`):**
   - When `⟨χ_1, α⟩ = -1`, `χ_1 + α` is STILL A ROOT (`|χ_1 + α|^2 = 2 + 2 - 2 = 2`)! Only when `⟨χ_1, α⟩ = 0` (`|S|^2 = 4`) or `+1` (`|S|^2 = 6`) is `χ_1 + α` not a root! We will compute `⟨χ_1, α⟩ = -1` (as asked: "each kind of root it meets"), and also check `⟨χ_1, α⟩ = +1` and `0` for completeness.
   - Wait: since `χ_1` has `f = -6`, `χ_1 + α` for `α` in `Q, d^c, L, u^c, e^c, X` (meeting `χ_1` with `-1`) has day sum `-6 + f(α)` (`-5, -8, -3, -2, ..., -1`? Wait: `e^c` does NOT meet `χ_1` with `-1`, only `ebar` does with `-1`, `f = +6`, giving `χ_1 + ebar` with `f = 0`? Wait: `⟨χ_1, ebar_1⟩ = -2`, `⟨χ_1, ebar_j⟩ = -1` for `j ≠ 1`, which gives a mover `χ_1 - χ_j`!).
3. **Ladder in set size `1, 2, 3 χ`:** In `|S|^2 = k(k+1)` (`2, 6, 12`) and `Q = 6k` (`6, 12, 18`) and `|f| = 6k` (`6, 12, 18`), there IS a linear/quadratic ladder in `k = 1, 2, 3`, whereas `r = (4/25, 6/25, 6/25)` saturates at `k=2, 3` and drops back to `0` at `k=5`.
