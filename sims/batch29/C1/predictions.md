# C1 Predictions — Five minus two, in full

Before running `C1/run.py`:
1. Enumerating all 10 pairs `p = {i, j}` of `{1,2,3,4,X}` will give for each pair: an off-pair three of cardinality 3, 2 left-over single-place ten positions `{i}, {j}` (each holding Q, u^c, e^c and opposites), 1 five-bar position on `p` itself, 6 five-bar positions sharing one index with `p`, and 3 five-bar positions strictly inside the off-pair three; plus 1 pair of movers `{i>j, j>i}` orthogonal to all 90 roots strictly inside the off-pair three.
2. Selectors:
   - Tick `W`: cycles `(1->2->3->4->X->1)`, dividing the 10 pairs into two 5-orbits (adjacent mod 5 vs non-adjacent mod 5); selects NO pair.
   - `P_3` (`gN^{-1} s_7 s_8 gN` and raw `s_7 s_8`): if `P_3` acts as a cycle of three places in `TL`, it will single out 1 fixed pair (predicted `{4, X}` if aligned with CRY-1622, or none if `s_7 s_8` does not permute the 5 `χ`).
   - Six turns of four `C_4` in `W(A_3) = <s_7, s_8, s_0>` (both raw and `gN^{-1} C_4 gN`): predicted either to break the 5 `χ` (selecting none) or cycle 4 of the 5 `χ` (singling out no pair, only 1 fixed place).
   - `E_7` turn `W_7` (Batch 16 matrix `W7`, order 12, and its cube/fourth power `W7^4` of order 3): `W7` breaks the ten-objects so it cannot preserve all 5 places; predict `W7` selects NO pair, while `W7^4` (order 3) either fixes 2 places (one pair, possibly `{4, X}`) or does not preserve the 5 `χ`.
