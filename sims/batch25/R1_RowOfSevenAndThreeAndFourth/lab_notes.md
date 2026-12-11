# R1 Row of seven and 'three and a fourth': lab notes

Prediction before run:
- `W(A2) = <s_7, s_8>` sits inside `W(A3) = <s_7, s_8, s_0>` with `P3 = s_7 s_8` fixing copy 4 and `C4 = s_theta s_8 s_7` turning all four copies.
- `alpha_4` (hub) and `alpha_1, alpha_3` (color) are fixed by `C4` and `W(A3)`.
- Extending E8 to E12 along `8-9-10-11-12` makes `<s_7..s_12>` (`W(A6)`) intersect `<s_7, s_8, s_0>` (`W(A3)`) only in `<s_7, s_8>` (`A2`), because node 9 pairs `-2` with `theta` (distinct from E9 node 0).

Observed output (`run.py`, exit 0):
- `W_A2_in_W_A3`: `true` (`P3^3 = I`, `C4 = s_theta (s_8 s_7)`).
- `C4_fixes_hub_and_color`: `true` (`<a4, a7> = <a4, a8> = <a4, -theta> = 0`; `C4` fixes `alpha_4, alpha_1, alpha_3`).
- `E12_node9_pairs_theta_neg2`: `true` (`<theta, alpha_9>_12 = -2`).
- `A3_A6_intersection`: `A2 (<s_7, s_8>)`.
