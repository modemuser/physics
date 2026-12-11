# D4 Lab Notes

Script: `sims/batch29/D4/run.py` -> `sims/batch29/D4/out.txt` (`sympy` exact matrices + numerical SVD at double precision for non-trivial benchmarks).

Prediction check:
- Prediction 1 (`M1-B9` and diagonal place-basis models): **Held.** `U_u^† U_d = I_3` (identity, zero mixing).
- Prediction 2 (`CRY-1626` antisymmetric `M_u` + diagonal lifting vs `CRY-1629` diagonal/anti-diagonal `M_d`): **Held.** Because the zero-mode axis of `A` is `(a, b, c)/r` (`[1/3, 2/3, 2/3]` for benchmark `(1,2,2)`), `|U_u^† U_d|` has `O(1)` off-diagonals (`[0.288, 0.671, 0.683; 0.940, 0.335, 0.068; 0.184, 0.662, 0.727]` for two mirrors `diag(1,3,0)/10`), i.e., **large** non-permutation mixing angles (not small hierarchical CKM angles unless `(a, b, c)` itself is strongly hierarchical).
