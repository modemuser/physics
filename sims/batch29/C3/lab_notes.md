# C3 Lab Notes

Script: `sims/batch29/C3/run.py` -> `sims/batch29/C3/out.txt` (exact integer/`Fraction`/`sympy` arithmetic on `src/python/physics/`).

Prediction check:
- Prediction 1 (`D_4` nodes and `S_3` outer automorphisms): **Held.** Hub node is 0-indexed `3` (Bourbaki `4`), neighbours `[1, 2, 4]` (Bourbaki `[2, 3, 5]`), arm lengths `1, 2, 4`. All 6 `S_3` permutations preserve the 24 `D_4` roots; none of the 5 non-trivial maps extends trivially (fixing `D_4^\perp`) as an integral `E_8` root map.
- Prediction 2 (16 projection onto `span(D_4)`): **Refined after initial script filter fix.** First run filtered `OL` with `TL` kind names and captured only 7/16; second run captures all 16 roots of `OL` copy 1, EVERY ONE of which projects onto `span(D_4)` with squared length `1` (`|P_D4(r)|^2 = 1` for all 16!). By contrast, `TL` place `'1'` roots do not all lie at `|P_D4|^2 = 1` (e.g., `Q` at `'1'` splits `0:2, 1:4`, `d^c` `1:10, 0:2`, `L` `1:7, 2:1`). Under `D_4 \times D_4`, the 192 non-sublattice roots split into three 64-root triality cosets `(0,1,1), (1,0,1), (1,1,0)`, with `W` in `(1,1,0)` and `gluon` in `(1,0,1)`.
- Prediction 3 & 4 (`χ` projections & `(1,2,4)` vs `(2,3,5)`): **Held.** The five `χ` project identically onto the eigenplane `P_5` (`|P_5|^2 = 4/5`, `P_2=P_3=0`), whereas onto `span(D_4)` they have unequal norm squares `(1, 2, 2, 1, 1)` and unequal Gram entries (`1/2, 1, 2`). No `(1,2,4)` vs `(2,3,5)` breaking ratio appears.
