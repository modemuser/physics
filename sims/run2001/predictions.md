# Run 2001: Predictions (Lead C: Each generation at its own mirror)

Written and closed BEFORE writing or running `sims/run2001/run.py`.

## Searched first
- `.venv/bin/python scripts/registry.py find "mirror copy generation"` (0 records with >= half), `"pocket"` (55 records, including `CRY-273`, `CRY-284`, `CRY-291`, `CRY-295`, `CRY-299`, `CRY-681..684`), `"Salem"` (`CRY-1753`, `CRY-1757`, `CRY-1759`, `CRY-1760`, `CRY-1761`).
- `.venv/bin/python scripts/seen.py "mirror"`, `.venv/bin/python scripts/seen.py "generation storey"`, and `SPINE-INDEX.md` sections `Three and a fourth`, `Generations on a ring`, `The stretch above the stack`, `E18 to E38: the pocket ladder`, `E13: the Phi_8 turning pocket`.
- Built on: `CRY-1759` (run 1997), `CRY-1761` (run 1998), `CRY-1757` (run 1994), `CRY-684`, `CRY-299`, `CRY-295`, `CRY-1726`.
- Checked `ls <local-path>`: free.

## What is tested
1. **C1:** In older labels (copies 1, 2, 3, 4 at storeys 6, 7, 8, 8, mirrors `E18, E25, E38, E38`), compute `k+, k-, y, mu^2` at each copy's own mirror in both `n_1` normalisation and symmetric zero `y_sym = y + (N-9)/2 ln lambda_N` (also checking `y - y_mid` in `bip` and `<u+, u-> = -1` unit scaling for `k+, k-`), and all ratios between copies for all 16 states, in orders `c` and `bip`. Also note the tick's `e^c` at `E9/4, E13, E18, E25, E38`.
2. **C2:** The chain's own turn at `E_(k+h)` (`(N, k, h) = (13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30)`, plus `(9, 4, 5)` for control) acting on what is returned to `E12` together with the growing part: test `c_N^t` acting on `y_0 = Pi_12(pi_P r)`, `c_N^t` acting on `r` (pocket + Salem + rest), `lambda_N^t Pi_12(c_N^t pi_P r)`, `(lambda_N^(+-1) c_N)^t`, and `c_12^t y_0` over `h` turns (`t = 0..h-1` and `t = h`): sequence, sum, largest term, and whether a steady part (count / eigenvalue 1 mode) returns.
3. **C3:** Exact projection of all 240 roots, copies 3 and 4, and all 16 states onto each of the four Coxeter-plane factors `kappa_1 < kappa_2 < kappa_3 < kappa_4` (`kappa^4 - 34 kappa^3 + 336 kappa^2 - 1294 kappa + 1711 = 0`, `~ 3.229, 4.368, 5.924, 20.479`) of `E38`'s pocket `P = ker Phi_30(c_38)` in orders `c` and `bip`.
4. **C4:** Label-free diagram invariants of the root (`storey`, `|c_6|`, `(c_6, c_7, c_8)`, `D5` representation, `D5` weights `(p_1..p_5)`, `<r, theta>`, `C4` orbit) as a candidate for 'generation' and what the 16 states are then (comparing with both older labels and tick's-frame labels).

## Predictions
### C1
- **P1a (`y` and `y_sym`):** In order `c`, `y_sym` gives small `O(1)` turn differences across copies 1, 2, 3 (in particular `0, -1/2, -1` turns for the six half-turn states of `run1998`), so `e^(dy_sym)` is order 1 (`~0.5..3`) for most states, whereas in `n_1` normalisation the shift `-(N-9)/2 ln lambda_N` (`-4.5, -8, -14.5` turns) forces a systematic downward scale across storeys. **Unknown:** whether any of the 16 states lands in the `lambda^(n-3)` satellite band (`+- (16..20)` turns) at `E38` (or `E25`, `E18`), giving a large `e^(dy_sym)` jump (`10^2..10^4`) for copy 3 or copy 4.
- **P1b (`k+, k-, mu^2`):** In `n_1` normalisation, `|<u+, u->|` grows rapidly from `E18` (`135.7`) to `E25` (`1138.4`) to `E38` (predicted `10^4..10^5`), so `k+` and `k-` in `n_1` normalisation shrink across `E18 -> E25 -> E38` largely due to `1/sqrt(|<u+, u->|)`. `mu^2` ratios will stay `O(1)` (with sign changes between copies for some states).
- **P1c (Uniformity by kind and order):** Ratios between copies at their own mirrors will NOT be the same across all states of a kind (coloured quarks have 3 different ratios per copy) in either `c` or `bip`. Root-by-root values and ratios in `bip` will differ from `c`. **Unknown:** whether `bip` has the exact same `y`-midpoint `-(N-9)/2 ln lambda_N` as `c` at `E18, E25, E38`, and how large the `bip` ratios are.

### C2
- **P2a (Sequence, sum, largest term):** Under `c_N^t` (`t = 0..h-1`), the pure pocket part `c_N^t pi_P(r)` has period `h` and sums to `0` (`Phi_h | (x^h - 1)/(x - 1)`), so `Pi_12(c_N^t pi_P r)` has zero sum. When acting on `y_0 = Pi_12(pi_P r)` or on `r` (or multiplying by `lambda_N^t`), `y_0` is not orthogonal to `u+`, so the growing mode `lambda_N^t` dominates: the sequence grows to a largest term at `t = h - 1` (factor `~ lambda_N^(h-1)`: `~ 5.6` at E13, `20.6` at E18, `120` at E25, `3483` at E38) and the sum over `h` turns is nonzero and `O(lambda_N^h / (lambda_N - 1))`.
- **P2b (Steady part):** Because `chi_{E_N}(1) = 9 - N != 0` (`N >= 12`), `c_N` has NO eigenvalue `1` (`1 - c_N` is invertible), so `c_N^t` has NO steady part (shifting the `h`-turn window scales the sum rather than keeping a count). However, if the growth factor `lambda_N` and turn `c_N` are taken as `(lambda_N c_N)^t`, `lambda_N * (1/lambda_N) = 1` makes the shrinking Salem component `k- u-` a steady (eigenvalue-1) vector; similarly `(lambda_N^-1 c_N)^t` makes `k+ u+` steady. Whether `k-(y_0)` is nonzero and how large the steady part is relative to the turning/growing parts is computed in the run.

### C3
- **P3a (4-plane decomposition):** For every root `r`, `n(r) = sum_{j=1}^4 p_j(r)` with `p_j(r) = |r_j|^2 / kappa_j` and `sum_{j=1}^4 |r_j|^2 = 2`.
- **P3b (Copy 3 vs Copy 4):** Copy 4 is NOT supported exclusively on the large-`kappa` (`~ 20.48`) plane (since all 4 planes are 2D and generic roots project onto all 4), so it will have nonzero components on the three small factors too. However, because copy 4 has the smallest mean `n(r)` (`514/1711` vs `679/1711` or `716/1711`), I predict copy 4 has a **larger mean share `|r_4|^2` on the `~ 20.48` factor** than copy 3 (and copies 1, 2). **Unknown:** the exact values of `p_j(r)` in `Q(kappa_j)` for all 16 states, whether `e^c` or specific states sit cleanly on fewer factors, and whether copy 3 vs copy 4 differs cleanly on a single factor (e.g. `20.48`) or across all 4 factors in both `c` and `bip`.

### C4
- **P4a (Storey alone):** `storey(r)` alone does NOT separate all four generations: it gives only three values `(6, 7, 8)` for the four copies (`1 -> 6, 2 -> 7, 3 -> 8, 4 -> 8`), merging copies 3 and 4 at storey 8 and mixing `D5`-spinor roots with `D5`-vector and `A3` roots at storeys 7 and 8.
- **P4b (Diagram-fixed generation and 16 states):** Because `E8`'s diagram has no nontrivial automorphism, the sub-diagram `E5 = D5` (nodes `1..5`) and tail `6-7-8` uniquely fix (up to the single 2-fold sign `16 <-> 16bar`, `r <-> -r`):
  - the 128 spinor roots (`|c_6| in {1, 3}`),
  - the 3+1 split (`|c_6| = 1` vs `3`),
  - all 4 copies by `(storey(r), |c_6(r)|)` = `(6,1), (7,1), (8,1), (8,3)` (equivalently `(storey, sgn)` = `(6,+), (7,+), (8,+), (8,-)`),
  - and the 16 states as the 16 `D5` weights `(p_1, p_2, p_3, p_4, p_5)`.
  `C4` cycles `(6,+) -> (8,-) -> (8,+) -> (7,+)` while keeping `(p_1..p_5)` fixed, showing that the 4-way split into `(6,1), (7,1), (8,1), (8,3)` is fixed by the diagram chain `E5..E8` rather than `W(E8)`-invariant.
