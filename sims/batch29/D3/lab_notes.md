# D3 Lab Notes

Script: `sims/batch29/D3/run.py` -> `sims/batch29/D3/out.txt` (exact `sympy` over `Q(sqrt(5))[i]` + rational benchmark `(a,b,c)=(2,3,5)` at `r^2=38` + `ε = 1/100`).

First run hung inside `sympy` `charpoly`/`gcd` over nested `exp(2πi/5)` radicals; replaced `zeta` by algebraic `COS5/SIN5` in `Q(sqrt(5))` (`A5`) and computed `det(M_0 + ε δM)` symbolically plus `m^2` eigenvalues cleanly; also corrected `C1_bar = -C1_col` (`3bar` for `u^c, d^c`) and `L_0[('4','X')]` (vs `LB_0[('4','X')]`) for `M_d` so `M_d` reads exact `[[0,0,h],[0,-h,0],[h,0,0]]`.

Prediction check:
- `1a`/`1b` Lifted mirror (`CRY-1632`): **Held.** Lifts BOTH `0 -> nonzero` (`det = 4ε` / `31ε`) AND `r, r -> r_1 != r_2`.
- `2a`/`2b` `B1` body `m^2`: **Held.** Multiplicative lifts NEITHER; additive `I_3` lifts `0 -> ε^2` while leaving `r, r` degenerate (`38.0001, 38.0001`).
- `3a`/`3b` `A5` ring-of-five: **Held.** Symmetric `cos(Δc_1)` keeps `M` real antisymmetric -> lifts NEITHER; complex **`e^{i Δc_1}`** breaks skew-symmetry -> lifts BOTH `0 -> nonzero` AND `r, r -> r_1 != r_2` (`[0.000421, 37.9106, 38.1638]`)!
- `4` `A7` hinge height and `6` `A1` ripple energy: **Held.** Constant across places -> lift NEITHER.
- `5a`/`5b`/`5c` `A6b` `t_h^{exact}`: **Refined.** Multiplicative off-diagonal `[[0,21,21],[18,0,18],[12,12,0]]` breaks `a,b,c` symmetry so it splits `r, r -> r_1 != r_2` (`51.3656, 55.1006`) while leaving `0` at `0` (not `neither` as initially guessed!); additive diagonals lift both.
- `7a`/`7b` `A3b` directed skew `[[0,-1,0],[1,0,-1],[0,1,0]]`: **Refined.** Additive skew preserves antisymmetry (lifts NEITHER); multiplicative skew makes off-diagonals non-antisymmetric (`det = 120ε`), lifting BOTH (`[0.0010, 37.5395, 38.4653]`).
