# D3 Predictions — What would lift a degeneracy

Before running `D3/run.py`:
Starting from the exact `CRY-1626` `3×3` antisymmetric matrix `M_u` on `C1` (`{1, 2, 3}`, singular values `(r, r, 0)` with `r = sqrt(a^2+b^2+c^2)`) and `CRY-1629` down/lepton `M_d = M_e`:
Switching on each non-root-amount ingredient at first order (`ε`):
1. Lifted mirror (`CRY-1632`): a single mirror projects to a diagonal rank-1 term, lifting `0 -> non-zero` (and splitting `r, r` when combined with a second mirror / asymmetric weights -> `(a, b, 0)` or `3` nonzero singular values).
2. `B1` body `m^2` (`12 f^2`): constant across `{1,2,3}`, scales `M_u` uniformly -> lifts NEITHER `r, r` NOR `0` (`(c r, c r, 0)`), and adding a uniform multiple of `I_3` gives `(sqrt(r^2+ε^2), sqrt(r^2+ε^2), |ε|)` (`0` lifted to `|ε|`, `r, r` STILL degenerate!).
3. `A5` ring-of-five (`cos Δc` vs complex `e^{i Δc}`): `cos Δc` acts symmetrically (`Δ_{ij} = Δ_{ji}`) on `M_u` (`M` remains real antisymmetric), lifting NEITHER `r, r` NOR `0`. Complex `e^{i Δc}` where `c(Q_i) - c(u^c_j)` breaks skew-symmetry (`M_{ij} != -M_{ji}`) breaks rank-2 antisymmetry, lifting `0 -> O(ε)` AND testing whether `r, r` splits at `O(ε)`.
4. `A7` hinge height `e^{Δφ}`: constant across places -> lifts NEITHER.
5. `A6b` discrete crossing `t_h^{exact}`: symmetric entrywise weights keep `M_u` antisymmetric -> lifts NEITHER; additive place diagonal `(7,8,10)` lifts `0` and breaks `r, r` ONLY if the diagonal weights `(d_1, d_2, d_3)` are distinct (for `u`, `t_h` has a 2-way tie!).
6. `A1` ripple energy `r`: constant across places -> lifts NEITHER.
7. `A3b` directed skew `<a, Wb> - <b, Wa>`: antisymmetric (`-1, 0, +1`), preserves skew-symmetry -> lifts NEITHER `r, r` NOR `0` (`M_u` stays `(r', r', 0)`).
