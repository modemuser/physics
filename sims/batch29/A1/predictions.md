# Predictions for A1: The ripple energy as a rest mass

Written BEFORE `run.py` or any execution.

1. **Exact Parseval decomposition (`CRY-1652`):** For every root `α` in the 240, `mean(g_t^2) = v^2 + r` with `v = f/30` and `r = r_2 + r_3 + r_5 = |P_2 α|^2/2 + |P_3 α|^2/3 + |P_5 α|^2/5`. For the 180 roots with `|g_t| ≤ 1`, `ω = v^2 + r`; for the 60 roots of `Q/Qbar`, `v^2 + r - ω = 1/10`.
2. **Generation blindness of `r, r_2, r_3, r_5`:** Because `W` cycles the 5 places in `P_5` and commutes with `P_2, P_3, P_5`, and because every root's squared norms `|P_j α|^2` depend only on its `(E, Q)` / `(r_2, r_3, r_5)` class (wait: check whether `r_2, r_3, r_5` vary across places in tick's-frame or copies in `OLD`!), we predict:
   - In tick's-frame labels (`TL`): `r, r_2, r_3, r_5` are identical across all 5 places / pairs of places within each kind (`e^c, u^c, d^c, L, Q`), because the tick cycles the 5 places and preserves `P_2, P_3, P_5`.
   - In older labels (`OLD` via `gN`): since `gN` maps places `1..4, X` to copies `1..4, other` (varying day sums `f`), `r` and `v^2` WILL vary across copies/generations (`1..4`) because different `OLD` copies sit in different `(E, Q)` classes! Check raw `OL` as well.
3. **Order of kinds in `r`:** From `CRY-1557` (`r = 1 - v^2` for 180 roots, `19/30 - 1/900` for `Q`), `r` orders `e^c (4/25) < u^c (86/225) < singlets (2/5) < d^c (104/225) < X (17/36) < L (49/100) < Q (569/900) < gluons (2/3) < W (1)`.
4. **Multiplet-constant `X`:** `X = ω - v^2` is constant (`= r`) on every `TL` multiplet except `Q`, where `X = r - 1/10 = 479/900`, still constant across all 60 `Q/Qbar` roots. No `ω^2 = v^2 + X` gives a simpler integer/rational constant than `ω = v^2 + X`.
5. **Sum of `m` roots (`χ` sets and 4-frame sums):** For a set of `m` mutually `+1` `χ` (`e^c`), `Σ χ` has `|P_1|^2 = m^2/5` (`P_1` along `b`), so `v^2 = m^2/25` and `r_5 = |P_5(Σ χ)|^2 / 5`. Thus `r` for `m = 1, 2, 3, 4, 5` of the five `χ` will decrease to `0` at `m = 5` (since `Σ_{k=1}^5 χ_k = -b` has zero ripple!).
