# B10 FourClassesOnTheWalk — Lab Notes

## Searched first
1. `.venv/bin/python scripts/registry.py find four classes sixty inverters` -> `CRY-1177` (Batch 15 A3 `TheChargeConjugations`: 60 inverters `± u0 W^k` split 4x15 into `(-b, even)`, `(-b, odd)`, `(+b, odd)`, `(+b, even)` on Reading A labels), `CRY-1107` / `run 1863`.
2. `.venv/bin/python scripts/seen.py classes parity reversal walk` -> `run 1859`, Batch 15 B12 (`sims/batch15/FifteenConjugationsOnTheWalk`), which tested `P_c x {I_16, X_16, Z_T, Z_CPT}` on `T_tick` and unshifted `D_day`.

## Question
1. Test all 60 `W`-inverters `c = ± u_0 W^k` (`k = 0..29`) crossed with `{I_16, X_16, link inversion q -> -q}` (plus antiunitary `K` and `Z_T` / `Z_CPT`) on BOTH the single tick `T_tick(q)` and the 30-tick day `D_day(r; q)`.
2. Check all symmetry roles (`C`, `P`, `T`, `CP`, `CPT`, and `T_3`), explicitly checking **all 6 quark-doublet rings** (where `2 T_3 ≠ 0`).
3. Compare **Reading A** (`RA`) and **Reading B** (`RB`).

## Predictions (written BEFORE running)
- **P1 (Tick-level operators):** No `(P_c x Z)` can commute with `T_tick(q)` because `c W c = W^{-1}` reverses the tick step `W -> W^{-1}`. On the single tick, only `k = 3` (`± u_0 W^3`) gives `g(c r) = ± g(W^{-1} r)`, matching `T_tick(q)^{-1}` for `(+b, odd)` via `K(P_c x Z_T)` (`T`) and `T_tick(-q)^{-1}` for `(-b, odd)` via `K(P_c x Z_T)` (`PT`) / `K(P_c x Z_{CPT})` (`CPT`? Checking exact match), while `k = 4` maps `g(c r) = ± g(r)` (`X_16` sends `Wlag(g, q) -> Wlag(g, -q) = Wlag(-g, q)`!).
- **P2 (30-tick day & shift equivalence):** Across all 60 inverters (every `k = 0..29`, not just `k=3, 4`), `g(W^t c r) = ± g(W^{sh - t} r)` holds identically across all 240 roots for an exact shift `sh(k)`, so on the 30-tick day `D_day(r; q)` ALL 15 members of `(+b, odd)` and `(+b, even)` reverse `D_day` (up to shift conjugation by `D_shift`), and combining `(-b)` with `X_16` (or `q -> -q`) restores the spectrum across all 23 rings.
- **P3 (6 quark-doublet rings):** The 114 roots with `2 T_3 ≠ 0` occupy 6 specific `W`-rings (the quark/lepton weak doublets). Every inverter in `(-b, even)` negates `(col, T_3, Y, Q)` on all 6 doublet rings; every inverter in `(+b, odd)` negates `T_3` alone without negating `Y` (so `Q` is NOT negated on the 6 doublet rings, breaking electric charge conservation if used as `T`).
- **P4 (Reading A vs Reading B):** Reading B permutes/reassigns weak/color axes relative to `u_0` and `b_A`, so the exact label-action of the 4 classes (which signs negate `col, T_3, Y, Q`) differs in Reading B, while the underlying geometric `g(W^t c r)` sign/shift theorem on the 23 rings and 16 wires is unchanged.
