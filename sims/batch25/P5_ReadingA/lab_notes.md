# P5: ReadingA

Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); `theta = (2,3,4,6,5,4,3,2)`; E9 node 0 joins node 8 (Lean 7).

## Searched first
- `.venv/bin/python scripts/registry.py find reading A ring five remainder` -> `CRY-975`, `CRY-978`, `CRY-979`, `CRY-1109`, `CRY-1142`, `CRY-1143`.

## Predictions (before running)
1. The joint `A3` (`{alpha_7, alpha_8, -theta}`) carries non-zero `Y', T3', Q'` in Reading A, breaking Reading A's gauge labels.
2. `F_A = 6 Y'_A` identically on all 240 roots, so `F` is constant across the 5 places of the turning ring.
3. No `A3` inside Reading A's turning-5 can produce a non-constant day-sum ladder while keeping `Y'_A`, because preserving `Y'_A` fixes `b_A`.

## Results (all exact)
- Prediction 1 HELD: the 12 `A3` roots carry Reading A labels `Q/Qbar`, `d^c/dbar`, and `L/Lbar` (`Y' in {±1/6, ±1/3, ±1/2}`, `T3' in {0, ±1/2}`).
- Prediction 2 HELD: `b_A = 6 Yv_A`, so `F_A = 6 Y'_A` identically on all 240 roots (constant across places `0..4`); `R_3` varies across places `0..4` symmetrically `(0) | (1,4) | (2,3)` rather than as a step-1 ladder.
- Prediction 3 HELD: taking 4 places `{0,1,2,3}` of the turning-5 gives an `A3` whose Coxeter turn `T4_A` has order 4, fixes `40` roots, and keeps all Reading A gauge labels, **but** fixes `b_A` identically (`Gram = 30 J`, rank `1`, frame `(F,F,F,F)`). Any `g in Stab_{W(E8)}(Y'_A)` fixes `b_A = 6 Yv_A`.

## Slips and limits
- None.
