# Predictions for X1 (Lift the turn of three)

Written before writing or running `sims/batch30/X1/run.py`.

1. **Order of lifted `P₃ = n_{1~2} ∘ n_{2~3}` on the 248:**
   - Before lifting, `P₃` is the `3`-cycle `(1 2 3)` fixing `{4, X}` (`CRY-1733`), so `perm_order(P₃) = 3`.
   - Under Tits' lift `n = exp(ad e) exp(-ad f) exp(ad e)`, we predict `P₃_lifted` has order either `3` (matching `SL(3)` cycle matrices `[[0,0,1],[1,0,0],[0,1,0]]`) or `6` if double-cover signs appear on `(-1)` 3-cycles; specifically predict **`L.order() = 3`** (`L^3 = 1` on all `240` roots and `8` Cartan generators). (Will report plainly if it is `6`.)

2. **Eigenvalue sectors on the three tens and three five-bars:**
   - Places `{4, X}` are fixed (`1`) on `Q, u^c, e^c` (`3 + 1 + 1` -> on `1, 2, 3`, three `1`-dim sectors `1, ω, ω²`; on `4, X`, two fixed `1`s).
   - On the `10` five-bar pairs (`d^c`, `L⁻`): `{4, X}` is fixed (`1`), while the `9` remaining pairs decompose into three `3`-cycles (`{12, 13, 23}`, `{14, 24, 34}`, `{1X, 2X, 3X}`), each splitting into sectors `(1, ω, ω²)`.
   - Unlike `M2`'s `n_{4~X}` (which fixed `90` + `10` roots and had order `4`), `L` moves all three generations among themselves rather than separating them by eigenvalue `1` vs `±i`.

3. **Exact `3 × 3` Yukawa tables with joining root on `{4, X}` (`v`) and triangle movers `{1>2, 2>3, 3>1}` (`m₁₂, m₂₃, m₃₁`):**
   - Because `MOV` roots have hypercharge `Y = 0` while `Q + u^c`, `Q + d^c`, `e^c + L⁻` have `|Y| = 1/2` (doublet), linear amounts directly on the triangle movers give **zero** direct entries in `form(QU, UC)`, `form(QD, DC)`, `form(EC, LM)` (`inner` / charge conservation). (If a Higgs-like neutral `L₀` pair only sits at `{4, X}` with amount `v`, then `phi` puts `v` on `{4, X}` alone; whereas movers CAN pair within `Q↔Qbar`, `u^c↔u^c_bar`, `L₀↔N`, OR shift `phi` by commutator `[ad(mover), v E_{4X}]` — we will test both `form` directly AND the `L`-sector projections and `H_tri` commutators.)
   - On the `1, 2, 3` generations (`QU`, `UC`) with `v` on `{4, X}`, the unprojected `3 × 3` block is antisymmetric `(0, ±v, ∓v)`, hence a Hermitian/skew-symmetric circulant at phase `π/2` with diagonal `0` (`a = 0, Q = 1/2`), NOT Koide's `(a ≠ 0, |b|/a = 1/√2, δ = 2/9)`, while in `L`'s `(1, ω, ω²)` eigensectors `v` is purely diagonal (`m_u` eigenvalues `(0, |v|√3, |v|√3)`? Wait: for `{4, X}` fixing `{1,2,3}` antisymmetrically `M = [[0, -v, v], [v, 0, -v], [-v, v, 0]]`, eigenvalues of `M M†` are `0, 3v², 3v²` -> masses `(0, √3 v, √3 v)` — wait check against `(v, v, 0)`! In `upM` for `{4,X}` only, `{4,X}` only connects `{1,2}`, wait `{4,X}` connects `1` and `2`? No! `LB0[('4','X')]` joins `Q₁-u^c₂` ONLY (`24` nonzeros across `40 × 40`, and in `3 × 3` `UALL` `{4,X}` joins ONLY `1-2`, giving `(v, v, 0)`, NOT `(√3 v, √3 v, 0)`!). Predict `v` alone gives `(v, v, 0)`, NOT a symmetric-diagonal circulant, and rank `2` (unlike `CRY-1704` Class C which reaches rank `3` with distinct masses `(b, m₁, m₂)` via `a, b, v`).
