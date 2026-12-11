# Run 1610 Lab Notes: Deep Put-In Reduction Checks (`CRY-465`, `CRY-421`, `CRY-478`) and `CRY-130` (`E_{12}` vs `E_n` Selection)

## Searched First
1. `.venv/bin/python scripts/registry.py find put-in` and `.venv/bin/python scripts/seen.py put-in` -> returned `220` matching records in registry (`60` `status: "put-in"` in `registry/results/crystal.jsonl`, `CRY-026..499`) and matches across `MAP.md`, `notes/`, and `sims/`.
2. `.venv/bin/python scripts/registry.py find CRY-130` and `.venv/bin/python scripts/seen.py E_12` -> returned `8` registry records including `CRY-130` (`open`, kept open per Hostile Green-Box Audit DI `notes/storeys/second-read-green-boxes-di.md`) and `CRY-473..475` (Gem #10), `CRY-494..496` (Gem #19), plus `E12ParityAndS1WaveBridge.lean`, `sims/run1504`, `1550`, `1565`, `1599`.

## What Is Put In
- Bourbaki `E_8` Cartan matrix and root closure from `tower/e8.py` (`CRY-026`) and `E_n` (`n = 1..16`) Cartan extension (`CRY-418`) where node `9` attaches to node `8` and node `k` (`k >= 10`) attaches to node `k - 1`.
- Standard-Model node labels from `tower/charges.py` (`CRY-027`).
- Continuum/algebraic selection probes for `E_n` (`n >= 10`): `d = n - 9` (`A_{n-9}`), `D = d + 1`, `gravitonDOF(D) = D(D-3)/2`, single-power Huygens residual `(d-1)(d-3)/4`, odd-`D` Clifford chirality obstruction, `1/r^{d-2}` Kepler stability, and `E_1` quaternionic `SU(2)` (`dim im(H) = 3`) vs `Spin(d)` / `SL(2, C)`.

## Predictions (Before Running)
1. **`CRY-465` (`M_R_w0CP` from `E_{10}` `(126bar, 10)` real roots):**
   Inside `E_{10}` (`n = 10`), there are `6` real roots (`nrm_10 = 2`) with `v[9] = 1`, `v[8] = 4`, and `d5Labels10 = [0, 0, 0, 0, 2]`: `3` diagonal (`a3FamLabels10 = [2,0,0], [-2,2,0], [0,-2,2]`) and `3` off-diagonal (`[0,1,0], [1,-1,1], [-1,0,1]`). Symmetric `3 x 3` Majorana matrices built from these roots with `w_0 * CP`-symmetric complex weights satisfy `P_w0 M_R^T P_w0 = M_R^*` and `det != 0`.
2. **`CRY-421` (`invDelta9`, `s_9 = -1`, `l = 3` offsets):**
   - `cartanE 9` has rank `8` and unique null vector `delta_9 = (2, 3, 4, 6, 5, 4, 3, 2, 1)` up to scalar.
   - Only `2` `Z_2` twists of `E_{12}` preserve `E_8`, give `SO(1, 3)` on `A_3`, and fix `A_2 = {11, 12}`: `twist12_delta9` (`s_9 = +1`) and `twist12_ghostfree` (`s_9 = -1`), differing solely by `(-1)^{v_8}` (`l`-parity), which is an exact `E_{12}` grading automorphism.
   - `[3,0,0], [1,1,0], [0,0,1]` appear as `A_3^{space}` weights of `l = 3` real roots.
3. **`CRY-478` (`kappaRN = fRN'(r_+)/2`):**
   Exact `Fraction` evaluation on rational `(G, M, Q)` triples with rational `r_+` yields `kappaRN == fRN'(r_+)/2` identically.
4. **`CRY-130` (`E_{12}` vs `E_n` for `n = 8..16`):**
   - `det(C_n) = 9 - n` for `n = 1..16`, with signature `(n, 0, 0)` (`n <= 8`), `(8, 0, 1)` (`n = 9`), `(n - 1, 1, 0)` (`n >= 10`).
   - `dim SO(d) = 3 = dim im(H)` (`Spin(d) ~= SU(2)`) and `dim_R SO(1, d) = 6 = dim_R SL(2, C)` hold iff `n = 12` (`d = 3`) among `n >= 10`.
   - Combining Lorentzian `n >= 10` + `gravitonDOF > 0` (`n >= 12`) + `Huygens = 0` or `Kepler stable orbit` selects `n = 12` uniquely, while pure Cartan/Weyl algebra of `E_n` has no dynamical stopping rule at `n = 12`.

## Results (After Running `python3 sims/run1610/run.py`, saved to `sims/run1610/results.json`)
1. **Check 1 (`CRY-465`):**
   - In `E_8`, there are `4` `nu^c` roots (`d5Labels = [0, 0, 0, 0, 1]`, one per copy `copy1..4`).
   - Summing `r_i + r_j + v_8 * delta_8 + (v_8, 1)` in `E_{10}` (`n = 10`) produced **`4` diagonal `E_{10}` real roots** at `v_8 = 4` (`q_8 = 8`, `frame = 3`, `a3Fam = [2,0,0], [-2,2,0], [0,-2,2], [0,0,-2]`), and an inline follow-up check across `v_8 = 1..6` produced **`6` off-diagonal `E_{10}` real roots** at `v_8 = 3` (`q_8 = 6`, `frame = 2`)! Restricting to `copy1..3` gives **exact `3` diagonal (`v_8 = 4`) + `3` off-diagonal (`v_8 = 3`) = `6` `E_{10}` `(126bar, 10)` real roots**, all verified to descend to `alpha_{10}` (`node 9` in 0-indexed `Fin 10`) with `nrm_10 = 2`.
   - Under `P_w0 = !![0,0,1; 0,-1,0; 1,0,0]`, any symmetric `3 x 3` complex matrix built from those `6` channels with `f = a^*`, `e = -b^*`, `c, d in R` obeys `P_w0 M^T P_w0 = M^*` to `0.0` error and has `det != 0` (e.g. `det = -4 + 0i`).
2. **Check 2 (`CRY-421`):**
   - `rank(cartanE 9) = 8`, unique null vector `delta_9 = [2, 3, 4, 6, 5, 4, 3, 2, 1]` up to scale.
   - Exact `16`-twist census on `A_3`: `8 SO(1,3)`, `6 SO(2,2)`, `2 SO(4)`; only `2` `SO(1,3)` twists fix `A_2 = {11, 12}` (`s_9 = +1` and `s_9 = -1`).
   - **Surprise stronger than predicted:** Enumerating ALL dominant `A_3^{space}` Dynkin weights `[l_1, l_2, l_3]` (`l_i >= 0`) at `l = 3` (`v_8 = 3`, `v_9, v_{10}, v_{11} >= 0`) yields **ONLY `3` solutions in all of `E_{12}`**:
     - `(v_9, v_{10}, v_{11}) = (0, 0, 0)` -> `[3, 0, 0]`, `q_tail = 0`, `q_{E8} = 2` (adjoint `248` of `E_8`);
     - `(v_9, v_{10}, v_{11}) = (1, 0, 0)` -> `[1, 1, 0]`, `q_tail = -4`, `q_{E8} = 6` (matches `v_l3_30380_20`, `126_6`, `126bar_6`);
     - `(v_9, v_{10}, v_{11}) = (2, 1, 0)` -> `[0, 0, 1]`, `q_tail = -6`, `q_{E8} = 8` (matches `v_l3_147250_4bar`, `126_10`, `126bar_10bar`).
3. **Check 3 (`CRY-478` `kappaRN`):**
   - Exact `Fraction` equality `kappaRN == fRN'(r_+)/2` verified across all `4` rational `(G, M, Q)` test cases (`4/81`, `2/81`, `12/625`, `1/96`).
4. **Check 4 (`CRY-130` `E_1..E_{16}`):**
   - `det(C_n) = 9 - n` exact for all `n = 1..16`; signature `(n,0,0)` for `n <= 8`, `(8,0,1)` for `n = 9`, `(n-1,1,0)` for all `n = 10..16`.
   - `E_8^perp = A_{n-9}` (`det = n - 8`, signature `(n - 9, 0, 0)`) for all `n = 10..16`.
   - `Spin(d) ~= SU(2)` (`dim SO(d) = 3`) and `Spin(1,d) ~= SL(2, C)` (`dim SO(1,d) = 6`) select **`n = 12` (`E_{12}`, `d = 3`) uniquely** among all `n >= 10`.
   - `gravitonDOF > 0` (`n >= 12`) + `Huygens = 0` (`n in {10, 12}`) or `Kepler stable orbit` (`n = 12`) also select **`n = 12` (`E_{12}`)** uniquely.

## Failed Predictions & Slips
1. **Failed part of Prediction 1 (`CRY-465`):** Predicted all `6` `(126bar, 10)` real roots on `copy1..3` have `v[8] = 4` (`frame = 3`). Actual result: only the `3` diagonal roots `(i, i)` have `v[8] = 4` (`q_8 = 8`, `frame = 3`); the `3` off-diagonal roots `(i, j)` (`i < j`) have `q_8 = 6`, so `nrm_{10} = 2` forces `v[8] = 3` (`frame = 2`), not `v[8] = 4`. (Plus `copy4` adds `1` diagonal and `3` off-diagonal roots for `10` total in `Sym^2(C^4)`.)
2. **Slip in `run.py` Check 3 (first run):** Wrote `(2, 5, 4, 8)` expecting `4*25 - 2*16 = 64`, which is `68`; fixed to `(1, 10, 6, 8)` and `(18, 1, 4, 6)` before re-running cleanly with exit code `0`.
3. **Clarification in Check 2 (`CRY-421` `l = 3` weights):** In `E12ParityAndS1WaveBridge.lean` §5, the `6` Lean witnesses sit at `[1, 1, 0]` (`(1, 0, 0)`, `30380`, `q_{E8} = 6`) and `[0, 0, 1]` (`(2, 1, 0)`, `147250`, `q_{E8} = 8`), while the third and only remaining dominant `A_3^{space}` weight `[3, 0, 0]` sits at `(0, 0, 0)` (`q_{E8} = 2`, `E_8` `248`). Together these three exhaust all dominant `A_3^{space}` weights in `E_{12}` at `l = 3`.

## Limits
- `E_n` table covers `n = 1..16` explicitly; for `n >= 17`, `d(d-1)/2 > 3` and `gravitonDOF > 0` with `huygens_coeff > 0` hold monotonically.
- Algebraic uniqueness of `E_{12}` (`Spin(d) ~= SU(2)` from `E_1`) does NOT supply a dynamical potential or Coxeter-billiard stopping rule forcing the tower to terminate at `n = 12`.
