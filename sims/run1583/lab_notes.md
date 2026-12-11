# Lab Notes: `sims/run1583` (Pre-Registered Trial #11: Why `3D` Space Instead of `8D` or `1D` Inside `E_8 / E_9 / E_{10}`?)

**Date:** 2026-11-28
**Run folder:** `sims/run1583` (`run.py`, `results.json`, `lab_notes.md`)
**Biggest Open Debt (stated plainly):** The step from the One (`1`, `0`, whole ticks) to `E_8` (and `E_8 -> E_9 -> E_{10}`) is **NOT solid**; it is the biggest open debt of the entire project. Everything tested here starts from the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/wires.py`, `tower/standard_model.py`, `tower/days.py`).
**Strict Rules:** Clean crystal only (zero old-map support). Zero comparisons with measured physical values. Zero long dashes (no U+2014 or U+2013 anywhere). Every physics naming is marked **shape, not a result**.

---

## 1. Searched First (`registry.py find` and `seen.py`, twice with different word sets)

Commands run with system `python3` before writing code or predictions:
1. `python3 scripts/registry.py find "3D" "8D" "three directions" "A3" "Huygens"` and `python3 scripts/seen.py three directions space huygens orbit kasner`:
   - Found `CRY-283` (`run 1503`, `three-directions-probe.md`): proved no unforced external `3D` space exists across `E_8..E_{13}`, while `blind(5) = A_3` (`12` no-charge copy-carriers) is identically the `3` neutral room wires of the unique matter-sign frame `(0,1,0,0,1,0,0,0)`.
   - Found `CRY-332` (`run 1543`), `CRY-362` (`run 1556`), `CRY-376` (`run 1569`), `CRY-382` (`run 1575`), `CRY-386` (`run 1578`): `Q(E_8)`'s `240` pure translations give an exact isotropic `8D` light cone (`1/r^6`, `1/r^7`), whereas `E_6 x A_3` (`32D`) gives `16` isolated `3D` Dirac cones and `1/r`, `1/r^2` ONLY once the `A_3` restriction is explicitly put in.
2. `python3 scripts/registry.py find "why three" "D5" "E6" "Kasner"` and `python3 scripts/seen.py --all why three directions space`:
   - Found `CRY-130` (open Place-6 summit "why three directions and one time", referencing old-map `BOT-302` which we do NOT use as support), `CRY-195`, `CRY-218`, and `CRY-369`/`run 1579` (Trial #7 Kasner exponents of `v_Lehmer`).
   - Returned `0` clean-crystal records on `W(E_8)` Schur obstruction on `Q(E_8)`, `Cl(8)` `3+5` splitting vs `D_5 x A_3`, empirical `E_{10}` Kasner `(n_+, n_-)` distribution across `1,000` epochs, or Huygens / Ehrenfest stability comparison across `d = 1..8`.

---

## 2. What Is Put In (Explicit Put-In Ledger)

1. **Open Debt #1 (global):** `E_8`, Bourbaki node order `1..8`, closing node `9` (`E_9`), web node `10` (`E_{10}`), and chain extensions `E_{13}, E_{18}, E_{25}, E_{38}` (`tower/e8.py`, `tower/stack.py`, `wires.py`).
2. **Task 1 (Symmetry obstruction):** Pure representation theory of `W(E_8)`, `W(E_9)`, `W(E_{10})` on `Q^8, Q^9, Q^{10}` and on `E_8` root subsystems (`A_2`, `D_2`, `A_3`, `D_5 x A_3`, frames). Zero extra dynamical inputs.
3. **Mechanism A (`D_5` / `E_6` / `P_F` / `HML` & `Cl(8)`):** Uses clean-crystal charges (`tower/charges.py`, put-in reading), `16D` `Weil16` Basis B generators `hatT_0..hatT_8` (`sims/run1512`, `sims/run1519`, `sims/run1578`), and `32D` `E_{10}` spinors (`sims/run1556`). Tests whether `Cl(8)` splits `3 + 5` aligned with `D_5 x A_3`.
4. **Mechanism B (`E_{10}` BKL / Kasner):** Uses Trial #7's exact DeWitt metric dictionary `Phi` (`G_{AB} = delta_{AB} - 1`, `shape, not a result`) and `H^9` `K_{10}` chamber billiard (`sims/run1579`) across `5` independent random initial tangents (`1,000` `s_1` epochs total) plus `240` minimal `L=1, f=1` null `E_8` lifts.
5. **Mechanism C (`E_{13}`..`E_{38}` turning pockets):** Uses bipartite `T_N = G_N o F_N` (`N = 9, 13, 18, 25, 38`) and the `4` standard-model copy labels (`tower/standard_model.py`, put-in reading).
6. **Mechanism D (`d = 1..8` Wave & Bound-Orbit Stability):** **EXPLICITLY PUT IN:** Testing continuum and clean-crystal lattice wave equations (`u_{tt} = Delta_L u` on `A_1, A_2, A_3, D_4, A_5, E_6, E_7, E_8` and radial Hankel wave propagation) for Huygens interior wake, and coupling the crystal's own static Green function `G_d(r) ~ 1/r^{d-2}` into a central potential `V_d(r) = -g G_d(r)` (`shape, not a result`) for circular orbit stability (`Ehrenfest` test).
7. **Mechanism E (`EdgeAxes` spectrum):** Uses the `8` orthogonal `EdgeAxes` shifts `u_0..u_7` from `EdgeAxes.lean` (`sims/run1578`).

---

## 3. Pre-Registered Numbered Predictions (Written Before Running `run.py`)

- **P1 (Task 1 Symmetry Obstruction):**
  - `dim_Q Comm_{M_8(Q)}(W(E_8)) == 1` (`Q * I_8`, proving `8D` irreducibility over `Q, R, C`); `dim_Q Comm_{M_{10}(Q)}(W(E_{10})) == 1`; `dim_Q Comm_{M_9(Q)}(S_0..S_8) == 1` (with `1D` invariant line `R * DELTA` having NO `8D` invariant complement).
  - `W(E_8)` acts transitively on all `240` roots, all `135` wire frames, all `1,120` `A_2` planes, all `3,780` `D_2` pairs, AND all `A_3` sub-root systems inside `E_8` in a single orbit of size **`7,560`** (`D_5 x A_3` splittings also `7,560`).
  - `W(E_9)` acts transitively on `Q(E_8)` (reaching shells `h = 0..4` cleanly via pure translations `t_r in W(E_9)`).

- **P2 (Mechanism A: Storey Complements & `16D` `Cl(8)` `3 + 5` Test):**
  - Inside `E_8`, the regular `E_k` orthogonal complement chain is `A_1^perp = E_7 (126)`, `A_2^perp = E_6 (72)`, `A_3^perp = D_5 (40)`, `A_4^perp = A_4 (20)`, `D_5^perp = A_3 (12)`, `E_6^perp = A_2 (6)`, `E_7^perp = A_1 (2)`, while Bourbaki `storey(1..7)` gives `blind(2) = D_6 (60)` and `blind(3) = A_5 (30)` at `n = 2, 3`, and `blind(5) = A_3` at `n = 5`.
  - Inside `E_{10}`, `D_5^perp` (`nodes 1..5`) has exact signature `(4, 0, 1)` and `det = -4` (containing `A_4 = {7,8,9,10}`); `E_6^perp` (`nodes 1..6`) has exact signature `(3, 0, 1)` and `det = -3` (containing `3D` `A_3 = {8,9,10}`); `E_7^perp` has signature `(2, 0, 1)` and `det = -2` (containing `A_2 = {9,10}`); `E_8^perp` has signature `(1, 0, 1)` and `det = -1`.
  - Neither `F_8, G_8, T_8, D_9` (on `blind(5)`) nor `D_{10}` (on `{8,9,10}`) preserves the `A_3` subspace; `[H_{blind5}, U_{D9}] != 0` and `[H_{A3_{8910}}, U_{D10}] != 0`.
  - On `16D` (`<hatT_0..hatT_7>`), `Comm(D_5) = H x H` (`dim 8`, `(skew, sym) = (6, 2)`) contains NO nontrivial symmetric involution, and `PF16` lies in `Alg(blind(5))`, so **ZERO** `Cl(8)` bases with `Gamma_9 == PF16` can align `3 + 5` with `D_5 x A_3`. However, relaxing `Gamma_9 == PF16`, we predict a `3 + 5` `Cl(8)` basis DOES exist inside `M_{16}(R)` (and test whether one exists as exact monomials inside `<hatT_0..hatT_7>`) where `Gamma_3..Gamma_7` lie in `Comm(blind(5))`, `Gamma_0..Gamma_2` have `Cl_even(3)` in `Comm(D_5)`, and `PF16` itself grades the `3` spatial (`{PF16, Gamma_a} = 0`) vs `5` internal (`[PF16, Gamma_i] = 0`) generators!

- **P3 (Mechanism B: `E_{10}` BKL / Kasner `(n_+, n_-)` Distribution):**
  - Across `1,000` `s_1` billiard epochs (`5` seeds x `200` epochs), ALL bounces satisfy `sum p_A = 1` and `sum p_A^2 = 1` to `< 1e-11`.
  - `(n_+, n_-)` will show a **broad chaotic distribution** peaking near `(5, 5)`, `(6, 4)`, `(4, 6)` rather than collapsing onto `(3, 7)` or `(7, 3)` (`(3, 7)` + `(7, 3)` combined will be `< 25%` of epochs, NOT dominant!).
  - Across `240` `E_8` roots lifted to `(r, 1, 1)` (`M^2 = 0`), `(n_+, n_-)` will span multiple signatures, not uniquely `(3, 7)`.

- **P4 (Mechanism C: `E_{13}..E_{38}` Turning Pockets):**
  - Exact dimensions and signatures across `N = 9, 13, 18, 25, 38` are `(4, (4,0,0))`, `(4, (4,0,0))`, `(4, (4,0,0))`, `(6, (6,0,0))`, `(8, (8,0,0))` with **zero** `3D` pockets and **zero** `3D` real irreducible `T_N`-subspaces (all split strictly into `2D` rotation planes).
  - Only `E_{13}` (`4D`) and `E_{25}` (`6D`) exhibit `3 + 1` splits, and strictly on the `4` fermion copies, not spatial directions.

- **P5 (Mechanism D: Huygens Sharp Front + Bound-Orbit Stability Across `d = 1..8`):**
  - Clean-crystal radial Green functions on `A_3..E_8` (`d = 3..8`) match `p_s = d - 2` (`1.0, 2.0, 3.0, 4.0, 5.0, 6.0` within `+-0.05` on `r in [6, 20]`).
  - Huygens pulse test (`t = 12, 24`, continuum & lattice dispersion): odd dimensions `d = 3, 5, 7` will show strongly suppressed interior wake (`wake_ratio < 0.05` at `t = 24` in continuum, much smaller than even `d = 2, 4, 6, 8` and `d = 1`), and real-space discrete lattice evolution (`A_1, A_2, A_3, D_4`) will confirm `d = 3` (`A_3`) beats `d = 1, 2, 4` on interior wake suppression.
  - Ehrenfest circular-orbit stability: `V_eff''(r_0) = (4 - d) L^2 / r_0^4` holds identically (`+1, 0, -1, -2, -3, -4` at `r_0 = L = 1` for `d = 3..8`). Perturbed Verlet integration (`dr_0 = +-1e-3`): `d = 2` and `d = 3` remain bounded (`|r - r_0| < 0.01` over `50` orbital periods), `d = 4` collapses (`dr = -1e-3`) or escapes (`dr = +1e-3`) / drifts neutrally, and `d = 5, 6, 7, 8` ALL collapse to `r -> 0` for `dr = -1e-3` and escape for `dr = +1e-3` within `<= 5` orbital periods! Thus `d = 3` is the UNIQUE dimension `d >= 3` combining Huygens sharp fronts with stable Green-function bound orbits.

- **P6 (Mechanism E: `EdgeAxes` Alignment & Spectral Gaps):**
  - Exact `Fraction` check confirms `span(u_0..u_4) == span(D_5)` (`sum u_k^2 = 25`) and `span(u_5..u_7) == span(blind(5)) == A_3` (`sum u_k^2 = 5`).
  - However, `u_0^2 = 2 < u_5^2 = 3`, so the sorted `8` squared lengths `[1/2, 3/2, 2, 3, 9/2, 5, 6, 15/2]` have NO `3 + 5` spectral gap (largest ratio is `3.0` at `1+7`; largest additive gaps `1.5` at `4+4` and `7+1`), and `U_{edge}(k)` spreads ballistically in all `8D` with zero localization.

---

## 4. Results (Computed in `sims/run1583/run.py`, `61.024s`, `results.json`)

- **Task 1 (`No-Go` Symmetry Obstruction, `43.147s`, **computed** + **by hand**):**
  - `Comm_{M_8(Q)}(W(E_8)) = Q * I_8` (`dim_Q = 1`), `Comm_{M_{10}(Q)}(W(E_{10})) = Q * I_{10}` (`dim_Q = 1`), `Comm_{M_9(Q)}(S_0..S_8) = Q * I_9` (`dim_Q = 1`, dual invariant dim `= 0`, so `Q * DELTA` has no invariant complement).
  - `W(E_8)` acts transitively on `240` roots, `135` wire frames, `1,120` `A_2` planes, `3,780` `D_2` squares, **`7,560` `A_3` subsystems**, and **`7,560` `D_5 x A_3` splittings** (stabilizer order `92,160 = 2 * |W(D_5)| * |W(A_3)|`).
  - `W(E_9)` translations `t_r = s_9 o s_{THETA}` conjugated by `W(E_8)` reach all `240` roots in `1` step (`241` points around `0`), and `s_0..s_8` generate `21` points in `3` steps from `node(0)`.

- **Mechanism A (`Storeys, E_{10}, Charges, 16D Cl(8) & 32D`, `14.403s`, **computed** + **by hand**):**
  - Regular `E_k` chain complements in `E_8`: `A_1^perp = E_7 (126)`, `A_2^perp = E_6 (72)`, `A_3^perp = D_5 (40)`, `A_4^perp = A_4 (20)`, **`D_5^perp = A_3 (12)`**, `E_6^perp = A_2 (6)`, `E_7^perp = A_1 (2)`. Bourbaki `storey(1..7)` differs at `n = 2` (`A_1+A_1 -> D_6 (60)`) and `n = 3` (`A_1+A_2 -> A_5 (30)`), matching at `n = 1, 4, 5, 6, 7`.
  - In `E_{10}` (`C_{10}`, `det = -1`): `D_5^perp` (`rank 5, det -4, sig [4,1,0]`, contains `A_4`), **`E_6^perp` (`rank 4, det -3, sig [3,1,0]`, contains `3D` `A_3 = {8,9,10}`)**, `E_7^perp` (`rank 3, det -2, sig [2,1,0]`, contains `A_2`), `E_8^perp` (`rank 2, det -1, sig [1,1,0]`).
  - Charges on `blind(5)` (`12` roots): `colour_1, colour_3, weak_T3, hyper_A, electric` are identically `0`; `bl3` reaches `3`, and reading-B `hyper_B, electric_B` reach `5` (on `-THETA`).
  - Dynamical fate: `F_8` and `F_9` keep `12/12` of `blind(5)`, while `G_8, G_9, T_8, D_9` keep `6/12` (`node 6` breaks it; `D_9_lin` fixes `0/12`), and `0/6` positive `blind(5)` `hatT(r)` commute with `U_{D9}` (`max_comm = 2`). In `E_{10}`, `G_{10}` keeps `12/12` of `{8,9,10}`, `F_{10}` keeps `6/12` (`node 7` breaks it), `D_{10}` keeps `6/12`, `[E_6, A_3] = 0` in `32D`, and `[T_{A3}, M_{D10}]` has `max_comm = 16`.
  - `16D` `Cl(8)` inside `<hatT_0..hatT_7>` (`order 512`): `Comm(D_5)` has `dim = 8` (`skew = 6, sym = 2`), `Comm(blind(5))` has `dim = 32` (`skew = 20, sym = 12`), and `PF16 = +- hatT_6 hatT_8` lies inside `Alg(blind(5))`. Out of `270` non-scalar symmetric involutions, `2` (`+-PF16`) commute with `D_5`, `22` commute with `blind(5)`, and `128` anticommute with `PF16`. **`0` `3+5` `Cl(8)` bases exist with `Gamma_9 == PF16`**, whereas relaxing `Gamma_9 == PF16` produces **`64`** exact monomial `3+5` `Cl(8)` bases (`32` 5-cliques in `Comm(blind(5))`), ALL `64/64` having `Gamma_3..Gamma_7` strictly inside `<D_5>` (commuting with `blind(5)`), `Gamma_0..Gamma_2` bivectors inside `Comm(D_5)`, and **`PF16` grading `3` spatial (`{PF16, Gamma_{0..2}} = 0`) vs `5` internal (`[PF16, Gamma_{3..7}] = 0`)**! Sample basis: `cl3` words `[0,3,4,5], [0,3,1,5,7], [0,3,4,6,5]`; `cl5` words `[0,1], [0,0,0,3], [1,2], [1,2,0], [0,4,3]`; `gamma9` word `[0,3,4,5,6,7]`.

- **Mechanism B (`E_{10}` Kasner `(n_+, n_-)` Across `1,000` Epochs, `0.305s`, **computed**):**
  - `v_Lehmer` has `(6, 4)`. Across `1,000` `s_1` epochs (`5` seeds x `200`, `10,790` bounces, `max_sum_err = 4.44e-16`, `max_sq_err = 4.22e-14`):
    `(3, 7): 1 (0.1%)`, `(4, 6): 22 (2.2%)`, `(5, 5): 162 (16.2%)`, **`(6, 4): 461 (46.1%)`**, **`(7, 3): 308 (30.8%)`**, `(8, 2): 44 (4.4%)`, `(9, 1): 2 (0.2%)`.
    Mean `n_+ = 6.193`; `(3, 7) + (7, 3) = 30.90%` (`(3, 7)` 3-expanding is only `0.1%`!).
  - `240` null lifts `(r, 1, 1)` (`M^2 = 0`): `(1,0,z=9): 8`, `(2,1,z=7): 8`, `(3,1,z=6): 56`, `(4,6,z=0): 28`, `(5,5,z=0): 56`, `(7,3,z=0): 56`, `(8,2,z=0): 28`.

- **Mechanism C (`E_9..E_{38}` Turning Pockets, `0.205s`, **computed**):**
  - `E9_Phi5`: `dim=4`, `sig=[4,0,0]`, `zero=[5]`, `real_irreps=[2,2]`, copy split `2+2` (`21/20, 21/20, 19/20, 19/20`).
  - `E13_Phi8`: `dim=4`, `sig=[4,0,0]`, `zero=[6]`, `real_irreps=[2,2]`, copy split `3+1` (`5/7, 5/7, 5/7, 11/7`).
  - `E18_Phi12`: `dim=4`, `sig=[4,0,0]`, `zero=[7]`, `real_irreps=[2,2]`, copy split `2+1+1` (`41/104, 41/104, 51/104, 99/104`).
  - `E25_Phi18`: `dim=6`, `sig=[6,0,0]`, `zero=[8]`, `real_irreps=[2,2,2]`, copy split `3+1` (`211/438, 211/438, 211/438, 331/438`).
  - `E38_Phi30`: `dim=8`, `sig=[8,0,0]`, `zero=[9]`, `real_irreps=[2,2,2,2]`, copy split `2+1+1` (`679/1711, 679/1711, 716/1711, 514/1711`).

- **Mechanism D (`d = 1..8` Green, Huygens & Ehrenfest, `2.94s`, **computed**):**
  - Static crystal Green slopes (`r in [6, 20]`): `d=3..8` give `1.00000, 1.99957, 3.00000, 4.00002, 5.00009, 6.00005` (`d=1` linear, `d=2` log doubling `0.1103..0.1104` vs `ln(2)/(2 pi) = 0.110318`).
  - Huygens `continuum` (`sigma = 0.8, t = 24`, `wake/peak`): `d=1: 1.0000`, `d=2: 0.3334`, **`d=3: 1.01e-12`**, `d=4: 0.0410`, `d=5: 5.34e-11`, `d=6: 0.00693`, `d=7: 2.45e-9`, `d=8: 0.00161`.
  - Huygens `lattice` (`sigma = 0.8 < sqrt(2)` sub-bond, `t = 24`): `d=1..8` give `0.899, 0.592, 0.738, 1.063, 2.508, 8.558, 13.130, 19.745` (high-`k` UV slow modes dominate in high `d`).
  - Huygens `lattice` (`sigma = 1.8 > sqrt(2)` bond-resolved, `t = 24`): `d=1: 0.9384`, `d=2: 0.4854`, **`d=3: 0.0390`** (**global minimum!**), `d=4: 0.1817`, `d=5: 0.0713`, `d=6: 0.0831`, `d=7: 0.0904`, `d=8: 0.0595`.
  - Real-space discrete root lattice (`t = 10, sigma = 1.0`): `d=1 (A_1): 1.2338`, `d=2 (A_2): 0.5379`, **`d=3 (A_3): 0.4047`**.
  - Ehrenfest stability (`d = 2..8`, `31.8` orbits): `V_eff''(1) = +2, +1, 0, -1, -2, -3, -4`. `d = 2, 3` stay `BOUND` on all `6` kicks (`dr, vr, dL = +-1e-3`). `d = 5, 6, 7, 8` ALL `COLLAPSE_TO_0` on `-` kicks (`<= 1.02` orbits; `0.487` in `8D`) and `ESCAPE_TO_INF` on `+` kicks (`<= 6.58` orbits; `4.345` in `8D`). `d = 4` is stationary (`0.999, 1.001`) under `dr`, drifts linearly (`0.80, 1.20`) under `vr`, collapses in `3.556` orbits under `dL = -1e-3`, and grows monotonically to `r = 9.002` at `31.8` orbits under `dL = +1e-3`.

- **Mechanism E (`EdgeAxes`, `0.009s`, **computed**):**
  - Exact `Fraction` check: `span(u_0..u_4) == D_5` (`sum = 25`), `span(u_5..u_7) == blind(5) == A_3` (`sum = 5`). Sorted `u_k^2`: `[1/2 (A_3), 3/2 (A_3), 2 (D_5), 3 (A_3), 9/2 (D_5), 5 (D_5), 6 (D_5), 15/2 (D_5)]` (interleaved since `u_0^2 = 2 < u_5^2 = 3`, NO `3+5` spectral gap).

---

## 5. Failed Predictions, Slips, and Limits (Reported Plainly)

1. **Failed prediction P3 (Kasner `(3,7)+(7,3)` fraction and peak):** Predicted `< 25%` combined and peak near `(5,5), (6,4), (4,6)`. Actual `1,000`-epoch distribution peaked at **`(6, 4)` (`46.1%`)** and **`(7, 3)` (`30.8%`)**, giving `(3, 7) + (7, 3) = 30.90%` (`> 25%`), while `3`-expanding `(3, 7)` occurred only `1/1000` (`0.1%`).
2. **Partial fail on P5 (sub-bond `sigma = 0.8` lattice Huygens & `d = 4` `31.8`-orbit cutoff):**
   - For sub-bond width `sigma = 0.8 < sqrt(2)`, crystal lattice dispersion causes severe high-`k` slow-mode wakes in `d = 3..8` (`0.738..19.75`), rather than suppressing `d = 3, 5, 7` below `d = 2, 4, 6, 8`; only continuum dispersion (`10^{-12}, 10^{-11}, 10^{-9}`) and bond-resolved lattice wavepackets (`sigma = 1.8`, where `d = 3` hits global minimum `0.0390`) show clean Huygens suppression.
   - For `d = 4` (`V_eff'' = 0`), `dr_0 = +-1e-3` stays neutrally stationary (`0.999, 1.001`) at exact `L = 1, vr = 0`, `vr_0 = +-1e-3` reaches `0.80` / `1.20` (doesn't hit `0.05`/`20.0` in `31.8` orbits), and `dL = +1e-3` reaches `r = 9.002` (doesn't hit `20.0` in `31.8` orbits), while `dL = -1e-3` collapses in `3.556` orbits.
3. **Slips caught and fixed during development:**
   - First draft used `comm['sym_dim_Q']` instead of `run1556`'s key `'sym_subspace_dim_Q'`, and treated `invert_matrix_exact(...)` / `exact_sylvester_inertia(...)` as returning raw matrix/tuple instead of `(inv, det)` / dict; all fixed cleanly and re-run end-to-end.
   - Initial `Ehrenfest` test only perturbed `dr_0` with `vr = 0`, hiding `d = 4`'s `vr` and `dL` instability; expanded to all `6` perturbations `(dr_0, vr_0, dL = +-1e-3)`.
4. **Limits:**
   - Pure Python 3.9 stdlib; one round, not yet read by a hostile reader; no Lean proof for the new results (`Cl(8)` `3+5` search, `7,560` `A_3` orbit check, Kasner `1,000`-epoch survey, Huygens/Ehrenfest tests).
   - Huygens tests in `d = 4..8` use exact spherical-average radial Hankel integrals rather than full `N^d` real-space grids (cross-checked directly in real space on `A_1, A_2, A_3` for `d = 1, 2, 3`; pre-registered real-space `D_4` at `d = 4` was omitted in `run.py` due to `O(N^4)` pure-Python lattice size, logged in Hostile Read W).
   - Open Debt #1 (`One -> E_8`) remains open, and zero comparisons with measured physical values are made anywhere.
