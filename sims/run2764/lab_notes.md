# Run 2764: The electron's one loop — why 8.46 and not Schwinger's 1?

Question: What in the package's modem read-out (`physics.observer.particles.anomalous_moment`) makes the one-loop coefficient `(2/3)(11 phi - 7) sqrt(3 - phi) = 8.4628` where Schwinger has `1`, and does any choice read the way QED reads it give `1` exactly (and if so, is it forced by the structure or only possible)?

## Searched first

Two registry searches with different word sets (`scripts/registry.py find`), plus `scripts/seen.py`:
1. `scripts/registry.py find anomalous moment schwinger loop` -> 33 records, led by `CRY-NEW-554` (run 2763: gravity's full turn on the electron's line moves only the coupling, blocked first by `8.4628`), `CRY-NEW-412` (run 2592: the modem's read-out gives `a_2 = (1/(2 pi))(2/3)(11 phi - 7) sqrt(3 - phi)`), `CRY-NEW-411` (run 2591: discrete day `8/5`), `CRY-NEW-341` (run 2467: Lamb shift), `CRY-666` (run 1684: walk's Schwinger pair creation, different).
2. `scripts/registry.py find modem insertion photon weights ward` -> 8 records (`CRY-NEW-551`, `CRY-NEW-532`, `CRY-2027`, `CRY-1806`, etc.); nothing decomposes `8.4628` into photon-corner, turn-normalization, and read-out factors.
3. `scripts/seen.py anomalous moment schwinger` -> `sims/run2591/lab_notes.md`, `sims/run2592/lab_notes.md`, `sims/run2763/lab_notes.md`, `sims/run2745/lab_notes.md`.
4. Read records `CRY-NEW-291`, `341`, `411`, `412`, `540`, `550`, `554` and `CRY-081`, `082`, `296`, `302`, `448`, `587`, `647`, `666`; read whole `anomalous_moment.py`, `test_anomalous_moment.py`, `feynman.py`, `observer/light/__init__.py`, `kernel.py`, `exchange.py`, `coupling.py`, `angular_momentum.py`, `walk_spin.py`, `screen/__init__.py`, `screen/photon.py`.

## Tested

Target: `physics.tests.observer.particles.test_anomalous_moment::test_target_the_one_loop_coefficient_is_schwingers` (`@expected_failure`: Schwinger 1948, `a_e = alpha / (2 pi)` at one loop).
New decomposition and guard tests written in `test_anomalous_moment.py` BEFORE implementing the decomposition functions in `anomalous_moment.py`, run to observe exact RED failures first, then turned green.

## Predictions (before computing)

Formed from reading the code and exact algebra before running any new decomposition computation:

1. **Photon's 12 roots vs Cartan weights (`photon_corners` vs `photon_weights`) and corner separations**:
   - On all five `e` roots (`-chi_0 .. -chi_4`), `<e, +-u2> = 0` and every 1-corner intermediate root `chi_j - chi_i` (`j != i`) lies in `A_4 = V_5` with `<chi_j - chi_i, +-u2> = 0`. Therefore the `+-u2` corners contribute **0** identically on `e` at one loop; the entire `8.4628` comes from the 10 `+-chi_i` roots alone. On `L(-1)`, `<L, u2> = -1`, so `+-u2` contributes nonzero there.
   - Because all 10 `+-chi_i` carry the same Cartan weight magnitude `1/12` in `photon_weights()` (`+-1/12` on `+-chi_i`, `+-1/4` on `+-u2`; or `+-1/6, +-1/2` unhalved), weighting the corners by `w_b` multiplies `e`'s 1-loop amplitude by `-1/144` (signed `+-w`: one `+chi` at `+1/12` and one `-chi` at `-1/12`) or `+1/144` (magnitude `|w_b|`); normalizing by `|h_Q|^2 = 4/3` or `sum w_b^2 = 7/36` gives `-1/192` (`+1/192`) or `-1/28` (`+1/28`). None of these rational rescalings removes the irrational algebraic factor `(11 phi - 7) sqrt(3 - phi)` (whose algebraic norm over `Q` contains the prime `149`, and `N(sqrt(3 - phi)) = 5`), so none yields `1`.
   - The intermediate roots `chi_j - chi_i` on `e` split into two 5-root `w`-orbits in `V_5`: nearest-neighbour chronon differences (`d = +-1 mod 5`, `chi_{i+-1} - chi_i`) and next-nearest-neighbour differences (`d = +-2 mod 5`, `chi_{i+-2} - chi_i`). Both orbits will contribute nonzero `Q(zeta_60)` terms (with `j' - j` Fourier separations `+-6` and `+-12` generating `sqrt(3 - phi)` and `phi`), summing to `(2/3)(11 phi - 7) sqrt(3 - phi)`.

2. **The turn (`theta_turn` vs `turn`), tree normalization, and Ward's identity**:
   - On `e`, every reachable root at 1 loop has `<r, u2> = 0`, so `Q(w r) = Q(r)` everywhere along the 1-loop walk (`Q` commutes with `S` on the reachable subspace). Hence `yQ[2] = 0` identically on `e` (whereas on `L(-1)`, `yQ[2] != 0` because `w u2 = -u2` flips `T3`).
   - Because `steady_part(theta_turn) = (-1/10) steady_part(charge)` on all 240 roots, `sJ[0] = (-1/10) sQ[0]` (`+3` vs `-30` at `N = 30`). Dividing `yJ[2]` by `sJ[0]` therefore scales `y` by `-10` relative to `yJ[2] / sQ[0]`; normalizing `yJ[2]` by `-sQ[0]` instead gives `(1/15)(11 phi - 7) sqrt(3 - phi)` (magnitude `0.84628` in units of `1/(2 pi)`), which is close to `1` numerically (`0.846` vs `1`) but still not `1` algebraically.
   - Splitting `A_X^(2)` by corner partition `(k1, k2)` into external-leg `(2, 0) + (0, 2)` vs vertex `(1, 1)`: on `e`, `A_Q^(2)/A_Q^(0)` does NOT equal the return ratio `R^(2)/R^(0)` (since `Q = 0` on the intermediate `chi_j - chi_i` roots, `A_Q^(2)` drops the ticks spent inside the loop, so `A_Q^(2)/A_Q^(0) = R^(2)/R^(0) - <loop_len>/N`); and `yJ[2]` receives nonzero contributions from BOTH the vertex `(1, 1)` (where `theta_turn` sits inside the `V_5` loop) and the external legs `(2, 0) + (0, 2)` (because `theta_turn` varies along `e`'s 5-tick orbit, and a loop of length not divisible by 5 leaves an incomplete external period).

3. **The modem read-out (`insertion_modem`)**:
   - Placing `X_bar` after `S` (`X_bar S`) instead of before `S` (`S X_bar`) conjugates the phase integral `(e^{i phi} - 1)/(i phi)` -> `(1 - e^{-i phi})/(i phi)`; since `y` on `e` is real, `X_bar S` gives the exact same `y = (2/3)(11 phi - 7) sqrt(3 - phi) / 30`.
   - Symmetric tick-centered placement `u in [-1/2, 1/2]` (`2 sin(pi m / 30) / m`) gives a different real element of `Q(zeta_60)` (still in `Q(phi) sqrt(3 - phi)`), not `1`.
   - Integrating `S^{-u} X S^u` over the line's return period (`p = 5` on `e`) or over the full day (`DAY = 30`) instead of `1` tick kills all turning modes (`y = 0`), collapsing `a_2` back to `r = 0`.

4. **Coupling normalization (`coupling_readings`)**:
   - Only the Gaussian reading `g_c^2 = alpha` keeps `1/(2 pi)`; `walk kernel` (`pi alpha`) and `heaviside-lorentz` (`4 pi alpha`) multiply `8.4628` by `pi` and `4 pi`, moving further from `1`.
   - **Overall prediction**: NO choice in items 1-4 gives `1` exactly on `e`, because the algebraic factor `(11 phi - 7) sqrt(3 - phi)` (norm containing `149` and `5`) is generated inside the `V_5` chronon loop by `theta_turn` and the 1-tick integral, and none of the candidate weights, tree normalizations, read-out placements, or coupling conventions cancels `(11 phi - 7) sqrt(3 - phi)` to `1`. Therefore `@expected_failure` on `test_target_the_one_loop_coefficient_is_schwingers` will STAY, with `_one_loop_reason()` sharpened to name the exact factors.

## Results

All exact in `Q(zeta_60)` / `Fraction` arithmetic in `physics.observer.particles.anomalous_moment` (below the run-2764 line); five new guard tests in `physics/tests/observer/particles/test_anomalous_moment.py` seen RED (`AttributeError` on all five new functions, 21 ok / 5 FAIL / 5 xfail), then all 26 ok / 5 xfail after implementation.

1. **Photon's 12 roots vs Cartan weights (`one_loop_photon_split`, `one_loop_by_corner_separation`)**:
   - On `e0` (`N = 30`): `ten_chi == unit_12` (`r = 0`, `30 * y = (2/3)(11 phi - 7) sqrt(3 - phi) = 8.462833`) and `two_u2 == (0, 0)`. Prediction **HELD**.
   - On `L0` (`N = 10`): `ten_chi == unit_12` (`1.9415 - 0.2709 i`) and `two_u2 == (0, 0)` too (`returns = [1, 0, 5]`, `sJ = [1/2, 0, 5/2]`, `sQ = [-5, 0, -25]`, `yJ2 = yQ2 = 0`, because `L0 + u2 = nu_L` lies on `L0`'s own tick orbit!). `cartan_signed` (`+-1/12, +-1/4`) breaks the order-`g_c` turning cancellation (`yJ[1] != 0, yQ[1] != 0`), returning `None`. Prediction that `two_u2` is nonzero on `L0` **FAILED**.
   - Cartan weights on `e0`: `cartan_signed = (-1/144) * y0` (`-0.05877`), `cartan_magnitude = (1/144) * y0` (`0.05877`), `cartan_unhalved_magnitude = (1/36) * y0` (`0.23508`), `cartan_over_hQ2 = (1/192) * y0` (`0.04408`, with `|h_Q|^2 = 4/3`), `cartan_over_sum_w2 = (1/28) * y0` (`0.30224`, with `sum w_b^2 = 7/36`). None equals `1`. Prediction **HELD**.
   - Corner separation in `A_4 = V_5` on `e0`: `step_1` (`d = +-1 mod 5`) and `step_2` (`d = +-2 mod 5`) are equal (`step_1 == step_2 == y0 / 2`, `4.231417` each). Prediction **HELD**.

2. **Turn normalization & Ward's identity (`one_loop_turn_and_ward_split`)**:
   - On `e0` (`N = 30`): `sQ0 = -30`, `sJ0 = +3`, `tree_ratio = -1/10`, `sQ2 = -1632`, `sJ2 = 816/5`, `r = 0`, `return_ratio = R^(2)/R^(0) = 60` (against `sQ2/sQ0 = 272/5 = 54.4`: intermediate neutral ring roots `chi_j - chi_i` have `Q = 0`, dropping ticks from `A_Q^(2)`). `yQ2 = 0`. Predictions **HELD**.
   - On `L0` (`N = 10`): `Q` alternates `-1, 0, -1, 0, ...` along `L0`'s orbit, yet `yQ2 = 0` identically (`sQ2/sQ0 = 53/5` vs `return_ratio = 20`). Prediction that `yQ2 != 0` on `L0` **FAILED**.
   - `yJ2` decomposition on `e0` in `Q(phi, sqrt(3 - phi))` (`30 * ...`):
     - `30 * yJ2 = (-14 + 22 phi) sqrt(3 - phi) = 2 (11 phi - 7) sqrt(3 - phi) = 25.388500`
     - `30 * yJ_external = (7/2 - 11/2 phi) sqrt(3 - phi) = (-1/4) (30 * yJ2) = -6.347125`
     - `30 * yJ_vertex = (-35/2 + 55/2 phi) sqrt(3 - phi) = (+5/4) (30 * yJ2) = +31.735625`
     - `30 * yJ_over_sJ0 = (-14/3 + 22/3 phi) sqrt(3 - phi) = (2/3)(11 phi - 7) sqrt(3 - phi) = 8.462833`
     - `30 * yJ_over_neg_sQ0 = (-7/15 + 11/15 phi) sqrt(3 - phi) = (1/15)(11 phi - 7) sqrt(3 - phi) = 0.846283` (factor `-10` removed!).
     Predictions **HELD**.

3. **Modem read-out variants (`one_loop_modem_variants`)**:
   - `before_tick` (`S X_bar`, `u in [0, 1]`): `30 * y = (2/3)(11 phi - 7) sqrt(3 - phi) = +8.462833`.
   - `after_tick` (`X_bar S`, `u in [0, 1]` after `S`): `30 * y = (-4/3 - 6 phi) sqrt(3 - phi) = -(2/3)(9 phi + 2) sqrt(3 - phi) = -12.980106`. Differs from `before_tick` because of the corner `(1 + M)` on the insertion's own tick. Prediction that `after_tick == before_tick` **FAILED**.
   - `symmetric_tick` (`u in [-1/2, 1/2]`): `30 * y = (-52/15 + 34/5 phi) sqrt(3 - phi) = (2/15)(51 phi - 26) sqrt(3 - phi) = +8.859058`. Prediction **HELD**.
   - `period_average` (`u in [0, 5]`) and `day_average` (`u in [0, 30]`): `r = 0, y = 0`. Prediction **HELD**.

4. **Coupling readings & overall conclusion (`one_loop_candidate_coefficients`)**:
   - `walk kernel` (`pi alpha`): `26.586775/(2 pi)`; `heaviside-lorentz` (`4 pi alpha`): `106.347099/(2 pi)`.
   - **No candidate choice gives `1`**: `8.4628` is the product of `-10` from the tree normalization `sJ[0] = (-1/10) sQ[0]` (because `steady_part(theta_turn) = -1/10 steady_part(charge)`) and the irrational `V_5` chronon-loop factor `(11 phi - 7) sqrt(3 - phi)/15 = 0.846283` (norm containing prime `149` and `5`). `@expected_failure` on `test_target_the_one_loop_coefficient_is_schwingers` stays, with `_one_loop_reason()` sharpened to name both exact factors.

## Slips and limits

- Three initial predictions failed (documented above without rewriting): `two_u2` vanishes on `L0` as well as `e0`; `yQ2` vanishes on `L0` as well as `e0`; and `after_tick` (`X_bar S`) differs from `before_tick` (`S X_bar`) because `(1 + M)` sits before `S` on the insertion's tick.
- `one_loop_photon_split` initially crashed on `L0` because `cartan_signed` (`+-1/12, +-1/4`) breaks the order-`g_c` turning cancellation (`yJ[1] != 0, yQ[1] != 0`) on `L0`; handled cleanly by returning `None` for `cartan_signed` when the `k = 1` turning part is nonzero, and pinned by a test assertion.
- One-loop only (`k = 2`), `theta_turn` and `charge` only; two-loop (`a_4`) through the modem and Higgs-mixed `e + L` remain open.
- **Ansatz candidates (no Setting added to `config.py`)**: Cartan-weighted photon corners (`photon_weights()` signed or unsigned, or normalized by `|h_Q|^2 = 4/3` or `sum w_b^2 = 7/36`); normalizing `A_J^(2)` by `-A_Q^(0)` instead of `A_J^(0)` (which removes the `-10` tree-ratio factor); symmetric tick-centered read-out `u in [-1/2, 1/2]` vs `[0, 1]` vs `after_tick`; period/day averaging of the insertion. None gives `1`.
