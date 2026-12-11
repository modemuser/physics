# Run 2000: Lead B — The ladders the structure makes (B1, B2, B3)

Exact arithmetic: integer matrices, `Q(lambda_n)` polynomials modulo the Salem factor `S_n(x)` with exact rational inversion (`Fraction` XGCD) for ratios `R_{ji} = (k_+(j) k_-(i)) / (k_-(j) k_+(i))`, and `sympy` polynomial arithmetic (`Z[x]`). `mpmath` (70 dps) used only for display and pre-screens; every exact equality and rational turn verified in `Z` / `Q(lambda_n)`. `src/python/physics/` strictly read-only. 34.45 s total (`out.txt` 2323 lines, `results.json`).

Storeys: `n = 12, 13, 14, 18, 25, 38` (no `m = 0..60` trajectory loops).
Orders: `c` (`STD + [10..n]`), `c'` (`STD + [n..10]`), `b` (`[n..10] + STD`), `lit` (`[n..1]`), `bip` (bipartite).
Labellings: both **tick's labels** (`physics.labels.tick_frame_label`, places `1, 2, 3, 4, X`, pairs `12..4X`, and `r`-type `a-b`) and **older labels** (`physics.labels.old_label`, copies `1..4` and kinds `e, nu, e^c, nu^c, u, d, u^c, d^c`).

## Searched first
- `.venv/bin/python scripts/registry.py find ladder plastic e^c` (39 records, including `CRY-1141`, `CRY-1253`, `CRY-1378`, `CRY-1761`) and `find Salem rapidity turn order` (571 records, including `CRY-1760`, `CRY-556`).
- `.venv/bin/python scripts/seen.py ladder plastic` (30 lines) and `seen.py rapidity Salem turn` (236 lines).
- `SPINE-INDEX.md` sections `coxeter-above-e8` (HL-34), `arm-ring-above-e8` (HL-46), `stretch-above-the-stack` (HL-88), plus `CRY-1211`, `CRY-1759`, `CRY-1760`, `CRY-1761`.
- On file: `CRY-1760` (bit polynomial formula for `k_+`, `e^c` ladder `1 : lambda : ... : lambda^4`, 20 steps `lambda^(n-3)` from polynomial identity + `CRY-1211`, 30 roots divisible by `x^3 - x - 1`), `CRY-1761` (`k_- = sigma(k_+)`, `mu^2`, `y`, half-turn ladders on 6 older states).
- NOT on file: the complete `e^c` theorem across all orders (`b` included); exhaustive search for every other kind with an exact ladder in `k_+` or `y`; subsystem identification of the 30 plastic-divisible roots and algebraic distinction between the 20 steps and the remaining 10; `mu^2` scaling of the 30 roots from E12 to E38; full `Q(lambda_n)` tables of `y_i - y_j` across all 6 storeys.

## Predictions and FAILED predictions first
`predictions.md` was written and closed before `run.py`.
**Failed or missed predictions (stated plainly first):**
1. **Fixed `W^6` roots:** I predicted the 20 fixed roots (`ORB1`) were `nu^c/singlet` (`places = None`). **Wrong:** the 20 roots fixed by `W^6` are `X` (12), `gluon` (6), `W` (2); all 20 `nu^c/singlet` roots sit in 4 `W^6`-orbits of length 5 (`ORB5`) with `('r', a, b)` labels (`1-2`, etc.).
2. **Tick-label 5-element ladders in `y`:** I expected only `e^c`/`ebar` to have 5-element exact ladders in `y`. **Wrong:** in orders `c, c', b` at all 6 storeys, two of the four `nu^c/singlet` orbits (one opposite pair) form an exact **5-element arithmetic ladder in `y` of step `1/2` turn** (`4-1, 2-4, X-2, 3-X, 1-3` and opposite), though not along consecutive `W^6` steps; and at **E13** (`c, c', b`), `d^c` and `dbar` also form a 5-place `5/2`-turn ladder in `y`.
3. **Older-label ladders in `bip` and `lit`:** I did not foresee the **4-copy ladder** at **E13 `bip`**: `u^c (0, 1)` spans all four copies `(1, 3, 4, 2)` in exact steps of `3` turns (`y`); nor that in `bip` across all 6 storeys `u (0, -1)` has `k_+(3)/k_+(2) = -lambda^{-(n+2)}` and a 3-copy ladder `(2, 4, 3)` of step `-(n+2)/2` turns in `y` (`-7, -15/2, -8, -10, -27/2, -20`).
4. **Exact steps on `e^c` in `lit` and `bip`:** While the 5-place ladder disappears in `lit` and `bip`, single exact steps survive: `y` steps of `n - 3/2` and `1/2` in `lit`, and `1/2` and `-(n-1)/2` in `bip`.
5. **Subsystem of the 30 plastic-divisible roots:** Not foreseen beforehand — the 30 roots are an exact **`A_5`** root subsystem of `E_8`, and the 20 `this` roots of `lambda^(n-3)` are its **`A_4`** subsystem at storeys `4..7` (`g_{30} = <a, theta> = 0`).

Held: `e^c` theorem in `c, c'`; order `b` shares `c`'s ratios; `n-3` algebraic mechanism via `CRY-1211`; exponential decay of `mu^2` for the 30 roots; persistence of the 6 older half-turn states across all 6 storeys.

## Results (STRUCTURE)

### B1. The `e^c` theorem and every other kind with an exact ladder
- **Order relation (`c`, `c'`, `b` vs `lit`, `bip`):** On `E_8` roots, `T|_E8 = W` (`STANDARD_ORDER`) for all 240 roots in `c`, `c'`, and `b`: `k_+(c') = k_+(c)` identically, and `k_+(b) = C_n k_+(c)` with a single root-independent constant `C_n` (`2.00624455...` at E12). Hence `c, c', b` have **identical** `k_+` ratios, `y_i - y_j` differences, and `mu^2` for every pair of roots at every storey. `lit` and `bip` have `T|_E8 != W` on 238/240 roots and break the `e^c` ladder (`5` distinct `mu^2` values).
- **Exact theorem for `e^c` (tick's labels, orders `c`, `c'`, `b`, storeys `n = 12, 13, 14, 18, 25, 38`):**
  The five `e^c` roots have a 1-to-1 correspondence between storey `s in {4, 5, 6, 7, 8}`, place `p in {3, 2, 1, X, 4}`, first bit `t_0 = s - 3 in {1, 2, 3, 4, 5}` (period-5 bits `g_t = -1` iff `t === t_0 mod 5`, `(E, Q) = (24, 6)`, `f = -6`), and power of `lambda_n`:
  $$k_+(e^c_s) = -\frac{\kappa_n\,\lambda_n^{8-s}}{\lambda_n^5 - 1}, \qquad \frac{k_+(e^c_{s+1})}{k_+(e^c_s)} = \lambda_n^{-1}, \qquad y(e^c_s) - y(e^c_4) = -(s - 4)\ln\lambda_n,$$
  with `W^6` cycling `4 -> 3 -> 2 -> 1 -> X -> 4` (storeys `8 -> 4 -> 5 -> 6 -> 7 -> 8`), and one constant `mu^2(e^c)` across all 5 places (`1.01619` at E12 to `0.82351` at E38). The opposite `ebar` roots have `+kappa_n` and identical `y` and `mu^2`. In `lit` and `bip`, `e^c` has 5 distinct `mu^2` values and no `k_+` ratios in `+-lambda^r`, only isolated `y` steps (`n - 3/2, 1/2` in `lit`; `1/2, -(n-1)/2` in `bip`; plus `-3, 4, 0` at E13).
- **Every other kind with an exact ladder (`k_+` or `y`):**
  1. **Tick's labels, `W^6`-orbits (length 5), orders `c, c', b` (all 6 storeys):**
     - *Full 5-element `k_+` ladder:* **ONLY `e^c` and `ebar`** (`step = lambda^1`, constant `mu^2`).
     - *Full 5-element `y` ladder:* `e^c`/`ebar` (step `1` turn); **two of the four `nu^c/singlet` orbits** (`1-3, 3-X, X-2, 2-4, 4-1` and opposite, step `1/2` turn, 2 values of `mu^2`); and at **E13 only**, `d^c` and `dbar` (`step = 5/2` turns). Note: for `nu^c/singlet`, ALL 20 pairs in each canonical orbit are exact whole or half turns (`1, -1/2, -2, -1, -3/2, -3, 1/2`).
     - *Length-4 ladders (4 of 5 roots in an orbit):* in `k_+`, the other two `nu^c/singlet` orbits (`step = lambda^1`); in `y`, `u^c` and `ubar(u)` at E12 only (`step = 3` turns).
     - *Length-3 ladders (`>= 3` roots in an orbit):* in `k_+`, `L`/`Lbar` (`step = lambda^2`), `d^c`/`dbar` (`step = lambda^3`), all 6 storeys; in `y`, `L`/`Lbar` (`2, 3, 4, (n-1)/2` turns), `u^c`/`ubar(u)` (`3/2, 3, 9/2` at E12; `3/2, (n-3)/2` at E14..38), `d^c`/`dbar` (`3, (n-3)/2`). `Q`/`Qbar` have no length `>= 3` ladder in `c` (only single `lambda^(n-3)` steps).
     - *20 `W^6`-fixed roots (`X, gluon, W` — `W`-orbits of lengths 6, 6, 3, 3, 2):* under `W`, the two length-6 `X` orbits each contain a 4-element `lambda^1` ladder in `k_+` (`sto = 8, 7, 6, 5`) plus one `lambda^{10}` step at E12; across the 20 fixed roots, `k_+` has length-4 `lambda^1` chains and `y` has length-4 (`1` turn) and length-3 (`1/2, 3/2, (n-2)/2` turns) chains.
  2. **Tick's labels, orders `lit` and `bip`:** No `k_+` chains of length `>= 3` exist in `lit` or `bip` at any storey. In `y`, only length-3 chains occur: `Q`/`Qbar` (`1` turn at all storeys in `lit`; `4` at E12, `1/2` at E13); `u^c`/`ubar` (`3/2` at all storeys in `bip`; `7/2` at E12 `lit`); `L`/`Lbar` (`1` turn at all storeys in `bip`, `5/2` at E12, `7/2` at E14); `d^c`/`dbar` (`3/2` at E12 `lit`, `3` at E12 `bip`, `1, 7/2, 11/2` at E13 `bip`).
  3. **Older labels (16 states across copies `1..4`):**
     - *`k_+` ratios:* **No 3-copy ladder** in any order at any storey. Single-pair hits: `u(-1,1)` `(1->3)` has `lambda^2` at E13 in `c, c', b`; `d(-1,1)` `(1->3)` has `lambda^{-2}` at E13 in `lit`; in `bip`, `u(0,-1)` `(2->3)` has `-lambda^{-(n+2)}` at **all 6 storeys**, plus `u^c(0,1)` `(2->3)` has `lambda^{-6}` at E13.
     - *`y` 3-copy ladders (all 6 storeys):* in `c, c', b`, the **6 states** `e, e^c, nu^c, u(1,0), u^c(-1,0), d(0,-1)` step `(1->2->3)` by `-1/2` turn (as whole kinds: `e, e^c, nu^c`, which have 1 colour each; `u, u^c, d` on 1 of 3 colours; `nu, d^c` on none). In `lit`, 6 states `d(0,-1), e^c, nu, nu^c, u(1,0), u^c(0,1)` step `(1->2->3)` by `+1/2` turn at all 6 storeys. In `bip`, `u(0,-1)` steps `(2->4->3)` by `-(n+2)/2` turns at all 6 storeys.
     - *Extra ladders at E13 only:* `u(-1,1)` `(1->2->3)` by `1` turn and `u^c(0,1)` `(2->1->4)` by `-3/2` in `c, c', b`; `d(-1,1)` `(1->2->3)` by `-1` and `u^c(-1,0)` `(2->1->4)` by `3/2` in `lit`; and a **unique 4-copy ladder** in `E13 bip`: `u^c(0,1)` across `(1->3->4->2)` by `3` turns.

### B2. The `\lambda^{n-3}` step and the 30 plastic-divisible roots
- **Characterization of the 30 roots (`(x^3 - x - 1) | B_a(x)` in order `c`):**
  1. **Geometry in `E_8`:** Rank `5`, closed under `-a` and closed under root addition (`inner(a,b) = -1`), inner products `{-2: 30, -1: 240, 0: 360, 1: 240, 2: 30}`: **an exact `A_5` root subsystem of `E_8`**. (Its 5 simple roots form a chain `4-5-6-7-8` across storeys 4 to 8.)
  2. **Tick labels:** `Q (5), Qbar (5), d^c (4), dbar (4), L (3), Lbar (3), u^c (2), ubar (2), X (2)`. Storeys `{4:2, 5:4, 6:6, 7:8, 8:10}`; `(E,Q)` in `{(14,16):10, (15,15):8, (16,14):8, (18,12):4}`; day sums `f = +-1..+-5`.
  3. **Older labels:** Mixes matter (`16` roots across copies `+-1..+-4`) and non-matter (`14` roots: `other_triplet_or_10_6`: 8, `Higgs_10_6`: 4, `leptoquark_3_2`: 2), including `e^c, -e^c` of copy 4.
  4. **Reversals:** The 30 roots with `(x^3 + x^2 - 1) | B_a(x)` are disjoint from the 30 plastic-divisible roots and are their images under `R`.
- **Characterization of the 20 steps of `\lambda^{n-3}` (and why 20 of 30):**
  - The 20 `this` roots `(a, b = W^6 a)` satisfying `B_a(x)(x^3+x^2-1) + B_b(x) x (x^3-x-1) = 0` are **precisely the `20` roots of the `A_4` subsystem at storeys `4..7`** (`rank = 4`, `inners = {-2:20, -1:120, 0:120, 1:120, 2:20}`).
  - **Exact distinction `20` vs `10`:** Dividing `B_a(x) = (x^3 - x - 1) Q_a(x)` into the identity gives `Q_a(x)(x^3+x^2-1) + x B_b(x) = 0`, requiring `Q_a(0) = 0`. Since `B_a(0) = g_{30}(a) = <a, theta>`, `Q_a(0) = 0` holds iff `<a, theta> = 0` iff `a_8 = 0` iff `sto(a) <= 7`. All 20 `A_4` roots have `sto <= 7` and `Q_a(0) = 0`; all remaining 10 roots sit at `sto = 8` (`<a, theta> = +-1`, `Q_a(0) = +-1`), so `B_{W^6 a}` cannot satisfy the shifted identity.
  - Because `k_+(b)/k_+(a) = lambda_n^{n-3}` and `k_-(b)/k_-(a) = sigma(lambda_n^{n-3}) = lambda_n^{-(n-3)}`, every one of the 20 steps has BOTH `k_+(b)/k_+(a) = lambda_n^{n-3}` AND `y(b) - y(a) = (n-3)\ln\lambda_n` AND `mu^2(b) = mu^2(a)` (the 20 `b` roots lie in the reciprocal set `(x^3+x^2-1) | B_b`).
  - **Orders:** Identical 20 steps in `c, c', b`; `0` in `lit` and `bip` on `ORB5` (though `W_lit` and `W_bip` each have 30 plastic-divisible roots in their own bit polynomials!).
- **Algebraic explanation of the exponent `n - 3`:**
  For `E_n = T(2, 3, n-3)`, `CRY-1211` gives `(x-1) P_n(x) = x^{n-2}(x^3-x-1) + (x^3+x^2-1)` (verified identically in `Z[x]` for `n = 12, 13, 14, 18, 25, 38`). Since `P_n(lambda_n) = 0` and `lambda_n != 1`, `-(lambda_n^3 + lambda_n^2 - 1)/(lambda_n(lambda_n^3 - lambda_n - 1)) = lambda_n^{n-3}`. Together with `k_+(a) = kappa_n B_a(lambda_n)/(lambda_n^{30}-1)` and `B_b(x)/B_a(x) = -(x^3+x^2-1)/(x(x^3-x-1))`, the exponent is forced to be `n - 3`, the length of the long arm of `E_n`.
- **`mu^2` scaling of the 30 roots (`n = 12 -> 38`):**
  The 30 roots fall into 5 `mu^2` classes of sizes `10, 8, 6, 4, 2` (matching `|f| = 1, 2, 3, 4, 5`). As `n` grows from 12 to 38 (`lambda_n -> rho = 1.324717957...`):
  `lambda_n^3 - lambda_n - 1 ~ -3.079 lambda_n^{-(n-2)}`, `kappa_n ~ 1.680 lambda_n^{-(n-3)}`, `sigma(kappa_n) -> 0.2346`, `<u_+, u_-> ~ -1.045 lambda_n^n`. Hence `k_+(a) = O(lambda_n^{-2n})`, `k_-(a) = O(1)`, and `mu^2(a) = 2 k_+ k_- <u_+, u_->` decays exponentially as **`O(lambda_n^{-n})`** (`mu^2 * lambda_n^n` converges to `0.1524, 0.6216, 1.445, 2.688, 4.450` at E38 for the 5 classes; `mu^2` drops from `0.00887..0.2467` at E12 to `3.49e-6..1.02e-4` at E38).

### B3. In logs: `y_i - y_j` in turns as exact elements of `Q(lambda_n)` + digits
- Computed for all 6 storeys (`12, 13, 14, 18, 25, 38`), all 16 older positive-copy states (`96` pairs per storey) and all 22 canonical opposite-pair `W^6`-orbits (`220` canonical = `440` total pairs per storey), as exact rational vectors `R_{ji} = (k_+(j) k_-(i)) / (k_-(j) k_+(i))` in `Q(lambda_n)` (verified to `< 10^{-45}` against digits) and `dy = (y_j - y_i)/ln(lambda_n)` (full tables in `out.txt` and `results.json`).
- **Simple/exact value scan across all 6 storeys and all 5 orders:**
  - **No** quarter turns (`p/4`), **no** higher rational fractions `p/q` (`3 <= q <= 12`), and **no** non-unit rational `R_{ji}` occur anywhere. Every exact turn difference is strictly whole (`W`) or half (`H`) (`R_{ji} = +-lambda_n^t`).
  - Exact `(W, H)` counts per storey in `c, c', b`:
    - Older (`96` pairs): E12 `(18, 25) = 43`; E13 `(33, 40) = 73`; E14, E18, E38 `(16, 25) = 41`; E25 `(14, 27) = 41`.
    - Tick (`220` canonical pairs): E12 `(74, 28) = 102`; E13 `(86, 82) = 168`; E14, E18, E38 `(60, 28) = 88`; E25 `(64, 24) = 88`.
  - Thus for `n >= 14`, the total count of exact whole/half pairs stabilizes at `41/96` (older) and `88/220` (tick) (`E25` trades 2 `W` for 2 `H` in older and 4 `H` for 4 `W` in tick).

## Slips
- First run hit `ValueError` unpacking `find_arith_ladders_from_pairs` 2-tuples as 3-tuples.
- Second run timed out (>180s) because `exact_y_ratio_q` ran `Fraction` polynomial inversion for every pair across all 5 orders; optimized to per-root cached inversions (only when `need_R=True` in B3 order `c`) and integer-polynomial power tests in B1/`orders_summary`.
- Third run hit `TypeError` in `places(r)` for `nu^c/singlet` (`('r', a, b)` turning label) and `AssertionError` because `neg(a-b)` is `b-a`; fixed with `place_label`, `place_sort_key`, and `opp_so = [neg(r) for r in so]`.
- Final run (`task-110`) completed cleanly in 34.45s, exit 0, all assertions passing.

## Limits
- Five Coxeter orders tested (`c, c', b, lit, bip`); not all `256` E8 orientations or all `n!` orders of `E_n` tested.
- Simple rational turns tested for denominators `q <= 12` (excluding `q > 12`); non-monomial `R_{ji}` rational numbers tested only via proportionality of `num_ab` and `den_ab`.
- No comparison with measured masses in this run (per B3 brief).
- Computed in Python (`Z`, `Q`, `Q(lambda_n)`); not Lean.

## New relative to which record
- Relative to `CRY-1760` & `CRY-1761`: proves `c, c', b` give identical ratios and `y` differences; gives the full `e^c` theorem across orders (`b` included, single exact steps in `lit`/`bip`); finds the hidden 5-place `1/2`-turn `y`-ladder in `nu^c/singlet` (all 6 storeys), E13 `d^c` 5-place `5/2`-turn ladder, and `E13 bip` 4-copy `3`-turn ladder; identifies the 30 plastic-divisible roots as an exact `A_5` subsystem, the 20 `lambda^(n-3)` steps as its `A_4` at storeys `4..7` (`<a, theta> = 0`), explains `n-3` and `mu^2 = O(lambda_n^{-n})` scaling; delivers the complete `Q(lambda_n)` `R_{ji}` tables for `n = 12, 13, 14, 18, 25, 38` and shows `41/96` and `88/220` exact pairs stabilize for `n >= 14` with zero quarter or higher rational turns.

## STRUCTURE vs READING
- **STRUCTURE:** Everything in Results above: the `e^c` theorem, the exhaustive catalogue of exact `k_+` and `y` ladders across the 5 orders and 6 storeys, the `A_5`/`A_4` identification of the 30 plastic-divisible roots and 20 `lambda^{n-3}` steps, the `O(lambda_n^{-n})` decay of `mu^2`, and the exact `Q(lambda_n)` tables of `R_{ji}`.
- **READING (not claimed):** The `lambda^{n-3}` step and `nu^c/singlet` half-turn ladder show that `W` (not only `b` or `c_n` at one storey) embeds an `A_5` sub-system locked to the plastic polynomial `x^3 - x - 1`, whose `E_7` (`A_4`) part steps by the long arm `n - 3` at every storey.

## Next computation
Characterize the `nu^c/singlet` `1/2`-turn 5-place ladder and test Lead C1 (read each older copy's `k_+, k_-, y, mu^2` at its own mirror `E18, E25, E38, E38`) and Lead D1 (E13 period-8 generation bits in the other orders).
