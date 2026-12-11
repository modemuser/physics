# Run 1415: The mirror about the stack, storey by storey (8/10 down to 3/15, and the break below 3)

28 Nov 2026. Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`). Pure Python (`python3`, integers and `Fraction`).

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (run by coordinator):
1. `"mirror stack chain eleven twelve"`: found CRY-273 (run 1414: mirror holds for 3/15 to 8/10, fails at 2/16, 1/17, 0/18; `E_(10+m) = web + A_m`; `A_m` is also the complement of storey `8 - m` in E8), CRY-274 (run 1413: eleven nodes), plus CRY-214, CRY-251, CRY-253, CRY-262.
2. `"complement orthogonal dual class second kind"`: found CRY-119, CRY-190, CRY-222, CRY-239 (nothing on standard-model names of the complements or the exact action of `A_m` beside the web).

Run folder `sims/run1415/` checked free via `ls`.

## What is put in

- Diagram `C_N` (`N` up to 15): nodes `1..8` are `e8.CARTAN` (edges `(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)`), nodes `9..N` extend the long arm with edges `(k-1, k)` for `k = 9..N`.
- Web coordinates `(x, L, f)` for a 10-vector `t`: `L = t[9]`, `f = t[8] - t[9]`, `x = (t[i] - t[8]*THETA[i] for i in 0..7)`; `square = pair8(x, x) - 2*L*f`.
- Standard-model root labels from `tower/standard_model.py` (`build()`, `page_data()`), whose own PUT-IN conventions (colour on nodes 1 and 3, weak on node 2, hypercharge reading A, four matter copies, member names) are inherited without change.

## Predictions (written before running `run.py`)

- **P1 (The hinge 8/10)**:
  - On coordinates `(x, L, f)`: the ninth mirror `s_9` (reflection in `(-THETA, 0, 1)`) maps `(x, L, f)` to `(x - ((x, THETA) + L)*THETA, L, f + (x, THETA) + L)`. It leaves `L` fixed, preserves the level-0 stack (`L = 0`) as a whole (acting as affine reflection in `THETA` plus frame shift `(x, THETA)`), fixes the first stack's light direction `(0, 0, 1)`, and does not preserve the second stack (`f = 0`).
  - The tenth mirror `s_10` (reflection in `(0, 1, -1)`) maps `(x, L, f)` to `(x, f, L)`. It fixes `x` pointwise, swaps `L` and `f`, swaps the two stacks (`L = 0` and `f = 0`), swaps the two light directions `(0, 0, 1)` and `(0, 1, 0)`, and maps node 9 `(-THETA, 0, 1)` to `(-THETA, 1, 0)`.
  - Relation to the 8/10 mirror: `s_9` is the closing node that creates the determinant-0 hinge (E9, the stack) between E8 (det +1) and E10 (det -1). `s_10` is NOT the mirror between E8 and E10 as diagrams of different sizes; rather, inside E10 (`E10 = E8 + E8^perp`), `s_10` reflects across `(0, 1, -1)` in `E8^perp` (the 2D hyperbolic plane of `(L, f)`), fixing E8 (`L = 0, f = 0`) pointwise and swapping the two E9 stacks (`L = 0` and `f = 0`) that meet at E8.
- **P2 (Complements inside E8, `e8.blind(n)` for `n = 1..7`)**:
  - Exact root counts and diagrams: `n=7`: 2 roots (`A1`), `n=6`: 6 roots (`A2`), `n=5`: 12 roots (`A3`), `n=4`: 20 roots (`A4`), `n=3`: 30 roots (`A5`), `n=2`: 60 roots (`D6`), `n=1`: 126 roots (`E7`).
  - Why `n=2` and `n=1` branch: for `n = 3..7`, orthogonality to nodes `1..n` forces `v_1 = ... = v_4 = 0` on all positive roots except `THETA` (and `THETA` minus roots on `n+1..8`), because at `n=3` the conditions `2*v_1 - v_3 = 0`, `-v_1 + 2*v_3 - v_4 = 0`, `2*v_2 - v_4 = 0` force `2*v_2 = 3*v_1`, so `v_1` is even (`v_1 = 0` or `v_1 = 2`). Hence `{n+1, ..., 8, -THETA}` is a simple system, forming a plain chain `A_(8-n)`. Dropping node 3 (`n=2`) lifts the constraint on `v_3`, allowing `v_1 = 1, v_3 = 2, v_2 = 1, v_4 = 2`, which frees the root `beta = (1, 1, 2, 2, 1, 0, 0, 0)`. This `beta` attaches to node 6 (an interior node of the chain), making node 6 a branch point of degree 3 and giving `D6`. Dropping node 2 (`n=1`) also frees nodes 2 and 4; in E8's positive roots, `{node 2, node 4, node 5, node 6, node 7, node 8, beta}` has node 6 as branch point with arms of lengths 3, 2, 1, giving `E7`.
- **P3 (Standard-model labels of `blind(n)`)**:
  - For `n = 4..7`, all roots lie in the room (`colour = (0,0)`, `weak = 0`, `hypercharge = 0`), consisting of copy-carriers (`nocharge`, `ones`) and `nu^c` (plus mirror `nu^c`); specifically `n=7` (`A1`, 2 roots) is `pm THETA` (carrier between copies `(1,1,1)` and `(-3,-2,-1)`), `n=4` (`A4`, 20 roots) is the entire room (12 carriers + 8 `nu^c` and mirror `nu^c`).
  - `n = 3` (`A5`, 30 roots) adds 10 roots with `colour = (0,0), weak = 0, hypercharge = pm 1` (the 8 `e^c` and mirror `e^c` across copies, plus 2 `slab5` roots).
  - `n = 2` (`D6`, 60 roots) adds 30 roots with `colour = (0,0)` and nonzero weak (`weak` carriers, `nu`/`e` doublets, `weakpair` Higgs-shaped doublets, and `slab5`).
  - `n = 1` (`E7`, 126 roots) adds 66 roots with `colour_1 = 0, colour_3 != 0` (one colour/anticolour slice plus 2 colour carriers).
- **P4 (Glue inside E8 for `n = 3..7`)**:
  - Every root of E8 falls into a class `c in {0, ..., 8-n}` mod `9-n` of `A_(8-n)^* / A_(8-n)` via `c(v) = (sum_{i=1}^m i * pair(v, beta_i)) mod (m+1)` (`m = 8 - n`).
  - Class 0 contains ONLY the roots of storey `n` plus `A_(8-n)` (no mixed roots): counts `128` (`n=7`), `78` (`n=6`), `52` (`n=5`), `40` (`n=4`), `38` (`n=3`).
  - Class `k` and class `9 - n - k` have equal counts. Specifically: `n=7`: `(128, 112)`; `n=6`: `(78, 81, 81)`; `n=4`: class 0 has 40 roots (`(24,1)` + `(1,24)`), and classes 1, 2, 3, 4 match the four two-fives cells `(10,5)`, `(5bar,10)`, `(10bar,5bar)`, `(5,10bar)` with 50 roots each.
- **P5 (Beside the web for `m = 1..5`, `E11..E15`)**:
  - `v_1 = alpha_11 + omega` (where `omega = (0, 0, -1)` in `(x, L, f)`), `v_j = alpha_(10+j)` (`j = 2..m`) pair to `0` with nodes `1..10` and have exact Gram matrix `A_m`.
  - Under `c <-> (y, k_1, ..., k_m)` with `t = y + k_1 * omega` (`x(y)=x(t)`, `L(y)=L(t)`, `f(y)=f(t)+k_1`), `square(c) = square(y) + A_m(k)` holds identically on 2000 random vectors per `m`.
  - `s_10` acts as `(x, L, f; k) -> (x, f, L; k)`. `s_11` acts as `(x, L, f; k_1, k_2, ...) -> (x, L, f + L - 2*k_1 + k_2; L - k_1 + k_2, k_2, ...)` (with `k_2 = 0` for `m=1`), touching `f` and `k_1` while leaving `x`, `L`, and `k_2..k_m` fixed. Mirrors `s_12 .. s_(10+m)` leave ALL of `y = (x, L, f)` fixed and act purely on `(k_1, ..., k_m)`.
- **P6 (`A_m` vector squares up to 10, and dual class generators)**:
  - Smallest nonzero `A_m` squares: `m=1`: `2, 8` (missing 4, 6, 10); `m=2`: `2, 6, 8` (missing 4, 10); `m=3, 4, 5`: `2, 4, 6, 8, 10`. Thus `m_web = 1` (web square `-2`, smallest body) first becomes a square-2 vector at `m = 3` (`E13`, mirrored to storey 5 `D5`), and `m_web = 2` (web square `-4`) first becomes a square-2 vector at `m = 2` (`E12`, mirrored to storey 6 `E6`).
  - Dual class generator `w_1` of `A_m` inside `E_(10+m)^*` has square `m / (m + 1)`, and the squares `(k * w_1)^2 mod 2` (`k = 0..m`) are exact negatives mod 2 of storey `(8 - m)`'s class squares mod 2.

## Results (from `python3 sims/run1415/run.py`, saved in `results.json`)

- **P1 held**: Checked identically on 2000 random 10-vectors and on all 240 roots at `L = 0` and `f = 0`.
  - `s_9` maps `(x, L, f)` to `(x - ((x, theta) + L)*theta, L, f + (x, theta) + L)`; it preserves the `L = 0` stack (`True`), does not preserve `f = 0` (`False`), fixes `d_1 = (0, 0, 1)`, and maps `d_2 = (0, 1, 0)` to `(-theta, 1, 1)`.
  - `s_10` maps `(x, L, f)` to `(x, f, L)`; it swaps the `L = 0` and `f = 0` stacks (`True`), swaps `d_1 <-> d_2`, fixes `x` (and all nodes `1..8`) pointwise, maps node 9 `(-theta, 0, 1)` to `(-theta, 1, 0)`, and negates node 10 `(0, 1, -1)`. Inside `E10`, `E8^perp` has basis `(d_1, d_2)` with Gram `[[0, -1], [-1, 0]]`, and `s_10` reflects in `(0, 1, -1)` (square `+2`) fixing `(0, 1, 1)` (square `-2`).
- **P2 held (with one indexing slip corrected, see below)**:
  - Exact root counts and diagrams of `e8.blind(n)`: `n=7`: 2 (`A1`, det 2); `n=6`: 6 (`A2`, det 3); `n=5`: 12 (`A3`, det 4); `n=4`: 20 (`A4`, det 5); `n=3`: 30 (`A5`, det 6); `n=2`: 60 (`D6`, det 4); `n=1`: 126 (`E7`, det 2).
  - For `n = 3..7`, positive roots in `blind(n)` have `v_1 in {0, 2}` only (`n=7`: `{2:1}`; `n=6`: `{0:1, 2:2}`; `n=5`: `{0:3, 2:3}`; `n=4`: `{0:6, 2:4}`; `n=3`: `{0:10, 2:5}`), and `{node(n+2), ..., node(8), -theta}` is a simple chain `A_(8-n)`.
  - At `n = 2`, `v_1 = 1` appears (`{0:10, 1:15, 2:5}`), freeing `beta = (1, 1, 2, 2, 1, 0, 0, 0)`. Attaching `beta` to the `n=3` chain `{node 5, node 6, node 7, node 8, -theta}` makes **node 6** the branch point (arm lengths `[1, 1, 3]`, diagram `D6`). Under E8's own positive ordering, the `D6` simple roots are `{node 5, beta, node 6, node 7, node 8, (1,2,2,4,3,2,1,0)}`, also branching at node 6 with arm lengths `[1, 1, 3]`.
  - At `n = 1`, `v_1` counts are `{0:21, 1:35, 2:7}`; node 4 and node 2 join onto node 5, extending that arm to length 3 while `beta` stays on node 6 (`{node 2, node 4, node 5, beta, node 6, node 7, node 8}`, branch at **node 6**, arm lengths `[1, 2, 3]`, diagram `E7`).
- **P3 held (and sharpened at `n = 5` and `n = 2`)**:
  - `n = 7` (`A1`, 2 roots): the 2 `nocharge` carriers between copies `(1,1,1)` and `(-3,-2,-1)` (slab 8).
  - `n = 6` (`A2`, 6 roots): the 6 `nocharge` carriers among the three copies `(1,1,0), (1,1,1), (-3,-2,-1)` (all slab 8).
  - `n = 5` (`A3`, 12 roots): ALL 12 `nocharge` copy-carriers (2 in slab 7, 10 in slab 8), and zero `nu^c`.
  - `n = 4` (`A4`, 20 roots): the entire room (`12` `nocharge` carriers + `8` `nu^c` and mirror `nu^c`).
  - `n = 3` (`A5`, 30 roots): adds `8` `e^c` and mirror `e^c` + `2` `slab5` singlets `(1,1)_{pm 1}`.
  - `n = 2` (`D6`, 60 roots): adds `16` `u^c, d^c` (and mirrors, 1 colour weight `c_1 = 0` each) + `12` `coltrip` + `2` `slab5` (`(3,1)_{2/3}` and `(3bar,1)_{-2/3}` slice), so all 32 weak-singlet matter roots with `c_1 = 0`.
  - `n = 1` (`E7`, 126 roots): adds `32` `u, d, nu, e` (and mirrors) + `2` weak carriers `(1,3)_0` + `24` `weakpair` + `4` `leptoquark` + `4` `slab5` (zero gluons).
- **P4 held**:
  - `n = 7` (order 2): `[128, 112]`. Class 0 = `126 + 2` (contains slab-6/7 copies `(1,0,0), (1,1,0)` and mirrors, all 8 carriers, 12 leptoquarks, 20 `slab5`, etc.); class 1 = `112` (slab-8 copies `(1,1,1), (-3,-2,-1)` and mirrors, 24 `coltrip`, 16 `weakpair`, 8 `nocharge`).
  - `n = 6` (order 3): `[78, 81, 81]`. Class 0 = `72 + 6` (copy `(1,0,0)` and mirror, all 8 carriers, 12 leptoquarks, 20 `slab5`, 6 `A2` carriers); class 2 = `81` (three `sixteen` copies `(1,1,0), (1,1,1), (-3,-2,-1)` + 18 `coltrip` + 12 `weakpair` + 3 `nocharge`); class 1 = `81` (the three mirror copies + 18 `coltrip` + 12 `weakpair` + 3 `nocharge`).
  - `n = 5` (order 4): `[52, 64, 60, 64]`. Class 0 = `40 + 12` (all 8 carriers, 12 leptoquarks, 20 `slab5`, 12 `nocharge`); class 3 = `64` (all 4 `sixteen` copies); class 1 = `64` (all 4 `mirror` copies); class 2 = `60` (all 36 `coltrip` + all 24 `weakpair`).
  - `n = 4` (order 5): `[40, 50, 50, 50, 50]`, matching `(24,1)+(1,24)` (class 0), `(10bar,5bar)` (class 1), `(5,10bar)` (class 2), `(5bar,10)` (class 3), `(10,5)` (class 4).
  - `n = 3` (order 6): `[38, 36, 45, 40, 45, 36]`, separating `carriers+A5` (class 0), `u,d` vs mirrors (classes 5, 1), `u^c,d^c` vs mirrors (classes 4, 2), and `nu,e` + mirrors + `weakpair` (class 3).
- **P5 held**: Checked identically on 2000 random vectors for each `m = 1..5` (`E11..E15`).
- **P6 held**:
  - Counts of `A_m` vectors by square `0, 2, 4, 6, 8, 10`:
    - `m = 1`: `1, 2, 0, 0, 2, 0` (nonzero: `2, 8`)
    - `m = 2`: `1, 6, 0, 6, 6, 0` (nonzero: `2, 6, 8`)
    - `m = 3`: `1, 12, 6, 24, 12, 24` (nonzero: `2, 4, 6, 8, 10`)
    - `m = 4`: `1, 20, 30, 60, 60, 120` (nonzero: `2, 4, 6, 8, 10`)
    - `m = 5`: `1, 30, 90, 140, 270, 360` (nonzero: `2, 4, 6, 8, 10`)
  - Dual class generator `w_1` of `A_m` in `E_(10+m)^*` has `w_1^2 = m / (m + 1)` and class squares mod 2 exact negatives of storey `(8 - m)`'s class squares mod 2.

## Failed predictions and slips

- **Slip in P2 (and first draft of `run.py`)**: Before running, P2 wrote `{n+1, ..., 8, -THETA}` for the simple chain of `blind(n)`, and the first draft of `run.py` used `range(n, 8)` (which is nodes `n+1..8`). That failed on `assert ccl == set(bl)` because node `n+1` pairs to `-1` with node `n` and is not in `blind(n)`. The correct simple chain is `{node(n+2), ..., node(8), -THETA}` (`range(n+1, 8)` in 0-based indices): `7 - n` nodes of E8 plus `-THETA`, giving `8 - n` simple roots. Corrected in `run.py` and noted here.
- **No numerical prediction failed** once the off-by-one node index in P2 was fixed.

## Limits

- Purely structural lattice and root-system computation inside the clean crystal (`tower/`). No experimental comparison is made; any standard-model labels come directly from `tower/standard_model.py` (`PUT IN` labels) and are structural shapes, not physics results.
- Vector enumeration in `A_m` is capped at square 10 as requested.

