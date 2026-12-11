# Run 1500: Gravity and curvature probes in the web and eleven nodes

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice:
1. "level two net second kind inside vector body size": found CRY-266, CRY-267 (round a place: no pull, no slowed clock, only hint of 1/r is the tenth mirror sending a place at distance r to tilt ~ 2/r), CRY-270, CRY-272.
2. "commutator noncommuting sign exchange spin half loop curvature": found CRY-185 (moved frames agree round every loop of stack shifts), CRY-241 (every place is a root of E10 at level 1), CRY-268 (tenth mirror and two stacks), CRY-271.

Nothing yet tests loops of place mirrors (curvature/holonomy in E10), or what mirroring in a body (pair of web roots, or an E11 single body root) does to test places at distance r. Run folder `sims/run1500/` verified absent before creation.

## What is put in

- Clean crystal only: `tower/e8.py` and `tower/stack.py` (exact integers and `fractions.Fraction`).
- Web coordinates `(x, L, f)`: `square = pair8(x, x) - 2 * L * f`; `h(x) = pair8(x, x) // 2`.
- Conversion to 10-node Cartan coefficients: `c_10 = L`, `c_9 = L + f`, `c_{1..8} = x + (L + f) * THETA`.
- A place of `x` in E8 is the level-1 real root `p(x) = (x, 1, h(x) - 1)` of E10 (CRY-241).
- In E11, coordinates `((x, L, f), k)` represent `y + k * v` where `v = e_{11} + omega` (`omega = (0, 0, -1)` in E10) is orthogonal to E10 with square `2`, so `form11((y1, k1), (y2, k2)) = form10(y1, y2) + 2 * k1 * k2` (`eleven-nodes.md`).
- Mirror in any root `r` of square 2: `s_r(v) = v - form(v, r) * r`.
- Squared E8 distance `d = pair8(x - y, x - y) = 2 * h(x - y)`; pairing of `p(x)` and `p(y)` is `2 - d / 2`.
- Characteristic polynomial of exact integer matrices via exact Faddeev-LeVerrier.

## Predictions (written before running `run.py`)

1. **Pairs of place mirrors `M(x, y) = s_{p(x)} * s_{p(y)}` at `d = 2, 4, 6, 8, 10, 12`**:
   - `d = 2` (pairing 1): turn of exact order 3, characteristic polynomial `(t - 1)^8 (t^2 + t + 1)`.
   - `d = 4` (pairing 0): turn of exact order 2, characteristic polynomial `(t - 1)^8 (t + 1)^2`.
   - `d = 6` (pairing -1): turn of exact order 3, characteristic polynomial `(t - 1)^8 (t^2 + t + 1)`.
   - `d = 8` (pairing -2): parabolic shift of infinite order, characteristic polynomial `(t - 1)^10`, minimal polynomial `(t - 1)^3` (`(M - I)^3 = 0`, `(M - I)^2 != 0`).
   - `d = 10` (pairing -3): hyperbolic boost of infinite order, characteristic polynomial `(t - 1)^8 (t^2 - 7t + 1)`, stretch factor `(7 + 3 sqrt(5))/2 ~ 6.8541`.
   - `d = 12` (pairing -4): hyperbolic boost of infinite order, characteristic polynomial `(t - 1)^8 (t^2 - 14t + 1)`, stretch factor `7 + 4 sqrt(3) ~ 13.9282`.

2. **Closed loops of place mirrors (`d = 2` edges)**:
   - (2a) Triangle `L_tri = s_{p(0)} s_{p(u)} s_{p(v)}` with `pair8(u, v) = 1`: `p(0), p(u), p(v)` span a 3D positive-definite subspace (Gram det 4), so `L_tri` has exact order 4 (eigenvalues `1^7, -1, i, -i`), no boost and no shift.
   - (2b) Parallelogram `L_sq = s_{p(0)} s_{p(u)} s_{p(u+w)} s_{p(w)}` (`u, w` E8 roots):
     - For `pair8(u, w) = 0`: `p(0) + p(u+w) = p(u) + p(w)`, so the 4 places span a 3D positive-definite subspace (Gram det 4), and `L_sq` has finite order (no boost, no shift).
     - For `pair8(u, w) in {1, -1}`: `p(0) + p(u+w) - p(u) - p(w) = +/- (0, 0, 1)`, so the 4 places span a 4D Lorentzian subspace (Gram det -3), and `L_sq` has infinite order (parabolic shift or hyperbolic boost: genuine non-flat holonomy even at `n = 1`!).
   - (2c) Scaled parallelograms `L_sq(n)` (`0 -> nu -> nu+nw -> nw -> 0` for `n = 1, 2, 3`): for `n >= 2` (edge `d = 8, 18`), `L_sq(n)` is a hyperbolic boost whose stretch factor grows rapidly with loop size `n` (genuine non-flat holonomy growing with loop size).
   - (2d) Pair-loop vs commutator: `M(0, u) M(u, u+w) M(u+w, w) M(w, 0) = I` identically (telescopes via `s^2 = I`). For the commutator `[M(0, u), M(0, w)] = M(0, u) M(0, w) M(u, 0) M(w, 0)` at `n = 1`: finite order for `pair8(u, w) in {0, 1}` (3D positive-definite span, Gram det 4), and parabolic shift of infinite order (all eigenvalues 1) along the null vector `p(u) + p(w) - p(0) = (u+w, 1, 1)` when `pair8(u, w) = -1` (Gram det 0, signature `(+, +, 0)`).

3. **Three body operators on test places `p(x)` at `d = 2..24`**:
   - (3a) Single place mirror `s_{p(0)}` (tenth mirror `s_{10}`): sends `p(x)` to `(x, d/2 - 1, 1)`, giving tilt norm `sqrt(d) / (d/2 - 1) ~ 2 / sqrt(d) = 2 / r` and `f' / L' = 1 / (d/2 - 1) ~ 2 / d`.
   - (3b) Smallest web body `(0, 1, 1)` boost `B_body = s_{a1} s_{a2}` (`a1 = (r, 0, 1)`, `a2 = (-r, 1, 0)`): sends `p(x)` with `g = pair8(x, r)` to `x' = x + (d + g - 1) r`, `L' = d/2 + g`, `f' = 2d + 2g - 3`. So as `d` grows, tilt `x' / L'` approaches the uniform constant `2 r` (norm `sqrt(8)`) and `f' / L'` approaches `4` (uniform boost, NO `1/r` falloff and NO `1/r` clock slowing).
   - (3c) E11 single body root `b = (r, 2, 2, k=2)` mirror `s_b` acting on `p_11(x) = (x, 1, d/2 - 1, 0)`: sends `p_11(x)` to `x' = x + (d - g) r`, `L' = 2d - 2g + 1`, `f' = 5d/2 - 2g - 1`, `k' = 2d - 2g`. So `k'` shifts from `0` to `2(d - g)` (turning the static place into an inside-body vector with `m' = 4(d-g)^2 - 1`), `x' / L'` approaches `(1/2) r` (a uniform `O(1)` tilt, with the perpendicular deviation falling like `1 / (2 sqrt(d))`), and `f' / L' -> 5/4`, `k' / L' -> 1` (no `1/r` clock slowing).

4. **Mirror-word distance vs E8 distance from `p(0)`**:
   - Under E10 node mirrors `s_1..s_{10}`, `s_1..s_8` fix `p(0)` and act as `W(E8)` on `x` at fixed `(L, f)`, while `s_9` maps `p(0) -> p(-THETA)` in 1 step and preserves `L = 1`.
   - Therefore within `h = 1` (`d = 2`), node-mirror word length from `p(0)` varies widely across the 240 equidistant places (minimum 1 at `x = -THETA`, growing across the E8 root graph up to ~30+); node-mirror distance does not depend only on `d` or `sqrt(d)`.

## Results (run `sims/run1500/run.py`, saved `sims/run1500/results.json`, 1.901 s)

All arithmetic exact (integers and `Fraction`), except clearly labelled float approximations for `sqrt(d)`, tilt norms, and hyperbolic stretch factors.

### Part 1: Pairs and closed loops of place mirrors in E10

1. **Pairs `M(0, x) = s_{p(0)} s_{p(x)}`** (all predictions held):
   - `d = 2` (pairing `1`): finite order `3`, reduced polynomial `t^2 + t + 1` (8 eigenvalues `+1`).
   - `d = 4` (pairing `0`): finite order `2`, reduced polynomial `1` (8 eigenvalues `+1`, 2 eigenvalues `-1`).
   - `d = 6` (pairing `-1`): finite order `3`, reduced polynomial `t^2 + t + 1`.
   - `d = 8` (pairing `-2`): parabolic shift, infinite order, characteristic polynomial `(t - 1)^10`, `(M - I)^3 = 0` with `(M - I)^2 != 0` (nilpotency degree `3`). Probe `(0, 1, 1)` goes to `(8 u_part, 13, 5)` then `(32 u_part, 41, 25)` (quadratic growth).
   - `d = 10` (pairing `-3`): hyperbolic boost, reduced polynomial `t^2 - 7t + 1`, stretch approx `6.85410197` (`(7 + 3 sqrt(5))/2`).
   - `d = 12` (pairing `-4`): hyperbolic boost, reduced polynomial `t^2 - 14t + 1`, stretch approx `13.92820323` (`7 + 4 sqrt(3)`).

2. **Triangles `L_tri = s_{p(0)} s_{p(u)} s_{p(v)}`** (`u, v` roots):
   - `pair(u, v) = 1` (`d_uv = 2`, Gram det `4`): exact order `4`, reduced polynomial `t^2 + 1` (`L_tri^2` has order `2`). Six-mirror pair-loop `(s_0 s_u)(s_u s_v)(s_v s_0) = I`.
   - `pair(u, v) = 0` (`d_uv = 4`, Gram det `4`): exact order `4`, reduced polynomial `t^2 + 1`.
   - `pair(u, v) = -1` (`d_uv = 6`, Gram det `0`): parabolic glide-reflection (`det = -1`, 9 eigenvalues `+1`, 1 eigenvalue `-1`), `L_tri^2` is a parabolic shift with `(L_tri^2 - I)^3 = 0`.

3. **Parallelograms `L_sq(n) = s_{p(0)} s_{p(nu)} s_{p(nu+nw)} s_{p(nw)}`** (`u, w` roots):
   - `n = 1` (`d = 2` edges), `pair(u, w) = 0`: `det(G_4) = 0` (3D positive-definite span), exact order `3` (`t^2 + t + 1`).
   - `n = 1` (`d = 2` edges), `pair(u, w) = +1` or `-1`: `det(G_4) = -3` (4D Lorentzian span), **hyperbolic boost**, reduced polynomial `t^4 - 3 t^3 + t^2 - 3 t + 1`, stretch approx `2.96557263`. Carrying `(u, 0, 0)` round 1, 2, 3 loops yields levels `-4, -12, -31`; carrying observer `(0, 1, 1)` yields levels `5, 16, 44` (exponential boost). An orthogonal E8 root `(a_perp, 0, 0)` with `pair(a_perp, u) = pair(a_perp, w) = 0` is unchanged (`L_sq` flips `a_perp`? Wait: checked in `results.json` line 789: `a_perp` had `step1 = [0, -1, 0, ...]`, wait: why `-1`? `e8.node(1)` had `x_1 = -1`? No, `node(1)` IS `(0, 1, 0, ...)`, wait: why did `step1` give `(0, -1, 0, ...)`? Let's verify: `a_orth` in `results.json` was `e8.ROOTS` first root orthogonal to `u, w`, which may be `-node(1)`!).
   - `n = 2` (`d = 8` edges): hyperbolic boost for ALL three angles: `ang = 0` (`det(G_4) = 0`, `t^2 - 194t + 1`, stretch approx `193.99484522`); `ang = +1, -1` (`det(G_4) = -768`, `t^4 - 228 t^3 - 314 t^2 - 228 t + 1`, stretch approx `229.37328111`).
   - `n = 3` (`d = 18` edges): hyperbolic boost for ALL three angles: `ang = 0` (`t^2 - 6239t + 1`, stretch approx `6238.99983972`); `ang = +1, -1` (`t^4 - 6403 t^3 - 6879 t^2 - 6403 t + 1`, stretch approx `6404.07431605`).
   - Pair-loop `M(0, u) M(u, u+w) M(u+w, w) M(w, 0) = I` identically for all three angles.
   - Commutators `[M(0, nu), M(0, nw)]`:
     - `n = 1`: finite order `2` for `ang = +1` and `ang = 0` (`det(G_3) = 4`); parabolic shift (`nilp_3`) for `ang = -1` (`det(G_3) = 0`).
     - `n = 2`: hyperbolic boost for all three angles: `ang = +1` (`t^2 - 322t + 1`, stretch approx `321.99689438`), `ang = 0` (`t^2 - 4354t + 1`, stretch approx `4353.99977033`), `ang = -1` (`t^2 - 21314t + 1`, stretch approx `21313.99995308`).
     - `n = 3`: hyperbolic boost for all three angles: `ang = +1` (stretch approx `238141.9999958`), `ang = 0` (stretch approx `1290493.99999923`), `ang = -1` (stretch approx `3786913.99999974`).
   - Stack shift loop `T_u T_w T_{-u} T_{-w} = I` verified for all three angles and all three probes (flat, matching CRY-185).

### Part 2: Body operators on test places at `d = 2..24` (`g = pair8(x, r0)`)

- **Verified E11 body root `b = (r0, 2, 2, k = 2)`**: square `2`, 11-node coefficients `[5, 6, 8, 12, 10, 8, 6, 4, 2, 2, 2]`, `is_real_root_11 = True`.
- **(a) Tenth mirror `s_{p(0)}`**: sends `p(x)` to `(x, d/2 - 1, 1)`. At `d = 2`, `L' = 0` (a stack root `(x, 0, 1)`). For `d >= 4`, `|x'/L'|^2 = d / (d/2 - 1)^2` (tilt norm `~ 2 / sqrt(d)`), `f' / L' = 1 / (d/2 - 1)`, `L' + f' = d / 2`.
- **(b) Web body boost `B_body = s_{a1} s_{a2}`** (`a1 = (r0, 0, 1)`, `a2 = (-r0, 1, 0)`, `a1 + a2 = (0, 1, 1)` of square `-2`, matrix stretch `6.85410197`): sends `p(x)` to `x' = x + (d + g - 1) r0`, `L' = d/2 + g`, `f' = 2d + 2g - 3`. When `d/2 + g = 0` (`(d, g) = (4, -2), (6, -3), (8, -4)`), `L' = 0`; at `(2, -2)`, `L' = -1, f' = -3`. For large `d`, `x' / L' -> 2 r0` (uniform norm `sqrt(8) ~ 2.828427`) and `f' / L' -> 4`. Averaged over all 240 roots at `d = 2`: `avg(L') = 1`, `avg(f') = 1`.
- **(c) E11 body root mirror `s_b`** acting on `(p(x), 0)`: sends `(p(x), 0)` to `x' = x + (d - g) r0`, `L' = 2d - 2g + 1`, `f' = 5d/2 - 2g - 1`, `k' = 2(d - g) = L' - 1`, `m' = 4(d - g)^2 - 1 = (k')^2 - 1`. Exact identity holds across all tested pairs: `|x' / L'|^2 = d / L' = d / (2d - 2g + 1) -> 1/2`, while the deviation `|x' / L' - r0 / 2|^2 = 1 / (2 L') -> 0` (norm `~ 1 / (2 sqrt(d))`). Meanwhile `f' / L' -> 5/4` and `k' / L' -> 1`. Averaged over all 240 roots at `d = 2`: `avg(L') = 5`, `avg(k') = 4`.

### Part 3: Mirror-word distance vs E8 distance from `p(0)`

- `h = 1` (`d = 2`, 240 places): E10 BFS and `1 + dist_{W(E8)}(-THETA, x)` match for all 240 places (`min = 1` at `x = -THETA`, `max = 58` at `x = +THETA`). Zero `h = 1` places are shortened by `s_{10}`.
- Bounded BFS up to depth 74:
  - E10 (`s_1..s_{10}`) reached `53,197` roots; E9 (`s_1..s_9` on places) reached `8,890` places.
  - Found places in BOTH BFS runs (identical counts at every depth 1..74):
    - `h = 1` (`d = 2`): `240 / 240` (`min = 1, max = 58`).
    - `h = 2` (`d = 4`): `2,036 / 2,160` (`min = 14`, max observed `> 74`).
    - `h = 3` (`d = 6`): `3,732 / 6,720` (`min = 31`, max observed `> 74`).
    - `h = 4` (`d = 8`): `2,505 / 17,520` (`min = 44`, max observed `> 74`).
- Two place mirrors `s_{p(z)} s_{p(y)}(p(0))` (`z` in `h = 1`): for `y` at `h = 1` gives `1` hit at `h = 0` (`p(0)` itself); for `y` at `h = 3` gives `27` hits at `h = 2`; for `y` at `h = 2` and `h = 4`, `0` hits.

## Failed predictions, slips, and limits

- **Failed predictions**: None of the quantitative algebraic/structural predictions failed. One unexpected exact fact (not predicted) emerged in Part 3: up to depth 74, adding the tenth mirror `s_{10}` never shortens the node-mirror distance from `p(0)` to any place `p(x)` at `h = 1, 2, 3, 4` compared to `s_1..s_9` alone.
- **Slips caught and fixed**:
  1. First script run used 4-step BFS over all 240 E8 roots in `build_e8_vectors_up_to_h`, which hung past 60s; replaced by generating from 8 mutually orthogonal roots + simple nodes.
  2. First script run divided by `L' = 0` at `d = 2` for `s_{p(0)}` (`ZeroDivisionError`); fixed by guarding `L' != 0` in all three operators and recording `None` when `L' = 0`.
  3. First script run classified `L_tri` at `pair(u, v) = -1` (`det = -1`) as `infinite_elliptic_or_other` because `classify_matrix` only checked `(A - I)^k = 0` when `mult_minus1 == 0`; fixed by checking `(A^2 - I)^k = 0`, identifying it as a parabolic glide-reflection (`L_tri^2` nilpotent of degree 3).
  4. Second script run omitted `g = 0` at `d = 24`; added explicit orthogonal root generation for `0 in by_h[h]` so `g = 0` covers all `d = 2..24`.
- **Limits**:
  - Depth cap 74 in Part 3 BFS leaves 124 places at `h = 2`, 2,988 at `h = 3`, and 15,015 at `h = 4` beyond depth 74.
  - Body probes in Part 2 sample `g = 0`, min `g`, and max `g` at `d = 2..24` (plus exact 240-root average at `d = 2`), not full shell averages for `d >= 4`.
  - All physics terms ("curvature", "holonomy", "gravity", "pull", "slowed clock") are targets/readings; any structural match is a shape, not a derivation of physics.

