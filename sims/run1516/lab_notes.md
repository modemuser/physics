# Run 1516: Electroweak angle, 256-cut charge anatomy, and exact anomaly sums across the four copies

Date: 2026-11-28
Scope: Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/days.py`, and `notes/atlas-stack-web/energy-and-label-drift.md`, `step-e12-and-e13.md`, `three-directions-probe.md`).

## Searched first

Carried from coordinator pre-run searches (`scripts/registry.py find` and `scripts/seen.py`):
1. `"triality Weil billiard fundamental chamber Lehmer fourth copy"`: 0 records.
2. `"Weinberg Bell CHSH interference anomaly neutral current"`: 0 records. (Prior crystal records: CRY-285 / run 1505: across all 256 orientations of `EDGES9`, `T` has orthogonal square split `(colour, ew, room) = (8, 12, 10)`, `T_EW = (+-3)*w_T3 + (+-3)*w_Y`, and `5*T3 - 3*Y` is day-invariant in 128 of 256 cuts including both `T_bip` and `T_hub`.)

## What is put in

- E8 diagram and Bourbaki node order (`tower/e8.py`), plus closing node (`node 0` = `-THETA`) hung on `node 8` giving the 9-node tree `EDGES9 = e8.EDGES + [(0, 8)]` (8 edges).
- Standard Model linear forms from `tower/charges.py` and `tower/standard_model.py`:
  - Colour: `c1(x) = pair8(x, node 1)`, `c2(x) = pair8(x, node 3)`.
  - Weak isospin: `T3(x) = x[1] - (1/2) * x[3]`.
  - Hypercharge (reading A): `Y(x) = x[4] - (5/6) * x[3]`.
  - Electric charge (reading A): `Q(x) = T3(x) + Y(x)`.
  - Neutral-current reading: `Z_GUT(x) = (5 * T3(x) - 3 * Y(x)) / 8` (and the alternate-cut partner `Z_alt(x) = (5 * T3(x) + 3 * Y(x)) / 8`).
  - `B - L` reading: `bl3(x) / 3 = x[4] - (2/3) * x[3]`.
- Room linear forms: pairings with `node 6`, `node 7`, `node 8`, and `-THETA` (spanning the 4D orthogonal complement `A_4` of `V_SM`), and the 3D copy-carrier subspace `blind(5) = A_3` spanned by `{node 7, node 8, -THETA}` together with its 1D complement `v_1D = (2, 3, 4, 6, 5, 0, 0, 0)` inside the 4D room `A_4`.
- All 256 acyclic orientations of `EDGES9`, with `T` computed directly from 30 full turns of the oriented 9-mirror product.
- The 4 matter copies `LAB = [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]`, their 4 mirror copies, and the non-matter sectors (`weakpair`, `coltrip`, `leptoquark`, `slab5`, `carriers`, `nocharge`), plus the half-step involution `halfF` (`CRY-259`: closing node plus nodes `7, 5, 2, 3`).
- The `x`-parts of the `E13_Phi8` Z-basis `b0..b3` (`step-e12-and-e13.md`).

## Predictions (written BEFORE running `run.py`)

1. **P1 (E8 charge-vector Gram geometry and `w_BL`):**
   - `w_T3^2 = 1/2`, `w_Y^2 = 5/6`, `pair8(w_T3, w_Y) = 0`, `w_Q^2 = 4/3`, giving `w_T3^2 / w_Q^2 = 3/8` (textbook normalization, not compared with experiment).
   - `w_Z = (5/8) * w_T3 - (3/8) * w_Y` has `pair8(w_Q, w_Z) = 0` and is the unique direction (up to scalar multiple) orthogonal to `w_Q` in `span(w_T3, w_Y)`, with `w_Z^2 = (25/64)*(1/2) + (9/64)*(5/6) = 25/128 + 15/128 = 40/128 = 5/16`.
   - Unlike `w_c1, w_c2, w_T3, w_Y, w_Q, w_Z`, `w_BL` (dual to `bl3/3`) does NOT lie inside `V_SM = span(w_c1, w_c2, w_T3, w_Y)`; it has a nonzero projection into the 4D room `A_4` (pairing nonzero with `node 6, node 7, node 8`).

2. **P2 (Anatomy of all 256 day vectors `T` of `EDGES9`):**
   - **Electroweak:** `T_EW` is `+-3 * w_Q` in 128 cuts (including both `T_bip` and `T_hub`) and `+-3 * (w_T3 - w_Y)` in the other 128 cuts. I predict that a single edge bit in `EDGES9`, specifically edge `(4, 2)` (adjacent to the weak node 2), switches between `Z_GUT` kept and `Z_alt` kept (or a single XOR of edges around node 4).
   - **Colour:** `T_col` (`T_col^2 = 8`) keeps `c1 - c2` in 128 cuts and `2*c1 + c2` in 128 cuts. I predict that flipping edge `(3, 4)` (which flips between `T_bip` and `T_hub` while `(1, 3)` stays fixed) switches between `c1 - c2` kept and `2*c1 + c2` kept.
   - **Room split (`blind(5) = A_3` vs `v_1D`):** Even though both `T_bip` and `T_hub` give `(T_A3^2, T_1D^2) = (5, 5)`, I predict that across all 256 cuts the split `(T_A3^2, T_1D^2)` is NOT constant (some cuts will have unequal splits summing to `10`).

3. **P3 (Exact anomaly sums across the 4 copies, non-matter sectors, and `halfF`):**
   - On each of the 4 matter copies (16 states each) and 4 mirror copies, `sum(Y) = sum(Y^3) = sum(T3^2 * Y) = sum((c1^2 + c1*c2 + c2^2) * Y) = sum(Q) = sum(Q^3) = sum(Z_GUT) = sum(Z_GUT^3) = 0`.
   - Because `w_BL` pairs nonzero with the room (`nodes 6, 7, 8`), `B - L` will NOT match standard `(1/3, -1)` values uniformly across all 4 copies; instead `sum(B - L)` and `sum((B - L)^3)` will be nonzero on at least some of the 4 copies (differing between copies `1, 2, 3` and copy `4`).
   - On the non-matter sectors (`weakpair` 24, `coltrip` 36, `leptoquark` 12, `slab5` 20), every odd-power sum (`Y, Y^3, T3^2*Y, C2*Y, Q, Q^3, Z_GUT, Z_GUT^3, B-L, (B-L)^3`) will be `0` because each sector is closed under negation `v -> -v`.
   - Under `halfF`, since `T3` and `Y` change while `Q` shifts by `+-1`, `Z_GUT` will shift by fractional eighths (not integers), while `B - L` will shift by integers (`0` on copies `1 <-> 2` and `+-1` on copies `3 <-> 4`).

4. **P4 (`E13_Phi8` basis `x`-parts `b0..b3`):**
   - From the `T3, Y` values of `b0..b3` in `step-e12-and-e13.md`, `Z_GUT` on `b0, b1, b2, b3` will be `0, 0, 0, 1/4`, while `B - L` will take fractional thirds (`0` on `b0`, nonzero thirds on `b1, b2, b3`).

## Results

Ran `python3 sims/run1516/run.py` (exact `fractions.Fraction` and integer arithmetic, 3.0383 s, saved `sims/run1516/results.json`).

### 1. Exact E8 charge-vector geometry (`tower/charges.py`, `tower/e8.py`)

Dual vectors `w` in `Q^8` satisfying `pair8(x, w) == form(x)` for all `x`, and their squared lengths (`computed`):
- `w_c1` (`colour_1`): `[1, 0, 0, 0, 0, 0, 0, 0]`, square `2`.
- `w_c2` (`colour_3`): `[0, 0, 1, 0, 0, 0, 0, 0]`, square `2`, `pair8(w_c1, w_c2) = -1`.
- `w_T3` (`weak`): `[0, 1/2, 0, 0, 0, 0, 0, 0]`, square `1/2`.
- `w_Y` (`hyper_A`): `[-1/3, -1/2, -2/3, -1, 0, 0, 0, 0]`, square `5/6`, `pair8(w_T3, w_Y) = 0`.
- `w_Q = w_T3 + w_Y` (`electric`): `[-1/3, 0, -2/3, -1, 0, 0, 0, 0]`, square `4/3`.
- `w_Z = (5/8) w_T3 - (3/8) w_Y = w_T3 - (3/8) w_Q` (`Z_GUT = (5*T3 - 3*Y)/8`): `[1/8, 1/2, 1/4, 3/8, 0, 0, 0, 0]`, square `5/16`, `pair8(w_Q, w_Z) = 0`.
- `w_Z_alt = (5/8) w_T3 + (3/8) w_Y`: `[-1/8, 1/8, -1/4, -3/8, 0, 0, 0, 0]`, square `5/16`.
- `w_BL` (`bl3 / 3`): `[4/3, 2, 8/3, 4, 4, 3, 2, 1]`, square `4/3`. Decomposes orthogonally as `(4/5) w_Y - (1/4) n_7 - (1/2) n_8 - (3/4)(-THETA) + (1/20) v_1D`, with squared-norm split `8/15` (EW) `+ 3/4` (`A_3`) `+ 1/20` (`v_1D`) `= 4/3`.
- `w_HML` (`heavy - light = v[5] - (2/3) v[3]`, `kept-and-persisting.md`): `[-2/3, -1, -4/3, -2, -1, 0, 0, 0]`, square `4/3`. Decomposes orthogonally as `(4/5) w_Y - (1/5) v_1D`, with `col_sq = 0`, `a3_sq = 0`, `ew_sq = 8/15`, `v1d_sq = 4/5`.
- Room basis vectors: `w_r6` (`node 6`), `w_r7` (`node 7`), `w_r8` (`node 8`), `w_rclos` (`-THETA`), each of square `2`, forming `A_4` orthogonal to `V_SM = span(w_c1, w_c2, w_T3, w_Y)`.
- Exact electroweak angle ratio (`computed`): `w_T3^2 / w_Q^2 = (1/2) / (4/3) = 3/8` (**textbook** `SU(5)`/`SO(10)` normalization `sin^2(theta_W) = 3/8`; no experimental comparison).
- Uniqueness (`computed`): solving `pair8(a * w_T3 + b * w_Y, w_Q) = 0` in `Q^2` gives a 1D nullspace spanned by `(-5/3, 1)` (proportional to `(5, -3)`), so `5 * T3 - 3 * Y` (`8 * Z_GUT`) is the unique direction orthogonal to `Q` in `span(w_T3, w_Y)`.

### 2. Complete anatomy of all 256 day vectors `T` of `EDGES9`

`EDGES9` edges indexed `0..7`: `[(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (0,8)]` (`0` = closing node). Orientation bit `o_k = 1` directs `(a, b)` as `a -> b` (`a` reflected before `b`); `o_k = 0` directs `b -> a`.
- `T_bip = (1, 0, 0, 3, 0, 2, 0, 1)` has `bip_orient = (1, 0, 1, 1, 0, 1, 0, 0)` (every edge directed `G -> F` under `reflect9` with `+THETA`, matching `F`-first in `C10` at `L = +1`).
- `T_hub = (3, 6, 8, 15, 10, 6, 3, 1)` has `hub_orient = (0, 0, 1, 1, 1, 1, 1, 0)` (every edge directed outward from hub node `4`), differing from `bip_orient` at edges `0, 4, 6` (`(1,3), (5,6), (7,8)`).

**Exact orthogonal edge-vector theorem (`computed` across all 256 cuts):**
Every day vector `T(orient)` is an exact signed sum `T(orient) = sum_{k=0}^7 s_k * u_k` (`s_k = +1` if `o_k = 1` else `-1`) of **eight pairwise mutually orthogonal vectors** `u_0..u_7` (`Gram = diag(2, 6, 9/2, 15/2, 5, 3, 3/2, 1/2)`, summing to `30`):
- **Colour (`T_col^2 = 8`):**
  - `u_0` (`(1, 3)`): `w_c1`, square `2`.
  - `u_1` (`(3, 4)`): `w_c1 + 2 * w_c2`, square `6` (orthogonal to `w_c1`).
  - In `SU(3)` orthogonal basis `(T3_col = c1/2, H8_col = (c1 + 2*c2)/2)`, `(T3_col, H8_col)` drift/projection coefficients take `(+-1, +-1)` (64 cuts each).
  - `c1 - c2` is invariant (`128` cuts, including `T_hub`) iff `o_0 == o_1` (`(1, 3)` and `(3, 4)` oriented in series across node `3`); `2*c1 + c2` is invariant (`128` cuts, including `T_bip`) iff `o_0 != o_1`.
- **Electroweak (`T_EW^2 = 12`):**
  - `u_2` (`(4, 2)`): `-3 * w_T3`, square `9/2`.
  - `u_3` (`(4, 5)`): `-3 * w_Y`, square `15/2`.
  - Thus `T_EW = (-3 * s_2) * w_T3 + (-3 * s_3) * w_Y` across all 256 cuts (`64` cuts each for `(+-3, +-3)`).
  - `Z_GUT = (5*T3 - 3*Y)/8` is strictly day-invariant (`128` cuts, including both `T_bip` where `(o_2, o_3) = (1, 1)` and `T_hub` where `(o_2, o_3) = (1, 1)`) iff `o_2 == o_3` (edges `(4, 2)` and `(4, 5)` both point outward from hub `4` or both point inward to hub `4`). When `o_2 != o_3` (`128` cuts), `T_EW = +-3 * (w_T3 - w_Y)` and `5*T3 + 3*Y` is invariant.
- **Room (`T_room^2 = 10`):**
  - `u_4` (`(5, 6)`): `(1/2) * v_1D = (1, 3/2, 2, 3, 5/2, 0, 0, 0)`, square `5`, lying purely along the 1D complement `v_1D` of `blind(5)` in `A_4`.
  - `u_5` (`(6, 7)`): `-(3/2) n_7 - n_8 - (1/2)(-THETA)`, square `3`, purely in `blind(5) = A_3`.
  - `u_6` (`(7, 8)`): `-n_8 - (1/2)(-THETA)`, square `3/2`, purely in `blind(5) = A_3`.
  - `u_7` (`(0, 8)`): `+(1/2)(-THETA)`, square `1/2`, purely in `blind(5) = A_3`.
  - Therefore **across ALL 256 cuts**, `T_room` splits orthogonally between `blind(5) = A_3` and `v_1D` with exact constant squared norms **`(T_A3^2, T_1D^2) = (5, 5)`** (`256 of 256` cuts). `T_1D = +-(1/2) v_1D` (128 cuts each, switched by edge `(5, 6)`), and `T_A3` takes 8 distinct vectors (32 cuts each). `heavy - light` (`w_HML`) is invariant in `128` cuts iff `o_3 != o_4` (edges `(4, 5)` and `(5, 6)` opposite, as in `T_bip`).

### 3. Exact gauge & gravitational anomaly sums, `halfF`, and `E13_Phi8`

- **Four matter copies and four mirror copies (`computed`):**
  - On each of the 4 matter copies `(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)` (16 roots each) and each of the 4 mirror copies:
    `sum(Y) = sum(Y^3) = sum(T3^2 * Y) = sum((c1^2 + c1*c2 + c2^2) * Y) = sum(Q) = sum(Q^3) = sum(Z_GUT) = sum(Z_GUT^3) = sum(T3^2 * Z_GUT) = sum(C2_col * Z_GUT) = 0`.
  - For `B - L = bl3 / 3` (`v[4] - (2/3) v[3]`): copies 1, 2, 3 each give `(sum_BL, sum_BL3, sum_T3sq_BL, sum_C2col_BL) = (4, 2, 1/2, 3)`, while copy 4 `(-3,-2,-1)` gives `(-12, -12, -3/2, -9)` (shifted by `-1` on every member because `v[3]` shifts by `-6`). Over all 64 matter roots, `sum_BL = 0`, `sum_T3sq_BL = 0`, `sum_C2col_BL = 0`, and `sum_BL3 = -6` (cancelling against `+6` on the 64 mirror roots).
  - For `heavy - light` (`v[5] - (2/3) v[3]`): takes exact textbook `SO(10)` `B - L` values `(+1/3, +1/3, -1/3, -1/3, -1, -1, +1, +1)` on `(u, d, u^c, d^c, nu, e, e^c, nu^c)` identically across all 4 matter copies, with all four anomaly sums equal to `0` on every single copy!
- **Non-matter sectors (`computed`):** On `weakpair` (24), `coltrip` (36), `leptoquark` (12), `slab5` (20), `carriers` (8), and `nocharge` (12), every single one of those anomaly sums (`Y, Y^3, T3^2 Y, C2_col Y, Q, Q^3, Z_GUT, Z_GUT^3, BL, BL^3, HML, HML^3`, etc.) is identically `0`.
- **`halfF` on the 64 matter roots (`computed`):** Swaps `u <-> d`, `u^c <-> d^c`, `nu <-> e`, `nu^c <-> e^c` across copies `1 <-> 2` (`frame_step = 0`) and `3 <-> 4` (`frame_step = +-1`):
  - `d_Q = +-1` on every member (`-1` for `u->d, nu->e, d^c->u^c, e^c->nu^c`; `+1` for inverses).
  - `d_Z_GUT = +-5/8` on weak doublets (`u <-> d`, `nu <-> e`) and `+-3/8` on weak singlets (`u^c <-> d^c`, `nu^c <-> e^c`).
  - `d_BL` (`bl3/3`): on `1 <-> 2`, `0` on doublets and `+-1` on singlets; on `3 -> 4`, `-1` on doublets and `0` or `-2` on singlets (negated for `4 -> 3`).
  - `d_HML` (`heavy - light`): identically **`0` on all 64 matter roots and all 240 roots of E8** (`w_HML` is orthogonal to all 5 mirrors of `halfF`).
- **`E13_Phi8` `x`-parts along the 8-cycle `b0 -> b2 -> b3 -> b1 -> -b0` (`computed`):**
  - `b0`: `x = [1,0,0,0,0,0,0,0]` (`sq = 2`), `c=(2,-1), T3=0, Y=0, Q=0, Z_GUT=0, bl3/3=0, HML=0`.
  - `b2`: `x = [2,3,5,7,5,4,3,1]` (`sq = 4`), `c=(-1,1), T3=-1/2, Y=-5/6, Q=-4/3, Z_GUT=0, bl3/3=1/3, HML=-2/3`.
  - `b3`: `x = [2,4,4,7,6,4,2,1]` (`sq = 4`), `c=(0,-1), T3=1/2, Y=1/6, Q=2/3, Z_GUT=1/4, bl3/3=4/3, HML=-2/3`.
  - `b1`: `x = [3,3,5,6,5,4,3,2]` (`sq = 4`), `c=(1,1), T3=0, Y=0, Q=0, Z_GUT=0, bl3/3=1, HML=0`.

## Failed predictions

1. **P2 (Room split across 256 cuts) FAILED:** Predicted `(T_A3^2, T_1D^2) = (5, 5)` would NOT be constant across all 256 cuts. In fact, `(T_A3^2, T_1D^2) = (5, 5)` holds in **all 256 of 256 cuts**, because `T(orient)` is an exact signed sum of 8 mutually orthogonal edge vectors `u_0..u_7` where edge `(5, 6)` maps purely into `v_1D` (square `5`) and edges `(6, 7), (7, 8), (0, 8)` map purely into `blind(5) = A_3` (squares `3, 3/2, 1/2`, sum `5`).
2. **P2 (Electroweak and Colour single-edge switches) FAILED IN PART:** Predicted edge `(4, 2)` alone switches `Z_GUT` kept vs `Z_alt` kept, and edge `(3, 4)` alone switches `c1 - c2` vs `2*c1 + c2`. In fact, each single edge flips ONE orthogonal coordinate (`(4, 2)` flips `c_T3`; `(4, 5)` flips `c_Y`; `(1, 3)` flips `c1`; `(3, 4)` flips `c1 + 2*c2`), so **the XOR (relative orientation) of `(4, 2)` and `(4, 5)`** switches `Z_GUT` vs `Z_alt`, and **the XOR of `(1, 3)` and `(3, 4)`** switches `c1 - c2` vs `2*c1 + c2`.
3. **P3 (`halfF` shift of `bl3/3`) FAILED IN DETAIL:** Predicted `d_BL` would be `0` on `1 <-> 2` and `+-1` on `3 <-> 4`. In fact, `bl3/3 = Y + (1/6) v[3]` changes by `+-1` on weak singlets even in `1 <-> 2`, and by `0, -1, -2` (`3 -> 4`) or `0, +1, +2` (`4 -> 3`). Instead, it is `heavy - light` (`v[5] - (2/3) v[3]`) that has `d_HML = 0` identically on all 64 matter roots and all 240 roots.

## Slips

- Initial `run.py` failed two small bugs before completing (`ew_orth_null[0] == (F(-5, 3), F(1))` normalization in `nullspace`, and `str(fr(...))` in a print format string), and took 56.5 s because `find_linear_bit_dependence` recomputed `pair8` inside the `255 * 256` loop.
- After inspecting the first run's output (which revealed that `charges.bl3 / 3` does not match `SO(10)` `B - L` on `slab 6`, confirming `kept-and-persisting.md` line 412), `run.py` was extended to track `w_HML` (`heavy - light = v[5] - (2/3) v[3]`) alongside `w_BL` and precompute cut attributes for speed, then re-run cleanly in 3.04 s.

## Limits

- Purely exact linear algebra and finite enumeration over E8 (`240` roots), E9 (`256` acyclic orientations of `EDGES9`), and `E13_Phi8`'s 8-cycle; one round, not yet read by a hostile reader.
- All physics names (`weak`, `hyper_A`, `electric`, `Z_GUT`, `B - L`, `sin^2(theta_W) = 3/8`) are **put-in** readings or **textbook** comparisons marked **shape, not a result**; no experimental measurement is compared or touched.

