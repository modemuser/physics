# Run 1547 Lab Notes: `E_{10}` Level Decompositions (`A_9` `l = 7..8`, `D_9` `l = 0..3`, `E_6 x A_3` `l = 0..3`) and Clean-Crystal Web Bridge

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, plus exact `billiard_reduce` and `K_{10}` coweight notation from `sims/run1515/run.py`, `sims/run1524/run.py`, `sims/run1545/run.py`). Pure Python 3.9 stdlib (`int`, `fractions.Fraction`, `math`, `itertools`, `collections`, `json`). No `.venv`, no `numpy`, no `sympy`, no old-map files, no long dashes.

## Searched first

Carried from coordinator pre-run searches:
1. `"Kramers Berry nodal line D_9 E_6 A_3 Pesin Poincare E38"` -> 0 records.
2. `"7704 W(E8) level 2 parity trace order 3 torus A_9 level 7"` -> 0 records.
3. Prior clean-crystal records built on: `CRY-297` (`run 1515`), `CRY-304` (`run 1524`), `CRY-325` (`run 1540`), `CRY-331` (`run 1545`).

## What is put in

1. **`E_{10}` diagram (`tower/e8.py`, `tower/stack.py`):**
   - `E_{10}` has Bourbaki nodes `1..10` (`0`-based `0..9`): `E_8` (`1..8`), closing node `9` (the ninth mirror where the flat stack `E_9` meets `E_8`), and web node `10` hung on `9` (`C_{10} = stack.C10`).
   - Three level decompositions (`shape, not a result`):
     * **`A_9` (`SL(10)`):** deleting node `2` (`alpha_2`, `0`-based `1`, attached only to hub `4`), level `l = v_2`. Gravity-line order `G = (10, 9, 8, 7, 6, 5, 4, 3, 1)` (`0`-based `[9, 8, 7, 6, 5, 4, 3, 2, 0]`) and Bourbaki order `B = (1, 3, 4, 5, 6, 7, 8, 9, 10)`. Push `sims/run1545/run.py` to `l = 7` (and `l = 8` if total runtime stays fast).
     * **`D_9` (`SO(18)`):** deleting node `1` (`alpha_1`, `0`-based `0`, attached only to `alpha_3`), level `l_{D9} = v_1`, on nodes `D9 = (10, 9, 8, 7, 6, 5, 4, 3, 2)` (`0`-based `[9, 8, 7, 6, 5, 4, 3, 2, 1]`), where `alpha_1` attaches to node `8` of `D_9` (`alpha_3`, `D9[7]`). Compute `l_{D9} = 0, 1, 2, 3` (and `4` if fast).
     * **`E_6 x A_3`:** deleting node `7` (`alpha_7`, `0`-based `6`), level `l_{E6A3} = v_7`, splitting `E_{10}` into `E_6` on `(1, 2, 3, 4, 5, 6)` (`0`-based `[0..5]`, attached at `alpha_6`) and `A_3` (`SU(4) ~ SO(6)`) on `(8, 9, 10)` (`0`-based `[7, 8, 9]`, attached at `alpha_8`). Compute `l_{E6A3} = 0, 1, 2, 3` (and `4` if fast).
2. **Textbook inputs:**
   - Peterson Kac-Moody root-multiplicity recursion evaluated on the unique anti-dominant representative of each Weyl orbit of `v^2 <= 2` weights at level `l`, processed in increasing height `sum(v_anti)` (with `d * u` pre-populated for real roots `u` at `d | l` and at `l = 0`).
   - Exact Freudenthal weight-multiplicity formula and Weyl dimension formula for `A_9`, `D_9`, and `E_6 x A_3`.
   - `W(E_{10})` billiard reduction (`billiard_reduce`) onto `K_{10} = {v : C_{10} v <= 0}` (`a = -C_{10} v`, `M^2 = -v^2 = 2*L*f - pair_8(x, x)`).
3. **Clean-crystal web & `E_8` SM coordinates (`tower/stack.py`, `tower/standard_model.py`):**
   - Web coordinates `(x, L, f)`: `L = v_{10}`, `f = v_9 - v_{10}`, `x = v[:8] - v_9 * DELTA[:8]`, `h_x = pair_8(x, x)/2`, `nrm = 2*h_x - 2*L*f = -M^2`.
   - Matter parity `P_F = (-1)^{v_6} == (-1)^{pair_8(x, alpha_2 + alpha_5)}`, and `tower/standard_model.py` (`group`, `COPY`, `member`, `storey`, `BLOCK`).
   - All physics labels (`SL(10)`, `SO(18)`, `E_6`, `11D`, `spinor`, `dual graviton`, `generation`, `matter parity`, `mass shell`) are marked **shape, not a result**.

## Predictions (stated before running `sims/run1547/run.py`)

- **P1 (`A_9` levels `l = 7` and `l = 8`):**
  - `l = 7` introduces the first `M^2 = 4` (`nrm = -4`) irrep OR `outer_mult >= 2` irrep (to be determined via exact Peterson + Freudenthal), with `M^2 = 2` multiplets reducing to `w_9` (`mult = 44`) and any `M^2 = 4` reducing to `w_8` or `2*w_9` (`mult = 206` or `192`).
  - `P_F` (`(-1)^{v_6}`) splits on the new timelike irreps will be computed explicitly.
- **P2 (`D_9` / `SO(18)` level decomposition, `l_{D9} = v_1 = 0, 1, 2` and `3`):**
  - `l = 0`: `72` positive roots of `D_9` (`adj(SO(18)) = 153`, `nrm = 2`).
  - `l = 1`: single `256`-dim chiral half-spinor of `SO(18)` (`nrm_hw = 2`; check whether it contains `nrm = 0` or `nrm = -2` weights).
  - `l = 2`: contains `Lambda^k(18)` antisymmetric tensors including `nrm = 0` and `nrm = -2` (`w_9`) weights.
  - Inside `E_8` (`L = 0, f = 0`), `l_{D9} = 0, 1, 2` slices `120 = 42 (D_7) + 64 (spinor) + 14 (vector)`, and also slices the three sixteen-copies `(1,0,0), (1,1,0), (1,1,1)`.
- **P3 (`E_6 x A_3` level decomposition, `l_{E6A3} = v_7 = 0, 1, 2` and `3`):**
  - `l = 0`: `36` (`E_6`) + `6` (`A_3`) = `42` positive roots.
  - `l = 1`: `(27, 4)` (or `(27bar, 4)`), `108` real roots (`mult = 1`).
  - `l = 2`: contains `(27bar, 6)` (`162` real roots) plus null/imaginary weights at `l = 2` (or `l = 3`), cleanly separating `E_8`'s `E_6` generation structure (`36 + 1 + 27*2 + 27 + 2 = 120`) from the `A_3` `{8, 9, 10}` web tail.

---

## Results (computed by `python3 sims/run1547/run.py`, `5.392s`, exit code `0`)

### Part 1: `A_9` (`SL(10)`) pushed to `l = 7` and `l = 8`
- Levels `l = 0..6` match `sims/run1545/run.py` identically (`0.364s` cumulative through `l = 6`).
- **`l = 7`** (`10,540` distinct vectors, `46,200` root-space dim, `0.701s`, `7` irreps):
  1. `1 * 19,800` (`p_G = [0,0,0,1,0,0,1,0,0]`, `p_B = [0,0,1,0,0,1,0,0,0]`, `nrm_hw = 2`, `P_F: 9900/9900`)
  2. `1 * 13,860` (`p_G = [1,1,0,0,0,0,0,1,0]`, `p_B = [0,1,0,0,0,0,0,1,1]`, `nrm_hw = 2`, `P_F: 6930/6930`)
  3. `1 * 6,160` (`p_G = [0,0,1,0,0,0,0,0,2]`, `p_B = [2,0,0,0,0,0,1,0,0]`, `nrm_hw = 2`, `P_F: 3080/3080`)
  4. `1 * 4,950` (`p_G = [0,0,1,0,0,0,0,1,0]`, `p_B = [0,1,0,0,0,0,1,0,0]`, `nrm_hw = 0`, `K_{10} = DELTA10`, `P_F: 2475/2475`)
  5. `1 * 540` (`p_G = [2,0,0,0,0,0,0,0,1]`, `p_B = [1,0,0,0,0,0,0,0,2]`, `nrm_hw = 0`, `K_{10} = DELTA10`, `P_F: 270/270`)
  6. **`2 * 440`** (`p_G = [0,1,0,0,0,0,0,0,1]`, `p_B = [1,0,0,0,0,0,0,1,0]`, `nrm_hw = -2`, `M^2 = 2`, `K_{10} = w_9`, `P_F: 220/220` per copy) -> **VERY FIRST `outer_mult >= 2` irrep in `A_9` (`outer_mult = 2`)**.
  7. **`1 * 10`** (`p_G = [1,0,0,0,0,0,0,0,0]`, `p_B = [0,0,0,0,0,0,0,0,1]`, `nrm_hw = -4`, `M^2 = 4`, `K_{10} = w_1`, `P_F: 5/5`) -> **VERY FIRST `M^2 = 4` (`nrm = -4`) irrep in `A_9`**.
  - Imaginary root summary at `l = 7`:
    * `nrm = 0` (`DELTA10`): `2,610` vectors (`1,305 (+1) / 1,305 (-1)`), `mult = 8` each.
    * `nrm = -2` (`M^2 = 2`, `w_9`, `L = 1, f = 1`): `360` vectors (`180 (+1) / 180 (-1)`), `mult = 44` each (`14 + 14 + 7 + 6 + 1 + 2*1 = 44`).
    * `nrm = -4` (`M^2 = 4`, `w_1`, `L = 2, f = 2`, stab `D_9`): `10` vectors (`5 (+1) / 5 (-1)`), `mult = 192` each (`48 + 63 + 28 + 27 + 9 + 2*8 + 1 = 192`).
- **`l = 8`** (`24,345` distinct vectors, `178,530` root-space dim, `1.671s`, `10` irreps):
  - Six `outer_mult = 1` irreps: `83,160` (`nrm=2`, `41560/41600`), `31,185` (`nrm=2`, `15585/15600`), `9,240` (`nrm=2`, `4600/4640`), `4,950` (`nrm=2`, `2450/2500`), `6,930` (`nrm=0`, `3490/3440`), `1,485` (`nrm=2`, `735/750`).
  - Four `outer_mult = 2` irreps: **`2 * 17,280`** (`p_G = [1,0,0,1,0,0,0,0,1]`, `nrm_hw = 0`, `8640/8640`), **`2 * 2,310`** (`p_G = [0,0,0,0,1,0,0,0,1]`, `nrm_hw = -2`, `w_9`, `1150/1160`), **`2 * 990`** (`p_G = [1,0,1,0,0,0,0,0,0]`, `nrm_hw = -2`, `w_9`, `490/500`), **`2 * 210`** (`p_G = [0,0,0,1,0,0,0,0,0]`, `Lambda^4`, `nrm_hw = -4`, `M^2 = 4`, `w_1`, `110/100`).
  - Imaginary root summary at `l = 8`: `6,300` `DELTA10` (`mult=8`, `3340/2960`), `45` `2*DELTA10` (`mult=8`, `45/0`), `1,620` `w_9` (`mult=44`, `760/860`), `210` `w_1` (`mult=192`, `110/100`).
- **Why `P_F` splits 50/50 on every odd `l` in `A_9` (and not even `l`):** Swapping the two `5`-blocks `{1..5} <-> {6..10}` in `S_{10} = W(A_9)` gives `v_6(x) + v_6(sigma(x)) = 3*l`, so odd `l` reverses `P_F` on every weight while even `l` preserves `P_F`.

### Part 2: `D_9` (`SO(18)`, deleting node `1`, `l_{D9} = v_1 = 0..4`)
- `l_{D9} = 0`: `72` positive roots of `D_9` (`nrm = 2, mult = 1`).
- `l_{D9} = 1`: `1 * 256` (`[0,0,0,0,0,0,0,0,1]`, `omega_9`, chiral half-spinor `256'`, `nrm = 2, mult = 1` on all `256` weights; `P_F: 128/128`; zero `nrm <= 0` weights).
- `l_{D9} = 2`: `1 * 816` (`[0,0,1,0,0,0,0,0,0]`, `Lambda^3(18)`, `nrm_hw = 2`, `P_F: 400/416`): `672` real roots + `18` null `omega_1` (`18`, `DELTA10`, `mult = 8 = 8`, outer mult `0`, `P_F: 10/8`). Zero `nrm <= -2` weights.
- `l_{D9} = 3`: `1 * 4,352` (`[1,0,0,0,0,0,0,0,1]`, `omega_1 + omega_9`, `nrm_hw = 2`, `P_F: 2176/2176`): `2,304` real roots + `256` null `omega_8` (`DELTA10`, `mult = 8 = 8`, outer mult `0`, `P_F: 128/128`). Zero `nrm <= -2` weights.
- `l_{D9} = 4` (`9,571` distinct, `30,192` dim): `1 * 18,564` (`[0,0,0,0,0,1,0,0,0]`, `Lambda^6(18)`, `nrm_hw = 2`) + `1 * 11,475` (`[1,0,1,0,0,0,0,0,0]`, `nrm_hw = 2`) + **`1 * 153`** (`[0,1,0,0,0,0,0,0,0]`, `Lambda^2(18)`, `nrm_hw = -2`, `M^2 = 2`, `w_9`, `P_F: 73/80`). First `nrm = -2` (`w_9`, `144` vectors, `mult = 44`, `P_F: 64/80`) and first `nrm = -4` (`w_1`, `1` vector `[0,...,0]`, `mult = 192 = 84 + 99 + 9`, `P_F: 1/0`, outer mult `0`).
- `E_8` (`L = 0, f = 0`) slice under `D_9`: **`42 + 64 + 14 = 120`** (`v_1 = 0, 1, 2`), splitting each sixteen-copy `(1,0,0), (1,1,0), (1,1,1)` as **`8 + 8 + 0`** (`2u+2d+u^c+d^c+e^c+nu^c` at `v_1 = 0`, `u+d+2u^c+2d^c+e+nu` at `v_1 = 1`) and `mirror:(3,2,1)` as `0 + 8 + 8`.

### Part 3: `E_6 x A_3` (deleting node `7`, `l_{E6A3} = v_7 = 0..6`)
- `l_{E6A3} = 0`: `36` (`E_6`) + `6` (`A_3`) = `42` positive roots (`nrm = 2, mult = 1`).
- `l_{E6A3} = 1`: `1 * (27, 4bar)` (`[1,0,0,0,0,0],[0,0,1]`, `108` real roots, `nrm = 2, mult = 1`, `P_F: 44/64`).
- `l_{E6A3} = 2`: `1 * (27bar, 6)` (`[0,0,0,0,0,1],[0,1,0]`, `162` real roots, `nrm = 2, mult = 1`, `P_F: 66/96`). Zero `nrm <= 0` weights.
- `l_{E6A3} = 3` (`304` distinct, `332` dim): `1 * (78, 4)` (`[0,1,0,0,0,0],[1,0,0]`, `nrm_hw = 2`, `184/128`) + `1 * (1, 20bar)` (`[0,0,0,0,0,0],[0,1,1]`, `nrm_hw = 2`, `20/0`). Four null weights `(1, 4)` (`DELTA10`, `mult = 8 = 6 + 2`, outer mult `0`, `P_F: 4/0`).
- `l_{E6A3} = 4` (`567` distinct, `756` dim): `1 * (351, 1)` + `1 * (27, 15)` (`27` null weights `(27, 1)`, `mult = 8 = 5 + 3`, outer mult `0`).
- `l_{E6A3} = 5` (`1,296` distinct, `2,052` dim): `1 * (351', 4bar)` + `1 * (27bar, 20)` + **`1 * (27bar, 4bar)`** (`nrm_hw = 0`, `DELTA10`, `108` weights, `mult = 8 = 5 + 2 + 1`, `P_F: 44/64`).
- `l_{E6A3} = 6` (`2,666` distinct, `6,004` dim): `1 * (650, 6)` + `1 * (78, 10)` + `1 * (78, 10bar)` + `1 * (78, 6)` (`nrm_hw = 0`, `DELTA10`) + `1 * (1, 64)` + **`2 * (1, 6)`** (`nrm_hw = -2`, `M^2 = 2`, `w_9`, `outer_mult = 2`, `mult = 44 = 20 + 6 + 6 + 6 + 4 + 2*1`, ALL `6` weights have **`P_F = +1` (`6 / 0`)**).
- `E_8` (`L = 0, f = 0`) slice under `E_6 x A_3`: **`37 + 54 + 27 + 2 = 120`** (`v_7 = 0, 1, 2, 3`), keeping each sixteen-copy **100% whole**: `(1,0,0)` at `l = 0` (`36 + 1`), `(1,1,0)` and `(1,1,1)` at `l = 1` (`27 * 2`), `mirror:(3,2,1)` at `l = 2` (`27 * 1`), and `2` `nocharge` roots at `l = 3`.

---

## Failed predictions, slips, and limits

- **Failed predictions:**
  1. **P1 (`w_8` / `2*w_9` for `M^2 = 4`):** Predicted `M^2 = 4` reduces to `w_8` or `2*w_9` (`mult = 206` or `192`). In `E_{10}`, `w_8` has `M^2 = 6` (`v_2 = 9`) and `2*w_9` has `M^2 = 8` (`v_2 = 12`). All `M^2 = 4` weights at `l = 7` (`10`) and `l = 8` (`210`) reduce to **`w_1`** (`a = [1,0,...,0]`, `L = 2, f = 2`, stab `D_9`) with exact root multiplicity **`192`**. (The other `M^2 = 4` orbit `w_9 + w_{10}` has `v_2 = 9`.)
  2. **P2 (`nrm = -2` at `l_{D9} = 2`):** Predicted `l_{D9} = 2` already contains `nrm = -2` (`w_9`) weights. Exact result: `l_{D9} = 2` has zero `nrm <= -2` weights (`1 * 816` with `18` `nrm = 0` weights of `18` at outer mult `0`). `nrm = -2` (`1 * 153`, `w_9`) and `nrm = -4` (`w_1`, outer mult `0`) first appear at **`l_{D9} = 4`**.
  3. **P3 (null/imaginary weights at `l_{E6A3} = 2`):** Predicted null/imaginary weights at `l = 2` (or `l = 3`). Exact result: `l_{E6A3} = 2` has zero `nrm <= 0` weights; null weights (`(1, 4)`, outer mult `0`) first enter at `l = 3`, outer-mult-1 `nrm = 0` enters at `l = 5`, and `nrm = -2` (`2 * (1, 6)`, `w_9`) enters at `l = 6`.
- **Slips:** None in `run.py` logic; one minor `f`-string backslash syntax error in a one-line `results.json` inspection command in shell, immediately fixed.
- **Limits:** `A_9` computed through `l = 8` (`l >= 9`, including `w_9 + w_{10}` at `l = 9`, not run); `D_9` computed through `l = 4`; `E_6 x A_3` computed through `l = 6`. All physics labels remain **shape, not a result**; no experimental data is touched.
