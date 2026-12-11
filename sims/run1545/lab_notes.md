# Run 1545 Lab Notes: `E_{10}` `A_9` (`SL(10)`) Level Decomposition (`l = 0..6`) and Clean-Crystal Web Bridge

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, plus exact `billiard_reduce` from `sims/run1515/run.py` / `sims/run1524/run.py`). Pure Python 3.9 stdlib (`int`, `fractions.Fraction`, `math`, `itertools`, `collections`, `json`). No `.venv`, no `numpy`, no `sympy`, no old-map files, no long dashes.

## Searched first

Carried from coordinator pre-run searches:
1. `"Weil Dirac dispersion A_9 level decomposition billiard entropy"` -> 0 records.
2. `"E11 Siegel mass rank 10 E21 entry 130 Poincare E12"` -> 0 records.
3. Prior clean-crystal records used: `CRY-297` (`run 1515`, `E_{10}` fundamental Weyl chamber `K_{10}`, billiard reduction, `to_web`), `CRY-304` (`run 1524`, `K_{10}` stabilizer orders and mass shells), `CRY-315` (`run 1530`, Peterson recursion and `W(D_7)` decomposition), `CRY-325` (`run 1540`, `M^2 = 120` census and Siegel-Vinberg bridge).

## What is put in

1. **`E_{10}` diagram and `A_9` (`SL(10)`) slicing (`tower/e8.py`, `tower/stack.py`):**
   - `E_{10}` has nodes `1..10` (`0`-based `0..9`): Bourbaki `E_8` (`1..8`), closing node `9` (the ninth mirror where the flat stack `E_9` meets `E_8`), and web node `10` hung on `9`.
   - Deleting node `2` (`alpha_2`, `0`-based `1`, connected only to hub `4`) leaves the pure straight `A_9` chain of `9` nodes.
   - Two equivalent linear orders for `A_9` (explicitly recorded side by side):
     * Bourbaki-increasing order `B = (1, 3, 4, 5, 6, 7, 8, 9, 10)` (`0`-based `[0, 2, 3, 4, 5, 6, 7, 8, 9]`), where `alpha_2` attaches to the 3rd node (hub `4`).
     * Gravity-line order `G = (10, 9, 8, 7, 6, 5, 4, 3, 1)` (`0`-based `[9, 8, 7, 6, 5, 4, 3, 2, 0]`), where `alpha_2` attaches to the 7th node (hub `4`).
   - The `A_9` level is `l = v_2` (`v10[1]`, the coefficient of `alpha_2`).
2. **Textbook inputs:**
   - Peterson root-multiplicity recursion for Kac-Moody algebras (`((v, v) - 2*height(v)) * c_v = sum_{v'+v''=v} (v', v'') * c_{v'} * c_{v''}`), evaluated on the unique `A_9`-anti-dominant representative `v_anti` of each `W(A_9) = S_{10}` orbit of `v^2 <= 2` weights at level `l` in order of decreasing `v^2` (`nrm = 2, 0, -2, ...`).
   - Exact Freudenthal weight-multiplicity formula and Weyl dimension formula for irreducible `A_9 = SL(10)` representations `V(p)`.
   - `W(E_{10})` billiard reduction (`billiard_reduce`) onto `K_{10}` (`C_{10} v <= 0`, `M^2 = -v^2 = 2*L*f - pair_8(x, x)`).
3. **Clean-crystal web & `E_8` SM coordinates (`tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`):**
   - Web coordinates `(x, L, f)` with `L = v_{10}`, `f = v_9 - v_{10}`, `x = v[:8] - v_9 * DELTA[:8]`, `h_x = pair_8(x, x)/2`, `nrm = pair_8(x, x) - 2*L*f = -M^2`.
   - Matter parity `P_F = (-1)^{v_6} == (-1)^{pair_8(x, alpha_2 + alpha_5)}` (`n_2^2 * n_5^2`), plus `tower/standard_model.py` groups, blocks, and matter copies on `L = 0, f = 0` (`E_8`).
   - Physics labels (`11D supergravity`, `3-form`, `6-form`, `dual graviton`, `SL(10)`, `matter parity`, `mass shell`) are marked **shape, not a result**.

## Predictions (stated before running `sims/run1545/run.py`)

- **P1 (Exact Peterson multiplicities and `A_9` irrep decomposition at `l = 0, 1, 2, 3`):**
  - `l = 0`: `45` positive roots of `A_9`, all `nrm = 2`, `mult = 1`.
  - `l = 1`: single `A_9` irrep `[0, 0, 1, 0, 0, 0, 0, 0, 0]` (in `G` order; `[0, 0, 0, 0, 0, 0, 1, 0, 0]` in `B` order), `Lambda^3`, dim `120`, all `nrm = 2`, `mult = 1`, outer multiplicity `1`.
  - `l = 2`: single `A_9` irrep `[0, 0, 0, 0, 0, 1, 0, 0, 0]` (in `G` order), `Lambda^6`, dim `210`, all `nrm = 2`, `mult = 1`, outer multiplicity `1`, zero imaginary roots (`nrm <= 0`).
  - `l = 3`: single `A_9` irrep `[1, 0, 0, 0, 0, 0, 0, 1, 0]` (in `G` order, `(8, 1)` Young tableau, dim `440`), with `360` real roots (`nrm = 2`, `mult = 1`) and `10` null weights `[0, 0, 0, 0, 0, 0, 0, 0, 1]` (`Lambda^9`, `nrm = 0`) each having root multiplicity `mult = 8` from Peterson, matching the inner weight multiplicity `8` of `Lambda^9` inside `(8, 1)` so `Lambda^9` has exact **outer multiplicity `8 - 8 = 0`**. No `nrm <= -2` roots exist at `l = 3`.
- **P2 (Exact web-shell bridge `(L, f)` and `E_8` slice `28 + 56 + 28 + 8 = 120`):**
  - Restricting to `L = 0, f = 0` (`E_8`, `v_9 = v_{10} = 0`) slices `l = 0, 1, 2, 3` into **`28 + 56 + 28 + 8 = 120`** positive roots of `E_8` (`A_7`, `Lambda^3(8)`, `Lambda^6(8)`, `Lambda^1(8)`), with zero `nrm = 0` weights in `E_8`.
  - Slicing by `L = v_{10}`: `L = 1` carries `9` roots of `l = 0`, `36 = binom(9, 2)` roots of `l = 1`, `126 = binom(9, 5)` roots of `l = 2`, and `360` (or exact slice!) of `l = 3` (including `8` `nrm = 0` null weights in the `L = 0` or `L = 1` stack).
- **P3 (Higher `A_9` levels `l = 4, 5, 6`, first `nrm = -2` multiplet, and `K_{10}` orbits):**
  - By `nrm = p^T C_{A9}^{-1} p - l^2 / 10`, `nrm = -2` (`M^2 = 2`) cannot occur at `l = 4` (`nrm >= -1.6`) or `l = 5` (`nrm >= -2.5` with `sum j p_j == 5 mod 10` allowing only `p = omega_5` at `nrm = 0` or `p = 0` disallowed by `10`-ality). Thus `nrm = -2` (`M^2 = 2`) first becomes algebraically possible at **`l = 6`** (`p = omega_8 = Lambda^8`, dim `45`, `nrm = -2`).
  - All `nrm = 0` weights at `l = 3` reduce via `billiard_reduce` to the `K_{10}` null ray `DELTA10`, and any `nrm = -2` weights at `l = 6` reduce to `w_{10}` (`M^2 = 2`).

---

## Results (computed by `python3 sims/run1545/run.py`, `0.733s`, exit code `0`)

### Part 1: Exact Peterson Multiplicities and `A_9` Irrep Decomposition (`l = 0..6`)
- **P1 HELD IDENTICALLY:**
  - `l = 0`: `45` positive roots of `A_9`, all `nrm = 2, mult = 1`.
  - `l = 1`: `1 * [0, 0, 1, 0, 0, 0, 0, 0, 0]` (`p_B = [0, 0, 0, 0, 0, 0, 1, 0, 0]`, `Lambda^3`, dim `120`, `nrm = 2, mult = 1`).
  - `l = 2`: `1 * [0, 0, 0, 0, 0, 1, 0, 0, 0]` (`p_B = [0, 0, 0, 1, 0, 0, 0, 0, 0]`, `Lambda^6`, dim `210`, `nrm = 2, mult = 1`), zero imaginary roots.
  - `l = 3`: `1 * [1, 0, 0, 0, 0, 0, 0, 1, 0]` (`p_B = [0, 1, 0, 0, 0, 0, 0, 0, 1]`, `(8, 1)` dual graviton shape, dim `440`, `nrm_hw = 2`), consisting of `360` real roots (`nrm = 2, mult = 1`) and `10` null weights `q_G = [0, 0, 0, 0, 0, 0, 0, 0, 1]` (`Lambda^9`, `nrm = 0`) each with Peterson multiplicity **`8`** matching the inner multiplicity **`8`** inside `(8, 1)`, giving exact outer multiplicity **`8 - 8 = 0`** for `Lambda^9`.
- **Higher levels `l = 4, 5, 6` (P3):**
  - `l = 4` (`1,210` dim, `895` distinct vectors): `1 * 1,155 [0,0,1,0,0,0,0,0,1]` (`nrm_hw = 2`, `840` real + `45` null `q_G = [0,1,0,0,0,0,0,0,0]` with inner mult `7`) + `1 * 55 [2,0,0,0,0,0,0,0,0]` (`Sym^2(10)`, `nrm_hw = 2`, `10` real + `45` null with inner mult `1`). On `q_G = [0,1,0,0,0,0,0,0,0]` (`nrm = 0`, `45` vectors), Peterson gives `mult = 8 = 7 + 1`, so `Lambda^2` has outer mult `0`. Zero `nrm <= -2` roots.
  - `l = 5` (`3,696` dim, `1,932` distinct vectors): `1 * 1,848 [1,0,0,1,0,0,0,0,0]` (`nrm_hw = 2`, `840` real + `252` null `q_G = [0,0,0,0,1,0,0,0,0]` with inner mult `4`) + `1 * 1,848 [0,0,0,0,0,1,0,0,1]` (`nrm_hw = 2`, `840` real + `252` null with inner mult `4`). On `Lambda^5` (`nrm = 0`, `252` vectors), Peterson gives `mult = 8 = 4 + 4`, outer mult `0`. Zero `nrm <= -2` roots.
  - `l = 6` (`12,650` dim, `4,765` distinct vectors): **four irreps, ALL with `outer_mult = 1`:**
    * `1 * 8,250 [0,1,0,0,0,1,0,0,0]` (`nrm_hw = 2`),
    * `1 * 3,200 [1,0,0,0,0,0,0,1,1]` (`nrm_hw = 2`),
    * `1 * 1,155 [1,0,0,0,0,0,1,0,0]` (**first `nrm_hw = 0` irrep with `outer_mult = 1`**),
    * `1 * 45 [0,0,0,0,0,0,0,1,0]` (`Lambda^8`, **first `nrm_hw = -2` (`M^2 = 2`) irrep**, `outer_mult = 1`, with root multiplicity **`20 + 16 + 7 + 1 = 44`** on each of its `45` weights).
    * On `q_G = [0,0,0,0,0,0,0,0,2]` (`2*DELTA10`, `nrm = 0`, `10` vectors), Peterson gives `mult = 8` (all `8` absorbed by `3,200`, outer mult `0`); on `q_G = [1,0,0,0,0,0,1,0,0]` (`DELTA10` orbit, `nrm = 0`, `840` vectors), Peterson gives `mult = 8 = 5 + 2 + 1`.
  - Sample `nrm = 4` Peterson checks at `l = 1` (`p_G = [1,1,0,0,0,0,0,0,0]`) and `l = 2` (`p_G = [1,0,0,0,1,0,0,0,0]`) both give `c = 0`.

### Part 2: Web-Shell Bridge (`L, f, h_x, P_F, K_{10}`) and `E_8` SM Slicing
- **P2 (`E_8` slice): HELD IDENTICALLY:** `L = 0, f = 0` slices `l = 0, 1, 2, 3` into **`28 + 56 + 28 + 8 = 120`** positive roots of `E_8`.
  - Under `tower/standard_model.py` (`shape, not a result`), each of the three sixteen-copies `(1,0,0), (1,1,0), (1,1,1)` splits across `l = (0, 1, 2, 3)` as **`5 + 10 + 1 + 0`** (`l=0`: `3*d + e^c + nu^c`; `l=1`: `3*u + 3*u^c + 3*d^c + e`; `l=2`: `nu`), whereas the positive `mirror:(3,2,1)` roots (negatives of `(-3,-2,-1)`) split in reverse as **`0 + 1 + 10 + 5`**.
  - Verified `(-1)^{v_6} == (-1)^{pair_8(x, alpha_2 + alpha_5)}` (`P_F`) identically on all roots.
- **P2 (`L`-slicing of `l = 0..3`):**
  - `l = 0`: `L = 0`: `36` (`28` at `f = 0`, `8` at `f = 1`); `L = 1`: `9` (`1` at `f = -1` = `alpha_{10}`, `8` at `f = 0`).
  - `l = 1`: `L = 0`: `84` (`56` at `f = 0`, `28` at `f = 1`); `L = 1`: `36` (`28` at `f = 0`, `8` at `f = 1`).
  - `l = 2`: `L = 0`: `84` (`28` at `f = 0`, `56` at `f = 1`); `L = 1`: `126` (`56` at `f = 0`, `70` at `f = 1`).
  - `l = 3` (`370` distinct, `440` dim):
    * `L = 0`: `73` distinct (`80` dim: `8` at `f = 0`, `56` real + `1` null (`mult = 8`, `DELTA10`) at `f = 1`, `8` at `f = 2`),
    * `L = 1`: **`261` distinct (`324` dim**: `56` real + `1` null (`mult = 8`) at `f = 0`, `168` real + `8` null (`mult = 8` each, `64` dim) at `f = 1`, `28` real at `f = 2`),
    * `L = 2`: **`36` real (`36` dim**: `8` at `f = 0`, `28` at `f = 1`).
- **Imaginary roots and `K_{10}` billiard reduction:**
  - All `nrm = 0` weights in `l = 3, 4, 5, 6` (`10 + 45 + 252 + 840 = 1,147` vectors) reduce to `DELTA10` (`mult = 8` each), and the `10` vectors `[0,0,0,0,0,0,0,0,2]` at `l = 6` reduce to `2 * DELTA10` (`mult = 8` each).
  - At `l = 3`, the `10` null weights of `Lambda^9` lie `1` at `(L=0, f=1, h_x=0, P_F=+1)` (`DELTA10` itself), `1` at `(L=1, f=0, h_x=0, P_F=+1)`, and `8` at `(L=1, f=1, h_x=1)` (`3` with `P_F=+1`, `5` with `P_F=-1`).
  - At `l = 6`, all `45` `nrm = -2` (`M^2 = 2`) weights of `Lambda^8` reduce to **`w_9`** (`a = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0]`, `L = 1, f = 1, h_x = 0`, NOT `w_{10}`), each with root multiplicity `44`, slicing across web `(L, f, h_x)` as `1` at `(1, 1, 0)` + `8` at `(1, 2, 1)` + `8` at `(2, 1, 1)` + `28` at `(2, 2, 3)` (`P_F`: `20 (+1) / 25 (-1)`).

## Failed predictions, slips, and limits

- **Failed predictions:**
  1. **P2 (`L = 1` count at `l = 3`):** Expected `360` (or exact slice) at `L = 1` for `l = 3` with `8` null weights in `L = 0` or `L = 1`; exact result is `L = 0` holds `73` distinct (`80` dim, `1` null), `L = 1` holds **`261` distinct (`324` dim, `9` null)**, and **`L = 2` holds `36` real roots** (`36` dim).
  2. **P3 (`w_{10}` vs `w_9` for `M^2 = 2`):** Pre-run text carelessly wrote `w_{10}` for the `M^2 = 2` `K_{10}` orbit; in `E_{10}`, `w_{10} = DELTA10` (`M^2 = 0`), whereas the unique `M^2 = 2` `K_{10}` orbit is **`w_9`** (`a = [0,0,0,0,0,0,0,0,1,0]`, `L = 1, f = 1`).
- **Slips during development (caught and fixed before final run):**
  1. Initial `run.py` populated `c_dict[0]` with only the `45` positive `A_9` roots `u` (`c = 1`), omitting `d * u` (`d >= 2`, `c = 1/d`). Because `l = 0` is divisible by every `d >= 2`, this omitted `2 * alpha` (`l1 = 0`) + `2 * (DELTA10 - alpha)` (`l2 = 6`) when evaluating `2 * DELTA10` at `l = 6` (giving `34/5` instead of `8`). Adding `d * u` (`d = 2..15`) to `c_dict[0]` fixed this immediately and all assertions pass.
  2. Initial `run.py` referenced `standard_model.build()["inst_of"]`; `standard_model.page_data()` provides the exact per-root `"rows"` table cleanly.
- **Limits:**
  1. Exact Peterson + Freudenthal decomposition is computed for `l = 0..6`; `l >= 7` (`nrm <= -4` or higher outer multiplicities) is not computed in this run.
  2. All physics labels (`11D supergravity`, `3-form`, `6-form`, `dual graviton`, `SL(10)`, `matter parity`, `mass shell`) are **shape, not a result**; no experimental measurement is touched.
