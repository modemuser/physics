# Run 1550 Lab Notes: `E_{10}` `A_9` `l = 9`, `D_5 x A_4`, `E_7 x A_2`, `E_8 x A_1`, and `D_{gauge}(k)` `O(8, C)` Test

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/sixteen.py`, `tower/standard_model.py`, plus `sims/run1512/run.py`, `sims/run1543/run.py`, `sims/run1545/run.py`, `sims/run1546/run.py`, `sims/run1547/run.py`). Pure Python 3.9 stdlib only (`int`, `fractions.Fraction`, `math`, `cmath`, `collections`, `itertools`, `json`), with pure-Python floating Jacobi eigenvalues for `D_{gauge}(k)^2` and `D_{E8}(k)^2`. Zero long dashes; zero experimental comparisons.

## Searched first

Carried from coordinator pre-run searches:
1. `"A_9 level 9 E_7 A_2 D_8 A_1 D_gauge O(8,C) E_12 Siegel"` -> `0` records.
2. `"E_11 billiard Lyapunov Pesin E_22 M^2=160 Nielsen-Ninomiya anomaly Dirac recurrence"` -> `0` records.
3. Prior clean-crystal records built on: `CRY-331` (`run 1545`), `CRY-335` (`run 1547`), `CRY-336` (`run 1546`).

## What is put in

1. **`tower`'s own (`tower/e8.py`, `tower/stack.py`, `tower/standard_model.py`):**
   - `E_{10}` diagram (`C_{10} = stack.C10`, nodes `1..10` in Bourbaki order, `0`-indexed `0..9`: `E_8` on `0..7`, closing node `9` (the ninth mirror where `E_9` meets `E_8`) at `8`, web node `10` at `9`).
   - Web coordinates `(x, L, f)`: `L = v_{10}`, `f = v_9 - v_{10}`, `x = v[:8] - v_9 * DELTA[:8]`, `h_x = pair_8(x, x)/2`, `nrm = 2*h_x - 2*L*f = -M^2` (`M^2` is a label; `shape, not a result`).
   - Matter parity `P_F = (-1)^{v_6} == (-1)^{pair_8(x, alpha_2 + alpha_5)}` (`shape, not a result`), and `tower/standard_model.py` copy/group tables (`shape, not a result`).
   - Basis B representation `rho_B_q_root[r]` (`16 x 16` signed permutation matrices `hatT(r)` in `2^{1+8}_+ <= O(16)`) and `c_PF` from `sims/run1512/run.py`.
2. **Textbook:**
   - Peterson Kac-Moody root-multiplicity recursion, Freudenthal weight-multiplicity formula, Weyl dimension formula, and `W(E_{10})` billiard reduction onto `K_{10} = {v : C_{10} v <= 0}`.
   - Four maximal regular subalgebra decompositions of `E_{10}` (`shape, not a result`):
     * Part 1: `A_9` (`SL(10)`, `shape, not a result`), deleting node `2` (`0`-indexed `1`), `l = v_2`, pushed to `l = 9`.
     * Part 2a: `D_5 x A_4` (`SO(10) x SU(5)`, `shape, not a result`), deleting node `6` (`0`-indexed `5`), `l = n_6 = v_{10}[5]`, for `l = 0..5`.
     * Part 2b: `E_7 x A_2` (`shape, not a result`), deleting node `8` (`0`-indexed `7`), `l = n_8 = v_{10}[7]`, for `l = 0..4`.
     * Part 2c: `E_8 x A_1` (`shape, not a result`), deleting node `9` (`0`-indexed `8`), `l = n_9 = v_{10}[8] = L + f`, for `l = 0..2`.
   - Part 3: Root-sum bucket test `sum_{r+s=w, r!=s} (X_r^T X_s + X_s^T X_r)` on `V_+` (`G_r^+`), `V_-` (`G_r^-`), and full `16 x 16` `hatT(r)` for the `56` positive `P_F = +1` gauge roots (`shape, not a result`), cross-checked against the `64` positive `P_F = -1` matter roots (`shape, not a result`), and tested on all `120` positive `E_8` roots together; plus `G_0^\pm` and `D_{gauge}(k)^2`, `D_{E8}(k)^2` (`shape, not a result`) spectra at `3` generic `k` vectors and the linear `t -> 0` limit.

## Predictions (stated before running `sims/run1550/run.py`)

- **P1a (`E_{10}` `A_9` level `l = 9`, `shape, not a result`):**
  In `E_{10}` `A_9` (`SL(10)`) level `l = 9`, the second `M^2 = 4` orbit `w_9 + w_{10}` (`mult = 206`, stabilizer `E_8`) enters with nontrivial `outer_mult`, and the `P_F` split stays exact `50/50` on every `l = 9` irrep.
- **P1b (`E_{10}` `D_5 x A_4`, `E_7 x A_2`, `E_8 x A_1`, `shape, not a result`):**
  - Deleting node `6` (`alpha_6`, Bourbaki `1`-indexed) gives `D_5 x A_4` (`SO(10) x SU(5)`) with `l = n_6`, where every level `l` has `100%` pure `P_F = (-1)^l`, and `l = 1` is a single irrep of dim `80` (`(16, 5)` or `(16_bar, 5)` / `(16_bar, 5_bar)` depending on orientation).
  - Deleting node `8` gives `E_7 x A_2` (`l = n_8`), with `l = 1` = `(56, 3)` (or `(56, 3_bar)`, dim `168`).
  - Deleting node `9` gives `E_8 x A_1` (`l = n_9`), with `l = 1` = `(248, 2)` (dim `496`, containing `DELTA10` weights at `nrm = 0`).
- **P1c (`O(8, C)` root-sum test & `D_{gauge}(k)^2` / `D_{E8}(k)^2`, `shape, not a result`):**
  On `D_{gauge}(k)` (`56` positive `P_F = +1` roots in Basis B, `V_+` and `V_-` `8 x 8` blocks), the `O(8, C)` root-sum bucket cancellation fails (nonzero buckets exist on `V_+`, `V_-`, and `16 x 16`), and generic `D_{gauge}(k)^2` breaks `4`-fold degeneracy (so `V_+` and `V_-` each have `[2,2,2,2]` or split, and we check whether `V_+` and `V_-` are isospectral or split relative to each other). Also test `64` matter roots (`0` nonzero buckets) and all `120` `E_8` roots together.

---

## Results (`computed`, `by hand`; `python3 sims/run1550/run.py`, `28.044s`, exit code `0`)

### Part 1: `E_{10}` `A_9` (`SL(10)`, `shape, not a result`) level `l = 9` (`2.372s`)
- Levels `l = 0..8` match `sims/run1547/run.py` identically.
- **`l = 9` summary (`computed`):** `15` dominant candidates, **`50,020`** distinct root vectors, exact `E_{10}` level-9 root-space dimension **`717,200`** (`sum(outer_mult * dim) == 717,200` exact match), **`14`** irreps (sum of `outer_mult` = `27`), total `P_F` split exact `50/50`: **`+1 = 358,600` / `-1 = 358,600`**, and every single one of the `14` irreps splits exact `50/50` (`+1 = dim/2`, `-1 = dim/2`):
  1. `1 * 184,800` (`p_G = [0,0,1,0,1,0,0,0,1]`, `p_B = [1,0,0,0,1,0,1,0,0]`, `M^2 = -2`, `rmult = 1`, `P_F: 92400/92400`)
  2. `1 * 130,680` (`p_G = [0,1,0,0,0,0,1,1,0]`, `p_B = [0,1,1,0,0,0,0,1,0]`, `M^2 = -2`, `rmult = 1`, `P_F: 65340/65340`)
  3. `1 * 90,090` (`p_G = [2,0,0,0,0,1,0,0,1]`, `p_B = [1,0,0,1,0,0,0,0,2]`, `M^2 = -2`, `rmult = 1`, `P_F: 45045/45045`)
  4. `1 * 46,200` (`p_G = [1,1,0,1,0,0,0,0,0]`, `p_B = [0,0,0,0,0,1,0,1,1]`, `M^2 = -2`, `rmult = 1`, `P_F: 23100/23100`)
  5. `1 * 14,300` (`p_G = [1,0,0,0,0,0,0,1,2]`, `p_B = [2,1,0,0,0,0,0,0,1]`, `M^2 = -2`, `rmult = 1`, `P_F: 7150/7150`)
  6. `2 * 71,280` (`p_G = [0,1,0,0,0,1,0,0,1]`, `p_B = [1,0,0,1,0,0,0,1,0]`, `M^2 = 0`, `DELTA10`, `rmult = 8`, `P_F: 35640/35640`)
  7. `1 * 13,860` (`p_G = [0,0,1,1,0,0,0,0,0]`, `p_B = [0,0,0,0,0,1,1,0,0]`, `M^2 = 0`, `DELTA10`, `rmult = 8`, `P_F: 6930/6930`)
  8. `1 * 11,880` (`p_G = [2,0,0,0,1,0,0,0,0]`, `p_B = [0,0,0,0,1,0,0,0,2]`, `M^2 = 0`, `DELTA10`, `rmult = 8`, `P_F: 5940/5940`)
  9. `1 * 7,920` (`p_G = [1,0,0,0,0,0,0,2,0]`, `p_B = [0,2,0,0,0,0,0,0,1]`, `M^2 = 0`, `DELTA10`, `rmult = 8`, `P_F: 3960/3960`)
  10. `3 * 9,240` (`p_G = [0,1,0,0,1,0,0,0,0]`, `p_B = [0,0,0,0,1,0,0,1,0]`, `M^2 = 2`, `w_9`, `rmult = 44`, `P_F: 4620/4620`)
  11. `4 * 9,450` (`p_G = [1,0,0,0,0,0,1,0,1]`, `p_B = [1,0,1,0,0,0,0,0,1]`, `M^2 = 2`, `w_9`, `rmult = 44`, `P_F: 4725/4725`)
  12. `4 * 1,980` (`p_G = [1,0,0,0,0,1,0,0,0]`, `p_B = [0,0,0,1,0,0,0,0,1]`, `M^2 = 4`, `w_1`, `rmult = 192`, `P_F: 990/990`)
  13. **`3 * 330`** (`p_G = [0,0,0,0,0,0,0,1,1]`, `p_B = [1,1,0,0,0,0,0,0,0]`, `M^2 = 4`, **`w_9 + w_{10}`**, `L = 1, f = 2`, stabilizer `E_8`, **`outer_mult = 3`**, **`rmult = 192`**, `P_F: 165/165`)
  14. **`4 * 120`** (`p_G = [0,0,0,0,0,0,1,0,0]`, `p_B = [0,0,1,0,0,0,0,0,0]`, `Lambda^3`, **`M^2 = 6`**, **`w_8`**, `L = 2, f = 2`, stabilizer `E_7 x A_1`, **`outer_mult = 4`**, **`rmult = 727`**, `P_F: 60/60`)
- Imaginary `K_{10}` orbits at `l = 9` (`computed`): `15,060` `DELTA10` (`mult = 8`, `7530/7530`), `10` `3*DELTA10` (`mult = 8`, `5/5`), `5,040` `w_9` (`M^2 = 2, mult = 44`, `2520/2520`), `1,260` `w_1` (`M^2 = 4, mult = 192`, `630/630`), `90` `w_9 + w_{10}` (`M^2 = 4, mult = 192`, `45/45`), and `120` `w_8` (`M^2 = 6, mult = 727`, `60/60`).

### Part 2: `D_5 x A_4`, `E_7 x A_2`, and `E_8 x A_1` (`shape, not a result`; `computed`, `by hand`)
1. **`D_5 x A_4` (`SO(10) x SU(5)`, delete node `6`, `l = n_6 = 0..5`):**
   - `20 * nrm10 = 5 * norm_4(p) + 4 * norm_5(q) - l^2`.
   - `P_F` purity is **`100%` pure `(-1)^l`** at every level (`l=0`: `30/0`, `l=1`: `0/80`, `l=2`: `100/0`, `l=3`: `0/160`, `l=4`: `270/0`, `l=5`: `0/528`).
   - `l = 0`: `20 (D_5) + 10 (A_4) = 30` positive roots.
   - `l = 1`: `1 * (16, 5)` (`p_{D5}=[0,0,0,1,0]`, `q_{A4}=[0,0,0,1]` = `5_bar`, `dim = 80`, `nrm = 2`).
   - `l = 2`: `1 * (10, 10)` (`[1,0,0,0,0],[0,0,1,0]`, `dim = 100`, `nrm = 2`).
   - `l = 3`: `1 * (16_bar, 10)` (`[0,0,0,0,1],[0,1,0,0]`, `dim = 160`, `nrm = 2`).
   - `l = 4`: `1 * (45, 5) + 1 * (1, 45)` (`dim = 225 + 45 = 270`, `5` null `DELTA10` weights `(1, 5)` at outer mult `0`, `mult = 8 = 5 + 3`).
   - `l = 5`: `1 * (144, 1) + 1 * (16, 24)` (`dim = 144 + 384 = 528`, `16` null `DELTA10` weights `(16, 1)` at outer mult `0`, `mult = 8 = 4 + 4`).
   - `E_8` (`L = 0, f = 0`) slice by `n_6`: `23 + 48 + 30 + 16 + 3 = 120` (`n_6 = 0..4`).
   - Embedding of `E_8`'s `64` positive `P_F = -1` matter roots: **`48`** sit at `l = n_6 = 1` (`16 x 5`, three `16`-copies `(1,0,0)`, `(1,1,0)`, `(1,1,1)` at `v_{7..10} = (0,0,0,0), (1,0,0,0), (1,1,0,0)`), and **`16`** (`mirror:(3,2,1)`) sit at `l = n_6 = 3` (`16_bar x 10`, at `v_{7..10} = (2,1,0,0)`).
2. **`E_7 x A_2` (delete node `8`, `l = n_8 = 0..4`):**
   - `6 * nrm10 = 3 * norm_2(p) + 2 * norm_3(q) - l^2`.
   - `l = 0`: `63 (E_7) + 3 (A_2) = 66` positive roots (`P_F: 34/32`).
   - `l = 1`: `1 * (56, 3)` (`[0,0,0,0,0,0,1],[0,1]`, `dim = 168`, `P_F: 72/96`).
   - `l = 2`: `1 * (133, 3) + 1 * (1, 6)` (`dim = 399 + 6 = 405`, `P_F: 213/192`, `3` null `DELTA10` weights `(1, 3)` at outer mult `0`, `mult = 8 = 7 + 1`).
   - `l = 3`: `1 * (912, 1) + 1 * (56, 8)` (`dim = 912 + 448 = 1,360`, `P_F: 656/704`, `56` null `DELTA10` weights `(56, 1)` at outer mult `0`, `mult = 8 = 6 + 2`).
   - `l = 4`: `1 * (1539, 3) + 1 * (133, 6) + 1 * (133, 3) [M^2=0, DELTA10, mult=8] + 1 * (1, 15) + 1 * (1, 3) [M^2=2, w_9, mult=44=27+7+7+2+1]` (`dim = 5,832`, `P_F: 2952/2880`).
   - `E_8` (`L = 0, f = 0`) slice by `n_8`: `63 + 56 + 1 = 120` (`n_8 = 0, 1, 2`).
3. **`E_8 x A_1` (delete node `9`, `l = n_9 = L + f = 0..2`):**
   - `2 * nrm10 = 2 * norm_1(p) + norm_2(q) - l^2`.
   - `l = 0`: `120 (E_8) + 1 (A_1) = 121` positive roots (`P_F: 57/64`; holds all `120` `E_8` roots).
   - `l = 1`: `1 * (248, 2)` (`dim = 496`, `P_F: 240/256`; contains `2` null `DELTA10` weights `(1, 2)` at inner mult `8`, outer mult `0`).
   - `l = 2`: `1 * (3875, 1) + 1 * (248, 3) + 1 * (1, 1) [M^2=2, w_9, mult=44=35+8+1]` (`dim = 4,620`, `P_F: 2316/2304`).

### Part 3: `O(8, C)` root-sum bucket test & `D_{gauge}(k)^2`, `D_{E8}(k)^2` (`computed`, `by hand`; `shape, not a result`)
- Basis B partition: `plus_idx = [0,1,2,3,4,5,6,7]`, `minus_idx = [8,9,10,11,12,13,14,15]`.
- **Root-sum buckets `sum_{r+s=w, r!=s} (X_r^T X_s + X_s^T X_r)` (`computed`):**
  - `64` matter roots (`M_r` `8x8` and `hatT(r)` `16x16`): `1,041` buckets, `400` nonzero-pair buckets, **`0` nonzero sum buckets** (`max_entry = 0`).
  - `56` gauge roots (`G_r^+` `8x8`, `G_r^-` `8x8`, `hatT(r)` `16x16`): `923` buckets, `427` nonzero-pair buckets, **`284` nonzero sum buckets** (`max_entry(r!=s) = 4`) on `V_+`, `V_-`, and `16x16`.
  - All `120` `E_8` positive roots (`hatT(r)` `16x16`): `3,297` buckets, `945` nonzero-pair buckets, **`540` nonzero sum buckets** (`max_entry(r!=s) = 4`; kinds: `84 GG`, `200 GG+MM`, `96 GM`, `112 GM+MG`, `48 MG`).
- **`t -> 0` sum matrices (`computed`):**
  - `M_{0,matter}^T M_{0,matter} = 64 I_8` (`mult = [8]`, trace `512`).
  - `(G_0^+)^T G_0^+` has trace `384`, `mult = [2, 2, 2, 2]`, eigs `[(14.6219168376, 2), (32.0, 2), (57.1518922931, 2), (88.2261908694, 2)]`.
  - `(G_0^-)^T G_0^-` has trace `512`, `mult = [2, 2, 2, 2]`, eigs `[(24.1199122848, 2), (32.0, 2), (61.2476344027, 2), (138.6324533125, 2)]`.
  - `G_0^+` and `G_0^-` are NOT isospectral (exact charpolys differ), sharing only an accidental `32.0` doublet (`[2, 2, 4, 2, 2, 2, 2]` in `16 x 16`).
  - `hatT_{0,E8}^T hatT_{0,E8}` has trace `1,920` and `mult = [2, 2, 2, 2, 2, 2, 2, 2]`.
- **Generic `k` spectra (`k_1`, `k_2` rational, `k_3` incommensurate) for `sin`, `linear`, and `exp` (`computed`):**
  - `D_{gauge}(k)^2` has **`[2, 2, 2, 2]` on `V_+`**, **`[2, 2, 2, 2]` on `V_-`**, and **`[2, 2, 2, 2, 2, 2, 2, 2]` on `16 x 16`** across ALL `9` `(weight, k)` pairs (even `exp`!). **`V_+` and `V_-` are STRICTLY SPLIT (NOT isospectral)** (exact rational `D_{gauge,lin}(k_2)^2` traces: `Tr(V_+) = 1538443981193506150592/179386844958462141` vs `Tr(V_-) = 94261013766123899584/8542230712307721`).
  - `D_{E8}(k)^2` has **`[2, 2, 2, 2, 2, 2, 2, 2]`** across ALL `9` `(weight, k)` pairs.
  - `Commutant_R` is `{c I}` (`dim = 1`) for `D_{gauge,+}^2`, `D_{gauge,-}^2`, and `D_{E8}^2`; `Z_{gauge}^+(k_1)` deviates from `alpha_g I_8` by `11.140433`.

---

## Failed predictions, slips, and limits

- **Failed prediction (reported plainly):**
  - **P1a (`mult = 206` for `w_9 + w_{10}`):** Predicted `w_9 + w_{10}` (`M^2 = 4`, stabilizer `E_8`) enters at `l = 9` with `mult = 206`. It DOES enter at `l = 9` with nontrivial `outer_mult = 3` (`3 * 330`), and `P_F` stays exact `50/50`, **but its exact `E_{10}` root multiplicity is `192` (`= p_8(3)`), NOT `206`** (the same `192` as `w_1`!). Also, `w_8` (`M^2 = 6`) simultaneously enters at `l = 9` as `4 * 120` with `mult = 727` (`= p_8(4) + 1`).
- **Slips:**
  - Two quick shell `python3 -c` inspection commands hit Python 3.9's f-string backslash restriction (`SyntaxError`); no slip in `run.py` itself, which passed all assertions on the first run (`28.044s`).
- **Limits:**
  - `A_9` computed through `l = 9` (`l >= 10` not run); `D_5 x A_4` through `l = 5` (`w_9` at `l = 8` not run); `E_7 x A_2` through `l = 4`; `E_8 x A_1` through `l = 2`.
  - Exact integer / `Fraction` arithmetic for all `E_{10}` decompositions, root-sum buckets, `G_0^\pm` charpolys, and `k_2` linear traces; pure-Python floating Jacobi (`tol = 1e-12`) for eigenvalues of `D_{gauge}(k)^2` and `D_{E8}(k)^2`.
  - One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
