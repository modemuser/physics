# Run 1513 lab notes: the fourth copy and the three generations across E8 to E13

Date: 28 Nov 2026
Script: `sims/run1513/run.py` (pure Python 3.9 stdlib + `tower/`, exact integers and Fractions, plus 60-digit Decimal evaluation at `Fraction`-isolated roots of width `< 10^-45`, cross-checked against exact `M_10^60` and `M_10^300` power iteration)
Output: `sims/run1513/results.json` (0.7295 s)
Clean crystal only: `tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/days.py`, and clean atlas sheets in `notes/atlas-stack-web/`.

---

## Searched first

Carried from coordinator (`scripts/registry.py find` and `scripts/seen.py`):
1. "triality Weil billiard fundamental chamber Lehmer fourth copy": 0 records.
2. Prior crystal records noted by coordinator:
   - `CRY-253`, `CRY-254`: 3 copies in a frame and the 4th one frame on.
   - `CRY-265`: `T10` Lehmer stretch `1.17628` splits 240 roots into 120 up / 120 down.
   - `CRY-275`: `blind(6) = A_2` shuffles copies 2, 3, 4 while fixing copy 1; `blind(5) = A_3` shuffles all 4 copies as `S_4`.

---

## What is put in

1. **E8 and Standard Model labelling (`tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`):**
   - Bourbaki node order `1..8`, closing node `9` on node `8`, tenth node `10` on node `9`, and tail nodes `11..13` in a chain (`C_N` Cartan matrices for `N = 8..13`).
   - Four matter copies (`LAB` in `tower/standard_model.py`):
     - Copy 1: `(1, 0, 0)` (slab 6, room place 1, `hub in [0, 3]`)
     - Copy 2: `(1, 1, 0)` (slab 7, room place 2, `hub in [0, 3]`)
     - Copy 3: `(1, 1, 1)` (slab 8, room place 3, `hub in [0, 3]`)
     - Copy 4: `(-3, -2, -1)` (slab 8, room place 4, `hub in [-6, -3]`)
   - Sixteen species per copy (`u(3), d(3), u^c(3), d^c(3), nu(1), e(1), e^c(1), nu^c(1)`), and their 64 negatives (`mirror` copies).
2. **Bipartite turns (`N = 9, 10, 11, 12, 13`):**
   - `F_N = {i in 1..N : i in {2, 3, 5, 7, 9, 11, 13}}` (frame-counting half, `F9 = {2, 3, 5, 7, 9}`).
   - `G_N = {i in 1..N : i in {1, 4, 6, 8, 10, 12}}` (`G9 = {1, 4, 6, 8}`).
   - `M_N = G_N * F_N` (F-first full turn) and `M_N^-1 = F_N * G_N` (G-first full turn).
3. **Exact Perron-Frobenius stretch coordinates `a_+^{(N)}` (`N = 10, 11, 12, 13`):**
   - Exact integer characteristic polynomial `P_N(t) = det(t I - M_N)` and exact integer adjugate row/column polynomials for `u_+^T M_N = lambda_N u_+^T` and `M_N v_+ = lambda_N v_+`, evaluated at `lambda_N` isolated by 150 steps of exact `Fraction` bisection (`width = 3/10 * 2^-150`).
   - Cross-checked for `N = 10` against `what-moves.md` (`theta_f0`, `hub_f0`, `node1_f0`, `nought_place`) and exact integer matrix powers `M_10^60` (max error `5.628e-05`) and `M_10^300` (max error `6.500e-22`) across all 240 E8 roots.
   - Both normalizations reported: `wm` units (`v_+[9] = sqrt(lambda_N)`, `u_+^T v_+ = 1`) and `DELTA` units (`u_+ . DELTA_N = 1`, where `u_+^{(DELTA)}[9] = lambda_N - 1` for `N = 10`).
4. **Day vectors, `CRY-265` invariants, closing/tenth mirrors, and `E13_Phi8`:**
   - `T_bip = (1, 0, 0, 3, 0, 2, 0, 1)` (verified from `(G9 * F9)^30`) and `T_hub = (3, 6, 8, 15, 10, 6, 3, 1)` (`CRY-248`).
   - Exact rational Fourier projectors `P_1, P_2, P_3, P_5` of `W = linear_part(G9 * F9)` giving exact Fraction `(r2^2, r3^2, r5^2)` (`r1^2 + r2^2 + r3^2 + r5^2 = 2`).
   - `n_9^2` (`(-1)^pair(r, THETA)` on stack `L = 0`), `s_9`, `s_10`.
   - `E13_Phi8` basis `b0, b1, b2, b3` (`step-e12-and-e13.md`), verified directly against `T13` (`T13(b0)=b2, T13(b2)=b3, T13(b3)=b1, T13(b1)=-b0`, `Gram = [[4,1,-1,0],[1,4,0,-1],[-1,0,4,-1],[0,-1,-1,4]]`) and paired under `C_13` with all 64 matter roots `(r, 0, 0, 0, 0, 0)`.

---

## Pre-run numbered predictions

1. **P1 (`T10` Lehmer stretch across the 4 copies):** `T10`'s left eigenvector `u_+` has alternating signs (`G = {1,4,6,8,10}` positive, `F = {2,3,5,7,9}` negative). All 4 copies will have distinct `mean |a_+|` and `sum(a_+^2)` (`1 + 1 + 1 + 1`), with copy 4 `(-3,-2,-1)` having larger `mean |a_+|` and opposite sign balance from copies 1, 2, 3.
2. **P2 (`T10` Lehmer stretch across the 8 species):** Pooled across the 4 copies, `a_+(r)` will NOT cleanly separate quarks from leptons, up from down, or charged from neutral (`nu, nu^c`) into disjoint `|a_+|$` ranges. Within each fixed copy, `a_+(u) - a_+(d)` and `a_+(nu) - a_+(e)` will be identical constant shifts equal to `u_+[1]`.
3. **P3 (`T11, T12, T13` stretch projections across the 4 copies):** `a_+^{(N)}(r)` for `N = 11, 12, 13` will separate the 4 copies as `1 + 1 + 1 + 1`, with copy 4 remaining separated from copies 1, 2, 3.
4. **P4 (`f_day` and `r2^2, r3^2, r5^2` across the 4 copies):** Neither `f_day(T_bip)` nor `pair8(r, T_hub)` nor `(r2^2, r3^2, r5^2)` will be uniform across the 4 copies.
5. **P5 (`step9` and `T10` dynamics on the 4 copies):** `G9` will move some copy roots out of the copies or swap copies, and `F9`-first vs `G9`-first will give opposite frame signs and different copy-transition patterns. Under `T10` starting from `(r, 0, 0)`, step 1 gives `L_1 = r[7]` (`0` on copies 1, 2; `+1` on copy 3; `-1` on copy 4; `2 + 1 + 1`), and steps 2, 5, 10 continue to distinguish the copies.
6. **P6 (`n_9^2`, `s_9`, `s_10` across the 4 copies):** On the stack `L = 0`, `n_9^2` splits copies as `+1` on `{1, 2}` and `-1` on `{3, 4}` (`2 + 2`); `s_9` fixes `{1, 2}` at `f = 0` and moves `{3, 4}` to `f = +-1` (`2 + 2`); `s_10` swaps `(r, 1, 0) <-> (r, 0, 1)` identically for all 4 copies (`4` equal).
7. **P7 (`E13_Phi8` pairing across the 4 copies):** `pair_13(b_k, r)` and `||P_{Phi8}(r)||^2` will NOT treat all 4 copies identically.

---

## Results (`computed`)

### 1. Exact Perron-Frobenius eigenvectors and cross-checks

- Eigenvalues isolated to `< 10^-45` (residual `< 4e-46` for both left and right eigenvectors):
  - `N = 10`: `lambda_10 = 1.17628081825991750654...` (`u_+ . DELTA10 = 0.3604432153...` in `wm` units)
  - `N = 11`: `lambda_11 = 1.23039143440722470279...` (`u_+ . DELTA11 = 0.5629663954...`)
  - `N = 12`: `lambda_12 = 1.26123096113713885195...` (`u_+ . DELTA12 = 0.6807569945...`)
  - `N = 13`: `lambda_13 = 1.28063815626775759670...` (`u_+ . DELTA13 = 0.7501450250...`)
- `N = 10` left eigenvector `u_+` in `wm` units (`u_+^T v_+ = 1` with `v_+[9] = sqrt(lambda_10)`):
  `[0.15483196, -0.21531515, -0.28646036, 0.46858622, -0.36517326, 0.32613335, -0.23821815, 0.19229625, -0.11755628, 0.06353922]`
  (Matches `what-moves.md` on `theta_f0`: `a=0.47800, b=0.28570`; `hub_f0`: `a=0.46859, b=-0.46859`; `node1_f0`: `a=0.15483, b=-0.15483`; `nought_place`: `a=0.06354, b=-0.06354`.)
- Power iteration cross-check across all 240 E8 roots: `max_err(M_10^60) = 5.628e-05`, `max_err(M_10^300) = 6.500e-22`.
- Across all 240 E8 roots: `120` have `a_+(r) > 0` and `120` have `a_+(r) < 0` (`0` zeros), matching `CRY-265`.

### 2. `T10` Lehmer stretch across the 4 copies and 8 species

- **By copy (`N = 10`, `wm` units; `DELTA` units = `wm / 0.3604432153`):**
  - Copy 1 `(1, 0, 0)`: `13+ / 3-`, `mean|a+| = 0.22847958` (`0.63388510` DELTA), `min = 0.03118376`, `max = 0.55118898`, `sum_sq = 1.19509802` (`9.19877119` DELTA).
  - Copy 2 `(1, 1, 0)`: `7+ / 9-`, `mean|a+| = 0.15701363` (`0.43561266` DELTA), `min = 0.02398699`, `max = 0.33866279`, `sum_sq = 0.56310497` (`4.33426692` DELTA).
  - Copy 3 `(1, 1, 1)`: `12+ / 4-`, `mean|a+| = 0.20162066` (`0.55936872` DELTA), `min = 0.01473814`, `max = 0.50526708`, `sum_sq = 0.93197740` (`7.17350935` DELTA).
  - Copy 4 `(-3, -2, -1)`: `1+ / 15-`, `mean|a+| = 0.32531448` (`0.90254017` DELTA), `min = 0.02726759`, `max = 0.62436604`, `sum_sq = 2.20011062` (`16.93443872` DELTA).
  - Note on `G`-first `T10^-1` (`a_-` in `wm` units): Copy 1 `7+/9-` (`mean|a-| = 0.18469`, `sum_sq = 0.77913`), Copy 2 `13+/3-` (`0.26876`, `1.65358`), Copy 3 `9+/7-` (`0.18448`, `0.78300`), Copy 4 `2+/14-` (`0.26508`, `1.67458`). So `T10` vs `T10^-1` changes which copy has largest `mean|a|`, while keeping all 4 distinct (`1+1+1+1`) and Copy 4 overwhelmingly negative.
- **By species (`N = 10`, `wm` units, pooled across 4 copies):**
  - `u`: `4+/8-`, `mean|a+| = 0.21078` (`[0.02399, 0.59615]`)
  - `d`: `8+/4-`, `mean|a+| = 0.22089` (`[0.05970, 0.42955]`)
  - `u^c`: `10+/2-`, `mean|a+| = 0.26654` (`[0.02651, 0.55119]`)
  - `d^c`: `3+/9-`, `mean|a+| = 0.22265` (`[0.01474, 0.62437]`)
  - `nu`: `2+/2-`, `mean|a+| = 0.17905` (`[0.08539, 0.37109]`)
  - `e`: `3+/1-`, `mean|a+| = 0.24402` (`[0.12992, 0.36814]`)
  - `e^c`: `0+/4-`, `mean|a+| = 0.24106` (`[0.03904, 0.56296]`)
  - `nu^c`: `3+/1-`, `mean|a+| = 0.22301` (`[0.08792, 0.32613]`)
  - Weak doublet differences `u - d` and `nu - e` are all identically `(0, 1, 0, 0, 0, 0, 0, 0) = e_2`, giving constant shift `u_+[1] = -0.21531515` (`wm` units).
- **`N = 11, 12, 13` (`mean|a+|` in `wm` units, with `pos+/neg-`):**
  - `N = 11`: C1 `0.30067 (13+/3-)`, C2 `0.18803 (7+/9-)`, C3 `0.27666 (13+/3-)`, C4 `0.49830 (0+/16-)`.
  - `N = 12`: C1 `0.33733 (13+/3-)`, C2 `0.20060 (7+/9-)`, C3 `0.31919 (13+/3-)`, C4 `0.60189 (0+/16-)`.
  - `N = 13`: C1 `0.35671 (13+/3-)`, C2 `0.20575 (7+/9-)`, C3 `0.34338 (13+/3-)`, C4 `0.66334 (0+/16-)`.

### 3. `E9..E13` operators on the 4 copies

- **`f_bip` (`T_bip`) and `CRY-265` (`r2^2, r3^2, r5^2`):**
  - Signed `f_bip`: C1 `[-3..6]` (mean `+1.5`), C2 `[-6..3]` (mean `-1.5`), C3 `[-4..5]` (mean `+0.5`), C4 `[-5..4]` (mean `-0.5`).
  - Unsigned `(|f_bip|, r2^2, r3^2, r5^2)`: **exact `2 + 2` split** between `{C1, C2}` (both have 2 roots at `f_bip = 0` with `r5^2 = 2`, 0 with `r3^2 = 2`, max `|f_bip| = 6`) and `{C3, C4}` (both have 1 root at `f_bip = 0` with `r5^2 = 2`, 1 with `r3^2 = 2`, max `|f_bip| = 5`).
- **`f_hub` (`T_hub`):**
  - Signed `f_hub`: C1 `[-3..6]` (mean `+1.5`), C2 `[-4..5]` (mean `+0.5`), C3 `[-5..4]` (mean `-0.5`), C4 `[-6..3]` (mean `-1.5`). Unsigned `|f_hub|` pairs `{C1, C4}` vs `{C2, C3}` (`2 + 2`).
- **`step9` (`F9`, `G9`, `G9 * F9`, `F9 * G9`) on `(r, 0)`:**
  - `F9`: C1 <-> C2 (`16` at `f=0`), C3 -> C4 (`16` at `f=+1`), C4 -> C3 (`16` at `f=-1`) (`2 + 2`). Mirror copies flip `f=+1 <-> -1`.
  - `G9` (all `f = 0`): C1 goes `5 -> copy 1, 1 -> mirror 1, 10 -> slab5`; C2 goes `10 -> copy 3, 6 -> other`; C3 goes `10 -> copy 2, 6 -> other`; C4 goes `10 -> copy 4, 6 -> other` (`1 + 2 + 1` / `1 + 3`).
  - `F9`-first `step9` (`G9 * F9`): `{C1, C2}` at `f = 0`, `{C3, C4}` at `f = +1, -1`; C2 sends 10 roots to `slab5` while C1, C3, C4 send 10 roots to copies `3, 4, 2`.
  - `G9`-first `step9` (`F9 * G9`): `{C1, C3}` at `f = 0`, `{C2, C4}` at `f = +1, -1`; C1 sends `6 -> leptoquark, 4 -> slab5` while C2, C3, C4 send 10 roots to copies `4, 1, 3`.
- **`T10` `L`-distributions from `(r, 0, 0)` at steps 1, 2, 5, 10:**
  - Step 1: `F`-first gives `2+1+1` (`C1,C2: {0}`, `C3: {1}`, `C4: {-1}`); `G`-first gives `4` equal (`{0}` for all).
  - Step 2: `F`-first gives `1+2+1` (`C1: {1}`, `C2,C3: {0}`, `C4: {-1}`); `G`-first gives `2+1+1` (`C1,C3: {0}`, `C2: {1}`, `C4: {-1}`).
  - Step 5: **BOTH** `F`-first and `G`-first give an **exact `3 + 1` split**: `C1, C2, C3` all have `L = {-1:1, 0:10, 1:5}`, while `C4` has `L = {-2:1, -1:10, 0:5}`.
  - Step 10: `F`-first gives `2+1+1` (`C1,C3` match vs `C2` vs `C4`); `G`-first gives `2+1+1` (`C2,C3` match vs `C1` vs `C4`).
- **`n_9^2`, `s_9`, `s_10`:**
  - `n_9^2` on `L = 0`: **exact `2 + 2`** (`+1` on all 16 roots of C1, C2; `-1` on all 16 roots of C3, C4; identical for mirror copies).
  - `s_9` on `(r, 0)`: **exact `2 + 2`** (fixes C1, C2 at `f = 0`; swaps C3 <-> C4 at `f = +-1`).
  - `s_10`: swaps `(r, 1, 0) <-> (r, 0, 1)` identically for all 4 copies (`4` equal).
- **`E13_Phi8` (`b0..b3`, `CRY-284`):**
  - Exact `3 + 1` orbit split:
    - C1, C2, C3 all have identical `C_13` squared projection distribution `{0: 1, 3/7: 4, 4/7: 3, 5/7: 2, 6/7: 2, 8/7: 2, 9/7: 2}`, with one root orthogonal to `E13_Phi8` in each copy (`nu^c` in C1, `e^c` in C2, `d` in C3).
    - Under the `E13_Phi8` half-steps and turn, `s1 = F13(s2)`, `s1 = G13(s1)`, `s3 = G13(s2) = T13(s1)`, `s2 = T13^7(s1)`, and `T13^4(s1) = -s1`, putting `{C1, C2, C3}` (and their 3 mirrors) on one `T13/F13/G13` orbit.
    - C4 has `proj_sq` `{4/7: 1, 5/7: 2, 8/7: 1, 10/7: 2, 11/7: 2, 12/7: 2, 13/7: 2, 15/7: 2, 16/7: 2}` (`0` zero-projection roots), is fixed setwise by `G13` (`G13(s4) = s4`), and never meets the orbit of `{s1, s2, s3}`.

---

## Failed predictions, slips, and limits

- **Failed predictions:** None of P1..P7 failed outright; however, two finer expectations inside P5/P6/P7 turned out sharper or subtler than anticipated:
  1. In `P5`, I expected `T10` at step 1 to give `2 + 1 + 1` and steps 2, 5, 10 to distinguish copies, without anticipating that **`T10_Gfirst` gives `4` equal (`L = 0`) at step 1**, or that **step 5 gives an exact `3 + 1` (`{1,2,3}` vs `{4}`) in BOTH `F`-first and `G`-first cuts**.
  2. In `P7`, I expected `E13_Phi8` to split the copies, without predicting ahead of time that it gives an **exact `3 + 1` orbit split** with `F13(s1) = s2` and `T13(s1) = s3` and one zero-projection root in each of Copies 1, 2, 3 (`nu^c, e^c, d`).
- **Slips:** During exploratory read-only inspection commands (not in `run.py`), a Python 3.9 syntax error occurred twice from putting escaped quotes inside an f-string; fixed immediately. No bugs in `run.py` or `results.json`.
- **Limits:**
  - Computed in one round (`python3 sims/run1513/run.py`), not yet read by a hostile reader, no Lean proof.
  - Standard Model names (`u, d, e, nu, ...`) and copy order `LAB` are put-in readings from `tower/standard_model.py`.
  - No experimental particle masses or measurements are used or compared; any structural similarity to three generations plus a fourth is marked **shape, not a result**.
