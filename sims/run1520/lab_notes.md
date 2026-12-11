# Run 1520 Lab Notes: Global W(E10) Body-Orbit Census (M^2 = 2..42), Real-Root Lockout Audit (E11..E15), and Kasner-Epoch Billiard Dynamics

Date: 28 Nov 2026
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, plus prior clean sheets `e10-billiard-and-body-orbits.md`, `mirror-13-to-15.md`, `comoving-scattering-and-observer-mirror.md`).
Pure Python 3.9 stdlib (`python3`, exact integers and `Fraction`; `float` only for approximate eigenvalues and `H^9` distances, clearly labelled).

## Searched first

Carried from coordinator pre-run searches:
1. `"E25 E38 Shapovalov billiard lockout forty-four"` -> 0 records.
2. `"Weil 256 orientations tensor entanglement Kasner epochs"` -> 0 records.
3. Prior clean-crystal records: `CRY-281` (`m_web = 1, 4` locked out of real roots for all `m`), `CRY-289` (`59` polynomials of `T10_left(r)`), `CRY-293` (Lean proof of `m_web = 1, 4` lockout), `CRY-297` (`M^2 = 2..16` global orbit counts `1, 2, 2, 3, 3, 4, 3, 6`, with `0/3` orbits at `M^2 = 14` entering `E11..E13`).

## What is put in

- `E10` Cartan matrix `C10` (`tower/stack.py`), negative inverse `W = -C10^{-1}` (`det(C10) = -1`), fundamental coweights `w_1..w_10` spanning `K_10 = {v in Z^10 : pair10(v, alpha_i) <= 0 for i = 1..10}`, with `M^2(a) = a^T W a`.
- Extensions `E_{10+m}` (`m = 1..5`, `E11..E15`) with orthogonal split `square(c) = -M^2 + A_m(k)`, where `A_m(k) = k_1^2 + (k_1 - k_2)^2 + ... + k_m^2`, and exact Kac-Moody real-root descent via `s_1..s_{10+m}` (`mirror-13-to-15.md`).
- Billiard step operators on `E10`: `T10 = G10 * F10`, `D10 = s_10 * T9^30`, and observer-centered `T10_left(r) = s_{p(r)} * T9` where `p(r) = (r, 1, h(r) - 1)` (`r in e8.ROOTS`, `CRY-289`).
- Standard Model charge labels (`tower/charges.py`, `tower/standard_model.py`) are put-in readings on `x`.
- Physics comparisons ("Kasner epoch", "Kasner inversion", "billiard", "chaos", "gravity") are **shape, not a result**.

## Predictions (written before executing run.py)

1. **P1 (`W(E10)` orbit census `M^2 = 2..42`):**
   - Corners enter at their diagonal masses: `w_3` at `M^2 = 18`, `w_6` at `M^2 = 20`, `w_5` at `M^2 = 30`, and the hub `w_4` at `M^2 = 42`.
   - Every orbit up to `M^2 = 42` has a finite orthogonal ADE root system (never `E9` or indefinite).
   - Beyond the known `4 -> 3` drop at `M^2 = 12 -> 14`, the orbit count will exhibit at least one more non-monotonic drop in `M^2 = 18..42` (likely at `M^2 = 26`, `34`, or `38`, where `M^2/2` is prime and no new corners enter).

2. **P2 (Real-root audit `M^2 = 2..20` across `E11..E15`):**
   - `m_web = 1` (`M^2 = 2`) and `m_web = 4` (`M^2 = 8`): `0` orbits enter `E11..E15` (`CRY-281`).
   - `m_web = 7` (`M^2 = 14`): despite `A_4(3, 1, 2, 1) = 16` appearing at `E14`, we predict **all `3` orbits at `M^2 = 14` remain locked out (`0/3`) in both `E14` and `E15`** (hand trace of `(w_1 + w_9, 3, 1, 2, 1)` hits `k_3 = 0` after `s_11` and `s_13`, turning `k_4` negative).
   - `m_web = 9` (`M^2 = 18`) and `m_web = 10` (`M^2 = 20`) will first enter real roots at `E13` or `E14` (e.g. via `A_4(4, 3, 2, 1) = 20` or `A_3(4, 2, 1) = 22`).

3. **P3 (Level-1 lockout across all `m = 1..21`):**
   - Every level-1 orbit `(0, 1, m)` (`m = 1..21`) yields `0` real roots across `E11..E15`, confirming the by-hand proof that all `(0, 1, m)` are permanently locked out of real roots at every rung `E_{10+r}` (`r >= 1`).

4. **P4 (Arrow-in-the-label rule for `M^2 = 2..20`):**
   - Every real-root extension `(v_0, k)` found for any orbit in `M^2 = 2..20` across `E11..E15` has `k_1 >= 1` and `k_j >= 0` for all `j`.

5. **P5 (`T10^n (0, 1, 1)` for `n = 1..40`):**
   - Total bounce count `L(n)` grows linearly (bounded by `10 * n`), NOT exponentially as `lambda_10^n`.
   - Because `T10` is a Coxeter element of infinite `W(E10)` (whose powers `T10^n` are reduced of length `10*n`) and `Stab(w_9) = W(E8 + A1)` has bounded max length `121`, the step difference `L(n) - L(n - 1)` will stabilize at **`10`** for large `n <= 40`.

6. **P6 (`D10^n (0, 1, 1)` for `n = 1..10`):**
   - Exact bounce count `L(n) = 220 + 271 * (n - 1)` for `n = 1..10`, with `n` `s_10` inversions and `E9` epoch lengths `(219, 270, 270, ..., 270)` under `min_idx` reduction.

7. **P7 (`T10_left(r)^n (0, 1, 1)` across representative `CRY-289` roots):**
   - For every root `r`, `L(n)` grows **linearly** with `n` (since `T10_left(r)` has finite Coxeter length), while `(x, L, f)` grows exponentially as `lambda(r)^n`.
   - Roots with larger stretch `lambda(r)` (`5.64553`, `2.82209`, `2.63236`, `1.17628`) will have strictly larger asymptotic bounce slope `Delta L` per step (possibly ordered monotonically with `lambda(r)`).

---

## Results (from `python3 sims/run1520/run.py`, `8.2781s`, exit code `0`)

### Part 1: Complete global `W(E10)` body-orbit census (`M^2 = 2..42`)
- **Total global orbits (`M^2 = 2..42`, `m_web = 1..21`):** **`124`** orbits (`110` primitive with `gcd = 1`, `14` non-primitive with `gcd >= 2`).
- **Exact counts `M^2 = 2, 4, ..., 42`:**
  `1, 2, 2, 3, 3, 4, 3, 6, 5, 5, 5, 8, 5, 8, 7, 9, 8, 10, 7, 13, 10` (reproducing `CRY-297`'s `1, 2, 2, 3, 3, 4, 3, 6` for `M^2 = 2..16`).
- **Corner entry masses:** `w_9` (`2`), `w_1` (`4`), `w_8` (`6`), `w_2` (`10`), `w_7` (`12`), `w_3` (`18`), `w_6` (`20`), `w_5` (`30`), `w_4` (`42`).
- **Non-monotonic drops (`7` drops total):** `12->14` (`4->3`), `16->18` (`6->5`), `24->26` (`8->5`), `28->30` (`8->7`), `32->34` (`9->8`), `36->38` (`10->7`), `40->42` (`13->10`). Every peak (`12, 16, 24, 28, 32, 36, 40`) is divisible by `4`.
- **Plateaus (`4` plateaus):** `4->6` (`2`), `8->10` (`3`), `18->20` (`5`), `20->22` (`5`).
- **Orthogonal ADE root systems:** `124/124` orbits have finite ADE orthogonal root systems (verified by direct Weyl-BFS closure). Every even `M^2 = 2..42` has exactly `1` level-1 orbit `(0, 1, m_web) = w_9 + (m_web - 1)*w_10`.

### Part 2: Higher-mass real-root lockout audit (`M^2 = 2..20` in `E11..E15`, plus level-1 `m = 1..21`)
- **First entry rung by `m_web` (`1..10`):**
  - `m_web = 1` (`M^2 = 2`): `0/1` across `E11..E15` (locked out permanently, `CRY-281`/`CRY-293`).
  - `m_web = 2` (`M^2 = 4`): `E12` (`1/2`, `M4_2 = w_1`, `k = [2, 1]`).
  - `m_web = 3` (`M^2 = 6`): `E11` (`1/2`, `M6_2 = w_8`, `k = [2]`).
  - `m_web = 4` (`M^2 = 8`): `0/3` across `E11..E15` (locked out permanently, `CRY-281`/`CRY-293`).
  - `m_web = 5` (`M^2 = 10`): `E13` (`1/3`, `M10_3 = w_2`, `k = [3, 2, 1]`).
  - `m_web = 6` (`M^2 = 12`): `E12` (`1/4`, `M12_4 = w_7`, `k = [3, 1]`).
  - `m_web = 7` (`M^2 = 14`): **`0/3` across `E11..E15`, AND `0/3` across `E16..E18`** (for `k >= 0, k_1 <= 3`). In `E14`, `M14_3 = w_1 + w_9` with `k = (3, 1, 2, 1)` (`A_4 = 16`) hits mixed sign `(DELTA, 0, 0, 0, 0, -1)` after `21` descent steps (`s_14` turns `k_4 = 1 -> -1`).
  - `m_web = 8` (`M^2 = 16`): `E11` (`2/6`, `M16_4 = w_8 + w_9` and `M16_5 = w_2 + w_10`, `k = [3]`).
  - `m_web = 9` (`M^2 = 18`): **`E14`** (`1/5`, `M18_5 = w_3`, `k = [4, 3, 2, 1]`; `5` hits in `E15`).
  - `m_web = 10` (`M^2 = 20`): **`E13`** (`1/5`, `M20_5 = w_6`, `3` hits in `E13`: `[4, 2, 1], [4, 3, 1], [4, 3, 2]`; `12` in `E14`; `30` in `E15`). Notice `m_web = 10` (`1 mod 3`) breaks the `1, 4, 7` pattern at `E13`!
- **Level-1 `(0, 1, m)` (`m = 1..21`):** `0` real roots across all of `E11..E15` (matching the by-hand proof for all `E_{10+r}`, `r >= 1`).
- **Arrow-in-the-label rule:** `True` across 100% of real-root extensions for `M^2 = 2..20` in `E11..E15`.

### Part 3: Kasner-epoch billiard dynamics
- **`T10^n (0, 1, 1)` (`n = 1..40`):**
  - Exact bounce count `L(n)`: transient `3, 7, 11, 16, 22, 29, 39, 49, 58, 66` (`n = 1..10`), then `Delta L = 10` identically for all `n = 11..40`: `L(n) = 10*n - 34` (`366` at `n = 40`), while `(L, f)` reaches `(562, 478)` (exponential at `lambda_10 = 1.176281`).
  - `min_idx` (`E9`-first) vs `steepest` (`max_pair`): identical `L(n)`, different `(E9, s10)` split from `n = 14` onward (`min_idx` gives `[360, 6]` at `n=40` with epochs `[54, 69, 69, 65, 60, 42, 1]`; `steepest` gives `[344, 22]`).
- **`D10^n (0, 1, 1)` (`n = 1..10`):**
  - Exact `L(n) = 220 + 271*(n - 1)` (`2659` at `n = 10`), `(E9, s10) = (270*n - 51, n)` identical for `min_idx` and `steepest`, `min_idx` epochs `[55, 270, ..., 270, 164]`.
- **`T10_left(r)^n (0, 1, 1)` (`n = 1..25`) across `59` polynomials (`CRY-289`):**
  - `T10_raw` (`lam = 1.176281`): `l(M) = 10`, `L(25) = 216`, asymptotic `dL = 10`, `s10(25) = 4`.
  - `r_lehmer` (`d^c`, `lam = 1.176281`): `l(M) = 38`, `L(25) = 245`, asymptotic `dL = 10` (`28` letters/step cancel!), `s10(25) = 3`.
  - `r_poly11` (`slab5`, `lam = 1.825148`): `l(M) = 54`, `L(25) = 914`, asymptotic `dL = 36`, `s10(25) = 14`, epochs lock to `71..72`.
  - `a_e` (`e`, `lam = 2.632356`): `l(M) = 82`, `L(25) = 1494`, asymptotic `dL = 60`, `s10(25) = 22`, epochs in `{58..65, 74, 89}`.
  - `a_u` (`u`, `lam = 2.822090`): `l(M) = 70`, `L(25) = 1587`, asymptotic `dL = 64`, `s10(25) = 23`, epochs in `{64, 65, 70, 74, 104}`.
  - `r_poly46` (`d`, `lam = 4.062517`): `l(M) = 116`, `L(25) = 2099`, asymptotic `dL = 84`, `s10(25) = 25` (`1/step`), epochs lock to `83`.
  - `r_max` (`nocharge`, `lam = 5.645532`): `l(M) = 124`, `L(25) = 2765`, asymptotic `dL = 110`, `s10(25) = 25` (`1/step`), epochs lock to `109`.

## Failed predictions, surprises, slips, and limits

- **Predictions `P1` through `P6`:** All held cleanly as predicted.
- **Partial surprise on `P7`:** Linearity of `L(n)` and monotonic ordering of asymptotic slope `Delta L` (`10, 10, 36, 60, 64, 84, 110`) with `lambda(r)` held across all `7` tested operators. However, single-step Coxeter length `l(M)` is NOT monotonic with `lambda(r)` or `Delta L`: `T10_left(a_e)` has larger single-step Coxeter length (`82`) than `T10_left(a_u)` (`70`), yet smaller asymptotic slope (`60 < 64`) and smaller stretch (`2.632356 < 2.822090`); and `r_lehmer` has `l(M) = 38` yet cancels `28` letters per step to give `Delta L = 10`.
- **Rule-dependence of `s_10` / `E9` epoch decomposition:** While total bounce count `L(n)` is rule-independent (`min_idx == steepest`), the split into `(E9, s10)` and `E9` epoch lengths depends on wall choice (`T10^40`: `6` `s_10` inversions under `min_idx` vs `22` under `steepest`).
- **Slip caught and fixed during execution:** In the initial run of `run.py`, the final stdout summary formatted `r['sm_mem']` with `:6s`, raising `TypeError` when `r_max` (in `nocharge`) had `sm_mem = None` (`results.json` had already completed cleanly). Fixed line 708 in `run.py` to fall back to `sm_info['g']` and re-ran cleanly (`exit 0` in `8.2781s`).
- **Limits:**
  1. Detailed `E11..E15` real-root checks cover all `34` orbits in `M^2 = 2..20` (`m_web = 1..10`) and all `21` level-1 orbits `(0, 1, m)` (`m = 1..21`), not the remaining higher-level orbits in `M^2 = 22..42`.
  2. For `m_web = 7` (`M^2 = 14`), `M14_1` is proved locked out for all `E_{10+r}`, while `M14_2` and `M14_3` are verified locked out up to `E18` (`0/3`), leaving `m >= 9` (`E19+`) open for `M14_2, M14_3`.
  3. `T10_left(r)^n` epoch dynamics were computed for `7` representative operators across the `59` spectra up to `n = 25`, not all `240` roots.
  4. Approximate `lambda` and `H^9` distances (`float`) derive from exact integer/`Fraction` arithmetic.
