# Run 1521 Lab Notes: m_web = 7 Real-Root Lockout Audit (E11..E24), All M^2 = 2..24 Orbits, and Full W(E_(10+m)) Lockout Mechanism

Date: 28 Nov 2026
Clean crystal only (`tower/e8.py`, `tower/stack.py`, plus prior clean records `CRY-281`, `CRY-293` / `Physics/Billiard/MirrorLadder.lean`, `CRY-297`, `CRY-302` / `sims/run1520`).
Pure Python 3.9 stdlib (`python3`, exact integers and `Fraction`; no `.venv`, no `numpy`, no `sympy`).

## Searched first

Carried from coordinator pre-run searches:
1. `"lockout shallow hole Peterson imaginary"` -> 0 records.
2. `"Weil walk interference orthogonal edge"` -> 0 records.
3. Prior clean records: `CRY-281` (`m_web = 1, 4` locked out of real roots for all `m`), `CRY-293` (`Physics/Billiard/MirrorLadder.lean`, Lean proof of `m_web = 1, 4` lockout with one disconnected branch `(L = 1, k_2 = 1)` sending `k_1' = 0`, Hostile Read E1), `CRY-297` (`M^2 = 2..16` orbit counts), and `CRY-302` (`sims/run1520`: by-hand proof that every level-1 body `(0, 1, m)` (`m >= 1`) is locked out across all `E_(10+m)`, `m_web = 7` has `0/3` entries through `E18`, and `m_web = 10` (`w_6`) enters at `E13`).

## What is put in

- `E8` diagram in Bourbaki order (`tower/e8.py`), `E9` (closing node, the ninth mirror where the flat stack meets `E8`) and `E10` (`C10` in `tower/stack.py`), and long-arm extensions `E_(10+m)` (`m >= 1`) formed by appending nodes `11..10+m` in a chain `(10, 11), (11, 12), ..., (9+m, 10+m)`.
- Orthogonal split `E_(10+m) = E10 + A_m` (`MirrorLadder.lean`, `run 1520`): a vector `c in Z^(10+m)` maps to `(y, k)` with `y = pr_10(c) = c[:10] + k_1 * DELTA10` and `k = c[10:]`, satisfying `pair_N(c, c) = pair_10(y, y) + qA_m(k) = -2*m_web + qA_m(k)`, where `qA_m(k) = k_1^2 + (k_1 - k_2)^2 + ... + k_m^2`.
- Fundamental chamber `K_10 = {y in Z^10 : pair_10(y, alpha_i) <= 0 for i = 1..10}`, spanned over `Z_(>=0)` by the fundamental coweights `w_1..w_10` (columns of `W = -C10^(-1)`).
- Real-root definition (**textbook** Kac-Moody theory): `r in Z^(10+m)` is a real root of `E_(10+m)` iff `r` is `W(E_(10+m))`-conjugate to a simple root `alpha_i` (`1 <= i <= 10+m`), equivalently `pair_N(r, r) = 2`, `r` is wholly `>= 0` or wholly `<= 0`, and positive-pairing descent reaches a simple root.
- No physics claim is derived here; any mention of mass shells or ladders is structural terminology only (**shape, not a result**).

## Predictions (written before executing run.py)

1. **P1 (`m_web = 7`, `M^2 = 14`, `qA = 16` through `E24`):**
   - `m_web = 7` (`M14_1 = (0, 1, 7)`, `M14_2 = (r, 2, 4)`, `M14_3 = (x_{h=2}, 3, 3)`) will stay locked out `0/3` through `E24` (`m = 1..14`), OR if either `M14_2` (`L = 2`) or `M14_3` (`L = 3`) enters real roots, it will do so via a specific `A_m` tail solution `qA(k) = 16` at `E19+` (`m >= 9`). We will enumerate ALL full-support `k >= 1` with `qA_m(k) = 16` for `m = 1..14` and test exact Kac-Moody descent.

2. **P2 (All `24` `W(E10)` orbits of `M^2 = 2..16`, extended to `M^2 = 18..24`):**
   - Across all `24` orbits of `M^2 = 2..16` (checked through `E18`) and the `23` orbits of `M^2 = 18..24` (`47` orbits total, checked through `E16`), every orbit will be classified into (a) enters real roots at finite `E_(10+m)` (recording exact `N_min` and explicit witness root) vs (b) stays locked out across all checked rungs.
   - We will test which exact property distinguishes permanently locked-out orbits: `L = 1` (`(0, 1, m)`), `gcd(a) > 1` (non-primitive `v10`), `m_web` congruence (`1 mod 3` vs general), `L < k_1`, or `y_0 - k_1 * DELTA10` negativity (`u_min < k_1`). We predict `L = 1` is always locked out, `gcd(a) > 1` may stay locked out (to be tested carefully, since `gcd(v10) > 1` does not automatically divide `k_1`), and `u_min >= k_1` is necessary for entry.

3. **P3 (Full `W(E_(10+m))` Weyl-orbit lockout mechanism and `E11..E18` positive real-root BFS):**
   - Because `s_1..s_10` fix `k` and reduce any forward `y` with `nrm(y) < 0` into `K_10` without leaving positive coordinates (`K_10` Reduction Lemma), NO real root `r` of `E_(10+m)` (positive or negative) can project to ANY vector `y` in the `W(E10)`-orbit of `m_web = 1`, `m_web = 4`, or `L = 1` (`(0, 1, m)` for `m >= 1`).
   - On Hostile Read E1's catch (`m_web = 4`, `(L = 1, k_2 = 1)` sending `k_1' = 0`), `s_11` keeps `c'[:10] = c[:10] != 0` and sends `c'_11 = 0` while `c'_12 = 1`, producing a non-negative vector with disconnected support, which is impossible for any real root; and on the `k_1' = 1` branches (`(2, 1)` and `(1, 2)`), `nrm(y')` shifts to `-4` or `-6`, `s_11` stays permanently blocked (`pair_11 <= 0` for all `L' >= 1, k_2' >= 1`), and `y' != 0` can never vanish.
   - Direct BFS of positive real roots of `E11..E18` from `alpha_1..alpha_N` will yield `0` real roots with `m_web in {1, 4, 7}` or `L(y_0) = 1`.

---

## Results (from `python3 sims/run1521/run.py`, `275.035s`, exit code `0`)

### Part 1 (P1): `m_web = 7` (`M^2 = 14`, `qA = 16`) across `E11..E24` (`computed`, `by hand`)
- **Exact result (`computed`):** Across ALL `14` rungs `E11..E24` (`m = 1..14`), enumerating all `1,626,845` full-support tails `k >= 1` with `qA_m(k) = 16` (`0, 0, 1, 23, 86, 300, 985, 2821, 7602, 20742, 57255, 154429, 398684, 983918`), ALL `3` orbits (`M14_1 = (0, 1, 7)`, `M14_2 = w_8 + 2*w_10` with `L=2, f=4`, `M14_3 = w_1 + w_9` with `L=3, f=3`) yield **`0/3` real roots in every rung `E11..E24`** (`Part 1` took `267.56s`).
- **A_m tail collapse (`computed`):** Under `s_12..s_{10+m}` alone, EVERY SINGLE ONE of the `1,626,845` tails `k >= 1` with `qA_m(k) = 16` collapses to `disconnected` (`1,596,650` total) or `negative` (`30,195` total), never reaching any `A_m`-anti-dominant tail!
- **All-`m` Partition Cutoff Proof (`by hand`):** Any positive real root `(y_0, k)` at any rung `E_{10+m}` (`m >= 1`) reduces under `s_12..s_{10+m}` (fixing `y_0` and `k_1`) to an `A_s`-anti-dominant tail `k(d)` (`s <= m`, `k_j = sum_{i>=j} d_i`) corresponding to a partition `d = (d_1 >= ... >= d_s >= 1)` of `k_1` satisfying `(sum d_j)^2 + sum d_j^2 = M^2 + 2 = 2*m_web + 2`. For `m_web = 7` (`qA = 16`), `s*(s + 1) <= 16` forces `s <= 3`, and checking `s = 1, 2, 3` (`2*k_1^2 = 16`, `k_1^2 - k_1*k_2 + k_2^2 = 8 = 2 (mod 3)`, and `qA_3(3, 2, 1) = 12 != 16`) proves **ZERO partitions exist for `qA = 16`**, locking out all `3` orbits of `m_web = 7` for **EVERY `E_{10+m}` (`m >= 1` to infinity)**.

### Part 2 (P2): Exact all-rung classification of `M^2 = 2..24` (`47` orbits) and `M^2 = 2..42` (`124` orbits)
- **Zero discrepancy (`computed`):** Brute-force full-support check (`M^2 = 2..16` in `E11..E18` and `M^2 = 18..24` in `E11..E16`) matches the Partition Cutoff Theorem with **`bf_mismatches = 0`** across all `47` orbits.
- **Exact entry counts across ALL `E_{10+m}` (`m >= 1` to infinity):**
  - `M^2 = 2..16` (`24` orbits): **`6/24` enter**, **`18/24` permanently locked out** (`M4_2` at `E12`, `M6_2` at `E11`, `M10_3` at `E13`, `M12_4` at `E12`, `M16_4` and `M16_5` at `E11`).
  - `M^2 = 18..24` (`23` orbits): **`5/23` enter**, **`18/23` permanently locked out** (`M18_5` at `E14`, `M20_5` at `E13`, `M22_5` at `E12`, `M24_6` and `M24_7` at `E12`).
  - Total `M^2 = 2..24` (`47` orbits): **`11/47` enter**, **`36/47` permanently locked out**.
  - Total `M^2 = 2..42` (`124` orbits): **`24/124` enter**, **`100/124` permanently locked out**.
- **Exact taxonomy of all `100` locked orbits in `M^2 = 2..42`:**
  1. **`m_web` Partition Obstruction (`19/100` locked orbits, `7/36` in `M^2 <= 24`):** `m_web in {1, 4, 7, 13, 19}` (`M^2 = 2, 8, 14, 26, 38`) have ZERO partitions `(sum d)^2 + sum d^2 = 2*m_web + 2`.
  2. **`L < min k_1` Wall (`77/100` locked orbits, `27/36` in `M^2 <= 24`):** Includes ALL `21` level-1 orbits `(0, 1, m)` plus `56` orbits with `L in {2, 3, 4, 5}` below the minimum partition `k_1` for that `m_web`. Every single entering orbit in `M^2 = 2..42` has `L >= k_1` (`0` entering orbits have `L < min k_1`), and every entering orbit has at least one witness with `k_1 = L`.
  3. **Null-boundary `a_1 >= 2` exceptions (`4/100` locked orbits: `M16_6 = 2*w_1`, `M24_8 = 2*w_1 + w_10`, `M34_8 = 2*w_1 + w_9`, `M36_10 = 3*w_1`):** Only `4` orbits in `M^2 = 2..42` pass both the partition test and `L >= min k_1` yet fail; `M16_6`, `M24_8`, `M34_8` descend to the null-`E9` boundary `(DELTA, 0, ..., -1)`, and `M36_10` hits `[2, 4, 5, 8, 7, 6, 5, 4, 3, 2, 1, -1]`.
- **`gcd(a) > 1` does NOT imply lockout (refuted!):** Two non-primitive orbits in `M^2 <= 42` (`M24_6 = 2*w_8` with `gcd = 2`, entering at `E12` via `k = [4, 1]`, and `M40_12 = 2*w_2` with `gcd = 2`, entering at `E12` via `k = [5, 1]` and `E16` via `k = [6, 5, 4, 3, 2, 1]`) DO enter real roots because `k` breaks the common divisor (`gcd(c) = 1`).
- **Arrow-in-the-label rule (`computed`):** Holds `100%` (`arrow_in_label_ok = True`).

### Part 3 (P3): Full `W(E_(10+m))` Weyl-orbit lockout & `E11..E18` real-root BFS (`computed`, `by hand`)
- **`K_10` Reduction Lemma (`by hand`):** Any positive real root `r = (y, k)` of `E_(10+m)` with `nrm(y) < 0` reduces via `s_1..s_10` (fixing `k` and preserving `r >= 0`) to `(y_0, k)` with `y_0 in K_10`, and negative real roots map to `-K_10` (`L < 0`). Thus locking `y_0 in K_10` across `E_(10+m)` locks the ENTIRE `W(E_(10+m))`-orbit of `y_0` (`pr_10(r)` can never land in `W(E10) . y_0`).
- **Hostile Read E1 verification (`computed`):** Across `M8_1` (`42` branches in `E11..E16`), `M8_2` (`12` branches), and `M8_3` (`12` branches): every `k_1' = 0` branch (`M8_1` with `L = 1, k_2 = 1`) keeps `c'[:10] = c[:10] != 0`, sets `c'_11 = 0`, and leaves `c'_12 = k_2 >= 1` (disconnected support, impossible for any real root); every `k_1' = 1` branch (`(L=2, k_2=1)` or `(L=1, k_2=2)`) shifts `m_web'` to `2` or `3`, leaves `pair_11 <= 0` permanently for all `L' >= 1, k_2' >= 1`, and leaves `y' != 0` unable to vanish.
- **`E11..E18` height-ordered positive real-root BFS (`computed`):** Generating `25,000` (`25,002` at `E11`, `25,001` at `E18`) lowest-height positive real roots per rung (`200,003` total):
  - `E11` (`h <= 70`): `6,080` inside roots (`nrm(y) < 0`), `m_web` in `{3, 8}` (`M6_2`, `M16_4`, `M16_5`).
  - `E12` (`h <= 60`): `10,793` inside roots, `m_web` in `{2, 3, 6, 8, 11}`.
  - `E13` (`h <= 55`): `12,801` inside roots, `m_web` in `{2, 3, 5, 6, 10}`.
  - `E14..E18` (`h <= 52..46`): `13,943..15,181` inside roots per rung, `m_web` in `{2, 3, 5, 6, 9, 10}` (`{2, 3, 5, 6, 9}` at `E18`).
  - **`0` roots** across all `200,003` BFS roots hit `m_web in {1, 4, 7}` or `L(y_0) = 1` or `L(y) = 1` (`nrm(y) < 0`).

---

## Failed predictions, surprises, slips, and limits

1. **`gcd(a) > 1` hypothesis failed (surprise):** Contrary to our tentative P2 expectation that non-primitive `v10` might lock out orbits, **`M24_6 = 2*w_8` (`gcd = 2`, enters `E12`)** and **`M40_12 = 2*w_2` (`gcd = 2`, enters `E12`)** enter real roots because `k = [4, 1]` and `[5, 1]` restore `gcd(c) = 1`.
2. **Exact Partition Cutoff Theorem (unexpected structural closure):** We did not predict beforehand that `A_{m-1}` reduction would collapse ALL finite-rung search to a finite list of integer partitions `(sum d_j)^2 + sum d_j^2 = 2*m_web + 2` (`s*(s + 1) <= 2*m_web + 2`), closing `m_web = 7` (plus `m_web = 13, 19`) for **every `E_{10+m}` to infinity**, and classifying all `124` orbits up to `M^2 = 42` across all rungs (`24/124` enter, `100/124` permanently locked).
3. **`L < k_1` vs `k_1 = L` distinction:** `L < min k_1` kills `77/100` locked orbits, and `M30_7` (`L = 5`, `k = [4]` at `E11`) plus `M40_12` (`L = 6`, `k = [5, 1]` at `E12`) show minimal witnesses can have `k_1 < L`, though never `k_1 > L`.
4. **No slips or crashes:** Script ran cleanly (`exit 0`, `275.035s`), with `bf_mismatches = 0`. Note that the `sims/run1520` / prompt summary had swapped labels `M14_2` (`L=2`, `w_8 + 2*w_10`) vs `M14_3` (`L=3`, `w_1 + w_9`); `run 1521` uses the exact `run 1520` `results.json` IDs (`M14_2` has `L=2`, `M14_3` has `L=3`) and prints both `a` and `(L, f)`.
5. **Limits:**
   - Brute-force `k >= 1` enumeration covers `E11..E24` for `m_web = 7`, `E11..E18` for `M^2 <= 16`, and `E11..E16` for `M^2 = 18..24`; extensions to `m_web = 1..21` (`m = 1..infinity`) rely on the **by-hand** Partition Cutoff Theorem (`s_{12}..s_{10+m}` descent), which is not yet formalized in Lean.
   - `E11..E18` BFS is capped at `25,000` lowest-height positive real roots per rung (`h <= 46..70`), so higher-height entries (like `m_web = 15` at `E11`) lie above the BFS cap and are captured by the chamber + partition check.
   - All claims are mathematical/combinatorial within `E_(10+m)`; no experimental measurement is touched.
