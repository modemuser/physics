# Lab Notes: Run 1572 (Wave 20D)

**Date:** 2026-11-28
**Script:** `sims/run1572/run.py`
**Output:** `sims/run1572/results.json`
**Runtime:** `56.983s` (`python3` 3.9.6, clean crystal stdlib only)
**Standing:** Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1549/run.py`, `sims/run1552/run.py`, `sims/run1555/run.py`, `sims/run1558/run.py`, `sims/run1560/run.py`, `sims/run1564/run.py`, `sims/run1568/run.py`). Pure Python 3.9 stdlib only. Zero comparisons with experimental measurements.

---

## Searched first (from coordinator)

- `python3 scripts/registry.py find SO256 256D E16 conductor 11 17 Jacobi triple product` -> `0` records; `seen.py` -> `0` lines.
- `python3 scripts/registry.py find hyperplane reflection factorization irreducible length 13 sign_pair odd Salem` -> hits `CRY-341`, `CRY-361`, `CRY-365` (`0` lines in `seen.py`).

---

## What is put in

1. **Part 1: Structural Mechanism of the `|w| = 13` Irreducible 4-Class Obstruction:**
   - Collect a fresh sample of `>= 500` genuinely irreducible `|w| = 13` words (`260` in `(3, 2, 1^8)` and `260` in `(2, 2, 2, 1^7)`, `520` total) using `shortlex_reduce_word` on the word and all 12 cyclic shifts, plus `iterated_cyclic_min(max_states=220, braid_trials=220)`. Check whether any 5th charpoly class appears.
   - For EVERY collected `|w| = 13` word `M`:
     - Compute the exact primitive integer `-1`-eigenvector `v_- in ker(M + I)` and its exact Lorentzian norm `(v_-, v_-)` in `C_{10}`.
     - When `(v_-, v_-) = 2`, conjugate `v_-` back to a simple root `alpha_i` via exact Coxeter reflection descent (`u(v_-) = alpha_i`). Compute `w_conj = ShortLex(u * w * u^{-1})` and `w' = ShortLex(s_i * w_conj)`, verifying `M'(alpha_i) = alpha_i` and `det(M') = +1`, and recording the lengths and generator supports of `w_conj` and `w'`.
     - Perform exact Coxeter chamber descent on `ker(M - I)` (`v_+` timelike for elliptic classes, `v_0` null for parabolic classes) into the fundamental chamber `D_0` (`u_0(v) in D_0`), recording which parabolic subgroup `W_J` (`|J| <= 9`) `ShortLex(u_0 * w * u_0^{-1})` lands in and its true Coxeter length.
   - Compute `(v_-, v_-)` and `ker(M - I)` norms for all `11` odd hyperbolic charpoly classes from `run1568` (including `cmin = 15`, `mu = 1.280638156268`) and sample even words (`|w| = 12`) with `ker(M + I) != 0`.
   - Prove the `9`-reflection reduction of `(3, 2, 1^8)` (`s_b u s_b v` -> eliminate `b`, pair two `a`s -> `9` roots `r_1..r_9`), verify it on all `260` `(3, 2, 1^8)` words, and exhaustively enumerate all reachable `9`-root Gram matrix signatures `(n_+, n_0, n_-)` across `(3, 2, 1^8)`.

2. **Part 2: Orthochronous `sign_pair = +1` Theorem, `100,000`-Word Odd Hunt, and Exhaustive Degree `<= 8` Salem Minimum:**
   - Verify computationally that `s_i(v_{in}) in int(C^+)` (`(s_i(v_{in}), v_{in}) < 0` for all `10` simple reflections) alongside the by-hand proof that `W(E_{10}) subset O^+(9, 1)` forces `sign_pair = +1` for `100%` of hyperbolic elements.
   - Screen `100,000` targeted odd words (`s_i * W_{10}^k` and conjugations `15,000`; `s_i * w_{even}` and `s_i s_j s_k * w_{even}` across all `4` even cores `25,000`; rare flat odd partitions at `|w| = 15..25` `30,000`; long uniform walks at `|w| = 31, 41, 61` `23,000`; small-`mu` products `7,000`) using exact `is_hyperbolic_o91_exact`. Audit exact 80-bit `mu`, `sign_pair`, `cmin`, and `O^+(10, 2)` / `SO(32)` orders for all distinct cores.
   - Run an exhaustive exact integer `R(y)` + Sturm root-count search over ALL palindromic monic integer polynomials of degrees `2, 4, 6, 8` with `1 < mu <= 1.41` to verify mathematically whether any degree `<= 8` Salem number exists below `1.280638156268`.

---

## Predictions (stated before running)

- **P1 (`|w| = 13` irreducible obstruction and `(v_-, v_-)` root structure):**
  1. Across `>= 500` freshly collected irreducible `|w| = 13` words (`>= 260` in `(3, 2, 1^8)` and `>= 260` in `(2, 2, 2, 1^7)`), `0` will be hyperbolic and no 5th charpoly class will appear (only the `4` classes from Run 1568).
  2. Across `100%` of the `500+` irreducible `|w| = 13` words, `v_- in ker(M + I)` will have exact norm `(v_-, v_-) = +2` (a real root of `E_{10}`).
  3. Under `v_-` descent (`u(v_-) = alpha_i`), `M' = s_i u M u^{-1}` will fix `alpha_i` and have `det = +1`, but `w' = ShortLex(s_i u w u^{-1})` will generally NOT lie in `E_{10} \ {i}`. In contrast, Coxeter chamber descent on `ker(M - I)` (`v_+` or `v_0` into `D_0`) will conjugate `100%` of words literally into a `9`-node parabolic subgroup `W_J`, and many/all will shorten strictly below length `13` (to `9` or `11`).
  4. For the `15`-step odd hyperbolic word `mu = 1.280638156268`, `(v_-, v_-)` will be `> 2`.
  5. Enumerating all `9`-root sets `{r_1, ..., r_9}` reachable from `(3, 2, 1^8)` will show that their Gram matrices never allow a hyperbolic element.

- **P2 (Orthochronous `sign_pair = +1`, `100,000` targeted odd words, and exhaustive degree `<= 8` Salem minimum):**
  1. Every simple reflection satisfies `(s_i(v_{in}), v_{in}) < 0`, and `100%` of hyperbolic hits across the `100,000` targeted odd words will have `sign_pair = +1` (`0` hits with `sign_pair = -1`).
  2. Across the `100,000` targeted odd words, `0` hits will have `1 < mu < 1.280638156268`, while new odd Salem cores with `mu > 1.280638` will be discovered.
  3. The exhaustive exact integer `R(y)` + Sturm search over all palindromic monic integer polynomials of degrees `2, 4, 6, 8` will find `0` Salem numbers in `(1, 1.280638156268)`, confirming `1.280638156268` (`x^8 - x^5 - x^4 - x^3 + 1`) as the exact mathematical minimum degree-`<= 8` Salem number.

---

## Results (`56.983s`, Python `3.9.6`, `sims/run1572/results.json`)

### Part 1: Structural Mechanism of the `|w| = 13` Irreducible 4-Class Obstruction (`computed`)

1. **Collection (`520 / 520` non-hyperbolic, `0` new classes):**
   - `(3, 2, 1^8)`: `41,854` sampled -> `3,485` ShortLex `13` -> `653` all-cyclic-shifts `13` -> `260` verified irreducible under `iterated_cyclic_min` (`3` distinct charpolys). Note: `131 / 260` hopped partition to `(2, 2, 2, 1^7)` under braid moves inside `iterated_cyclic_min`.
   - `(2, 2, 2, 1^7)`: `40,991` sampled -> `7,314` ShortLex `13` -> `1,077` all-cyclic-shifts `13` -> `260` verified irreducible (`4` distinct charpolys; `55 / 260` hopped to `(3, 2, 1^8)`).
   - Combined (`520` words): `0 / 520` hyperbolic, **only the same `4` charpoly classes** (no 5th class).

2. **Root norm `(v_-, v_-)` and `ker(M - I)` chamber descent (why `|w| = 13` collapses completely):**
   Contrary to P1.2, `norm(v_-)` is **NOT** always `2`; instead, each of the `4` charpoly classes has a unique fixed `norm(v_-)` and collapses strictly below length `13` under deterministic Coxeter chamber descent `u_0` on `ker(M - I)` into `D_0`:

   | Class | Count (`321^8` / `2221^7`) | Cyclotomic | `norm(v_-)` | `ker(M - I)` `D_0` stabilizer `J` | `len(u_0 w u_0^{-1})` |
   | :--- | ---: | :--- | ---: | :--- | ---: |
   | `1` | `236` (`81` / `155`) | `Phi_1^3 Phi_2 Phi_4 Phi_5` | **`16`** (`236/236`) | `E_9` (missing `10`) | **`11`** (`236/236`) |
   | `2` | `220` (`142` / `78`) | `Phi_1 Phi_2 Phi_{30}` | **`2`** (`220/220`) | `E_8 x A_1` (missing `9`) | **`9`** (`220/220`) |
   | `3` | `58` (`37` / `21`) | `Phi_1^3 Phi_2 Phi_3 Phi_5` | **`8`** (`58/58`) | `E_9` (missing `10`) | **`9`** (`58/58`) |
   | `4` | `6` (`0` / `6`) | `Phi_1^3 Phi_2 Phi_{18}` | **`6`** (`6/6`) | `E_7 x A_2` (missing `8`; word uses `E_7` only) | **`7`** (`6/6`) |

   - **Key finding (`computed`):** `520 / 520` (`100%`) of the words that resisted `iterated_cyclic_min` at length `13` were NOT conjugacy-minimal at length `13`: they were trapped behind multi-step conjugation barriers (`len(u_0) = 3..12`), and deterministic Coxeter chamber descent `u_0` on `ker(M - I)` conjugated `100%` of them into `9`-node (or `7`-node) parabolic subgroups at lengths **`11` (`236`), `9` (`278`), or `7` (`6`)**.
   - For the `220` Class 2 words with `(v_-, v_-) = 2`: descending `v_-` to `alpha_i` (`i in {4, 5, 6, 7, 8}`) gave `len(w_conj) = 13` and `len(w') = 12` (`w' = ShortLex(s_i w_conj)` fixed `alpha_i` with `det = +1`), with `0 / 220` lying in `E_{10} \ {i}` because `w'` still used `s_i` internally (fixing `alpha_i` via conjugation inside `alpha_i^\perp`).

3. **Part 1(c): `(v_-, v_-)` on odd hyperbolic words and even words (`computed`):**
   - For `cmin = 15`, `mu = 1.280638156268`: `norm(v_-) = 6`, `dim ker(M - I) = 1`, `norm(v_+) = 2` (spacelike).
   - Across all `11` odd hyperbolic classes from Run 1568: `norm(v_-)` takes values `{2, 4, 6, 10, 14, 20, 22, 30}`. Notably, `#4` (`cmin = 21`, `deg 6` core `1.401268` with `Phi_3`) HAS **`norm(v_-) = 2`** (a real root!) while still being hyperbolic (`norm(v_+) = 6`), showing that `(v_-, v_-) = 2` does NOT forbid hyperbolicity (`alpha_i^\perp` is Lorentzian `(8, 1)`).
   - Across `12` sample length-`12` even words with `ker(M + I) != 0`: `dim ker(M + I) = 2` purely spacelike, with first basis vector norm in `{2, 4, 6}`.

4. **Exhaustive `(3, 2, 1^8)` 9-reflection reduction and Gram census (`computed` + `by hand`):**
   - Every word `w` in `(3, 2, 1^8)` cyclically shifts to `s_b u s_b v`, eliminates `b` (`s_b u s_b`), and pairs two of the three copies of `a`, reducing identically to a product of `9` reflections in `9` roots `{r_1, ..., r_9}`.
   - Exhaustive enumeration over all `(a, b)` pairs (`90`) and local neighbor conjugation states (`685` distinct `9`-root sets covering all words in `(3, 2, 1^8)`) yields **ONLY** Gram signatures `(9+, 00, 0-)` (`484 / 685`) and `(8+, 10, 0-)` (`201 / 685`), with **`0 / 685` negative eigenvalues**. Hence no word in `(3, 2, 1^8)` can ever have `mu > 1`.

### Part 2: Orthochronous `sign_pair = +1` Proof, `100,000`-Word Hunt, and Exhaustive Degree `<= 8` Salem Minimum (`computed` + `by hand`)

1. **Orthochronous verification (`100%` `sign_pair = +1`):**
   - `v_{in}` has `(v_{in}, v_{in}) = -1240` (`< 0`, timelike in `C^+`); for all `10` simple reflections, `(s_i(v_{in}), v_{in}) = -1241 < 0`, verifying `W(E_{10}) subset O^+(9, 1)`.
   - Across `100,000` targeted odd words (`7,027` hyperbolic hits), **`0 / 7,027` had `sign_pair = -1`** (`7,027 / 7,027` had `sign_pair = +1`).

2. **`100,000` targeted odd word census (`7,027` hits, `13` distinct Salem cores):**
   - `si_W10k_and_conj`: `6,197 / 15,000` (`41.3%`) hits, `9` distinct charpolys; `si_and_sijk_w_even_ext`: `84 / 25,000` (`1` cp: `1.280638`); `flat_15..25`: `40 / 30,000`; `long_unif_31,41,61`: `265 / 23,000` (`10` cp at `|w| = 61`); `small_mu_products`: `441 / 7,000` (`6` cp).
   - **`0 / 7,027` hits had `1 < mu < 1.280638156268`.**
   - Uncovered **`6` new odd Salem cores** (raising the clean-crystal odd catalog from `8` to `14` total cores, `13` seen in Run 1572):
     - `mu = 1.547196965626` (`deg 8`, `[1, -2, 2, -3, 3, -3, 2, -2, 1]`, `cmin <= 27`, `O^+ = 34`, `SO32 = 136`)
     - `mu = 1.556030191323` (`deg 6`, `[1, -1, -1, 1, -1, -1, 1]`, `rem = [Phi_4]`, `cmin <= 27`, `O^+ = 28`, `SO32 = 28`)
     - `mu = 1.605449828808` (`deg 8`, `[1, -2, 1, 0, -1, 0, 1, -2, 1]`, `cmin <= 29`, `O^+ = 10`, `SO32 = 40`)
     - `mu = 1.635573129922` (`deg 6`, `[1, -2, 2, -3, 2, -2, 1]`, `rem = [Phi_4]`, `cmin <= 39`, `O^+ = 36`, `SO32 = 72`)
     - `mu = 1.781643598608` (`deg 6`, `[1, -1, -1, 0, -1, -1, 1]`, `rem = [Phi_4]`, `cmin <= 37`, `O^+ = 24`, `SO32 = 48`)
     - `mu = 1.883203505914` (`deg 4`, `[1, -2, 1, -2, 1]`, `rem = [Phi_5]`, `cmin <= 39`, `O^+ = 30`, `SO32 = 60`; **first degree-4 odd Salem core**!)

3. **Exhaustive mathematical search for degree `<= 8` Salem numbers `<= 1.41` (`6.813s`):**
   - Exact Sturm + rational root-multiplicity search over ALL monic palindromic integer polynomials of degrees `2, 4, 6, 8` with `1 < mu <= 1.41` found `8` total polynomial matches (including cyclotomic multiples) representing **exactly `3` distinct irreducible Salem cores**:
     1. `1.280638156268` (`deg 8`, `x^8 - x^5 - x^4 - x^3 + 1`)
     2. `1.359999711712` (`deg 8`, `x^8 - x^7 + x^6 - 2x^5 + x^4 - 2x^3 + x^2 - x + 1`)
     3. `1.401268367940` (`deg 6`, `x^6 - x^4 - x^3 - x^2 + 1`)
   - **`0` Salem numbers of degree `<= 8` exist in `(1, 1.280638156268)`**, proving mathematically that `1.280638156268` is the **exact absolute minimum** odd hyperbolic spectral radius in `W(E_{10})` across all word lengths.

---

## Failed predictions

1. **P1.2 FAILED (`(v_-, v_-) = 2` for `100%` of `|w| = 13` irreducible words):** Only `220 / 520` (`42.3%`, exclusively Class 2 `Phi_1 Phi_2 Phi_{30}`) had `(v_-, v_-) = 2`; Classes 1, 3, and 4 had `(v_-, v_-) = 16` (`236`), `8` (`58`), and `6` (`6`), respectively. (And conversely, hyperbolic `cmin = 21` core `1.401268` with `Phi_3` had `(v_-, v_-) = 2`, showing `(v_-, v_-) = 2` neither characterizes `|w| = 13` nor blocks hyperbolicity.)

---

## Slips and Limits

- **Slips caught before final run:**
  1. First run crashed with `IndexError` in `reduce_3218_to_9_roots` because `iterated_cyclic_min` mutated `131 / 260` `(3, 2, 1^8)` words via braid moves into `(2, 2, 2, 1^7)` at length `13`; fixed by passing the original unbraided `(3, 2, 1^8)` word `w_orig` to `reduce_3218_to_9_roots`.
  2. Initial version of `exhaustive_salem_deg_le_8` returned `0` cores because of two bugs caught by the `mu <= 1.41` sanity check: `chebyshev_R_to_palindromic_Q` for `deg 4` had `c4 + 2*c2 + 2` instead of `c4 + 2*c2 + 6`, and `check_R` checked `n_in != len(r) - 1` instead of `n_in != len(r) - 2`. After fixing both, the search recovered the exact `3` smallest degree `<= 8` Salem cores (`1.280638`, `1.360000`, `1.401268`).
- **Limits:**
  - `(2, 2, 2, 1^7)` was sampled (`40,991` words -> `260` `iterated_cyclic_min`-irreducible) rather than exhaustively enumerated over all `9`-root / `11`-reflection Gram matrices (unlike `(3, 2, 1^8)`, which was proved exhaustively).
  - For the `6` newly discovered odd Salem cores in `part2`, `cmin` (`27..39`) is an upper bound from `300`-state `iterated_cyclic_min` rather than proven global minimal length (`#4`, `1.425005`, showed `23` at `300` states vs `21` in Run 1568's `700`-state run).
