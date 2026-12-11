# Run 1568 (Wave 19D): Breaking the |w| = 19 Odd Salem Uniqueness Wall and the |w| = 13 Irreducible Obstruction

## Searched first

Pre-run searches completed by coordinator:
- `python3 scripts/registry.py find Bott periodicity Arf invariant 128D O-minus Potts L=3 Lambda3` -> `0` records; `seen.py` -> `0` lines.
- `python3 scripts/registry.py find Mahler conductor elliptic curve Euler generating function Salem length 21 23` -> `0` records; `seen.py` -> `0` lines.

Builds strictly on clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1512/run.py`, `sims/run1549/run.py`, `sims/run1552/run.py`, `sims/run1555/run.py`, `sims/run1556/run.py`, `sims/run1558/run.py`, `sims/run1560/run.py`, `sims/run1564/run.py`).

## What is put in

1. **Part 1: Breaking the `|w| = 19` odd Salem uniqueness wall (`|w| = 19` targeted, `|w| = 21`, `|w| = 23`, and `|w| = 25, 29, 35, 51`):**
   - Reuse `sims/run1564/run.py`'s exact zero-blind-spot Chebyshev `R(y)` test (`is_hyperbolic_o91_exact`) and iterated cyclic-shift + ShortLex + generator-conjugation + braid minimizer (`iterated_cyclic_min`).
   - Run targeted `|w| = 19` hunts (`~42,000` words):
     * Five rare full-support partitions: `(2^9, 1)` (`10,000`), `(3, 2^7, 1^2)` (`8,000`), `(3^2, 2^5, 1^3)` (`8,000`), `(4, 3^2, 2^2, 1^5)` (`6,000`), `(6, 3^2, 1^7)` (`6,000`).
     * Targeted `s_i * w_{18}` and `w_{18} * s_i` extensions built from hyperbolic `w_{18}` witnesses covering ALL 4 even Salem cores (`1.176281`, `1.216392`, `1.261231`, `1.293486`).
   - Run broad + structured `|w| = 21` (`>= 30,000` random/uniform + `(3, 2^9)` + structured products `w_{10} * s_a * w'_{10}`, `s_i * w_{20}`, `w_{15} * w_6`) and `|w| = 23` (`>= 30,000` random/uniform + structured products `w_{12} * s_a * w_{10}`, `w_{15} * w_8`).
   - Run random cyclically reduced full-support walks at `|w| = 25, 29, 35, 51` (`10,000` each: `5,000` `random_reduced_word_all10` + `5,000` `random_uniform_full_support_cyclically_reduced`) to guarantee multiple distinct odd Salem polynomials and pin down the exact minimal odd length where a second odd Salem polynomial first enters.
   - For EVERY distinct odd hyperbolic polynomial found at `|w| <= 23` (and at least the smallest 25 cores by `mu` or minimal odd length across all lengths, plus all degree `< 8` cores), compute: exact degree-10 integer charpoly, irreducible Salem factor (degree 8, 6, 4, or 2), exact spectral radius `mu`, true iterated minimal odd conjugacy length, sample witness word, and exact finite orders in `O^+(10, 2)` and `SO(32)` via Run 1558's homomorphism.

2. **Part 2: Structural investigation of irreducible `|w| = 13` words in `(3, 2, 1^8)` and `(2, 2, 2, 1^7)`:**
   - Sample cyclically reduced words in `(3, 2, 1^8)` and `(2, 2, 2, 1^7)` until collecting `>= 100` genuinely irreducible minimal-length-13 words in EACH partition (pre-filtered by ShortLex length 13 on the word and all 12 cyclic shifts, then verified to stay at length 13 under `iterated_cyclic_min` with `max_states = 400, braid_trials = 500`).
   - Classify EVERY distinct charpoly among all `>= 200` irreducible `|w| = 13` words: exact `R(y)` check for `mu = 1`, exact cyclotomic factorization, finite order (`M^{lcm} == I` and exact minimal order) vs infinite parabolic order (`M^{lcm} != I`), and `O^+(10, 2)` / `SO(32)` orders.
   - For each distinct irreducible `|w| = 13` charpoly / witness, compute exact rational bases of `ker(M - I)` and `ker(M + I)` in `Q^{10}` and exact Lorentzian signatures `(n_+, n_0, n_-)` of `C_{10}` restricted to `ker(M - I)` and `ker(M + I)` via exact rational symmetric congruence diagonalization, checking whether every irreducible `|w| = 13` word fixes a nonzero spacelike or null vector (or lies in a finite/parabolic 9D stabilizer).

## Predictions (stated before running)

- **P1 (`|w| = 19` targeted and `|w| = 21..51` odd Salem spectrum):**
  1. At `|w| = 19`, `x^8 - x^5 - x^4 - x^3 + 1` (`mu = 1.280638156268`) will account for `> 90%` of hyperbolic hits, with at most `0..2` new odd Salem polynomials appearing in the rare partitions or `s_i * w_{18}` extensions, and global minimal odd length `15` will remain unique.
  2. By `|w| = 21` and `|w| = 23`, the odd uniqueness wall will decisively break: we will find at least `3` new distinct odd Salem polynomials at `|w| = 21` and at least `8` distinct odd Salem polynomials across `|w| = 19..23`, with the second odd Salem polynomial first entering at minimal odd length `19` or `21` (most likely `21` in generic sampling or `19` in `(2^9, 1)`).
  3. Across `|w| = 25, 29, 35, 51`, at least `30` distinct odd Salem polynomials will appear, including at least `1` lower-degree Salem core (degree `6`, `4`, or `2`, where extra `Phi_m` factors split off from `Q(x)`), and at least `1` odd hyperbolic polynomial will have `1.176281 <= mu < 1.280638` (smaller `mu` than the `|w| = 15` core). Every odd hyperbolic witness will have finite order in `O^+(10, 2)` and `SO(32)`.
- **P2 (`|w| = 13` irreducible words in `(3, 2, 1^8)` and `(2, 2, 2, 1^7)`):**
  1. All `>= 200` genuinely irreducible minimal-length-13 words (`>= 100` in each partition) will have `mu = 1` (`0` hyperbolic hits) and factor completely into cyclotomic polynomials `Phi_m` (`m <= 30`).
  2. Both elliptic (finite order, `n_- = 1` timelike direction in `ker(M - I)`) and parabolic (infinite order, `n_0 >= 1, n_- = 0` null direction in `ker(M - I)`) classes, or purely elliptic finite-order classes, will appear, with `100%` of irreducible `|w| = 13` words fixing a nonzero spacelike or null vector in `ker(M - I)` or `ker(M + I)` (`ker(M + I)` purely spacelike with `dim >= 1`).

---

## Results (`88.957s`, Python `3.9.6`, `sims/run1568/results.json`)

### Part 1: Breaking the `|w| = 19` Odd Salem Uniqueness Wall (`computed`)

Across `157,640` odd full-support cyclically reduced words tested over `|w| = 19, 21, 23, 25, 29, 35, 51` (`709` total hyperbolic hits under the zero-blind-spot exact Chebyshev `R(y)` test), we found **`11` distinct degree-10 charpolys** representing **`8` distinct irreducible odd Salem cores** (`5` of degree `8`, `3` of degree `6`):

| Length `L` | Tested | Hyperbolic hits (`%`) | Distinct `cp10` | New `cp10` first seen | Core degrees seen | `min_mu .. max_mu` |
| ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| `19` (targeted + `s_i w_{18}`) | `40,944` | `115` (`0.28087%`) | `2` | `2` | `{8: 2}` | `1.2806381563 .. 1.3599997117` |
| `21` (random + struct) | `41,696` | `195` (`0.46767%`) | `2` | `0` | `{8: 2}` | `1.2806381563 .. 1.3599997117` |
| `23` (random + struct) | `35,000` | `131` (`0.37429%`) | `2` | `0` | `{8: 2}` | `1.2806381563 .. 1.3599997117` |
| `25` (`5k + 5k`) | `10,000` | `20` (`0.20000%`) | `1` | `0` | `{8: 1}` | `1.2806381563 .. 1.2806381563` |
| `29` (`5k + 5k`) | `10,000` | `40` (`0.40000%`) | `3` | `1` | `{8: 3}` | `1.2806381563 .. 1.4250052678` |
| `35` (`5k + 5k`) | `10,000` | `51` (`0.51000%`) | `4` | `2` | `{6: 1, 8: 3}` | `1.2806381563 .. 1.4579874796` |
| `51` (`5k + 5k`) | `10,000` | `157` (`1.57000%`) | `11` | `6` | `{6: 6, 8: 5}` | `1.2806381563 .. 1.5823471837` |

- **How the `|w| = 19` wall broke:**
  - At `|w| = 19`, `112 / 115` hits were the `cmin = 15` core `1.280638156268`, while **`3 / 115` hits** (in `part_2x9_1` and `si_w18_all4_cores`) yielded the **second odd Salem polynomial**, `x^8 - x^7 + x^6 - 2x^5 + x^4 - 2x^3 + x^2 - x + 1` (`mu = 1.359999711712`, minimal odd length `19`, `O^+(10, 2)` order `34`, `SO(32)` order `136`).
  - At `|w| = 21`, the `1.360000` polynomial appeared in `part_3_2x9`, `w10_sa_w10`, and `w15_w6` (but `0` times in `30,000` random/uniform `|w| = 21` words); at `|w| = 23`, it appeared in all `4` batches including `random_all10` and `uniform_full_support`.
  - Meanwhile, cores with minimal odd lengths `21`, `23`, `25`, and `29` were too rare to hit directly at `|w| = 21` or `23`, and were caught via `|w| = 29, 35, 51` random walks followed by iterated conjugacy minimization (`51 -> 25`, `35 -> 21`, `35 -> 23`, `29 -> 21`, `51 -> 29`).

- **All `11` distinct odd hyperbolic charpolys (`8` distinct Salem cores), sorted by iterated minimal odd length `cmin`:**
  1. `cmin = 15`, `deg = 8`, `mu = 1.280638156268` (`rate/Lehmer = 1.015694`), `core = [1, 0, 0, -1, -1, -1, 0, 0, 1]`, `removed = []`, `O^+ = 34`, `SO32 = 68`.
  2. `cmin = 19`, `deg = 8`, `mu = 1.359999711712` (`rate/Lehmer = 0.996775`), `core = [1, -1, 1, -2, 1, -2, 1, -1, 1]`, `removed = []`, `O^+ = 34`, `SO32 = 136`, min witness `[1, 2, 5, 4, 2, 3, 1, 7, 6, 5, 4, 3, 8, 7, 9, 8, 7, 6, 10]`.
  3. `cmin = 21`, `deg = 6`, `mu = 1.401268367940` (`rate/Lehmer = 0.989520`), `core = [1, 0, -1, -1, -1, 0, 1]`, `removed = [Phi_6]` (first seen at `35`), `O^+ = 30`, `SO32 = 120`, min witness `[4, 3, 6, 5, 7, 6, 5, 4, 2, 3, 1, 4, 3, 5, 4, 2, 6, 5, 8, 9, 10]`.
  4. `cmin = 21`, `deg = 6`, `mu = 1.401268367940`, same core `[1, 0, -1, -1, -1, 0, 1]`, `removed = [Phi_3]` (first seen at `51`), `O^+ = 30`, `SO32 = 120`.
  5. `cmin = 21`, `deg = 8`, `mu = 1.425005267838` (`rate/Lehmer = 1.038787`), `core = [1, -1, 0, -1, 1, -1, 0, -1, 1]`, `removed = []` (first seen at `29`), `O^+ = 30`, `SO32 = 120`.
  6. `cmin = 23`, `deg = 8`, `mu = 1.457987479648` (`rate/Lehmer = 1.009733`), `core = [1, 0, -1, -1, 0, -1, -1, 0, 1]`, `removed = []` (first seen at `35`), `O^+ = 36`, `SO32 = 72`.
  7. `cmin = 25`, `deg = 6`, `mu = 1.506135679554` (`rate/Lehmer = 1.009000`), `core = [1, -1, 0, -1, 0, -1, 1]`, `removed = [Phi_4]` (first seen at `51`), `O^+ = 12`, `SO32 = 24`.
  8. `cmin = 25`, `deg = 6`, `mu = 1.506135679554`, same core `[1, -1, 0, -1, 0, -1, 1]`, `removed = [Phi_3]` (first seen at `51`), `O^+ = 12`, `SO32 = 24`.
  9. `cmin = 25`, `deg = 6`, `mu = 1.506135679554`, same core `[1, -1, 0, -1, 0, -1, 1]`, `removed = [Phi_6]` (first seen at `51`), `O^+ = 12`, `SO32 = 12` (`ord_Ud_in_H10 = 1`).
  10. `cmin = 25`, `deg = 8`, `mu = 1.523060248947` (`rate/Lehmer = 1.036531`), `core = [1, -1, -1, 0, 1, 0, -1, -1, 1]`, `removed = []` (first seen at `51`), `O^+ = 34`, `SO32 = 68`.
  11. `cmin = 29`, `deg = 6`, `mu = 1.582347183680` (`rate/Lehmer = 0.974667`), `core = [1, 0, -1, -2, -1, 0, 1]`, `removed = [(x - 1), (x - 1)]` (first seen at `51`), `O^+ = 8`, `SO32 = 16`.

### Part 2: Structural Classification of `220` Irreducible `|w| = 13` Words (`computed`)

- **Collection:**
  - `(3, 2, 1^8)`: `19,596` sampled -> `1,665` ShortLex len 13 -> `331` all-cyclic-shifts len 13 -> **`110`** verified irreducible (`3` distinct charpolys).
  - `(2, 2, 2, 1^7)`: `20,168` sampled -> `3,628` ShortLex len 13 -> `573` all-cyclic-shifts len 13 -> **`110`** verified irreducible (`4` distinct charpolys).
- **Zero hyperbolic hits (`0 / 220`):** Every one of the `220` irreducible `|w| = 13` words has `mu = 1` and falls into **just `4` charpoly classes** (with zero sub-variants in order or signature):
  1. `Phi_1 * Phi_2 * Phi_30` (`n = 108`: `75` in `(3, 2, 1^8)`, `33` in `(2, 2, 2, 1^7)`): finite elliptic order `30` in `W(E_{10})`, `ker(M - I)` is `1`-dim **purely timelike** `(0+, 00, 1-)`, `ker(M + I)` is `1`-dim **purely spacelike** `(1+, 00, 0-)`, `O^+(10, 2) = 30`, `SO(32) = 120`.
  2. `Phi_1^3 * Phi_2 * Phi_4 * Phi_5` (`n = 98`: `33` in `(3, 2, 1^8)`, `65` in `(2, 2, 2, 1^7)`): **infinite parabolic** (`3 x 3` Jordan block at `+1`, `rk(M-I) - rk((M-I)^2) = 1`), `ker(M - I)` is `1`-dim **purely null** `(0+, 10, 0-)`, `ker(M + I)` is `1`-dim **purely spacelike** `(1+, 00, 0-)`, `O^+(10, 2) = 40`, `SO(32) = 80`.
  3. `Phi_1^3 * Phi_2 * Phi_3 * Phi_5` (`n = 7`: `2` in `(3, 2, 1^8)`, `5` in `(2, 2, 2, 1^7)`): **infinite parabolic** (`3 x 3` Jordan block at `+1`), `ker(M - I)` is `1`-dim **purely null** `(0+, 10, 0-)`, `ker(M + I)` is `1`-dim **purely spacelike** `(1+, 00, 0-)`, `O^+(10, 2) = 60`, `SO(32) = 120`.
  4. `Phi_1^3 * Phi_2 * Phi_18` (`n = 7`: `0` in `(3, 2, 1^8)`, `7` in `(2, 2, 2, 1^7)`): finite elliptic order `18` in `W(E_{10})`, `ker(M - I)` is `3`-dim **Lorentzian indefinite** `(2+, 00, 1-)` (fixes timelike, null, and spacelike vectors), `ker(M + I)` is `1`-dim **purely spacelike** `(1+, 00, 0-)`, `O^+(10, 2) = 18`, `SO(32) = 18`.
- **Summary of fixed subspaces:** `115 / 220` (`52.3%`) are finite-order elliptic (`ker(M - I)` contains timelike), `105 / 220` (`47.7%`) are infinite-order parabolic (`ker(M - I)` is 1D purely null), and `220 / 220` (`100%`) have `ker(M + I)` `1`-dim purely spacelike (so `100%` fix a nonzero spacelike vector at `-1` and preserve a `9`-dimensional Lorentzian hyperplane `v_-^\perp`).

## Failed predictions

1. **P1.2 (prolificacy at `|w| = 21` and `|w| = 23`):** Predicted `>= 3` new odd Salem polynomials directly at `|w| = 21` and `>= 8` across `|w| = 19..23`. In fact, direct sampling + structured products at `|w| = 21` (`41,696` words) and `|w| = 23` (`35,000` words) yielded only the **same `2` charpolys** (`1.280638` and `1.360000`) already found at `|w| = 19`. Minimal-length `21` and `23` cores exist (`1.401268`, `1.425005`, `1.457987`), but were only reached by sampling `|w| = 29, 35, 51` and minimizing downward.
2. **P1.3 (`>= 30` cores and `mu < 1.280638`):** Predicted `>= 30` distinct odd Salem polynomials across `|w| = 25..51` and at least `1` with `1.176281 <= mu < 1.280638`. Instead, only `11` distinct charpolys (`8` distinct Salem cores) appeared across all `157,640` words (`19..51`), because even at `|w| = 51` only `1.57%` of random cyclically reduced words are hyperbolic; moreover, **none** had `mu < 1.280638156268` (`mu` climbed monotonically with `cmin`, keeping `ln(mu) / cmin` in `0.0158..0.0169`).
3. **P2.2 nuance:** While `220 / 220` words fixed a nonzero spacelike or null vector in `ker(M - I) + ker(M + I)`, the largest class (`108 / 220`, `Phi_1 Phi_2 Phi_30`) fixed **no** spacelike or null vector in `ker(M - I)` itself (`ker(M - I)` was 1D purely timelike).

## Slips and Limits

- In `collect_len18_witnesses_all_4_cores`, random sampling + `5,000` conjugation attempts yielded `80` length-18 witnesses for `1.176281` and `1.216392`, `21` for `1.261231`, and `3` for `1.293486` (`2,944` total `s_i * w_{18}` words tested).
- All searches at `|w| = 13` (irreducible sampling) and `|w| = 19..51` are sampled rather than exhaustive; an exhaustive algebraic proof explaining why `|w| = 13` irreducible words only hit those `4` elliptic/parabolic classes (and whether any other classes exist in the finite set of irreducible length-13 words) remains open.
- Also open: whether any odd word of any length in `W(E_{10})` can achieve `mu < 1.280638156268` (or `sign_pair = -1` on the Salem pair).

