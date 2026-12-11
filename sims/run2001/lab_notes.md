# Run 2001: Lead C — Each generation at its own mirror (C1, C2, C3, C4)

Exact arithmetic: integer matrices, `Q(lambda_n)` polynomials modulo the Salem factor (reusing `sims/run1998/run.py`'s `Field`), `Q(kappa)` polynomials modulo `E38`'s quartic `kappa^4 - 34 kappa^3 + 336 kappa^2 - 1294 kappa + 1711`, `sympy` rationals, `Fraction`; `mpmath` (70 dps) for display and pre-screens only, with every exact identity verified in integers / `Q(lambda_n)` / `Q(kappa)` / `Q`. `src/python/physics/` strictly read-only.
Files: `predictions.md` (written and closed before `run.py`), `run.py`, `out.txt` (573 lines), `results.json`, `draft_record.json`.
Storeys: `N = 12, 13, 18, 25, 38`. Reflection orders: `c` (`STANDARD_ORDER + [10..N]`) and `bip` (`[1,4,6,8,10..] + [2,3,5,7,9..]`, `run1998`'s bipartite order).
Labels: both older labels (`old_label`) and tick's-frame labels (`tick_frame_label`); each statement says which. No measured mass values used.

## Searched first
- `.venv/bin/python scripts/registry.py find "mirror copy generation"` (0 records >= half); `"pocket"` (55 records: `CRY-273`, `CRY-284`, `CRY-291`, `CRY-295`, `CRY-299`, `CRY-681..684`); `"Salem"` (`CRY-1753`, `CRY-1757`, `CRY-1759`, `CRY-1760`, `CRY-1761`).
- `.venv/bin/python scripts/seen.py "mirror"`, `.venv/bin/python scripts/seen.py "generation storey"`.
- `SPINE-INDEX.md`: `Three and a fourth`, `Generations on a ring`, `The stretch above the stack`, `E18 to E38: the pocket ladder`, `E13: the Phi_8 turning pocket`.
- Built on: `CRY-1759` (`run1997`, mirrors and `(u, 0, w)` pockets), `CRY-1761` (`run1998`, `k+, k-, y, mu^2` and symmetric zero), `CRY-1757` (`run1994`, no steady part above E9), `CRY-684`, `CRY-299`, `CRY-295`, `CRY-1726`.
- Free check: `ls sims/run2001/` confirmed absent before writing.

## Tested
1. **C1:** In older labels (`copies 1, 2, 3, 4` at storeys `6, 7, 8, 8`, mirrors `E18, E25, E38, E38`), computed `k+, k-, y, mu^2` for all 16 states at their own mirrors under `n_1` normalisation (`u+_N[n_1] = u-_N[n_1] = 1`), symmetric zero `y_sym = y + (N-9)/2 ln lambda_N` (rescaling `k+_sym = k+ lambda^((N-9)/2)`, `k-_sym = k- lambda^(-(N-9)/2)`), `y_midsym = y - y_mid` (true multiset midpoint), and `<u+, u-> = -1` unit scaling (`k+_sym_unit = k+_sym sqrt(|<u+,u->|)`), in both `c` and `bip` orders. Also checked tick's `e^c` at `E13, E18, E25, E38` (storeys 5..8).
2. **C2:** Constructed exact rational spectral projectors `Pi_P` onto `P = ker Phi_h(c_N)` and `Pi_Sal` onto `ker Sp(c_N)` for `(N, k, h) = (13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30)` in order `c` (and `13, 18` in `bip`), plus `Pi_12` and `E12` link map `F_from_N`. Computed over `h` turns (`t = 0..h-1` and `h`): pure pocket `Pi_12(c_N^t Pi_P r)`, `c_N^t y_0` (`y_0 = Pi_12(Pi_P r)`), `c_N^t r`, `c_N^t(Pi_P r + Pi_Sal r)`, `lambda_N^t Pi_12(c_N^t Pi_P r)`, `(lambda_N^(+-1) c_N)^t y_0`, and `c_12^t y_0`; checked `sum_{t=0}^{h-1}`, largest term, `det(I - c_N)`, and steady-part eigenvalues.
3. **C3:** Built exact `G_P`-self-adjoint operator `K = Gk^-1 G_P` on `E38`'s pocket `P = ker Phi_30(c_38)` in both `c` and `bip` orders, found `K_8` as an exact polynomial in `J = c_8 + c_8^-1`, mapped the 4 Coxeter planes `P_1..P_4`, and solved exact Lagrange projections `p_j(r)` and `|r_j|^2 = kappa_j p_j(r)` in `Q[kappa]/(kappa^4 - 34 kappa^3 + 336 kappa^2 - 1294 kappa + 1711)` for all 240 roots and all 16 states of copies 1..4.
4. **C4:** Checked `C4 = s_theta s_8 s_7` and `P3 = s_7 s_8` on copies 1..4 and `D5` weights `(p_1..p_5)`; computed diagram-fixed label-free classifications (`storey`, `|c_6|`, `|pi_D5|^2`, `(c_6, c_7, c_8)`, `(p_7, p_8, -c_8)`) across all 240 roots and the 64 `D5`-spinor (`16`) roots, and compared with both older labels and tick's-frame labels.

## Failed Predictions (plainly first)
1. **P1b (`mu^2` ratio sizes) FAILED:** Predicted `|mu^2|` ratios between copies at their own mirrors would stay `O(1)` (`~ 1..10`). In fact, because states in the `lambda^(n-3)` satellite band at `E25` and `E38` have tiny `mu^2` (`3.49e-6` for `u^c(1,-1)` copy 3, `6.15e-5` for `u(-1,1)` copy 4 at `E38`, `1.39e-4` for `d(-1,1)` copy 2 at `E25`), `|mu^2|` ratios span `0.0015..59` (`2/1`), `4.0e-5..472` (`3/2`), and `7.9e-5..3.315e5` (`4/3`) in order `c`, and up to `2549` (`3/2`), `3.315e5` (`4/3`) in order `bip`.
2. **P1a (six half-turn states in `y_sym`) PARTIALLY FAILED:** Predicted all six half-turn states from `run1998` (`e, e^c, nu^c, u(1,0), u^c(-1,0), d(0,-1)`) would give small `O(1)` `e^(dy_sym)` ratios across copies 1, 2, 3 at their own mirrors in order `c`. In fact ONLY THREE do (`e`: `y_sym = 0, -0.5, -1.0` turns; `u^c(-1,0)`: `0.5, 0, -0.5`; `d(0,-1)`: `1.0, 0.5, 0.0`; `e^(dy_sym) ≈ 0.87` per step). The other three (`nu^c`, `e^c`, `u(1,0)`) ride the upper `+(N-3)/2` satellite (`8, 11, 17`; `8.5, 11.5, 17.5`; `9, 12, 18` turns), giving `2/1 ≈ 2.44`, `3/2 ≈ 5.46`, and for `e^c` copy 4 drops to `-18.0` turns (`4/3 = 4.623e-5`, `3/4 = 21629`).
3. **P1c (`bip` midpoint unknown, resolved against literal `y_sym`):** In `run1998`'s `bip` order, the `y` multiset midpoint is **`+(N-9)/2` turns** (`+4.5, +8.0, +14.5`, opposite to `c`'s `-(N-9)/2`), because `bip` is the inverse-direction bipartite element relative to `run1997`'s `bip_order`. Adding `+(N-9)/2` shifts `bip` *away* from zero (`y_sym` up to `46.5` turns, `e^(dy_sym)` up to `3068` for `3/2`), whereas centring at `y_mid` (`y_midsym = y - (N-9)/2 ln lambda_N`) keeps `|e^(dy_midsym)| <= 78.3` for `2/1, 3/2` and `<= 277` for `4/3`.
4. **P2a nuance:** At `E13` (`h = 8`), for small `k+(y_0)` (e.g. `copy4_e` with `k+(y_0) = -0.00174`), the periodic part beats `lambda_13^7 = 5.65` over 8 turns, so the largest term of `c_13^t y_0` sits at `t = 0` (`-1.524`) rather than `t = 7` (`-1.127`); also `copy3_e` is blind to `E13` (`y_0 = 0`). For `E18, E25, E38`, `t = h - 1` dominates on generic roots.

## Results (STRUCTURE first; READING marked)

### C1. Each generation at its own mirror (older labels: `1->E18, 2->E25, 3,4->E38`)
- **Normalisation and `<u+,u->`:** `lam = 1.315914, 1.323576, 1.324689`; `<u+, u-> = -135.666, -1138.419, -45635.372` (`E18, E25, E38`, identical in `c` and `bip`). Exact `y` midpoints (verified in `Q(lam)` via `exact_sum_turns`): `-(N-9)/2 = -9/2, -8, -29/2` turns in `c`; `+(N-9)/2 = +9/2, +8, +29/2` turns in `bip`.
- **Not the same for all states of a kind (`c` and `bip`):** Across the 3 colours of `u, d, u^c, d^c`, ratios of `e^(dy)`, `e^(dy_sym)`, `k+`, `k-`, and `mu^2` are ALL colour-dependent (`False` for every kind and every metric in both orders).
- **Sizes of ratios (order `c`, magnitude ranges across all 16 states):**
  - `n_1` norm `|e^(dy)|`: `2/1 in [0.0145, 2.85]`, `3/2 in [1.01e-3, 3.48]`, `3/1 in [2.42e-4, 0.778]`, `4/3 in [4.62e-5, 277]`, `4/1 in [3.58e-5, 0.381]`.
  - Symmetric zero `|e^(dy_sym)|`: `2/1 in [0.0396, 7.82]`, `3/2 in [6.33e-3, 21.8]`, `3/1 in [4.14e-3, 13.3]`, `4/3 in [4.62e-5, 277]`, `4/1 in [6.14e-4, 6.53]`. Large jumps (`277`, `1/4.62e-5 = 21629`) come solely from roots entering/leaving the `lambda^(n-3)` satellite bands (`e^c` copy 3 at `+17.5t` vs copy 4 at `-18.0t`; `u^c(1,-1)` copy 3 at `-20.0t`; `u(-1,1)` copy 4 at `-18.5t`; `d(-1,1)` copy 2 at `-12.5t`).
  - `k+` ratios (`n_1`): driven small by `<u+,u->` scaling (`2/1` down to `1.9e-4`, `3/2` down to `1.0e-6`, `4/3` up to `1.59e5`); even in `kp_sym_unit` (both `(N-9)/2` and `sqrt(|<u+,u->|)` removed), `2/1` spans `[1.53e-3, 60.0]`, `3/2` `[3.98e-5, 474]`, `4/3` `[2.56e-5, 1.59e5]`. `|mu^2|` spans `[1.50e-3, 59.0]` (`2/1`), `[3.96e-5, 472]` (`3/2`), `[7.88e-5, 3.32e5]` (`4/3`).
- **Order `bip`:** Completely different state-by-state ratios: `|e^(dy)|` up to `209` (`2/1`), `490` (`3/2`), `277` (`4/3`); `|e^(dy_sym)|` up to `571` (`2/1`), `3068` (`3/2`), `4482` (`3/1`); `|e^(dy_midsym)|` in `[0.069, 76.2]` (`2/1`), `[8.2e-5, 78.3]` (`3/2`), `[4.62e-5, 277]` (`4/3`).
- **Tick's `e^c` at own mirrors (`E13, E18, E25, E38` for storeys 5..8):** `c`: `y_sym = 1, 0, -1, -2` turns (`mu^2 = 0.979, 0.876, 0.834, 0.824`). `bip`: `y = 2.5, -3.5, 6.990, 13.364` turns (`y_sym = 4.5, 1.0, 14.990, 27.864` turns, `mu^2 = -0.060, 0.011, -0.472, -0.889`).

### C2. The chain's turn at `E_(k+h)` with the growing part
- **Exact cancellation of the pocket turn:** For `(N, k, h) = (13, 5, 8), (18, 6, 12), (25, 7, 18), (38, 8, 30)` (both `c` and `bip`), `sum_{t=0}^{h-1} c_N^t Pi_P == 0` identically (because `Phi_h(x) | (x^h - 1)/(x - 1)`), so `Pi_12(c_N^t Pi_P r)` has zero sum over `h` turns.
- **No steady part under `c_N`:** `det(I - c_N) = 9 - N = -4, -9, -16, -29 != 0`; `1` is not an eigenvalue of `c_N`.
- **Acting on `y_0 = Pi_12(Pi_P r)` (`C2-A`, `c_N^t y_0`):** Because `y_0` lives in `E12` (not inside `P`), `k+(y_0) != 0` on `198/240` (`E13`), `236/240` (`E18`), `238/240` (`E25`), `240/240` (`E38`) roots (`c` order). Hence `c_N^t y_0` mixes the pocket turn with `lambda_N^t u+`:
  - `E13` (`lam^8 = 7.235`): `copy1_e`: `sum T = -64/63 = -1.016`, `max |T| = -0.778` at `t=2`; `copy3_e`: `0` (blind to `E13`); `copy4_e`: `sum T = -32/63`, `max |T| = -1.524` at `t=0`.
  - `E18` (`lam^12 = 26.96`): `copy1_e`: `sum T = -148/9 = -16.44`, `max |T| = -3.47` (`t=11`); `copy3_e`: `-184/39 = -4.72` (`max = -1.09` at `t=11`); `copy4_e`: `-3188/117 = -27.25`, `max = -6.30` (`t=11`). (In `bip`: `copy1_e` has `sum T = 3181/117 = 27.19`, `max = 6.44` at `t=11`).
  - `E25` (`lam^18 = 155.4`): `copy1_e`: `sum T = -10268/657 = -15.63`, `max = -3.63` (`t=17`); `copy3_e`: `16640/657 = +25.33`; `copy4_e`: `-159824/1971 = -81.09`, `max = -19.68` (`t=17`).
  - `E38` (`lam^30 = 4607.0`): `copy1_e`: `sum T = 2585600/15399 = +167.91`, `max = 41.26` (`t=29`); `copy3_e`: `-60604/531 = -114.13`, `max = -27.92` (`t=29`); `copy4_e`: `-1996960/5133 = -389.04`, `max = -95.33` (`t=29`).
- **Acting on `r` directly (`C2-B`, `c_N^t r`, whole integers):** `sum_{t=0}^{h-1} c_N^t r` cancels the pocket identically (`Sum * Pi_P == 0`) and isolates the growing + circle + other cyclotomic parts: `copy1_e` at `E13, 18, 25, 38` has `sum T = 16, 76, 459, 13661` (`max T` at `t=h-1`: `5.33, 20.33, 114, 3350.3`); `copy4_e` has `sum T = 34, 141, 813, 23981` (`max = 7.67, 34.33, 199.7, 5878.7`).
- **When combined as `(lambda_N^(+-1) c_N)^t`:**
  - `lambda_N^t c_N^t Pi_P(r)` (`C2-C`) has eigenvalues `lambda_N e^(2 pi i m/h)` (modulus `lambda_N > 1`, NO eigenvalue `1`), nonzero sum `~ lambda_N^h`.
  - `(lambda_N c_N)^t` turns `u-` (eigenvalue `1/lambda_N`) into an exact **steady part** `k- u-` (eigenvalue `1`), with `T_steady(r) = k- T(u-) ~ O(1)` (`-0.855, -0.835, -0.809, -0.801` for `copy1_e`), while `P` grows as `lambda_N^t` and `u+` as `lambda_N^(2t)`.
  - `(lambda_N^-1 c_N)^t` (dividing out the leading growth) turns `u+` into an exact **steady part** `k+ u+` (`T_steady(r) = k+ T(u+) = 0.909, 0.981, 0.971, 0.963` for `copy1_e`), while `P` decays as `lambda_N^-t`. Note `T(u+)` in `n_1` norm grows as `9.61, 59.38, 477.6, 18912.3` while `k+(r)` shrinks inversely so `k+ T(u+)` stays `O(1)`.

### C3. `E38`'s pocket quartic: Copy 3 vs Copy 4 and all 16 states
- **Exact operator identity (both `c` and `bip`):** On `E38`'s pocket `P = ker Phi_30(c_38)` (dim 8), `K = Gk^-1 G_P` has minimal polynomial `Q(kappa) = kappa^4 - 34 kappa^3 + 336 kappa^2 - 1294 kappa + 1711` and acts on the `E8`-restriction as
  `K_8 = 5 I + 4 J + 2 J^2`, where `J = c_8 + c_8^-1`.
  The four roots `kappa_1 < kappa_2 < kappa_3 < kappa_4` correspond to `E8` Coxeter exponents `m = 11, 13, 7, 1` (eigenangles `132°, 156°, 84°, 12°` of `c_8`): `kappa = 3.228841, 4.368159, 5.923637, 20.479363`.
- **Exact decomposition of every root:** `n(r) = sum_{j=1}^4 p_j(r)` with `p_j(r) = |r_j|^2 / kappa_j` and `sum_{j=1}^4 |r_j|^2 = 2`, computed as exact degree-`<=3` elements of `Q(kappa)`.
- **What tells Copy 3 and Copy 4 apart (both `c` and `bip`):**
  - Copy means of `(|r_1|^2, |r_2|^2, |r_3|^2, |r_4|^2)` (summing to `2`):
    - Order `c`: Copy 1 & Copy 3 = `[0.5225, 0.4905, 0.6213, 0.3657]` (`mean n = 679/1711`); Copy 2 = `[0.5644, 0.6682, 0.4436, 0.3238]` (`716/1711`); **Copy 4 = `[0.3907, 0.3508, 0.3138, 0.9447]`** (`514/1711`).
    - Order `bip`: Copy 1 & Copy 2 = `[0.5225, 0.4905, 0.6213, 0.3657]` (`679/1711`); Copy 3 = `[0.5644, 0.6682, 0.4436, 0.3238]` (`716/1711`); **Copy 4 = `[0.3907, 0.3508, 0.3138, 0.9447]`** (`514/1711`).
  - **Is Copy 4 on the large factor (`~20.48`)?** Not *exclusively* (every root projects onto all 4 planes, taking 8 permutations of `{0.0568, 0.1486, 0.2245, 0.3282, 0.4960, 0.5879, 0.8593, 1.2986}`), **but Copy 4 concentrates nearly half its E8 length on `kappa_4 ≈ 20.48`**: mean `|r_4|^2 = 0.9447 / 2` (`47.2%`) vs Copy 3's `18.3%` (`c`) or `16.2%` (`bip`). Copy 4's `|r_4|^2` lies in `[0.4960, 1.2986]` and satisfies `|r_4|^2(C4) >= |r_4|^2(C3)` for **16/16 states in `bip`** (all strictly `>`) and **16/16 states in `c`** (14 strictly `>`, 2 tied: `u(1,0)` at `1.2986` and `d^c(0,1)` at `0.4960`).
  - **Exact linear law on the `370/1711` class (`6` states of Copy 4 in `c`: `e, nu^c, e^c, u(1,0), d(0,-1), u^c(-1,0)`; `6` states in `bip`; all `5` tick `e^c` in `c`; `+-theta`):** `|r_j|^2 = (kappa_j - 1)/15` (`|r_4|^2 = 1.2986 = 64.9%`, `p_j = (1 - 1/kappa_j)/15`). Because `n(r) = sum |r_j|^2/kappa_j` divides by `kappa_j`, Copy 4's concentration on `kappa_4 = 20.48` makes its `E38` pocket norm smallest (`514/1711`) while making `<r, K_8 r> = 2 + sum_k <r, c_8^k theta>^2 = 24` largest (vs `14` or `15` for Copies 1–3).

### C4. Label-free diagram function for 'generation' and the 16 states
- **`C4 = s_theta s_8 s_7`** sends older copies `(1, 2, 3, 4) -> (4, 1, 2, 3)` and preserves the 16 `D5` weights `(p_1..p_5)` identically (`P3 = s_7 s_8` sends `1->2->3->1`, fixing `4`).
- **Storey alone is insufficient:** `storey(r)` over the 240 roots gives `2, 2, 4, 12, 20, 32, 54, 114`. Restricted to the 64 `16`-roots, `storey(r)` gives `{6: 16, 7: 16, 8: 32}`, merging Copies 3 and 4 at storey 8; on all 240 roots, storeys 7 and 8 also contain `10` (`20` at s7, `40` at s8) and `1 (A3)` (`2` at s7, `10` at s8).
- **What the fixed `E8` diagram (`1..8`, no automorphism) fixes label-free:**
  1. The `D5` sub-diagram (nodes `1..5`) sorts all 240 roots by `|pi_D5(r)|^2`: `2` (`40` roots, `45`), `0` (`12` roots, `A3`), `1` (`60` roots, `10`), `5/4` (`128` roots, `16 + 16bar`, identical to `|c_6(r)|` odd `in {1, 3}`).
  2. Up to the single global sign `r <-> -r` (`16` vs `16bar`, which have disjoint weight sets of size 16), the 64 `16`-roots split cleanly into **4 copies of 16** by `(storey(r), |c_6(r)|) = (6,1), (7,1), (8,1), (8,3)` — equivalently `(storey(r), sign(r)) = (6,+), (7,+), (8,+), (8,-)`, `(c_6, c_7, c_8) = (1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)`, or `A3` weights `(p_7, p_8, -c_8) = (-1,0,0), (1,-1,0), (0,1,-1), (0,0,1)` (the four weights of `4` of `SU(4)`).
  3. **The 16 states then:** Because `E8`'s diagram has no automorphism, the 16 `D5` Dynkin weights `(p_1, p_2, p_3, p_4, p_5)` are individually fixed and uniquely label the 16 states across all 4 copies (`A2(1,3)` weight `(p_1, p_3)`, `A1(2)` weight `p_2`, hub `p_4`, leg `p_5`).
- **Tick's-frame labels:** Every tick matter kind (`Q, u^c, d^c, L, nu^c`) spreads across multiple `(storey, |c_6|)` classes except `e^c` (`(4,0), (5,0), (6,1), (7,2), (8,3)`), so diagram storey is not tick-frame generation.

## Slips
- First pass of `run.py` crashed in `C2` (`y0[:12]` instead of `y0[:12, :]` on a SymPy matrix) and in `exact_sum_turns` (omitted `D^2, sD^2` denominators), and second pass hit `KeyError: 8` in `C3` (`ST_MAP[8]` and `0 <= 8`). All three fixed before the final clean run (`exit 0`).

## Limits
- Two reflection orders (`c`, `bip`); `C2` in `bip` computed at `E13, E18` only (not `E25, E38`), though the algebraic zero-sum and `det(I - c_N) = 9 - N` theorems hold at all `N >= 10`.
- Label-free diagram classification in `C4` still requires one global chirality choice `16` vs `16bar` (`r <-> -r`) and assumes the fixed Bourbaki chain `E1..E8` (since `C4` in `W(E8)` permutes copies `1,2,3,4 -> 4,1,2,3`).
- Not in Lean.

## New relative to which record
- **`CRY-1761` (`run1998`):** Extends the own-mirror reading to both `c` and `bip` across all 16 states for `k+, k-, y, y_sym, mu^2` (plus `<u+, u->` at `E38`), showing `bip` midpoint is `+(N-9)/2` turns and `|mu^2|` ratios reach `3.32e5` via satellite states, with no uniform ratios by kind.
- **`CRY-1759` (`run1997`) & `CRY-1757` (`run1994`):** Resolves `run1997`'s open question on the chain's turn + Salem growth: `c_N^t` has no steady part (`det(I - c_N) = 9 - N`), excites `u+` on `y_0` (`198..240/240` roots), and only `(lambda_N^(+-1) c_N)^t` creates a steady part (`k- u-` or `k+ u+`).
- **`CRY-684` & `CRY-299`:** Gives the exact `Q(kappa)` decomposition of `E38`'s pocket onto its four Coxeter planes via `K_8 = 5 + 4J + 2J^2`, proving Copy 4 concentrates `47.2%` of its E8 length on `kappa_4 ≈ 20.48` (`|r_j|^2 = (kappa_j - 1)/15` on 6 states) in both `c` and `bip`.
- **`CRY-215`, `CRY-231`, `CRY-1726`:** Makes explicit that `(storey, |c_6|)` (from `D5 subset E8`) rather than `storey` alone gives the 4 copies label-free, with `(p_1..p_5)` as the 16 states.

## STRUCTURE vs READING
- **STRUCTURE:** Exact values of `k+, k-, y, y_sym, mu^2` at `E18, E25, E38` (`c, bip`); `sum_{t=0}^{h-1} c_N^t Pi_P = 0`; `det(I - c_N) = 9 - N`; `K_8 = 5 + 4(c_8 + c_8^-1) + 2(c_8 + c_8^-1)^2`; Copy 4's `47.2%` mean weight on `P_4` (`kappa_4 ≈ 20.48`) and `|r_j|^2 = (kappa_j - 1)/15` on the `370/1711` orbit; `|pi_D5|^2 = 5/4` iff `|c_6|` odd and `(storey, |c_6|)` separating the four `16`s while `C4` keeps `(p_1..p_5)`.
- **READING:** The older copies `1, 2, 3, 4` are distinguished without labels by `(storey, |c_6|)` inside the fixed chain `E5..E8`, and Copy 4's reversal to lowest `E38` norm reflects its `47.2%` alignment with E8's slowest (`12°`, `m=1`) Coxeter plane (`kappa ≈ 20.48`). Reading each copy at its own mirror gives neither kind-uniform ratios nor a clean hierarchy without a further selection rule (and ratios differ completely between `c` and `bip`).

## Next computation
Carry `Lead D` (`D1–D3` from `notes/batch31/QUEUE.md`): check `CRY-1757`'s period-8 bits at `E13` across the other reflection orders (`c'`, `b`, `lit`, `bip`) to see whether "generation beside colour" (`g_0, g_1`) is structure or an artefact of order `c`.
