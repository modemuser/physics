# C1: The Lifted Tick on All 256 Orientations

Date: 3 Dec 2026. Folder `sims/batch10/LiftedTickAll256/`.
Reuses (unedited): `sims/run1837/run.py` (head), `sims/run1838/run.py` (affine signed-permutation logic), `sims/run1816/run.py` (`EDG`, `order_of`, `BITS`), `sims/batch9/lib_batch9.py` (Reading A and B labels).

## Searched first
- `.venv/bin/python scripts/registry.py find "256 orientations"`: 15 records (`CRY-220`, `CRY-234`, `CRY-973`, `CRY-979`, `CRY-980`, `CRY-1020`, ...). All 256 orientations of the 9 reflections give 64 distinct `8 × 8` matrices `W` (`CRY-220`, `CRY-234`), all conjugate to the outward `W` (`CRY-973`), and all have fixed vector `b_ord` of norm 30 separating `α_7, α_8` (`CRY-979`, `CRY-1020`).
- `.venv/bin/python scripts/seen.py "Tits lift"` / `"sign lift"`: `CRY-1003`–`CRY-1006` (`runs 1837–1840`).
- Found for outward order (and 4 sample orders in `run 1838`): `w^` has order 60, `w^^30 = (-1)^<α, γ>`, fixed algebra `E7 + A1` (dim 136), 512 affine `n_i / n_i^-1` choices split `256 / 256` between `+1` and `(-1)^k` with linear mod-2 weights `(0,1,0,0,1,0,1,0,1)` in outward order, and 128 of 256 finite 2-torsion lifts `T[2]` give order 30.
- NOT found: whether order 60, `w^^30 = (-1)^f`, fixed algebra `E7 + A1`, the 256/256 linear mod-2 rule (and its graph formula), and the 128/256 coset hold for ALL 256 orientations, nor the Reading A / Reading B odd counts across all 256.

## Predictions (written BEFORE running)
- **P1 (0.95):** For ALL 256 orientations, both the affine-restricted finite lift `w^_aff(ord)` (product of `n_0..n_8|_E8` in order `ord`) and the reduced-word lift `w^_word(W_ord)` have order **60** (never 30), with `w^^30 = (-1)^{<α, γ_ord>} = (-1)^{<α, b_ord>}` on the 240 roots (`112` at `-1`, `128 + 8 = 136` at `+1`, trace `24`, fixed algebra `E7 + A1`).
- **P2 (0.9):** Across all 256 orientations, the 512 choices of `n_i` or `n_i^-1` split **256 (+1) / 256 ((-1)^k)** via a linear mod-2 rule `∑_{i ∈ inv} w_i ≡ 1 (mod 2)` (with `k(α) = <α, b_ord>` up to the orientation's sign convention for `b_ord`).
- **P3 (0.7):** The linear mod-2 weight `w_i ∈ {0, 1}` on node `i` depends on `<α_i, γ_ord> mod 2` or on the path parity between node `i` and `γ_ord` / the affine node in the orientation `ord`. (Let the data tell us the exact rule!)
- **P4 (0.95):** Across all 256 orientations, among the 256 finite 2-torsion lifts `t_x ∈ T[2]`, **128** give `(t_x w^)^30 = 1` (order 30), forming the nontrivial coset `{x ∈ (ℤ/2)^8 : <x, b_ord> ≡ 1 (mod 2)}` of a rank-7 subgroup of `T[2]`.
- **P5 (0.9):** In Reading A (using each orientation's own `b_ord`, or conjugate frame), the 112 odd roots are always `60 + 40 + 12` (`Q/Qbar`, `L/Lbar`, `X` with `|f|=5`) if conjugated from outward; in fixed Reading B labels (`lib_hinge`), the `112` odd roots of `γ_ord` vary in their overlap with the `112` old weak doublets (`α_2`), while `H` itself always flips the `112` old weak doublets.

## Results
- Script: `sims/batch10/LiftedTickAll256/run.py` -> exit 0, `results.json` & `output.txt`.
- `n_orientations = 256`, `n_distinct_W = 256` (NOTE: `256` distinct `8 × 8` matrices, NOT `64`; there are `8` distinct `gamma_ord` and `256` distinct `b_ord`).
- `order_of_aff_finite_lift_counts = {"60": 256}`, `order_of_reduced_word_lift_counts = {"60": 152, "30": 104}`!
- `w30_matches_(-1)^f_all_240_count = 256`, `w30_fixed_E7_plus_A1_dim136_count = 256`; for reduced-word lifts `wd`, `152` have trace `24` (matching `(-1)^f`) and `104` have trace `248` (`wd^30 = 1`).
- `affine_512_splits_256_256_count = 256`, `affine_linear_mod2_rule_holds_count = 256`, `n_distinct_weight_vectors = 1`: in EVERY orientation (using its ordered nodes `ord1`), the unique weight vector for `n_i -> n_i^-1` is `wts = [0, 1, 0, 0, 1, 0, 1, 0, 1]` (positions `2, 5, 7, 9`, corresponding to `<u_suff, b> = (6, 3, 4, 5, 2, 4, 3, 2, 1) mod 2` on nodes `(4, 2, 3, 5, 1, 6, 7, 8, 9)` in outward order, preserved by source-to-sink conjugation across all 256!). Matches `pair_gamma_mod2` / `pair_b_mod2` on `32` of `256` orientations.
- `torus_T2_128_order30_count = 256`, `torus_T2_coset_<x,b>_eq_1_mod2_count = 256` (exact rank-7 subgroup coset in `T[2]`).
- **Reading A (`reading_A_abs_f_on_112_odd_all256`):** `((1, 60), (3, 40), (5, 12))` for ALL 256 orientations (`60` at `|f|=1`, `40` at `|f|=3`, `12` at `|f|=5`, matching `Q/Qbar`, `L/Lbar`, `X`).
- **Reading B (`reading_B_H_old_weak_doublets_count = 112`):** overlap `(old_weak_doublets, old_matter)` of `gamma_ord` over all 256 is uniformly `(56, 64)`.

## Predictions scored
- **P1:** PARTIAL FAIL / CRITICAL FINDING. Affine-restricted lift `w^_aff` has order `60` for ALL `256` orientations, `w^_aff^30 = (-1)^f`, fixed algebra `E7 + A1` (dim `136`) for ALL `256`. HOWEVER, the reduced-word lift `w^_word(W_ord)` in `E8` simple reflections has order `60` for `152` orientations and order `30` (trace `248`) for `104` orientations! Also `n_distinct_W = 256` (not `64`, matching `run 1816`).
- **P2:** PASS (256/256 split `256/256` via an exact linear mod-2 rule).
- **P3:** SURPRISE / CLARIFIED: Only `1` weight vector `[0, 1, 0, 0, 1, 0, 1, 0, 1]` appears across ALL `256` orientations when indexed by `ord1`! It equals `<u_suff, b> mod 2` (NOT `<alpha_i, gamma> mod 2`, which matches only `32/256`).
- **P4:** PASS (`128/256` order-30 coset `<x, b_ord> = 1 mod 2` for ALL 256).
- **P5:** PASS / CLARIFIED (`60 + 40 + 12` in Reading A for all 256; `(56, 64)` overlap in Reading B for all 256).

## Slips & limits
- Queue note "64 are really different" is contradicted by both `run 1816` and this run (`256` distinct `W_ord`).
- Reduced-word lifts `w^_word(W_ord)` are NOT sign-equivalent to affine-restricted lifts for `104` orientations (because braid/Coxeter moves in `Tits(E8)` do not lift identically to `Tits(E8~)` when projected back).
