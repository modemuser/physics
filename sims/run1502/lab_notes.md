# Run 1502 Lab Notes: Lifting the matter sign n_2^2 * n_5^2 and the Tits double cover to E9, E10, and E11

Date: 2026-11-28
Crystal status: Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, plus `sims/run1419/run.py` for E8/E11 conventions).

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice:
1. `"three directions space frame four nine eight"`: found CRY-128, CRY-052, CRY-190, CRY-246, CRY-266.
2. `"energy two seats label drift double cover Tits"`: found CRY-269, CRY-259, CRY-279 (run 1419: in E8's lifted-mirror double cover / Tits group, `n_2^2 * n_5^2` uniquely puts `-1` on all 128 matter+mirror roots and `+1` on all 112 non-copy roots, matching CRY-278's unique matter-sign half-point `(0,1,0,0,1,0,0,0)`, while lifted `tilde_W^30 = +I`).

Nothing yet lifts the Tits double cover and `n_2^2 * n_5^2` to E9, E10, and E11, or tests whether lifted stack shifts `tilde_T_u` and `tilde_T_w` commute or anticommute on roots.

## What is put in

- The E8 Cartan matrix `C_8` and Bourbaki node order from `tower/e8.py`, extended to `C_9` (node 9 attached to node 8), `C_10` (node 10 attached to node 9), and `C_11` (node 11 attached to node 10), as in `tower/stack.py` and `sims/run1419/run.py`.
- The Chevalley 2-cocycle exponent `B_N(a, b) = sum_{0 <= i < j < N} a_i * C_N[i][j] * b_j` and `eps_N(a, b) = (-1)^(B_N(a, b))`.
- The universal Tits reflection formula on any vector `r in Z^N` (matching `sims/run1419/run.py` on E8 for `p in {-2, -1, 0, 1, 2}` and handling `p = +-2` when `r != +-alpha_i` as well as `|p| >= 3` in E10/E11):
  `n_i(X_r) = (-1)^(p*(p+1)//2 + p * B_N(alpha_i, r)) * X_{s_i(r)}`, where `p = pair_N(r, alpha_i)`, and `n_i^{-1}(X_r) = (-1)^(p*(p-1)//2 + p * B_N(alpha_i, r)) * X_{s_i(r)}`.
- For E9, also the loop-algebra realization `e8 tensor C[t, t^-1]` (`X_a tensor t^f`, with `n_1..n_8` acting on `X_a` and `n_9` acting via `e_9 = X_{-theta} tensor t`, `f_9 = X_theta tensor t^{-1}`), to separate basis-dependent signs from basis-independent signs.
- Coordinates: `(a, 0, f)` for E9 stack roots; `(x, L, f)` for E10 (`L = 1, f = h - 1` for places at height `h`, `L = 2, f = 0` for level-2 roots); `(x, L, f, k)` for E11 (`(x, 1, 1, 1)` light-line roots and `(x, 2, 2, 2)` k=2 bodies) using `v_orth = (-2,-3,-4,-6,-5,-4,-3,-2,-1,0,1)` from `sims/run1419/run.py`.
- Standard-model sector labelling from `tower/standard_model.py` and `tower/charges.py`.

## Predictions (written before running `run.py`)

1. **Tits lift verification on E9, E10, E11**:
   The universal formula `n_i(X_r) = (-1)^(p*(p+1)//2 + p * B_N(alpha_i, r)) * X_{s_i(r)}` will match `run1419` identically on E8 and will satisfy `n_i^2(X_r) = (-1)^p X_r`, `n_i^4 = +I`, and all braid relations (`n_i n_j n_i = n_j n_i n_j` on edges, `n_i n_j = n_j n_i` off edges) with 0 failures across E9 stack roots (`f = -2..2`), E10 places (`h = 0, 1, 2`) and level-2 roots (`L = 2, f = 0`), and E11 light-line roots (`k = 1`) and bodies (`k = 2`).
2. **Fermion sign `P_F = n_2^2 * n_5^2` across E9, E10, E11**:
   - `pair_N(alpha_2 + alpha_5, alpha_j)` is `0, 2, 0, -2, 2, -1, 0, 0, 0, 0, 0` for `j = 1..11`. Because it is odd only at `j = 6` (`-1`), `P_F` will commute with `n_j` for all `j in {1, 2, 3, 4, 5, 7, 8, 9, 10, 11}` (including the closing mirror `n_9`, tenth mirror `n_10`, and eleventh mirror `n_11`) and fail to commute only with `n_6` (where `n_6 P_F n_6^{-1} = P_F * n_6^2`).
   - On stack roots `(a, 0, f)` at every frame `f`, `P_F` is independent of `f`: `-1` on 128 matter+mirror roots, `+1` on 112 non-matter roots.
   - On level-1 places: `h = 0` (`p(0)`) gets `+1`; `h = 1` (240 places) splits `128 (-1)` vs `112 (+1)`; `h = 2` (2160 places) will split `1024 (-1)` (64 cosets of 16) vs `1136 (+1)` (71 cosets of 16).
   - On E10 level-2 roots `(x, 2, 0)` (240 roots), E11 light-line roots `(x, 1, 1, 1)` (240 roots), and E11 `k = 2` bodies `(x, 2, 2, 2)` (240 roots), `P_F` will still split each set `128 (-1)` vs `112 (+1)`.
   - On `n_9^2` (closing mirror squared): on `L = 0` and `L = 2, f = 0` and E11 `(x, 2, 2, 2)`, it will put `-1` on the `112` roots pairing `+-1` with `theta` and `+1` on `128`; on `L = 1, h = 1` and E11 `(x, 1, 1, 1)`, the odd `L = 1` flips parity so it will put `-1` on `128` and `+1` on `112` (and `-1` on `h = 0`).
3. **Lifted affine E9 day `(tilde_W9)^30`**:
   - In the loop-algebra basis `X_a tensor t^f`, `(tilde_W9)^30(X_a tensor 1) = +X_a tensor t^{pair8(a, T)}` (`240 (+1), 0 (-1)`).
   - In the `C_9` Chevalley cocycle basis, moving from frame `0` to frame `f_day(a) = pair8(a, T)` picks up `(-1)^{f_day(a) * B_9(delta, a)}`, giving `176 (+1)` and `64 (-1)` for both `tilde_G9 * tilde_F9` and `tilde_F9 * tilde_G9`. (All roots with `f_day(a) = 0` get `+1`.)
4. **Lifted shift commutators `[tilde_T_u, tilde_T_w]` and `[tilde_T_u, tilde_S_w]^3`**:
   - Since `T_u` and `T_w` commute on the lattice, `[tilde_T_u, tilde_T_w]` maps every root `X_r` to `+- X_r` (100% basis-independent!).
   - On stack roots (`L = 0`), `[tilde_T_u, tilde_T_w]` will be `+I` (`+1` on all roots).
   - On level-1 places (`L = 1`), `[tilde_T_u, tilde_T_w]` will act by the Heisenberg-like central sign `(-1)^{pair8(u, w)}` (`-I` when `pair8(u, w) = +-1`, `+I` when `pair8(u, w) in {-2, 0, 2}`).
   - On level-2 roots (`L = 2`), `[tilde_T_u, tilde_T_w]` will be `+I` (`(-1)^{2 * pair8(u, w)} = +1`).
   - For `pair8(u, w) = 0`, `[tilde_T_u, tilde_S_w]^3` will be `+I` on `L = 0` and `+I` on `L = 1`.

## Results (computed by `sims/run1502/run.py`, saved in `sims/run1502/results.json`)

1. **Universal Tits lift verified with 0 failures**:
   - Matches `sims/run1419/run.py` on all 240 E8 roots x 8 nodes (`matches_run1419_e8_identically: true`).
   - Note on pairings: on E10 (`h = 2` places) and E11, `pair_N(r, alpha_i)` takes values `[-4, -3, -2, -1, 0, 1, 2]`, so the naive 5-case formula (`|p| <= 2` with `p = +-2` restricted to `+-alpha_i`) would not cover all real roots. The universal exponent `(p*(p+1)//2 + p * B_N(alpha_i, r)) mod 2` handles all `p in Z` and passes:
     * E9 (1,200 stack roots, `f = -2..2`): 10,800 `n_i^2`, 10,800 `n_i^4`, 10,800 inverse, 9,600 braid, 33,600 off-edge commutation checks.
     * E10 (2,641 roots: `h = 0, 1, 2` places and `L = 2, f = 0`): 26,410 `n_i^2`, 26,410 `n_i^4`, 26,410 inverse, 23,769 braid, 95,076 off-edge checks.
     * E11 (480 roots: `k = 1` light-line `(x,1,1,1)` and `k = 2` bodies `(x,2,2,2)`): 5,280 `n_i^2`, 5,280 `n_i^4`, 5,280 inverse, 4,800 braid, 21,600 off-edge checks.
2. **Matter sign `P_F = n_2^2 * n_5^2` and squared higher mirrors**:
   - `pair_11(alpha_2 + alpha_5, alpha_j)` = `(0, 2, 0, -2, 2, -1, 0, 0, 0, 0, 0)` for `j = 1..11`.
   - `P_F` commutes with `n_1, n_2, n_3, n_4, n_5, n_7, n_8, n_9, n_10, n_11` (`10` of `11` mirrors) and fails ONLY on `n_6` (`n_6 * P_F * n_6^{-1} = P_F * n_6^2`).
   - `P_F` values:
     * E9 stack `(a, 0, f)` at every frame `f`: `128 (-1)` matter+mirror, `112 (+1)` non-matter (carrier 8 `+1`, other 104 `+1`).
     * E10 `h = 0` (`p(0)`): `+1`. `h = 1` (240): `128 (-1), 112 (+1)`. `h = 2` (2,160): `1024 (-1)` vs `1136 (+1)`, uniform on all 135 `Q / 2Q` cosets of size 16 (`64` cosets `-1`, `71` cosets `+1`). `L = 2, f = 0` (240): `128 (-1), 112 (+1)`.
     * E11 `k = 1` light-line `(x, 1, 1, 1)` (240): `128 (-1), 112 (+1)`. `k = 2` bodies `(x, 2, 2, 2)` (240): `128 (-1), 112 (+1)`.
   - `n_9^2` (closing mirror squared):
     * E9 stack `(a, 0, f)` and E10 `L = 2, f = 0` and E11 `k = 2` bodies `(x, 2, 2, 2)`: `128 (+1), 112 (-1)` (splits matter `64 +1 / 64 -1`, carriers `8 +1`, other `56 +1 / 48 -1`).
     * E10 `h = 0`: `-1`. `h = 1` (240) and E11 `k = 1` light-line `(x, 1, 1, 1)` (240): parity flips to `112 (+1), 128 (-1)` (matter `64 +1 / 64 -1`, carriers `8 -1`, other `48 +1 / 56 -1`).
     * E10 `h = 2` (2,160): `1152 (+1), 1008 (-1)` (`72` vs `63` cosets of 16).
   - `n_10^2`: `+1` on `h = 0`, all 2,160 `h = 2`, all 240 `L = 2, f = 0`, all 240 E11 `k = 1`, all 240 E11 `k = 2`; `-1` on all 240 `h = 1` places (where `L - f = 1`).
   - `n_11^2`: `-1` on all 240 E11 `k = 1` light-line roots (`2k - L = 1`); `+1` on all 240 E11 `k = 2` bodies (`2k - L = 2`).
3. **Lifted affine E9 day `(tilde_W9)^30`**:
   - `(W9)^30(a, 0, 0) = (a, 0, pair8(a, T))` with `T = (1, 0, 0, 3, 0, 2, 0, 1)` (`T^2 = 30`) for `tilde_G9 * tilde_F9` (and `-T` for `tilde_F9 * tilde_G9`).
   - Loop-algebra basis `X_a tensor t^f`: `240 (+1), 0 (-1)` for both orders.
   - `C_9` Chevalley cocycle basis `X_{a + f*delta}`: `176 (+1), 64 (-1)` for both orders, matching `(-1)^{f_day(a) * B_9(delta, a)}` on all 240 roots.
   - Breakdown of the `64` minus ones in `C_9`: `f_day = -3` (8 of 20), `f_day = -1` (24 of 30), `f_day = +1` (24 of 30), `f_day = +3` (8 of 20); `0` minus ones at even `f_day` AND `0` minus ones at `f_day = +-5` (6+6 roots). By sector: `matter` `96 (+1) / 32 (-1)` (every one of the 4 matter copies and 4 mirror copies has `12 (+1) / 4 (-1)`), `carriers` `8 (+1) / 0 (-1)`, `other` `72 (+1) / 32 (-1)`.
4. **Lifted shift commutators `[tilde_T_u, tilde_T_w]` and `[tilde_T_u, tilde_S_w]^3`**:
   - Basis-independent (`[T_u, T_w] = I` on `Z^N`).
   - Tested across 3 pairs `(u, w)` at every pairing `p in {-2, -1, 0, 1, 2}` plus a full sweep of `u = alpha_1` against all 240 roots `w`:
     * On `L = 0` (E9 stack at `f = 0, 1` and E10 stack) and `L = 2` (E10 `L = 2, f = 0` and E11 `k = 2` bodies): **`+I` (`240 +1, 0 -1`) for ALL pairings `p`**.
     * On `L = 1` (E10 `h = 0`, all 240 `h = 1`, 240-sample of `h = 2`, and E11 `k = 1` light-line roots): **`(-1)^p * I`** (`-1` on every `L = 1` root when `p in {-1, +1}`, `+1` when `p in {-2, 0, +2}`).
   - `[tilde_T_u, tilde_S_w]^3` for `p = 0`: **`+I` on ALL tested sets** (`L = 0`, `L = 1`, `L = 2`, E11 `k = 1, 2`).

## Failed predictions and slips

- **Initial pre-run realization while designing `run.py`**: The naive 5-case Tits formula (`|p| <= 2` with `p = +-2` restricted to `+-alpha_i`) does not cover `p = +-2` on `r != +-alpha_i` in E9 (`r = theta + f*delta` with `alpha_9`) or `p = -3, -4` in E10/E11 (`h = 2` places). We resolved this before writing `run.py` by deriving the exact universal formula `(-1)^(p*(p+1)//2 + p * B_N(alpha_i, r))` and proving it satisfies all braid relations on all of `Z^N`.
- **All 4 numbered pre-run predictions held.** No prediction failed.
- **Technical slip during execution**: First run hit `KeyError: 'copy'` (the `standard_model.build()` row key is `"cp"`) and was slow due to calling `n_i^3` for `n_i^{-1}` inside tuple comprehensions. Fixed `"cp"` and wrote direct sparse `n_i^{-1}` in `apply_word` (after verifying `apply_n_inv` matches `n_i^3` on all 42,690 root-node checks).

## Limits

- The universal Tits action is checked on finite samples of real roots (1,200 in E9, 2,641 in E10, 480 in E11) rather than imaginary roots (whose root spaces have multiplicity > 1). However, the algebraic proof of `n_i^2 = h_i(-1)` and the braid/commutation relations holds identically for the operator `n_i` on `Z^N`.
- For `(tilde_W9)^30`, because `(W9)^30` changes the frame `f` when `f_day(a) != 0`, the `64` minus signs in `C_9` vs `0` minus signs in the loop-algebra basis are a basis-choice difference across frames, whereas the anticommutation `[tilde_T_u, tilde_T_w] = -I` on `L = 1` when `pair(u, w) = +-1` is completely basis-independent.
- No experimental numbers were used; any physics comparison ("fermion sign", "Heisenberg central sign") is shape, not a result.
