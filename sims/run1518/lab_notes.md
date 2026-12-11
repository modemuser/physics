# Run 1518 Lab Notes: Tits Double Cover and `P_F` on `E10`'s `8D` and `44D` Imaginary Spaces, Level `L = 3` Shifts, and Odd-Frame `tilde_S_u`

Date: 28 Nov 2026
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/wires.py`, `sims/run1502/run.py`, `sims/run1506/run.py`, `sims/run1508/run.py`, `sims/run1510/run.py`, `sims/run1511/run.py`).
Pure Python 3.9 stdlib (`fractions.Fraction`, exact integers).

## Searched first (carried from coordinator)

1. `"E25 E38 Shapovalov billiard lockout forty-four"` -> 0 records.
2. `"Weil 256 orientations tensor entanglement Kasner epochs"` -> 0 records.
3. Prior clean-crystal records: `CRY-282`, `CRY-286`, `CRY-288` (`dim g_{(0,1,0)} = 8`, `dim g_{(0,1,1)} = 44 = 1 + 8 + 35` of `E8` via exact Chevalley-Serre / Shapovalov rank), `CRY-290` (`16D` Weil space on `L = 1`), `CRY-291` (`L = 3` Peterson recursion across all `5` orbits of `Q(E8) / 3 Q(E8)`).

## What is put in

1. **Exact `E8` Chevalley basis and `E9` (`c = -1`) / `E10` Shapovalov module on `|v_0> = e_{10}`:**
   - `E8` structure constants `N[(a, b)]` built from `epsilon_mod2(a, b)` as in `sims/run1508/run.py`, with all Jacobi identities checked directly.
   - `E8` Chevalley generators: `e_i = ('e', alpha_i, 0)`, `f_i = -('e', -alpha_i, 0)`, `h_i = ('h', i, 0)` for `i = 0..7`; closing node `e_9 = ('e', -THETA, 1)`, `f_9 = -('e', THETA, -1)`; tenth node `e_{10} = |v_0>`, `f_{10}` with `[e_{10}, f_{10}] = h_{10}`, `[h_{10}, h_i[m]] = -m * h_i[m]`.
   - Exact Shapovalov spaces: `g_{(0,1,0)}` (`8D`, basis `h_i[1]|v_0>`), `V(1,0)` (`248D`, basis `240` `e_a[1]|v_0>` plus `8` `h_i[1]|v_0>`), `g_{(0,1,1)}` (`44D`, basis `8` `h_i[2]|v_0>` plus `36` symmetric `h_i[1] h_j[1]|v_0>`, plus mapping all `240` `e_a[1] e_{-a}[1]|v_0>` into this `44D` basis via `G_heis^{-1} * G_cross`), and `V(1,1)` (`4,124D = 1 + 248 + 3875`).
   - Exact Tits reflections `n_i = exp(ad e_i) exp(-ad f_i) exp(ad e_i)` (`i = 1..8`) on `8D`, `44D`, and `248D`, plus `n_{10}` on `44D` via the `8 + 44 + 8 = 60D` `sl_2(alpha_{10})` string `g_{(0,0,2)} + g_{(0,1,1)} + g_{(0,2,0)}`.
2. **Torus parities and `E8` decomposition:**
   - `P_F = n_2^2 * n_5^2`, `wires.UP[1] = n_2^2 * n_3^2`, `weak = n_2^2` on `g_{(0,1,0)}`, `g_{(0,1,1)}`, `V(1,0)`, `V(1,1)`, and the `E8` irreps `1`, `248`, `3875`.
3. **Lifted shifts `tilde_T_u` on Level `L = 3` real roots:**
   - `E8` lattice shells `H[0..4]` and `Q(E8) / 3 Q(E8)` (`5` orbits: `0, 1, 2, 3, 4`). Real roots (`m = 3*f - h(x) = -1`) occur in `orb 1` (`(r, 3, 0)`, `240` roots, plus `(x, 3, 1)` with `x in H[4]`) and `orb 4` (`(h4_shallow, 3, 1)`, shallow holes in `H[4]`).
   - Test `[tilde_T_u, tilde_T_w]`, `[P_v, tilde_T_u]`, `tilde_T_u * tilde_T_{-u}`, root triangles, `K_basis` vs `K_q`, `256` cosets `g(c)^2` and `g_q(c)^2`, `eps_q_root(u)`, `eps_tilde(j, u)`, and `(tilde_W9)^30` across `orb 1` and `orb 4`, comparing side-by-side with `L = 1` and `L = 2`.
4. **Second-stack shifts `tilde_S_u` on odd frame `f = -1, +1`:**
   - `tilde_S_u = n_{10} * tilde_T_u * n_{10}^{-1}` tested on `L = 0, f = +1` (`(a, 0, 1)`), `L = 1, f = -1` (`p(0)`), `L = 1, f = +1` (`(x, 1, 1)`), and `L = 2, f = +1` (`(x, 2, 1)` with `x in H[3]`).

## Predictions (written BEFORE running `run.py`)

- **P1 (Zero-weight spaces `8D` and `44D` under `n_1..n_8` and `P_F`):**
  On `g_{(0,1,0)}` (`8D`) and `g_{(0,1,1)}` (`44D`), `n_1..n_8` satisfy all `E8` Tits relations AND `n_i^2 = +I` identically (because `x = 0` gives `pair_8(0, alpha_i) = 0`), so the Tits double cover factors through `W(E8)` and `P_F = n_2^2 * n_5^2`, `wires.UP[1]`, and `weak` all act as `+I` identically on `8D` and `44D`. Meanwhile on the full `E8` slices, `P_F` splits `V(1,0)` (`248D`) as `120 (+1) / 128 (-1)`, and splits `V(1,1)` (`4,124D = 1 + 248 + 3875`) as `2,076 (+1) / 2,048 (-1)`, where `3875` splits `1,955 (+1) / 1,920 (-1)`.
- **P2 (`n_{10}` on `g_{(0,1,1)}` (`44D`)):**
  Because `(0,1,1)` is fixed by `s_{10}`, `n_{10}` preserves `g_{(0,1,1)}` (`44D`), commutes with `n_1..n_8`, squares to `+I_{44}`, and splits `44 = 8 + 36 = 8 + (1 + 35)` into exact eigenvalues **`-1` on the `8D` subspace `span{h_i[2]|v_0>}`** (eight `sl_2(alpha_{10})` spin-1 triplets bridging `g_{(0,0,2)}` and `g_{(0,2,0)}`) and **`+1` on the `36D` subspace `span{h_i[1] h_j[1]|v_0>} = 1 + 35`** (singlets of `sl_2(alpha_{10})`).
- **P3 (`L = 3` lifted shifts `tilde_T_u` on `orb 1` and `orb 4`):**
  On `L = 3` real roots (`orb 1` `(r, 3, 0)` and `orb 4` `(h4_shallow, 3, 1)`), `[tilde_T_u, tilde_T_w] = (-1)^{pair_8(u, w)}` and `[P_F, tilde_T_u] = (-1)^{pair_8(u, alpha_2 + alpha_5)}` (`112` commuting / `128` anticommuting) match `L = 1` identically. Moreover, `G_3 / K_q` forms an isomorphic `2^{1+8}_+` quotient on both `orb 1` and `orb 4`. However, we predict `L = 3` may differ from `L = 1` (or between `orb 1` and `orb 4`) by a fixed torus-parity twist in `eps_q_root(u)` or `eps_tilde(j, u)` due to `f = 0` vs `f = 1` or `3*delta` Chevalley cocycle phases. (To be tested directly!)
- **P4 (Second-stack shifts `tilde_S_u` on odd frame `f = -1, +1`):**
  On `L = 0, f = +1` (`(a, 0, 1)`, where `tilde_T_u` commutes), `<tilde_S_u> / K_q^{(S)}` forms an exact second copy of `2^{1+8}_+` with the exact same `eps_q_root(u)` and `eps_tilde(j, u)` as `G_1 / K_q` on `(a, 1, 0)` (conjugate by `n_{10}`), graded `112 (+1) / 128 (-1)` by `P_F`. On `L = 1, f = -1` (`p(0)`), `<tilde_S_u> / K_q^{(S)}` also gives `2^{1+8}_+`, possibly with an inverted root-sign convention from `L = -1` under `n_{10}^{-1}`.

---

## Results (`python3 sims/run1518/run.py`, `41.49s`, Python 3.9.6)

### Part 1: `E8` Chevalley, `g_{(0,1,0)}` (`8D`), `g_{(0,1,1)}` (`44D`), `n_{10}`, and `V(1,0)` / `V(1,1)` (**computed**)

1. **`g_{(0,1,0)}` (`8D`) and `V(1,0)` (`248D`):**
   - Exact Shapovalov Gram matrix on `h_i[1]|v_0>` (`i = 1..8`) equals `C8` (rank `8`).
   - Built `ad(e_i), ad(f_i), ad(h_i)` (`i = 1..8`) on `248D` (`240` `e_a[1]|v_0>` + `8` `h_i[1]|v_0>`), verified `[ad(e_i), ad(f_j)] = delta_{ij} ad(h_i)` and `(ad e_i)^3 = (ad f_i)^3 = 0`.
   - Exponentiated `n_i = exp(ad e_i) exp(-ad f_i) exp(ad e_i)` on `248D`: all `E8` Tits relations pass, `n_i^2` matches `(-1)^{pair_8(wt, alpha_i)}` on all `248` basis vectors, and the `8 x 8` restriction to `g_{(0,1,0)}` matches `s_i(h_k) = h_k - C8[k][i] h_i` with `n_i^2 = +I_8` (`P_F = +I_8`, `wires.UP[1] = +I_8`, `weak = +I_8`).
   - On `V(1,0)` (`248D`): `P_F` splits `120 (+1) / 128 (-1)`, `wires.UP[1]` splits `120 (+1) / 128 (-1)`, `weak` splits `136 (+1) / 112 (-1)`.
2. **`g_{(0,1,1)}` (`44D = 1 + 8 + 35`) and `n_{10}`:**
   - Exact `44 x 44` Shapovalov Gram matrix on `8` `h_i[2]|v_0>` + `36` `h_i[1] h_j[1]|v_0>` has rank `44` (block-diagonal `8 + 36`).
   - Mapped all `240` `e_a[1] e_{-a}[1]|v_0>` into this `44D` basis via `G_heis^{-1} * G_cross` (`5,100` integer and `1,920` half-integer nonzero entries, reproducing the full `240 x 240` Gram matrix `G_roots` identically).
   - `sum_{a in ROOTS} e_a[1] e_{-a}[1]|v_0>` cancels identically on `8D` (`h_i[2]|v_0>`) and equals `-30 * v_sing`, where `v_sing = sum_{i,j} (C8^{-1})_{ij} h_i[1] h_j[1]|v_0>` is the `1D` `W(E8)`-invariant singlet.
   - Exponentiated `n_1..n_8` directly on each `60D` `sl_2(alpha_i)` string (`8 + 44 + 8`), matching `Ad(n_i)` identically on `44D`. All `E8` Tits relations pass with `n_i^2 = +I_{44}` (`P_F = +I_{44}`, `wires.UP[1] = +I_{44}`, `weak = +I_{44}`).
   - `W(E8)` preserves `44 = 1 + 8 + 35` block-diagonally. Under the `E8` Coxeter element `W_{E8} = n_{G8} * n_{F8}`: `1` has eigenvalue `+1` (`Phi_1`); `8` has order `30` (`charpoly = Phi_30`); `35` has order `15` (`charpoly = Phi_1^3 * Phi_3^2 * Phi_5^3 * Phi_15^2`).
   - **`n_{10}` on `44D`:** Built `ad(e_{10}), ad(f_{10})` on `g_{(0,2,0)} + g_{(0,1,1)} + g_{(0,0,2)}` (`8 + 44 + 8 = 60D`), verified `(ad e_{10})^3 = (ad f_{10})^3 = 0` and `[ad e_{10}, ad f_{10}] = ad h_{10}`. Exponentiated `n_{10}` preserves `44D`, commutes with all `n_1..n_8`, satisfies `n_{10}^2 = +I_{44}`, and equals `diag(-1 x 8, +1 x 36)`: **`-1` on `8` (`h_i[2]|v_0>`)** and **`+1` on `36 = 1 + 35` (`h_i[1] h_j[1]|v_0>`)**, trace `28`.
3. **`V(1,1)` (`4,124D = 1 + 248 + 3875`) and `E8` irreps:**
   - `P_F` and `wires.UP[1]`: `1` (`1/+0`), `248` (`120/+1, 128/-1`), `3875` (`1,955/+1, 1,920/-1`), `V(1,1)` (`2,076/+1, 2,048/-1`).
   - `weak`: `1` (`1/+0`), `248` (`136/+1, 112/-1`), `3875` (`1,939/+1, 1,936/-1`), `V(1,1)` (`2,076/+1, 2,048/-1`).
   - Direct `sl_2(alpha_5)` doublet check on `e_{alpha_1}[1] e_{alpha_6}[1]|v_0>` (`x in H[2]`) confirms `n_5^2 = -1` (`P_F = -1`).

### Part 2: `L = 3` lifted shifts `tilde_T_u` (`orb 1` and `orb 4`) vs `L = 0, 1, 2` (**computed**)

- `L = 3` real roots in `H[1]` and `H[4]`: `orb 1, f = 0` (`240` roots `(r, 3, 0)`), `orb 1, f = 1` (`240` roots `(2r, 3, 1)`), and `orb 4, f = 1` (`17,280` shallow-hole roots `(h4_shallow, 3, 1)`, occupying all `135` light cosets of `Q(E8) / 2 Q(E8)` with `128` vectors each).
- `P_F` on `L = 3` real roots: `112 (+1) / 128 (-1)` on `orb 1, f = 0`; `240 (+1) / 0 (-1)` on `orb 1, f = 1` (`2r`); `9,088 (+1) / 8,192 (-1)` (`71*128` vs `64*128`) on `orb 4, f = 1`.
- On ALL THREE `L = 3` real-root sectors (`orb 1 f = 0`, `orb 4 f = 1`, `orb 1 f = 1`):
  - `[tilde_T_u, tilde_T_w] = (-1)^{pair_8(u, w)}` (`240/240` for `u = alpha_1`, all `5` pairings checked).
  - `[P_F, tilde_T_u]`: `112 (+1) / 128 (-1)`; `[wires.UP[1], tilde_T_u]`: `112 / 128`; `[weak, tilde_T_u]`: `128 / 112`.
  - `tilde_T_u * tilde_T_{-u} = (-1)^{height(u)}` (`240/240`).
  - `504` anchor triangles: `224 (+1) / 280 (-1)`, matching `L = 1` (`504/504`).
  - `K_basis` fails `W(E8)`-invariance on the same `14` ordered adjacent pairs; `K_q` is `W(E8)`-invariant (`64/64` `+1`).
  - `256` cosets give `136 (+1) / 120 (-1)` in both `G_3 / K_basis` and `G_3 / K_q` (`2^{1+8}_+`).
  - **`eps_q_root(u)` (`240/240`) and `eps_tilde(j, u)` (`1,920/1,920`) match `L = 1` (`p(0)`) IDENTICALLY (`v_diff = [0,0,0,0,0,0,0,0]`)!**
- Contrast with even `L`: on `L = 0, f = 0` (`(a, 0, 0)`) and `L = 2, f = 0` (`(a, 2, 0)`), `[tilde_T_u, tilde_T_w] = +I`, `[P_F, tilde_T_u] = +I`, `tilde_T_u * tilde_T_{-u} = +I`, and all `504` triangles `= +I` (abelian, no `2^{1+8}_+`).
- `(tilde_T_{T_day})^{-1} * (tilde_W9)^30 = n_{T_day mod 2}^2` holds `240/240` on `L = 1`, `L = 2`, `L = 3 orb 1`, and `L = 3 orb 4` sample.

### Part 3: Second-stack shifts `tilde_S_u` on odd frame `f = -1, +1` (**computed**)

- Across all four odd-`f` sectors (`L = 0, f = +1` stack `(a, 0, 1)`; `L = 1, f = -1` `p(0)`; `L = 1, f = +1` `(x, 1, 1)`; `L = 2, f = +1` `(x, 2, 1)` with `x in H[3]`, `6,720` roots):
  - `<tilde_S_u> / K_q^{(S)}` forms an exact second copy of `2^{1+8}_+`, graded `112 (+1) / 128 (-1)` by `P_F` and `wires.UP[1]` (`128 / 112` by `weak`).
  - `eps_q_root^{(S)}(u)` (`240/240`), `eps_tilde^{(S)}(j, u)` (`1,920/1,920`), and anchor triangles (`504/504`) match `L = 1` `tilde_T_u` **identically**, including at `f = -1` (`p(0)`).
  - On `h = 2` places `(x, 1, 1)` (where both `L = 1` and `f = 1` are odd), `[tilde_T_{alpha_1}, tilde_S_w]^3 = +I` for all `126` orthogonal roots `w` (`pair_8 = 0`), while moving `(x, 1, 1)` for `pair_8 != 0`.

## Failed predictions, slips, and limits

- **Failed sub-prediction in P3:** Predicted `L = 3` (`orb 1` or `orb 4`) might differ from `L = 1` by a fixed torus-parity twist in `eps_q_root(u)` or `eps_tilde(j, u)`. In fact, all three `L = 3` sectors (`orb 1 f=0`, `orb 4 f=1`, `orb 1 f=1`) match `L = 1` (`p(0)`) identically (`240/240` on `eps_q_root`, `1,920/1,920` on `eps_tilde`, `504/504` on anchor triangles).
- **Nuance in P4:** Predicted `tilde_S_u` on `f = -1` (`p(0)`) might invert root signs relative to `L = 1`. In fact, even at `f = -1` on `p(0)`, `eps_q_root^{(S)}(u)` and `eps_tilde^{(S)}(j, u)` match `L = 1` `tilde_T_u` identically (`240/240`, `1,920/1,920`).
- **Slips fixed before final clean run:**
  1. Removed a stray unused comprehension line `idx_h1h1` in `run_part1`.
  2. Replaced `alpha_4 + alpha_8` (which has even pairing `-2` with `alpha_2 + alpha_5`) with `alpha_1 + alpha_6` (odd pairing `-1` with `alpha_2 + alpha_5`) for the direct `sl_2(alpha_5)` doublet test on `H[2]`.
  3. Added fast integer LCM matrix multiplication and symmetric half-matrix evaluation for `G_roots` so the full run finishes in `41.49s` (down from `>60s`).
- **Limits:** Pure Python 3.9 exact integer and `Fraction` arithmetic; `g_{(0,1,0)}` (`8D`) and `g_{(0,1,1)}` (`44D`) are tested directly from the `E8` Chevalley-Serre / Shapovalov construction (`c = -1`), while `tilde_T_u` and `tilde_S_u` are tested on real roots (not directly on the `8D` or `44D` imaginary root spaces, where `T_u` shifts `(0,1,0)` and `(0,1,1)` to `(u, 1, 1)` and `(u, 1, 2)` and requires the full `E10` module). One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.

