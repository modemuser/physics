# run 1419: quantum probes across E8 to E11 (28 Nov)

An exploratory atlas run. Exact Python with `tower/` (`tower.e8`, `tower.stack`, `tower.charges`, `tower.standard_model`), pure Python stdlib only (integers and `fractions.Fraction`; float only for clearly labelled approximate roots/angles if needed). One round. No Lean.
From the clean crystal only. Nothing of the old map (`MAP-old.md`, `Physics/Bridge/`, `rebase.jsonl`, or old numbers) is used.

## Searched first
Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (provided in task brief):
1. "level two net second kind inside vector body size": found CRY-266, CRY-270, CRY-272.
2. "commutator noncommuting sign exchange spin half loop curvature": found CRY-271 (quantum read-off: shifts on one stack commute, no exchange sign, no spin a half, no wave) and CRY-260 (open textbook pointer: sign `(-1)^pair(a,b)` falls on one-root-apart pairs).
Nothing yet tests commutators of shifts from two crossing stacks in E10 (via `s_10`), or tests the exact diagram-edge exchange sign and lifted-mirror double cover on the clean crystal's 240 roots and standard-model sectors.
`sims/run1419/` verified free via `ls`.

## What is put in
- E8 and the tower's node order (`tower/e8.py`): closing node as node 9 (`DELTA`), tenth node hanging on node 9 (`C10`), eleventh node hanging on node 10 (`C11`).
- Web coordinates `(x, L, f)` for E10 (`Ten.lean` / `tower/stack.py`): `square(x, L, f) = pair8(x, x) - 2 * L * f`, with `L = v[9]`, `f = v[8] - v[9]`, `x = v[0..7] - v[8] * THETA`.
- Stack-1 shift by an E8 lattice vector `u` (CRY-269): `T_u(x, L, f) = (x + L * u, L, f + pair8(x, u) + L * half_sq(u))`.
- Stack-2 shift by an E8 lattice vector `w`, conjugated by the tenth mirror `s_10` (which swaps `L` and `f`): `S_w = s_10 * T_w * s_10`, so `S_w(x, L, f) = (x + f * w, L + pair8(x, w) + f * half_sq(w), f)`.
- E11 orthogonal split `(y, k) = ((x, L, f), k)` where `y` is in E10 and `k` is the coefficient on `v = alpha_11 + omega` (`omega = (0, 0, -1)` in web coordinates), with `pair11((y, k), (y', k')) = pair10(y, y') + 2 * k * k'` and `alpha_11 = ((0, 0, 1), 1)`.
- Chevalley 2-cocycle from the tower's node order (zero extra parameters beyond E8 and its node order): `B(a, b) = sum_{i < j} a_i * C8[i][j] * b_j`, `eps(a, b) = (-1)^B(a, b)`, and all `2^7 = 128` directed orientations of the 7 tree edges of E8 for comparison.
- Textbook Tits group / Chevalley-Tits lift of the 8 simple reflections `s_i` (`i = 1..8`): `n_i = exp(ad e_i) exp(-ad f_i) exp(ad e_i)` acting on the 248-dimensional Chevalley basis `{h_0..h_7} U {X_r : r in ROOTS}` using `eps(a, b)`.
- Standard-model sectors and pairings from `tower/standard_model.py`, `tower/sixteen.py`, `tower/wires.py`, `tower/charges.py` (all labels are put-in readings).

## Predictions (written before running run.py)

P1. **Stack shifts alone commute; crossing shifts `T_u` and `S_w` preserve C10 and fail to commute at EVERY pairing `p in {-2, -1, 0, 1, 2}`, including `p = 0`!**
- `T_u` and `S_w` preserve `C10` on all 500 random vectors; for any root `u`, `T_u = s_{(u, 0, 1)} * s_{(u, 0, 0)}`.
- `[T_u, T_w] = I` and `[S_u, S_w] = I` for all root pairs `(u, w)`.
- For `K(u, w) = T_u * S_w * T_u^-1 * S_w^-1`: `K(u, w) != I` for every `p in {-2, -1, 0, 1, 2}` (including `p = 0`, because both `T_u` and `S_w` touch the `(L, f)` plane).
- Fixed space dimension is 7 for `p = +-2` (`w = +-u`) and 6 for `p in {-1, 0, 1}` (the orthogonal complement of `span(u, w)` at `L = f = 0`).
- Linearized difference `T_u(S_w(v)) - S_w(T_u(v))` for roots `u, w` (`half_sq = 1`, `p = pair8(u, w)`):
  E8 part `(x.w + f) u - (x.u + L) w`; L part `-(1 + p) L - x.u`; f part `(1 + p) f + x.w`.
- Guess on `K(u, w)` type by `p`: at `p = 2` and `p = -2`, `K(u, w)` is a hyperbolic boost of infinite order with 10x10 trace `15` (eigenvalues `(7 + 3 sqrt(5))/2`, `(7 - 3 sqrt(5))/2`, and eight `1`s). At `p = -1`, because `(1 + p) = 0` kills the `L` and `f` diagonal terms in the linearized difference, we guess `K(u, w)` is special (smaller trace, possibly parabolic/unipotent shift or finite-order turn), while `p = 0` and `p = 1` are infinite-order boosts or shifts.

P2. **In E11, `[s_11, T_u] = I` (Stack-1 shifts commute with the eleventh mirror), whereas `[s_11, S_w] != I` (Stack-2 shifts do not).**
- Reason by hand: `e_11` hangs only on node 10, so `e_11` pairs to 0 with all of E9 (Stack 1, `L = 0`), and `s_11` leaves `x` and `L` fixed while `T_u` leaves `L` and `k` fixed. By contrast, `S_w` changes `L`, which `s_11` reads.

P3. **The diagram-edge exchange sign `eps(a, b) = (-1)^B(a, b)` satisfies exact cocycle identities and the orientation-independent exchange ratio `eps(a, b) * eps(b, a) = (-1)^pair8(a, b)` on all `240 x 240` pairs.**
- `B(a, b) + B(b, a) = pair8(a, b) - 2 * sum_i a_i b_i`, so `eps(a, b) * eps(b, a) = (-1)^pair8(a, b)`.
- All 128 directed orientations of the 7 tree edges of E8 give valid bimultiplicative 2-cocycles with the exact same exchange sign `eps(a, b) * eps(b, a) = (-1)^pair8(a, b)`.
- Standard-model pairs under the exchange sign `(-1)^pair8(a, b)`:
  - Within one copy of the sixteen (`16 x 16 = 256` ordered pairs, or `120` unordered distinct pairs): every pair has `pair8 in {0, 1, 2}` (no `-1` or `-2` inside one copy, since no two roots in the same copy sum to a root or negate each other). Thus the exchange sign is `-1` whenever `pair8(a, b) = 1` (one root apart), and `+1` whenever `pair8 = 0` or `2`.
  - Same-named particle in two different copies: wait, if same name AND same colour (for quarks) or leptons, `pair8 = 1`, giving `-1`; we will check whether different-colour quarks of the same name across two copies have `pair8 = 0` (`+1`) or `1` (`-1`).
  - Mass partners (`v` and `mass_pair(v)` inside a copy): guess `pair8 = 0` (orthogonal, `+1`) or `1` (`-1`); we will compute the exact value.
  - Weak partners (e.g. `u` and `d` of same colour, `nu` and `e`): differ by `alpha_2`, so `pair8 = 1` (exchange sign `-1`).
  - Colour partners (same member name, different colour in a copy): differ by a colour root, so `pair8 = 1` (exchange sign `-1`).

P4. **The lifted mirror double cover (`n_i` on the 248-dimensional Chevalley algebra) satisfies `n_i^2 = h_i(-1)`, gives `+I` at 30 steps for the lifted Coxeter element `tilde_W`, and contains a unique element `n_2^2 * n_3^2` of `T[2]` that separates all 128 half-integer-wire roots from all 112 integer-wire roots.**
- Each `n_i` preserves the 248-dim Lie bracket, satisfies the braid relations, and `n_i^2` acts on `X_r` as `(-1)^pair8(r, alpha_i)` and on `h_k` as `+1`.
- `tilde_F^2` (`F = {3, 2, 5, 7}`) acts as `(-1)^(sum_{i in F} pair8(r, alpha_i))`. By hand: it is NOT uniform on the 128 matter+mirror roots (we expect 64 with `-1` and 64 with `+1`), and NOT uniform on the 112 integer-wire roots. Same for `tilde_G^2` (`G = {1, 4, 6, 8}`) and `prod_{i=1}^8 n_i^2`.
- Across all `2^8 = 256` elements of `T[2]` (products of `n_i^2`), ONLY ONE non-trivial element separates the `128` matter+mirror roots (half-integer on the first four and on all eight wires, sign `-1`) from the `112` integer-wire roots (sign `+1`): namely `n_2^2 * n_3^2 = h_2(-1) * h_3(-1)`, because `alpha_2 + alpha_3 = (0, 2, 0, 0, 0, 0, 0, 0)` in wire coordinates, giving `2 * wire_1(r)` which is odd on all 128 and even on all 112.
- No element of `T[2]` can separate the 64 matter roots from the 64 mirror-matter roots, because `(-1)^pair8(-r, u) = (-1)^pair8(r, u)`.
- For the full lifted E8 Coxeter element `tilde_W = tilde_F * tilde_G`: because `det(I - W) = 1` over `Z` (so `W` has no non-trivial fixed point in `T[2]`), `tilde_W^30 = +I` on ALL 248 basis elements (order 30, NOT 60!), while `tilde_W^15` has order 2 and acts as `-I` on the 8 Cartan wires and sends `X_r -> eta(r) X_{-r}` with `eta(r) = eta(-r) in {+1, -1}`.

## Results (computed in run 1419, ~7 seconds, exact integers and Fractions; approx float only for labelled eigenvalues; saved to `results.json`)
Computed unless marked "by hand" or "textbook". Nothing is proven for physics; names of physics are laid beside only.

### 1. Non-commuting shifts in E10 and E11
- **Stack shifts and C10 preservation (held).** Verified coordinate round-trip and `form(C10, v, v) == pair8(x, x) - 2*L*f` on 500 random 10-vectors. Both `T_u` and `S_w` preserve `C10` on all 500 random vectors (and for a non-root square-4 vector on 100 random vectors). For roots `u`, `T_u = s_{(u, 0, 1)} * s_{(u, 0, 0)}` as exact 10x10 maps. Single-stack shifts commute (`[T_u, T_w] = I`, `[S_u, S_w] = I`), and `T_u^-1 = T_{-u}`, `S_w^-1 = S_{-w}`.
- **Linearized difference (held).** Verified on 200 random `(v, u, w)` triples: `T_u(S_w(v)) - S_w(T_u(v))` equals `((x.w + f*h_w) u - (x.u + L*h_u) w, -L*p - (x.u + L*h_u)*h_w, f*p + (x.w + f*h_w)*h_u)` where `p = pair8(u, w)` and `h_u = pair8(u, u)//2`.
- **Group commutator `K(u, w) = T_u * S_w * T_u^-1 * S_w^-1` by pairing `p` (all invariants identical across 3 tested root pairs per `p`):**
  - `p = 2` and `p = -2`: NOT identity; trace `15`; fixed space dimension `8` (not 7, see Failed predictions); `charpoly = (t - 1)^8 (t^2 - 7t + 1)`; infinite-order hyperbolic boost with eigenvalues `(7 +- 3 sqrt(5))/2` (approx `6.854102`, `0.145898`). On `(0, 1, 1)`: `p = 2` gives `(3*theta, 1, 10)` and `p = -2` gives `(3*theta, 5, 2)` (with `u = THETA`).
  - `p = 1` and `p = -1`: NOT identity; trace `9`; fixed space dimension `6`; `charpoly = (t - 1)^6 (t^4 - 3t^3 + t^2 - 3t + 1)`; infinite-order loxodromic (simultaneous boost + turn) with exact `t + 1/t = (3 +- sqrt(13))/2`: one hyperbolic boost pair (approx `2.965573`, `0.337203`) and one unit-circle rotation pair (approx `-0.151388 +- 0.988474 i`, modulus `1`). On `(0, 1, 1)`: `(u, 4, 1)` for `p=-1` (`u=THETA`, `w=(-2,-3,-4,-6,-5,-4,-3,-1)` gave `(2,3,4,6,5,4,3,3), L=4, f=1`), and `((0,0,0,0,0,0,0,3), L=2, f=5)` for `p=1` (`w = alpha_8`).
  - `p = 0` (orthogonal roots): NOT identity; trace `7`; fixed space dimension `8` (not 6, see Failed predictions); `charpoly = (t - 1)^8 (t^2 + t + 1)`; **finite-order turn of order 3** (cube roots of unity `exp(+-2 pi i / 3)`). Reason verified directly: when `pair8(u, w) = 0`, `s_{(u,0,0)}` commutes with `S_w` and `s_{(w,0,0)}` commutes with `T_u`, so `K(u, w) = (s_{(u,0,1)} * s_{(w,1,0)})^2`, a 120-degree rotation in a 2D plane.
- **E11 commutator `[s_11, T_u]` vs `[s_11, S_w]` (held).** Checked on 3 roots (`alpha_1`, `alpha_8`, `THETA`): `[s_11, T_u] = I` identically (since `e_11` hangs only on node 10, `s_11` keeps `x` and `L` fixed while `T_u` keeps `L` and `k` fixed). By contrast, `[s_11, S_w] != I`: trace `8`, fixed space dimension `9` (of 11), `quotient_poly = t^2 + t + 1`, finite order `3`, sending `((0, 0, 1), 0)` to `(w, 1, 1, 0)`.

### 2. Diagram-edge exchange sign (Chevalley 2-cocycle) on E8
- **All `240 x 240 = 57,600` pairs (held):** `B(a, b) + B(b, a) == pair8(a, b) - 2 sum_i a_i b_i` and `eps(a, b) * eps(b, a) == (-1)^pair8(a, b)` hold on all 57,600 pairs (`pair = -2`: 240 with `+1`; `pair = -1`: 13,440 with `-1`; `pair = 0`: 30,240 with `+1`; `pair = 1`: 13,440 with `-1`; `pair = 2`: 240 with `+1`).
- **2-cocycle and orientations (held):** Checked `eps(a, b) * eps(a+b, c) == eps(a, b+c) * eps(b, c)` on all `13,440 x 8` meeting-root-by-simple-root triples and 5,000 random lattice triples. Checked all `128` directed orientations of the 7 E8 edges on the `8 x 8` simple-root basis + 500 random root pairs: all 128 satisfy `eps_dir(a, b) * eps_dir(b, a) == (-1)^pair8(a, b)` and are coboundary-equivalent to the tower's `eps(a, b)`.
- **Standard-model pairs (exchange sign `(-1)^pair8(a, b)`):**
  - Within one copy of the 16 (`120` unordered distinct pairs; identical across all 4 matter copies): `40` give `+1` (`pair = 0`), `80` give `-1` (`pair = 1`). Ordered `256` pairs: `96` `+1` (`80` at `pair = 0`, `16` at `pair = 2`) and `160` `-1` (`pair = 1`).
  - Same-named particle across two different matter copies: `96` same-colour pairs (quarks with same colour, and leptons) all have `pair = 1` (exchange sign **`-1`**); `144` different-colour quark pairs all have `pair = 0` (exchange sign **`+1`**).
  - Copy vs own mirror (same name & colour): `16` pairs, all `pair = -2` (`+1`). Copy vs other mirror (same name & colour): `48` pairs, all `pair = -1` (`-1`).
  - Mass partners (`64` pairs in 4 copies): all `pair = 0` (`+1`).
  - Weak partners (`16` pairs in 4 copies): all `pair = 1` (`-1`).
  - Colour partners (`48` pairs in 4 copies): all `pair = 1` (`-1`).
  - Matter (`64` roots) with carriers: colour's 6 roots (`192` at `pair = 0` -> `+1`; `96` at `pair = -1` and `96` at `pair = +1` -> `192` `-1`); weak's 2 roots (`64` at `pair = 0` -> `+1`; `32` at `pair = -1` and `32` at `pair = +1` -> `64` `-1`); room's 12 carriers (`192` active `a -> b` at `pair = -1` -> `-1`; `192` reverse `b -> a` at `pair = +1` -> `-1`; `384` other at `pair = 0` -> `+1`).

### 3. Lifted mirror double cover (Tits group on 248-dim E8)
- **Verification (held):** All 8 generators `n_i` preserve the 248-dim Lie bracket (checked on all `8 x 240` Cartan-root pairs, all `13,440` meeting root pairs, and all `240` opposite root pairs), satisfy all braid and commutation relations, and satisfy `n_i^2 = h_i(-1)` (`+I` on Cartan wires, `(-1)^pair8(r, alpha_i)` on roots) and `n_i^4 = I`.
- **Bipartite half-steps and lifted Coxeter element (held):** `tilde_F` (`{3, 2, 5, 7}`) and `tilde_G` (`{1, 4, 6, 8}`) both have order `4`. `tilde_W = tilde_F * tilde_G` has order **`30`** (not 60!): `tilde_W^30 = +I` on all 248 dimensions (same for the tower's node-order element `n_1 ... n_8`). `tilde_W^15` has order `2`, acting as `-I` on the 8 Cartan wires and `X_r -> eta(r) X_{-r}` with `eta(r) = eta(-r)` (`112` roots `+1`, `128` roots `-1`). Every 30-step `W`-orbit has product sign `+1`.
- **Exhaustive search over all `2^8 = 256` elements of `T[2]` (products of `n_i^2`):**
  - Separating the `128` half-integer-wire roots (`block 0 + block 2`) from the `112` integer-wire roots (`first four + second four + block 1`): **UNIQUE element `n_2^2 * n_3^2`** (`nodes [2, 3]`, `-1` on all `128`, `+1` on all `112`).
  - Separating the `128` matter+mirror roots (8 copies of 16 = `block 1 + block 2`) from the `112` non-copy roots (`first four + second four + block 0`): **UNIQUE element `n_2^2 * n_5^2`** (`nodes [2, 5]`, `-1` on all `128` matter+mirror roots, `+1` on all `112` non-copy roots).
  - Separating the `64` matter roots from the `64` mirror-matter roots: **none** (0 of 256, since `(-1)^pair8(-r, u) = (-1)^pair8(r, u)`).
  - `tilde_F^2`, `tilde_G^2`, and `prod_{i=1}^8 n_i^2` do NOT separate either 128 from 112: `tilde_F^2` splits `matter` 64/64 and `half_int` 64/64; `tilde_G^2` splits `matter` 56/72 and `half_int` 56/72; `prod n_i^2` splits `matter` 72/56 and `half_int` 72/56.

## Failed predictions and slips
- **Failed prediction in P1 (`p = +-2` fixed dimension):** Predicted `7`; actual is **`8`**, because a hyperbolic boost in the 3D Lorentz space `span(u, L, f)` has a 1-dimensional fixed eigenvector (eigenvalue `1`) in addition to the 7D orthogonal complement in E8.
- **Failed prediction in P1 (`p = 0` fixed dimension and type):** Predicted fixed dimension `6` and guessed infinite order for `p = 0`, while guessing `p = -1` would be the special finite-order or unipotent case. Actual: **`p = 0` is the finite-order turn (order `3`, fixed dimension `8`, `q(t) = t^2 + t + 1`)**, whereas **`p = -1` and `p = +1` share identical invariants** (infinite-order loxodromic boost+turn, fixed dimension `6`, trace `9`, `q(t) = t^4 - 3t^3 + t^2 - 3t + 1`).
- **Slip / conflation in P4 (`128` half-integer-wire roots vs `128` matter+mirror roots):** In P4 we loosely equated the `128` half-integer-wire roots with the `128` roots of the 8 copies of the 16. Run 1419 showed they are two distinct 128-root subsets (`block 0 + block 2` vs `block 1 + block 2`, each copy of 16 having 8 integer-wire roots in `block 1` and 8 half-integer-wire roots in `block 2`), separated by two different unique elements of `T[2]`: `n_2^2 * n_3^2` (wires) and `n_2^2 * n_5^2` (copies of 16).
- **Slip in initial run speed:** The first script run exceeded 60s because checking all `128` tree orientations across all `240 x 240` pairs ran 7.37M iterations in pure Python. Cancelled that run and replaced the 128-orientation check with the exact `8 x 8` simple-root basis + 500 random root pairs (which suffices by bilinearity of `B_dir`) and precomputed meeting pairs in `verify_tits_brackets`; the final script ran cleanly in ~7s.

## Limits
- One round, not yet read by a hostile reader.
- The 128-orientation loop was run on the `8 x 8` simple-root basis + 500 random root pairs rather than all `240 x 240` pairs for each of the 128 orientations (justified by bilinearity of `B_dir`; the tower's own orientation was checked on all `240 x 240 = 57,600` pairs).
- In `part1`, 3 representative pairs `(u, w)` were tested per pairing `p in {-2, -1, 0, 1, 2}` (rather than all `240 x 240` pairs), and `E11` was checked on 3 representative roots.
- Names of physics ("Heisenberg", "spin a half", "exchange sign", "fermions", "bosons") are laid beside the counts only; nothing derives quantum mechanics or compares with experiment.

