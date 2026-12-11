# Lab Notes: B6 EightTicksAtE16WithTheClosingRoot

## Searched first
- `.venv/bin/python scripts/registry.py find phi E16 EightLinkTickWalkAtE16` (`CRY-1047`, `CRY-1064`, `CRY-1067`, `CRY-946`)
- `.venv/bin/python scripts/seen.py phi E16 equivariance closing root` (`MAP.md HL-26`, `CRY-946`, `CRY-683`)
- Reused: `sims/run1849/run.py` (`std_A7`, `e_i`, `φ`, `E7_L`, `E7_S`), `sims/batch9/lib_batch9.py`, `sims/batch11/EightLinkTickWalkAtE16`.

## Tested
- Replace `θ` with the closing root `γ'` (`g(γ) = -α_2` in Frame B, or standard closing root / `γ` in Frame A) in the eight ticks `T'_j` on `E16 = E8 + L_8`: `T'_j(α, x) = W α + ⟨W α, γ'⟩ n_j` (plus link shift `L_8` action / `(α, n_j)` on `16 × 16` integers).
- Check in BOTH Frame A (`W`, `γ` / `-γ_E8` closing root) and Frame B (`H = g_8 W g_8^{-1}`, `g_8(γ) = -α_2`):
  1. `16 × 16` integer matrix representation of `T'_j` on `(E8, L_8)` (`G_16 = diag(E8, I_8 - J_8)`); verify `T'_j` preserves `G_16` (`(T'_j)^T G_16 T'_j == G_16` exact over `ℤ`).
  2. Gain `g'(α) = ⟨W α, γ'⟩` (Frame A `W`, Frame B `H` with `g_8(γ')`) histogram across all `240` roots: check whether it equals `(1, 56, 126, 56, 1)` vs `T_j` (`θ`).
  3. Express `g'(α)` in the `A4` objects / ten objects (`e_0..e_7`, `5 + 3 + 2`).
  4. Test `φ`-equivariance: for `T'_j` (with `γ'`) and original `T_j` (with `θ`), check `φ(T'_j|_{E8}(α))` vs link permutation / `L_8` action on `E7_L` (`{α ∈ E8 : ⟨α, γ'⟩ = 0}` or `θ^⊥`) and whether `T'_j` commutes/intertwines `φ` onto `S_8` on `E7_S`!

## Predictions (written BEFORE running)
- Any root `γ'` in `E8` (`⟨γ', γ'⟩ = 2`) has pairing distribution `(1, 56, 126, 56, 1)` over all `240` roots, and since `W` (or `H`) is an `E8` isometry, `g'(α) = ⟨W α, γ'⟩` STILL has histogram `(1, 56, 126, 56, 1)` (isometric image of `E7(γ')`).
- Since `⟨α, n_j⟩ = 0` (`E8 ⊥ L_8`) and `G_{L8}(n_j, n_j) = 0`, adding `⟨W α, γ'⟩ n_j` leaves `G_16` (`diag(E8, I_8 - J_8)`) EXACTLY invariant (`(T'_j)^T G_16 T'_j = G_16` for any root `γ'`!).
- However, replacing `θ` with `γ` (`⟨γ, γ⟩ = 2`, orthogonal to all eight objects `e_0..e_7` in A3/A4!) behaves very differently from `θ`: because `⟨γ, e_i⟩ = 0` for ALL `i = 0..7`, `γ^⊥` is the `A7` (wait: `γ` is NOT `θ`, `θ` has `⟨θ, e_i⟩ = 0` for `e_i ∈ E7_L`!), wait — in Frame A `γ` is the `su(2)_W` root while `θ` is `ω_8`; for `γ' = θ`, `T_j` leaves `E7_L = θ^⊥` fixed point-wise as `W(E7_L)` (a 30-cycle permutation of `E7_L`'s `30` moving directions? No: `W` doesn't preserve `θ^⊥`, it sends `θ^⊥` to `(W^-1 θ)^⊥`!). Wait: with `γ'`, `φ` (built from `stdEightE` inside `θ^⊥`) does NOT intertwine `W` unless `γ'` respects `W(stdEightE)`, and `T'_j` acts by adding a multiple of `n_j` ONLY when `⟨W α, γ'⟩ ≠ 0`. We predict `φ`-equivariance (`φ(W α)` vs `S_8 φ(α)`) fails for `W` in general (even restricted to `E7_L ∩ W^-1(E7_L)`) and only holds on the cyclic/dihedral part if `stdEightE` is `W`-permuted — wait: in `A3`, `W` DOES permute `e_0..e_7` as `(5)(3)`! Let's check!! Oh!! Wait: `⟨W α, e_i⟩ = ⟨α, W^-1 e_i⟩`, and `W` acts on `e_0..e_7` as `(5)(3)` (a permutation in `S_8`!) EXCEPT on `E7_L` vs `γ'`! Let's compute the exact action of `W` and `T'_j` on `φ`!

## Results
- **Slip caught & fixed**: Initial probe used `lib_batch9.GAMMA0 = [2,3,4,6,4,3,2,1]`, which is NOT the closing root `γ` (`⟨GAMMA0, B_A⟩ = -5`, `W^{15} GAMMA0 ≠ -GAMMA0`). Corrected to the true closing root `γ = ±[1, 2, 2, 3, 2, 2, 1, 1]` satisfying `W γ = -γ` (`W^{15} γ = -γ`, `⟨γ, B_A⟩ = 0`, `g_8(-γ) = -α_2`, `H α_2 = -α_2`). Wait: predictions above already identified `γ` as `su(2)_W` orthogonal to `A3`'s eight objects `e_0..e_7`, which matches the corrected results!
- `(1)` Exact `16 × 16` integer structure in split basis `(E8, L_8)` (`G_16 = diag(C8, I_8 - J_8)`): `build_T_prime(θ, W, j) = S_{(θ, e_j)} ∘ diag(s_θ W, I_8)` reproduces all 8 `run1848` `split16(T_j)` matrices identically entry-for-entry over `ℤ` (`max diff = 0`).
- `(2)` Replacing `θ` with closing root `γ'` in BOTH Frame A (`γ' = ±[1,2,2,3,2,2,1,1]`, `M = W`) and Frame B (`γ' = ±α_2`, `M = H = g_8 W g_8^{-1}`):
  - All `8` `T'_j = S_{(γ', e_j)} ∘ diag(s_{γ'} M, I_8)` are exact integer `G_16`-isometries (`iso = True`), act on all `240` `E8` roots as `T'_j(α, 0) = (M α, ⟨M α, γ'⟩ e_j)` (`0` violations), satisfy `T'_j (T'_i)^{-1} = S_{(γ', e_j)} S_{(γ', e_i)}` (`A_9`/`S_9` tail), satisfy `S_8` link permutation equivariance, and Frame A & Frame B are exactly conjugated by `diag(g_8, I_8)`.
  - Gain `g'(α) = ⟨M α, γ'⟩` has histogram `{-2: 1, -1: 56, 0: 126, 1: 56, 2: 1}` in both frames (`M^{-1} γ' = -γ'`).
- `(3)` Projection onto still `A4` objects `c_0..c_4` (`M^6 = 1`, `⟨b, c⟩ = [2, 2, 2, -3, -3]`): `<γ', c_i> = [0, 0, 0, 1, -1]` (`norm² = 2` completely inside `A4`, purely the weak `b = -3` pair `c_4 - c_5`), `<M^{-1} γ', c_i> = [0, 0, 0, -1, 1] = -⟨γ', c_i⟩ = -2 T_3`, compared to `<θ, c_i> = [3/5, -2/5, -2/5, 3/5, -2/5]` (`norm² = 6/5 < 2`).
- `(4)` `φ`-equivariance comparison:
  - **On `E7_L = θ^⊥` (`run1849` `stdEightE`)**: `W(E7_L) ∩ E7_L` has `72/126` roots; `8 ⟨W e_i, θ⟩ = [6, -2, -2, 6, -2, -2, -2, -2]` (`0/8` stay in `E7_L`); `φ(W α)` fails even abs-multiset preservation on `40/72` roots; `T'_0(γ)` mixes `E7_L, θ, E7_S, N_8` blocks similarly to `T_0(θ)` and keeps `42/56` of `n_i - n_j` inside `L_8`.
  - **On `E7(γ) = γ^⊥` with `A3`'s `W`-stable eight objects `e_0..e_7`**: `W(E7(γ)) = E7(γ)` (`126/126`!), `W` permutes the eight objects as `(5)(3)` (`[1, 2, 3, 4, 0, 6, 7, 5]`), `φ_γ(W α) = σ_{(5)(3)}(φ_γ(α))` holds identically across all `126` roots of `E7(γ)`, and `T'_j` has identically zero link gain (`⟨W α, γ⟩ = 0`) on `E7(γ)`.
- Saved to `sims/batch12/EightTicksAtE16WithTheClosingRoot/{results.json, out.txt}`.

## Slips and limits
- **Slip caught**: `lib_batch9.GAMMA0 = [2,3,4,6,4,3,2,1]` is NOT the `W`-closing root (`W γ = -γ` holds uniquely for `±[1,2,2,3,2,2,1,1]`); corrected before finalizing.
- **Two frames**: Frame A (`W`, `γ = [1,2,2,3,2,2,1,1]`) and Frame B (`H`, `g_8(γ) = α_2`) are literally isomorphic under `diag(g_8, I_8)`. Neither frame is selected.
