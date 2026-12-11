# Lab notes: B14 `SpeedLawAndBitForAll256Orders`

## Search first (before computing)
1. `.venv/bin/python scripts/registry.py find "256 orders speed law dictionary"` and `.venv/bin/python scripts/seen.py 256 orders dictionary A7`:
   - `CRY-1020`, `CRY-831`, `NoFamilySafeTickFrame`: in all `256` Coxeter word orders, the day's vector `b_T` separates the generation seats (`α_7`, `α_8`, `α_7+α_8`).
2. `.venv/bin/python scripts/registry.py find "outward order stable A7 gain"` and `.venv/bin/python scripts/seen.py outward order 36 A7`:
   - `CRY-1041`, `CRY-1047`, `CRY-1049`, `CRY-973`, `sims/run1849/lab_notes.md`, `sims/run1851/lab_notes.md`: for the outward order, `E7(γ)` has `36` `A7` subsystems, `W` permutes them with cycle lengths `(1, 5, 15, 15)` leaving a unique `W`-stable `A7` (`8` objects with `(5)(3)` cycle type, `10` objects with `(5)(3)(2)`), `b = 4 N_5`, and gain histogram `(1, 56, 126, 56, 1)`.

## Test and predictions (written before running)
Reuse `sims/batch11/SpeedLawForAllOrders/run.py` (`TICK16`, `BITS16`, `order_of_16`, `e8part`, `emb16`) and `sims/batch9/lib_batch9.py` (`ROOTS`, `C8`, `ip8`, `THETA8`, `RB`). Notice that `E8` simple-reflection orientations have `2^8 = 256` sign choices (`bits` on `EDG16`), all trees in `E9` (`9` nodes, `8` edges) have Coxeter-like `W_T` of order `30` on `E8` (`W_T^15 = s_{γ_T}` for some positive root `γ_T` with `W_T γ_T = -γ_T`).
1. **Prediction P1 (order `30` and unique stable `A7`)**: Every one of the `256` orientations gives `W_T` of order `30` with a unique closing root `±γ_T` (`W_T^15 = s_{γ_T}` and `W_T γ_T = -γ_T`), `E7(γ_T)` (`126` roots orthogonal to `γ_T`) holds `36` `A7` subsystems, and `W_T` acts on those `36` with cycle lengths `[1, 5, 15, 15]` (Wait: could some orientations lack a `W_T`-stable `A7`, or do ALL `256` have `E8`-conjugate `W_T`? Wait: all orientations of a TREE `E8` Coxeter element are conjugate in `W(E8)`! Wait: `TICK16` multiplies `9` reflections of **`E9`**, i.e., `E8 + s_theta`, and `b_T` depends on `θ` which is FIXED! Because `W_T` IS a product of the `8` `E8` simple reflections + `s_theta`, wait — every orientation of an extended/tree graph? Actually `E9` is a tree too (`4` branches `(1,3,4,2)`/`(4,5,6,7,8,9)`), so all `256` Coxeter elements of `E8` parts are `W(E8)`-conjugate (`order 30`), giving `36` `A7`s with cycle lengths `(1, 5, 15, 15)` on EVERY order! What varies across the `256` orders is the position of `θ` relative to `γ_T` and the stable `A7`!).
2. **Prediction P2 (gain histogram `1, 56, 126, 56, 1`)**: Because `⟨γ_T, θ⟩` can vary with orientation? Wait: on the outward order, `g_T(α) = -e8part(M_T @ emb(α))[1] = ⟨W_T α, θ⟩` has histogram `{-2:1, -1:56, 0:126, 1:56, 2:1}` (`1, 56, 126, 56, 1`) ALWAYS because `θ` is a root of `E8` (`⟨x, θ⟩ ∈ {-2,-1,0,1,2}` has universal multiplicities `1, 56, 126, 56, 1` for ANY root `θ` and ANY `W_T ∈ W(E8)`!). Wait: what changes is `⟨W_T^(-1) θ, γ_T⟩` and `b_T` in object coordinates!
3. **Prediction P3 (`b_T` and object dictionary equivalence classes)**: Every order whose `(W_T, θ)` is conjugate to the outward `(W_out, θ)` by a `θ`-fixing Weyl element gives the exact same object dictionary `(W_T-orbit, b_T-weight, gain(α) in objects)` up to object relabelling; the `256` orders fall into a small number of equivalence classes indexed by the invariant pair `(⟨γ_T, θ⟩, norm/support of b_T in objects)` or object partition.
4. **Failure condition**: Some order fails to have order `30`, fails to have a unique `W_T`-stable `A7`, or fails `1, 56, 126, 56, 1` gain histogram (report any exceptions explicitly!).

## Both frames
- Frame A: `W_T` (`256` reflection orders on `E9`), `γ_T`, `8`/`10` objects, and Frame A particle labels (`LA_T`).
- Frame B: `RB` fixed labels and how `b_T` / object dictionary relate to Frame B labels.
- Neutral comparison across all `256` orders; neither frame is chosen.

## Observed results (`run.py`, exact integer/rational + `TICK16`/`run1826`, `29.85s`, exit 0)
- **Universal across all `256` orders (`P1`, `P2` confirmed)**:
  - Every `W_T` (`256/256`) has exact order `30`, unique `±γ_T` with `W_T^15 γ_T = -γ_T` and `W_T γ_T = -γ_T`, and `36` `A7` subsystems inside `E7(γ_T)` permuted with cycle lengths `(15, 15, 5, 1)` -> **`1` unique `W_T`-stable `A7`** (`256/256`).
  - On every order (`256/256`), `W_T` permutes the `8` objects as `(5, 3)` and the `10` objects as `(5, 3, 2)`, and `b_T = 4 N_5` gives `⟨b_T, e_five⟩ = 3/2`, `⟨b_T, e_three⟩ = -5/2`.
  - Both `g_Wtheta(r) = ⟨W_T r, θ⟩` and the affine tick gain `g_tick(r) = -e8part(M_T @ emb(r))[1]` have exact root histogram **`((-2, 1), (-1, 56), (0, 126), (1, 56), (2, 1))`** (`1, 56, 126, 56, 1`) on all `256/256` orders.
- **Equivalence classes across the `256` orders (`P3` confirmed, exact `2`-class splits)**:
  - Choosing `+γ_T` with `⟨+γ_T, θ⟩ = +1` (`256/256`), the fixed vector `b_T` aligned to `D26['fv']` satisfies `⟨b_T, θ⟩ = +1` on **`96`** orders (where `θ = odd(FT, -, lvl=+1)`) and `⟨b_T, θ⟩ = -1` on **`160`** orders (where `θ = odd(FT, +, lvl=+1)`).
  - Modulo the `30` `W_T`-equivariant shifts `(C_5 × C_3 × {±1})` on the `8` objects + `γ_T`:
    - The Frame A `kind` object dictionary (`LA_T`) falls into **`2`** equivalence classes (`96` vs `160`, corresponding to the `⟨b_T, θ⟩ = ±1` sign convention).
    - The `<W_T r, θ>` gain-in-objects dictionary falls into **`2`** equivalence classes: **`96`** matching the outward order `(1,)*8` (`⟨b_T, θ⟩ = +1`) and **`160`** (`⟨b_T, θ⟩ = -1`).
    - The actual affine tick gain `g_tick(r) = -e8part(M_T @ emb(r))[1]` falls into **`2`** equivalence classes of **`128`** matching the outward order and **`128`** in the second class (splitting by `±` relative to `θ` inside `M_T`).

