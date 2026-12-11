# Predictions for A9: The 256 orders as a source of spread

Written BEFORE `run.py` or any execution.

1. **All 256 orders (`physics.tick.all_orders()`):**
   - Each order `ord` defines `W_ord`, `b_ord`, and a unique set `χ_ord` of 5 mutually `+1` roots summing to `-b_ord` (`CRY-1683`, `CRY-1685`), with `128` distinct 5-sets across the 256 orders (each 5-set shared by 2 opposite-signed orientations? Wait: `day_vector(order)` in `src/python/physics/tick.py` keeps the raw sign of `sum W^{-t} θ`, so `256` signed day vectors or `128` unsigned pairs — let's verify!).
   - For each order, every root `r ∈ ROOTS` gets an exact `(kind_ord, f_ord, r_ord)` determined by its products with `χ_ord` (and `(E_ord, Q_ord)`).
2. **Distribution over the 256 orders for a fixed root `r`:**
   - Because all 256 orders fix `θ` (`s_0 = s_θ` is the reflection in `θ`, wait: `θ` is fixed by the Weyl group `W(E_7)`! No: `CRY-1643` says each of the 256 orders is conjugate to `W_STD` by an element `g` of `W(E_8)` that FIXES `θ`, i.e., `g ∈ W(E_7)`!).
   - Therefore, the 240 roots do NOT all have the same distribution over the 256 orders! Roots in different `W(E_7)` orbits relative to `θ` (`±θ` [2 roots], `⟨r, θ⟩ = ±1` [112 roots], `⟨r, θ⟩ = 0` [126 roots]) MUST have different distributions, and in fact even finer orbits under the stabiliser of the 256-element set in `W(E_7)`!
   - Specifically: `±θ` ALWAYS has `|f_ord| = 1` (since `⟨θ, b_ord⟩ = ∑ ⟨θ, W_ord^{-t} θ⟩` — wait: `θ` is `Q` or `Qbar` in EVERY order because `θ` is fixed by the conjugator `g ∈ W(E_7)`? Wait: `g(b_STD) = b_ord` and `g(θ) = θ`, so `⟨θ, b_ord⟩ = ⟨g^{-1} θ, b_STD⟩ = ⟨θ, b_STD⟩ = ±1`! Wait: check whether `day_vector` sign flips or stays fixed at `f(θ) = ±1`!). That means `±θ` has `kind_ord ∈ {Q, Qbar}` in **ALL 256 orders** (`|f_ord| = 1` in all 256)!
   - By contrast, the 126 roots orthogonal to `θ` (the `E_7` roots) and the 112 roots with `⟨r, θ⟩ = ±1` will spread across multiple `(kind_ord, f_ord, r_ord)` values!
3. **Is a generation a class of orders rather than a place?**
   - In `TL`, every root's place/generation is relative to `χ_ord`, which shifts across the 128 fives. We will tabulate the exact `(kind_ord, f_ord)` distributions and their orbits across the 240 roots: if `±θ` is locked to `Q/Qbar` in all 256 orders while other roots visit `e^c, L, d^c, u^c, W, gluon`, then the 256 orders cannot be 3 equal generations of a single multiplet, though we will report the exact orbit sizes (`2`, `126`, `112` or refinements thereof) cleanly.
