# F10: The Frame of a χ (Machine side, E8 only)

- **Searched first:** `registry.py find "E7 order four"`; `seen.py "perpendicular"`; `L2_TheLatchTurnsInFour/out.txt`; `F9_TurnsAboutAChi/out.txt`.
- **Tested:** Comparison between:
  (a) `L2` Latch frame (`(A+x, A+y, A-x, A-y)` from `E2`, `0` choices, invariant across all `256` Coxeter orders);
  (b) Conjugated `F9` turns `g = (h k) g₀ (h k)⁻¹ ∈ Stab(χ)` (`g₀ = W7_8^3` and `g₁ ∈ E7_class_7` with `(4,0,2)`), counting: (i) all `2^7 = 128` acyclic reflection orders of `E7 ∪ {θ₇}` giving distinct `g₀ = W7_8^3`, (ii) distinct conjugated frames `(daySum_{g^j W g⁻ʲ}(χ))_{j=0..3}` per `χ` as `k ∈ W(E7)` varies, and (iii) frames over all `240` `χ` for a fixed choice of `h` and `g₀`.
- **Predictions (before running):**
  1. `E7 ∪ {θ₇}` has `8` nodes forming a tree (`7` edges: `θ₇` attaches only to `α₀`), giving `2^7 = 128` acyclic orientations; these yield multiple distinct elements `g = W7_8^3` (at most `128`).
  2. When feeding `χ` itself (`g χ = χ`), `daySum_{W_k}(χ) = f(χ) ⟨g^k dayVec, θ⟩` depends strongly on the choice of conjugator `k ∈ W(E7)` (`|W(E7)| = 2,903,040`), producing many distinct `4`-tuples per `χ` whenever `f(χ) ≠ 0`, and collapsing to `(0,0,0,0)` for the `12` roots with `f(χ) = 0`.
  3. Thus `F9` requires choosing both an orientation of `E7 ∪ {θ₇}` (or order-4 class in `W(E7)`) AND a coset representative `h ∈ W(E8)` per `χ`, whereas the Latch requires `0` choices (`91` distinct frames, rank `3`).
- **Results:**
  - P1 confirmed (`out.txt`): `E7 ∪ {θ₇}` is an 8-node tree (`7` edges) with `128` acyclic orientations; all `128` give order-12 `W7_8` (`128` distinct) and `96` distinct order-4 cubes `W7_8^3`.
  - P2 confirmed (adjusted count: `28` roots have `f(χ) = 0`, not `12`!): across `41` sampled conjugators `k ∈ W(E7)`, only `30` roots (`28` with `f=0` giving `(0,0,0,0)`, plus `±θ` giving `(±1,±1,±1,±1)`) are independent of `k`; the other `210` roots produce `30..41` distinct 4-tuples.
  - P3 confirmed: fixed-`h` gives `207` distinct 4-tuples of rank `4` (when feeding `χ` itself to `g^j W g⁻ʲ` with `θ` fixed), and single-`g₀` over `240` roots gives `117` of rank `4`, whereas Latch has `0` choices and `91` distinct frames of rank `3`.
- **Slips & limits:** Note `f(χ) = 0` holds for `28` roots (`±γ` or? Actually `28` roots perpendicular to `dayVec`), plus `±θ` (`2` roots where `g` fixes `θ`) = `30` invariant roots. `q_j` evaluated on `χ` with fixed `θ` obeys `f(χ) * ⟨g^j dayVec, θ⟩`.
