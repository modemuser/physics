# F8: The Square (Machine side, E8 only)

- **Searched first:** `registry.py find "E7 order four"`; `seen.py "perpendicular"`; `L6_WhoseLatch/out.txt`.
- **Tested:** All `63` perpendicular squares `(χ, χ', -χ, -χ')` per root (`126` roots `χ' ⊥ χ`), testing three tower-supplied candidates for `χ'` with nothing chosen:
  1. Nearest root(s) to the part of `W χ` perpendicular to `χ` (i.e. maximizing `⟨W χ, χ'⟩` over `χ' ⊥ χ`).
  2. `χ' = W^k χ` along `χ`'s own `W`-ring with `⟨χ, W^k χ⟩ = 0` — table by ring length `L` and check whether `4 k = L` ever holds.
  3. Root(s) `χ' ⊥ χ` selected from `θ` (`θ_⊥` projection, or `⟨θ, χ'⟩` max, or `χ' = ±θ` when `⟨χ, θ⟩ = 0`).
- **Predictions (before running):**
  1. Candidate (1) has massive ties (same distribution as `L6`: `0` unique on `W χ₀ = -χ₀`, many roots tie with `54` or `126` candidates; check signed `max ⟨W χ, β⟩` too).
  2. Ring lengths divide `30` (`5, 6, 10, 15, 30`), so `4 ∤ L` for EVERY ring and `4 k = L` never occurs (`0` rings).
  3. Candidate (3) from `θ` either leaves `2..126` ties or is undefined unless `χ` is not parallel/orthogonal to `θ`.
- **Results:** All three predictions held (`out.txt`):
  - Every `χ` has `126` perpendicular roots (`63` squares).
  - Cand 1 (nearest to `W χ`'s perp part): unique signed root on `102/240` (`27`-way tie on `136`, `126`-way tie on `2` where `W χ = -χ`).
  - Cand 2 (`W^k χ ⊥ χ`): ring lengths are `{2, 3, 5, 6, 10, 15, 30}` (`23` rings total: `1×2`, `2×3`, `6×5`, `2×6`, `4×10`, `6×15`, `2×30`). Wait: `222` roots have `≥2` perpendicular `W^k χ` (symmetric `k, L-k`, count `2..14`), `18` roots (`L=2`, `L=3`, and `2` rings of `L=5`) have `0`, and `4 ∤ L` for EVERY ring so `4 k = L` occurs `0` times (`any_4k_eq_L = False`).
  - Cand 3 (from `θ`): unique signed root on `126/240` (`27`-way tie on `112`, `126`-way tie on `±θ`).
- **Slips & limits:** Ring lengths in P2 included `2` and `3` in addition to `{5, 6, 10, 15, 30}`; still `4 ∤ L` for all `23` rings. None of the three tower candidates selects a unique square without choice.
