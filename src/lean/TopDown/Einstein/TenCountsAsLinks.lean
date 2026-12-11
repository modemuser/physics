import Mathlib

/-!
# Five cells: the ten counts as ten links (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-026
**Shows:**
- Formalises top-down statements including squash_gram, cosines, time_links, time_links_mean, links_four, links_five.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.TenCountsAsLinks

open Matrix

/-- A direction squashed along the unit direction `b` by the factor `c`. -/
def squash (c : ℝ) (b v : Fin 3 → ℝ) : Fin 3 → ℝ := v - ((1 - c) * (v ⬝ᵥ b)) • b

/-- The body's table is a table of products of three squashed directions. -/
theorem squash_gram (u v b : Fin 3 → ℝ) (hb : b ⬝ᵥ b = 1) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    squash c b u ⬝ᵥ squash c b v = u ⬝ᵥ v - s ^ 2 * (u ⬝ᵥ b) * (v ⬝ᵥ b) := by
  unfold squash
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hb]
  rw [dotProduct_comm b v]
  linear_combination (u ⬝ᵥ b) * (v ⬝ᵥ b) * h

/-- The law of cosines: a product of two arrows from their lengths and the link between their tips. -/
theorem cosines (u v : Fin 3 → ℝ) :
    2 * (u ⬝ᵥ v) = u ⬝ᵥ u + v ⬝ᵥ v - (u - v) ⬝ᵥ (u - v) := by
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm v u]; ring

/-- The two links to the neighbours a tick later, with an offset `F` of the step count per cell: their
squared lengths differ by `4 N² F`. `g` is the squared length of the link in space. -/
theorem time_links (N F g : ℝ) :
    (-N ^ 2 * (1 - F) ^ 2 + g) - (-N ^ 2 * (1 + F) ^ 2 + g) = 4 * N ^ 2 * F := by ring

/-- Their mean is the clock's link plus the link in space, up to the square of the offset. -/
theorem time_links_mean (N F g : ℝ) :
    ((-N ^ 2 * (1 - F) ^ 2 + g) + (-N ^ 2 * (1 + F) ^ 2 + g)) / 2 = -N ^ 2 + g - N ^ 2 * F ^ 2 := by ring

/-- Four cells have six links. -/
theorem links_four : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))).card = 6 := by
  simp [Finset.card_powersetCard]; decide

/-- Five cells have ten links. -/
theorem links_five : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 5))).card = 10 := by
  simp [Finset.card_powersetCard]; decide

end TopDown.Einstein.TenCountsAsLinks
