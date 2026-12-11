import Mathlib
import Physics.Counts.ChiOfARing
import Mixed.Counts.TheChiOfTheFirstStoreyIsTheTable
import Physics.Counts.TheHalfOfTheTickOnTheHinge

/-!
# A root pair is not light-like (`J3 ARootPairIsNotLightLike`)

**Records:** CRY-1438
**Shows:**
- Proves the main results (blochSq_eq_one_sub_four_detRaw, blochSq_lt_one_iff_detRaw_pos, blochSq_eq_one_iff_detRaw_zero, interior_root_pair_not_light_like, continuous_chi_null_vs_interior_rings, limit_ring_zero_degenerate) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.ARootPairIsNotLightLike

open Complex Real
open Physics.Counts.EmptyTicksOfARing (Vec8 seeds23 ringOf emptyCountFast gFast)
open Physics.Counts.ChiOfARing
  (dft omegaSeq detRaw detAnalytic ringBit seeds23_chiGap_on_interior)

set_option maxHeartbeats 4000000

/-- Squared Bloch radius `(α - ω)² + 4 ‖c₁‖²` of any periodic `{0, 1}` ring sequence `b`. -/
noncomputable def blochSq {L : ℕ} (b : Fin L → ℝ) : ℝ :=
  (1 - 2 * omegaSeq b) ^ 2 + 4 * ‖dft b 1‖ ^ 2

/-- Identity linking the Bloch sphere radius and the `2 × 2` determinant:
`blochSq b = 1 - 4 * detRaw b`. -/
theorem blochSq_eq_one_sub_four_detRaw {L : ℕ} (b : Fin L → ℝ) :
    blochSq b = 1 - 4 * detRaw b := by
  unfold blochSq detRaw
  ring

/-- A `{0, 1}` ring table lies on the light-like sphere (`blochSq = 1`) iff `detRaw = 0`, and
strictly inside the ball (`blochSq < 1`) iff `0 < detRaw`. -/
theorem blochSq_lt_one_iff_detRaw_pos {L : ℕ} (b : Fin L → ℝ) :
    blochSq b < 1 ↔ 0 < detRaw b := by
  rw [blochSq_eq_one_sub_four_detRaw]
  constructor <;> intro h <;> linarith

theorem blochSq_eq_one_iff_detRaw_zero {L : ℕ} (b : Fin L → ℝ) :
    blochSq b = 1 ↔ detRaw b = 0 := by
  rw [blochSq_eq_one_sub_four_detRaw]
  constructor <;> intro h <;> linarith

/-- **J3 Main Theorem (interior `22` `W`-rings):** for every `p ∈ seeds23.tail`, the root pair's
table satisfies `detRaw (ringBit p) ≥ α ω / 2 > 0` and therefore lies strictly inside the Bloch
ball (`blochSq (ringBit p) < 1`, positive radial gap `0 < 1 - √(blochSq (ringBit p))`). No interior
root pair is light-like. -/
theorem interior_root_pair_not_light_like (p : Vec8 × ℕ) (hp : p ∈ seeds23.tail) :
    let ω := omegaSeq (ringBit p)
    let α := 1 - ω
    0 < α * ω / 2 ∧
    α * ω / 2 ≤ detRaw (ringBit p) ∧
    blochSq (ringBit p) ≤ 1 - 2 * α * ω ∧
    blochSq (ringBit p) < 1 ∧
    0 ≤ blochSq (ringBit p) ∧
    Real.sqrt (blochSq (ringBit p)) < 1 ∧
    0 < 1 - Real.sqrt (blochSq (ringBit p)) := by
  have hgap := (seeds23_chiGap_on_interior p hp).1
  have hbl_id := blochSq_eq_one_sub_four_detRaw (ringBit p)
  have hbl_nonneg : 0 ≤ blochSq (ringBit p) := by
    unfold blochSq
    positivity
  have hbl_le : blochSq (ringBit p) ≤ 1 - 2 * (1 - omegaSeq (ringBit p)) * omegaSeq (ringBit p) := by
    linarith [hgap.2]
  have hbl_lt : blochSq (ringBit p) < 1 := by
    linarith [hgap.1, hgap.2]
  have hsqrt_lt : Real.sqrt (blochSq (ringBit p)) < 1 := by
    calc Real.sqrt (blochSq (ringBit p))
        < Real.sqrt 1 := Real.sqrt_lt_sqrt hbl_nonneg hbl_lt
      _ = 1 := Real.sqrt_one
  refine ⟨hgap.1, hgap.2, hbl_le, hbl_lt, hbl_nonneg, hsqrt_lt, by linarith⟩

/-- **Continuous `χ` comparison (`TheChiOfTheFirstStoreyIsTheTable`):** the continuous null table
`(1 + u) / 2, (1 - u) / 2, ±√(1 - u²)/2` satisfies `det = 0`, whereas every interior `W`-ring has
`0 < detRaw (ringBit p)`. -/
theorem continuous_chi_null_vs_interior_rings (u : ℝ) (hu : |u| ≤ 1)
    (p : Vec8 × ℕ) (hp : p ∈ seeds23.tail) :
    ((1 + u) / 2) * ((1 - u) / 2) - (Real.sqrt (1 - u ^ 2) / 2) ^ 2 = 0 ∧
    0 < detRaw (ringBit p) := by
  have h1u : 0 ≤ 1 - u ^ 2 := by
    have hsq : u ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu]
    linarith
  refine ⟨?_, ?_⟩
  · have hs : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u
    calc ((1 + u) / 2) * ((1 - u) / 2) - (Real.sqrt (1 - u ^ 2) / 2) ^ 2
        = (1 - u ^ 2) / 4 - Real.sqrt (1 - u ^ 2) ^ 2 / 4 := by ring
      _ = 0 := by rw [hs]; ring
  · exact lt_of_lt_of_le (seeds23_chiGap_on_interior p hp).1.1 (seeds23_chiGap_on_interior p hp).1.2

/-- **Boundary Ring `0` (`L = 2`):** all roots carry marks (`emptyCount = 0`, `ω = 1`, `α = 0`),
giving the trivial rank-1 saturated boundary point `detRaw = 0`, `blochSq = 1`. -/
theorem limit_ring_zero_degenerate :
    ∀ p, p = seeds23.head! →
      p.2 = 2 ∧ emptyCountFast (ringOf p) = 0 ∧
      omegaSeq (ringBit p) = 1 ∧ detRaw (ringBit p) = 0 ∧ blochSq (ringBit p) = 1 := by
  intro p hp
  subst hp
  have h2 : seeds23.head!.2 = 2 := by decide
  have hemp : emptyCountFast (ringOf seeds23.head!) = 0 := by decide
  have hb01 : ∀ t : Fin seeds23.head!.2,
      (if decide (gFast ((ringOf seeds23.head!).get ⟨t.1, by simp [ringOf, t.isLt]⟩) ≠ 0)
        then (1 : ℝ) else 0) = 1 := by
    intro t
    have hfin : (seeds23.head!.2 : ℕ) = 2 := h2
    fin_cases t <;> simp <;> decide
  have hom : omegaSeq (ringBit seeds23.head!) = 1 := by
    unfold omegaSeq ringBit
    simp_rw [hb01]
    simp [h2]
  have hnorm1_zero : ‖dft (ringBit seeds23.head!) 1‖ ^ 2 = 0 := by
    have hb01_or : ∀ t : Fin seeds23.head!.2,
        ringBit seeds23.head! t = 0 ∨ ringBit seeds23.head! t = 1 := fun t => by
      exact Or.inr (by unfold ringBit; exact hb01 t)
    have hparse := Physics.Counts.ChiOfARing.parseval_zeroOne (L := seeds23.head!.2)
      (by omega) (ringBit seeds23.head!) hb01_or
    rw [hom] at hparse
    have hsum1 : ∑ k ∈ Finset.range (seeds23.head!.2 - 1),
        ‖dft (ringBit seeds23.head!) (k + 1)‖ ^ 2 =
        ‖dft (ringBit seeds23.head!) 1‖ ^ 2 := by
      have hsub : seeds23.head!.2 - 1 = 1 := by omega
      rw [hsub, Finset.sum_range_one]
    linarith
  have hdet : detRaw (ringBit seeds23.head!) = 0 := by
    unfold detRaw; rw [hom, hnorm1_zero]; norm_num
  have hbl : blochSq (ringBit seeds23.head!) = 1 := by
    rw [blochSq_eq_one_iff_detRaw_zero]; exact hdet
  exact ⟨h2, hemp, hom, hdet, hbl⟩

end Mixed.Counts.ARootPairIsNotLightLike

#print axioms Mixed.Counts.ARootPairIsNotLightLike.blochSq_eq_one_sub_four_detRaw
#print axioms Mixed.Counts.ARootPairIsNotLightLike.interior_root_pair_not_light_like
#print axioms Mixed.Counts.ARootPairIsNotLightLike.continuous_chi_null_vs_interior_rings
#print axioms Mixed.Counts.ARootPairIsNotLightLike.limit_ring_zero_degenerate
