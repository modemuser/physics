import Mathlib
import Physics.Counts.TheHalfOfTheTickOnTheHinge
import Physics.Thermo.CrowdTemperatureOnTheHinge

/-!
# Crowd temperature of the 23 `W`-rings (`J6 CrowdTemperatureOfTheRings`)

**Records:** CRY-1439
**Shows:**
- Proves the main results (seeds23_complete_partition, crowd_temperature_of_all_23_rings) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Thermo.CrowdTemperatureOfTheRings

open Real
open Physics.Counts.EmptyTicksOfARing (Vec8 seeds23 ringOf emptyCountFast)
open Physics.Counts.ThreeCoordinates (Hinge)
open Physics.Counts.TheHalfOfTheTickOnTheHinge
  (ringPlainHinge wholeFramePlainHinge wholeFrameMeanSqHinge)
open Physics.Thermo.CrowdTemperatureOnTheHinge
  (invTc Tc invTc_eq_log_N invTc_eq_neg_two_phi invTc_pos_iff_cold invTc_zero_iff_equator
   invTc_neg_iff_hot
   wholeFrameMeanSq_equator_invTc wholeFramePlain_cold_invTc
   isColdRing isEquatorRing isHotRing seeds23_plain_temp_counts interior_ring_cold_iff)

/-- Predicate identifying the single saturated limit ring (`L = 2`, `emptyCount = 0`, `α = 0`). -/
def isLimitRing (p : Vec8 × ℕ) : Bool :=
  decide (emptyCountFast (ringOf p) = 0)

theorem seeds23_complete_partition :
    seeds23.length = 23 ∧
    (seeds23.filter isLimitRing).length = 1 ∧
    seeds23.head!.2 = 2 ∧
    isLimitRing seeds23.head! = true ∧
    (seeds23.tail.filter isColdRing).length = 12 ∧
    (seeds23.tail.filter isEquatorRing).length = 6 ∧
    (seeds23.tail.filter isHotRing).length = 4 ∧
    (seeds23.tail.all fun p => isColdRing p || isEquatorRing p || isHotRing p) = true ∧
    (seeds23.tail.all fun p => !(isLimitRing p)) = true := by
  refine ⟨seeds23_plain_temp_counts.1, by decide +kernel, by decide, by decide,
    seeds23_plain_temp_counts.2.2.1, seeds23_plain_temp_counts.2.2.2.1,
    seeds23_plain_temp_counts.2.2.2.2, by decide +kernel, by decide +kernel⟩

/-- **J6 Unified Theorem:** across all `23` `W`-rings (`seeds23`), `(12, 6, 4, 1)` counts hold;
Ring `0` hits the saturated limit `α = 0`; every interior ring `p ∈ seeds23.tail` satisfies
`invTc (ringPlainHinge p hp) = log N = -2 phi` and lies strictly in one of the cold (`0 < invTc`),
equator (`invTc = 0`), or hot (`invTc < 0`) regimes matching `isColdRing`, `isEquatorRing`, `isHotRing`.
Also includes both whole-frame points (`19/40` cold, `1/2` equator). -/
theorem crowd_temperature_of_all_23_rings :
    (seeds23.length = 23 ∧
     (seeds23.filter isLimitRing).length = 1 ∧
     (seeds23.tail.filter isColdRing).length = 12 ∧
     (seeds23.tail.filter isEquatorRing).length = 6 ∧
     (seeds23.tail.filter isHotRing).length = 4) ∧
    (∀ p : Vec8 × ℕ, p ∈ seeds23 →
      p = seeds23.head! ∨ ∃ hp : p ∈ seeds23.tail,
        let h := ringPlainHinge p hp
        invTc h = Real.log h.N ∧
        invTc h = -2 * h.phi ∧
        (isColdRing p = true ↔ 0 < invTc h) ∧
        (isEquatorRing p = true ↔ invTc h = 0) ∧
        (isHotRing p = true ↔ invTc h < 0) ∧
        (isColdRing p = true ↔ h.omega < 1 / 2) ∧
        (isEquatorRing p = true ↔ h.omega = 1 / 2) ∧
        (isHotRing p = true ↔ 1 / 2 < h.omega)) ∧
    (0 < invTc wholeFramePlainHinge ∧ invTc wholeFrameMeanSqHinge = 0) := by
  refine ⟨⟨seeds23_plain_temp_counts.1, seeds23_complete_partition.2.1,
    seeds23_plain_temp_counts.2.2.1, seeds23_plain_temp_counts.2.2.2.1,
    seeds23_plain_temp_counts.2.2.2.2⟩, ?_,
    ⟨wholeFramePlain_cold_invTc, wholeFrameMeanSq_equator_invTc⟩⟩
  intro p hp
  have hcons : seeds23 = seeds23.head! :: seeds23.tail := by decide
  rw [hcons, List.mem_cons] at hp
  rcases hp with rfl | hp_tail
  · left; rfl
  · right
    refine ⟨hp_tail, ?_⟩
    have hiff := interior_ring_cold_iff p hp_tail
    exact ⟨invTc_eq_log_N _, invTc_eq_neg_two_phi _,
      hiff.1, hiff.2.1, hiff.2.2,
      hiff.1.trans (invTc_pos_iff_cold _),
      hiff.2.1.trans (invTc_zero_iff_equator _),
      hiff.2.2.trans (invTc_neg_iff_hot _)⟩

end Physics.Thermo.CrowdTemperatureOfTheRings

#print axioms Physics.Thermo.CrowdTemperatureOfTheRings.seeds23_complete_partition
#print axioms Physics.Thermo.CrowdTemperatureOfTheRings.crowd_temperature_of_all_23_rings
