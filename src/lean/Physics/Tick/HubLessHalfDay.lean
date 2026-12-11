import Mathlib
import Physics.Tick.HubLessTurn
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.ChargeAbove

/-!
# The half day of the hub-less turn

**Records:** CRY-1034
**Shows:**
- `H15_eq_sAlpha2`: `H15 = reflSimple 1`, `H ^ 15 = reflSimple 1`, `H15 * H15 = 1`, `H15 ≠ 1`, and `H *ᵥ alpha 1 = -alpha 1`.
- `alpha2_odd_iff_old_weak_doublet`: for every root `r ∈ rl`, `⟨r, α_2⟩` is odd iff `⟨r, α_2⟩ = 1 ∨ ⟨r, α_2⟩ = -1` (the `112` old weak-doublet roots, without using `f = ⟨r, b⟩`).
- `alpha2_partition_counts`: `rl` (`240` roots) partitions into `126` roots with `⟨r, α_2⟩ = 0`, `2` roots with `⟨r, α_2⟩ = ±2` (namely `±α_2`), and `112` odd roots (`126 + 2 + 112 = 240`).
- `alpha2_z2_grading_all`, `alpha2_z2_grading_roots`: `ℤ₂` grading under `⟨·, α_2⟩` parity for all `a, c : Fin 8 → ℤ` and hence all `240 × 240` pairs `(a, c)` in `rl` with `a + c ∈ rl`.
- `alpha2_doublet_swap`: the `112` odd roots form `56` opposite pairs `(r, -r)`, split `56 + 56` at `⟨r, α_2⟩ = ±1`, and are swapped between `+1` and `-1` by `H15 = s_{α_2}`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `HubLessTurn.H`, and the Reading B identification of node `2` (`alpha 1`, index `1`) as the weak root (`2 T_3 = ⟨r, α_2⟩`, `ChargeAbove`).
- Outward orientation of `H` only; conjugacy `g W g⁻¹ = H` (proved in `Hub Less Conjugate To Tick`).
- Particle-name assignment of the `112` odd roots in Reading A (`γ`) vs Reading B (`α_2`) (computed in `run 1838` and `C1`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HubLessHalfDay

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.HubLessTurn

/-- Oddness under Reading B's weak root `α_2 = alpha 1`: `⟨v, α_2⟩` is odd. -/
def isAlpha2Odd (v : Fin 8 → ℤ) : Prop := pair v (alpha 1) % 2 ≠ 0

/-- Old weak doublet in Reading B (`2 T_3 = ⟨r, α_2⟩ = ±1`). -/
def isOldWeakDoublet (v : Fin 8 → ℤ) : Prop :=
  pair v (alpha 1) = 1 ∨ pair v (alpha 1) = -1

instance (v : Fin 8 → ℤ) : Decidable (isAlpha2Odd v) := by
  unfold isAlpha2Odd; infer_instance

instance (v : Fin 8 → ℤ) : Decidable (isOldWeakDoublet v) := by
  unfold isOldWeakDoublet; infer_instance

def alpha2OddRoots : List (Fin 8 → ℤ) := rl.filter fun r => decide (isAlpha2Odd r)
def alpha2ZeroRoots : List (Fin 8 → ℤ) := rl.filter fun r => decide (pair r (alpha 1) = 0)
def alpha2A1Roots : List (Fin 8 → ℤ) :=
  rl.filter fun r => decide (pair r (alpha 1) = 2 ∨ pair r (alpha 1) = -2)

theorem H15_eq_sAlpha2 :
    H15 = reflSimple 1 ∧
    H ^ 15 = reflSimple 1 ∧
    H15 * H15 = 1 ∧
    H15 ≠ 1 ∧
    H *ᵥ alpha 1 = -alpha 1 := by
  have h15 : H15 = reflSimple 1 := by decide +kernel
  refine ⟨h15, H_pow_15.trans h15, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem alpha2_odd_iff_old_weak_doublet :
    ∀ r ∈ rl, isAlpha2Odd r ↔ isOldWeakDoublet r := by
  have hall : (rl.all fun r => decide (isAlpha2Odd r ↔ isOldWeakDoublet r)) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

theorem alpha2_partition_counts :
    rl.length = 240 ∧
    alpha2OddRoots.length = 112 ∧
    alpha2ZeroRoots.length = 126 ∧
    alpha2A1Roots.length = 2 ∧
    (126 + 2 + 112 = 240) ∧
    (∀ r ∈ alpha2A1Roots, r = alpha 1 ∨ r = -alpha 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, ?_⟩
  have ha : (alpha2A1Roots.all fun r => decide (r = alpha 1 ∨ r = -alpha 1)) = true := by
    decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp ha r hr)

private lemma pair_add_alpha2 (a c : Fin 8 → ℤ) :
    pair (a + c) (alpha 1) = pair a (alpha 1) + pair c (alpha 1) := by
  simp only [pair, add_dotProduct]

theorem alpha2_z2_grading_all (a c : Fin 8 → ℤ) :
    (isAlpha2Odd a → isAlpha2Odd c → ¬ isAlpha2Odd (a + c)) ∧
    (isAlpha2Odd a → ¬ isAlpha2Odd c → isAlpha2Odd (a + c)) ∧
    (¬ isAlpha2Odd a → ¬ isAlpha2Odd c → ¬ isAlpha2Odd (a + c)) := by
  have h := pair_add_alpha2 a c
  unfold isAlpha2Odd
  omega

theorem alpha2_z2_grading_roots (a : Fin 8 → ℤ) (_ha : a ∈ rl)
    (c : Fin 8 → ℤ) (_hc : c ∈ rl) (_hsum : a + c ∈ rl) :
    (isAlpha2Odd a → isAlpha2Odd c → ¬ isAlpha2Odd (a + c)) ∧
    (isAlpha2Odd a → ¬ isAlpha2Odd c → isAlpha2Odd (a + c)) ∧
    (¬ isAlpha2Odd a → ¬ isAlpha2Odd c → ¬ isAlpha2Odd (a + c)) :=
  alpha2_z2_grading_all a c

theorem alpha2_doublet_swap :
    (alpha2OddRoots.filter fun r => decide (pair r (alpha 1) = 1)).length = 56 ∧
    (alpha2OddRoots.filter fun r => decide (pair r (alpha 1) = -1)).length = 56 ∧
    (∀ r ∈ alpha2OddRoots, -r ∈ alpha2OddRoots) ∧
    (∀ r ∈ alpha2OddRoots, H15 *ᵥ r ∈ alpha2OddRoots ∧ pair (H15 *ᵥ r) (alpha 1) = -pair r (alpha 1)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have hall : (alpha2OddRoots.all fun r => decide (-r ∈ alpha2OddRoots)) = true := by
      decide +kernel
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  · have hall : (alpha2OddRoots.all fun r =>
        decide (H15 *ᵥ r ∈ alpha2OddRoots ∧ pair (H15 *ᵥ r) (alpha 1) = -pair r (alpha 1))) = true := by
      decide +kernel
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

#print axioms H15_eq_sAlpha2
#print axioms alpha2_odd_iff_old_weak_doublet
#print axioms alpha2_partition_counts
#print axioms alpha2_z2_grading_all
#print axioms alpha2_z2_grading_roots
#print axioms alpha2_doublet_swap

end Physics.Tick.HubLessHalfDay
