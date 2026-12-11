import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ThreeRings

/-!
# A Chi and Its Opposite (`AChiAndItsOpposite`)

**Records:** CRY-1654
**Shows:**
- Proves the main results (sm_joint_240_fast, a_chi_and_its_opposite) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.AChiAndItsOpposite

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 dotV8 bit daySum emptyCount carryCount thetaDualV8 bDualV8 bit_eq_dotV8 bDualV8_eq)
open Physics.Tick.ThreeRings (P1 P2 P3 P5)

private def rlV8 : List V8 := rl.map toV8

private def smJointOkV8 (u : V8) : Bool :=
  let ds := dotV8 u bDualV8
  if Int.natAbs ds != 6 then true
  else
    let pairs := (List.finRange 30).map fun t =>
      let b := dotV8 u (thetaDualV8 t)
      (b, -b)
    let act : ℤ × ℤ := if ds = 6 then (1, -1) else (-1, 1)
    decide (pairs.count (0, 0) = 24) &&
    decide (pairs.count act = 6) &&
    pairs.all (fun p => decide (p = (0, 0) ∨ p = act))

private lemma sm_joint_240_fast :
    rlV8.all smJointOkV8 = true := by
  decide +kernel

/-- **Main theorem (`D5`, `CRY-1562`, `CRY-1573`, `CRY-1565`, fills `B22` partly):**
    1. `bit (-a) t = -bit a t` for all `a : Vec8` and `t : Fin 30`.
    2. `P1 *ᵥ (-a) = -(P1 *ᵥ a)` and similarly for `P2, P3, P5` (every ring shifts by half a turn).
    3. For all `r ∈ rl` with `Int.natAbs (daySum r) = 6` (`10` straight movers, count `= 10`):
       - `(List.finRange 30).map (fun t => (bit r t, bit (-r) t))` has `24` copies of `(0, 0)` (share `4/5`)
         and `6` copies of `(if daySum r = 6 then (1, -1) else (-1, 1))` (share `1/5`),
       - and every tick hits one of those two joint outcomes. -/
theorem a_chi_and_its_opposite :
    (∀ a : Vec8, ∀ t : Fin 30, bit (-a) t = -bit a t) ∧
    (∀ a : Fin 8 → ℚ, P1 *ᵥ (-a) = -(P1 *ᵥ a) ∧ P2 *ᵥ (-a) = -(P2 *ᵥ a) ∧
      P3 *ᵥ (-a) = -(P3 *ᵥ a) ∧ P5 *ᵥ (-a) = -(P5 *ᵥ a)) ∧
    (rl.filter (fun r => decide (Int.natAbs (daySum r) = 6))).length = 10 ∧
    (∀ r ∈ rl, Int.natAbs (daySum r) = 6 →
      let pairs := (List.finRange 30).map (fun t => (bit r t, bit (-r) t))
      let act : ℤ × ℤ := if daySum r = 6 then (1, -1) else (-1, 1)
      pairs.count (0, 0) = 24 ∧
      pairs.count act = 6 ∧
      ((pairs.count (0, 0) : ℚ) / 30 = 4 / 5) ∧
      ((pairs.count act : ℚ) / 30 = 1 / 5) ∧
      ∀ t : Fin 30, (bit r t, bit (-r) t) = (0, 0) ∨ (bit r t, bit (-r) t) = act) := by
  have hbit_neg : ∀ a : Vec8, ∀ t : Fin 30, bit (-a) t = -bit a t := by
    intro a t
    unfold bit pair
    rw [Matrix.mulVec_neg, neg_dotProduct]
  refine ⟨hbit_neg, ?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [Matrix.mulVec_neg]
  · have h10_v8 : (rlV8.filter (fun u => decide (Int.natAbs (dotV8 u bDualV8) = 6))).length = 10 := by
      decide +kernel
    have hfilt : (rlV8.filter (fun u => decide (Int.natAbs (dotV8 u bDualV8) = 6))).length =
        (rl.filter (fun r => decide (Int.natAbs (daySum r) = 6))).length := by
      unfold rlV8
      rw [List.filter_map, List.length_map]
      congr 2
      ext r
      simp [Function.comp_apply, bDualV8_eq]
    exact hfilt.symm.trans h10_v8
  · intro r hr hsm
    have hok := List.all_eq_true.mp sm_joint_240_fast (toV8 r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
    unfold smJointOkV8 at hok
    have hds : dotV8 (toV8 r) bDualV8 = daySum r := bDualV8_eq r
    dsimp only at hok
    rw [hds] at hok
    have hne : (Int.natAbs (daySum r) != 6) = false := by
      simp [hsm]
    rw [hne] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hok
    rcases hok with ⟨⟨hc24, hc6⟩, hall⟩
    have hmap_eq : (List.finRange 30).map (fun t => (bit r t, bit (-r) t)) =
        (List.finRange 30).map (fun t => (dotV8 (toV8 r) (thetaDualV8 t), -dotV8 (toV8 r) (thetaDualV8 t))) := by
      congr 1
      funext t
      simp only [hbit_neg r t, bit_eq_dotV8 r t]
    rw [hmap_eq]
    refine ⟨hc24, hc6, by rw [hc24]; norm_num, by rw [hc6]; norm_num, ?_⟩
    intro t
    have ht_mem : (dotV8 (toV8 r) (thetaDualV8 t), -dotV8 (toV8 r) (thetaDualV8 t)) ∈
        (List.finRange 30).map (fun s => (dotV8 (toV8 r) (thetaDualV8 s), -dotV8 (toV8 r) (thetaDualV8 s))) :=
      List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
    have ht := hall _ ht_mem
    rwa [hbit_neg r t, bit_eq_dotV8 r t]

end Physics.Stack.AChiAndItsOpposite
