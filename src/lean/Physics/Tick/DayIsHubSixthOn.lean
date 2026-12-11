import Physics.Stack.Turn
import Physics.Tick.DayIsHub
import Mathlib

/-!
# The day's shift lies on the round of the hub's direction under the roof's turn

**Records:** CRY-242
**Shows:**
- Shown (all proofs; finite checks by `decide +kernel`, sizes: 8 x 8 whole-number matrices applied to one vector, and the matrix powers 5, 10, 15, 20, 30).**
- `hub_round`: the hub's direction `h = hVec` under `Mt` (the roof's turn of order 30, `Turn.order_thirty`): `Mt^5 h = -beta`, `Mt^10 h = (-3,-6,-8,-15,-14,-12,-9,-5)`, `Mt^15 h = -h`, `Mt^20 h = beta`, `Mt^30 h = h`, where `beta = Turn.beta` is the vector thirty nine-turns shift by (`Turn.thirty_is_shift`: the frame.
- `three_add_to_nought`: the three vectors `h`, `Mt^10 h` and `Mt^20 h = beta` add to nought, and they pair to -15 with one another and to 30 with themselves (`hub_pairs`): three vectors of equal length 120 degrees apart (cosine -15/30 = -1/2).
- `thirty_is_ten_on`: for EVERY whole vector `alpha` (not only roots), `pair alpha beta = hubLevel (Mt^10 alpha)`; so thirty nine-turns move the frame count of `ofPair alpha n` by the hub's level of `alpha` AFTER TEN TICKS OF THE ROOF'S TURN (a third of a round).
- `same_beta`: this `beta` is the one of `DayIsHub.word_d70` (`word d70 hVec = beta`), so the old theorem stands as it is and this one is a second, shorter statement of the same vector.
**Does not show:**
- E8 and the model's order of nodes; the hub is node 4 and `hVec` its direction (as in `DayIsHub`); the roof's turn `Turn.Mt` (the product of the eight node mirrors in the order 1, ..., 8: a Coxeter element, put in as a name); the nine-turn (the same, then the closing mirror) and our picture that thirty of them are "a.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.DayIsHubSixthOn

open Physics.E8.Storeys Matrix Physics.E8.Roof Physics.Stack.Nine

/-! ## 1. The hub's direction under the roof's turn -/

/-- Five ticks of the roof's turn carry the hub's direction to the OPPOSITE of the day's shift. -/
theorem Mt5_h : Physics.Stack.Turn.Mt ^ 5 *ᵥ DayIsHub.hVec = -Physics.Stack.Turn.beta := by decide +kernel

theorem Mt10_h : Physics.Stack.Turn.Mt ^ 10 *ᵥ DayIsHub.hVec = ![-3, -6, -8, -15, -14, -12, -9, -5] := by
  decide +kernel

theorem Mt15_h : Physics.Stack.Turn.Mt ^ 15 *ᵥ DayIsHub.hVec = -DayIsHub.hVec := by decide +kernel

/-- Twenty ticks carry the hub's direction to the day's shift itself. -/
theorem Mt20_h : Physics.Stack.Turn.Mt ^ 20 *ᵥ DayIsHub.hVec = Physics.Stack.Turn.beta := by decide +kernel

theorem Mt30_h : Physics.Stack.Turn.Mt ^ 30 *ᵥ DayIsHub.hVec = DayIsHub.hVec := by decide +kernel

/-- **The hub's round.** (1) in one statement. -/
theorem hub_round :
    Physics.Stack.Turn.Mt ^ 5 *ᵥ DayIsHub.hVec = -Physics.Stack.Turn.beta ∧
    Physics.Stack.Turn.Mt ^ 10 *ᵥ DayIsHub.hVec = ![-3, -6, -8, -15, -14, -12, -9, -5] ∧
    Physics.Stack.Turn.Mt ^ 15 *ᵥ DayIsHub.hVec = -DayIsHub.hVec ∧
    Physics.Stack.Turn.Mt ^ 20 *ᵥ DayIsHub.hVec = Physics.Stack.Turn.beta ∧
    Physics.Stack.Turn.Mt ^ 30 *ᵥ DayIsHub.hVec = DayIsHub.hVec :=
  ⟨Mt5_h, Mt10_h, Mt15_h, Mt20_h, Mt30_h⟩

/-- **Three vectors add to nought:** the hub's direction, its image after ten ticks, and its image
after twenty ticks, which is the day's shift. -/
theorem three_add_to_nought :
    DayIsHub.hVec + Physics.Stack.Turn.Mt ^ 10 *ᵥ DayIsHub.hVec + Physics.Stack.Turn.Mt ^ 20 *ᵥ DayIsHub.hVec = 0 := by
  decide +kernel

/-- The same with the day's shift written as `beta`. -/
theorem three_add_to_nought' :
    DayIsHub.hVec + ![-3, -6, -8, -15, -14, -12, -9, -5] + Physics.Stack.Turn.beta = 0 := by
  decide +kernel

/-- They pair to 30 with themselves and to -15 with each other: equal length, cosine -1/2. -/
theorem hub_pairs :
    pair DayIsHub.hVec DayIsHub.hVec = 30 ∧
    pair (Physics.Stack.Turn.Mt ^ 10 *ᵥ DayIsHub.hVec) (Physics.Stack.Turn.Mt ^ 10 *ᵥ DayIsHub.hVec) = 30 ∧
    pair Physics.Stack.Turn.beta Physics.Stack.Turn.beta = 30 ∧
    pair DayIsHub.hVec (Physics.Stack.Turn.Mt ^ 10 *ᵥ DayIsHub.hVec) = -15 ∧
    pair DayIsHub.hVec Physics.Stack.Turn.beta = -15 ∧
    pair (Physics.Stack.Turn.Mt ^ 10 *ᵥ DayIsHub.hVec) Physics.Stack.Turn.beta = -15 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- This `beta` is the one the word of 70 mirrors of `DayIsHub` produces from `hVec`. -/
theorem same_beta : word DayIsHub.d70 DayIsHub.hVec = Physics.Stack.Turn.Mt ^ 20 *ᵥ DayIsHub.hVec := by
  rw [Mt20_h]; exact DayIsHub.word_d70

/-! ## 2. The turn keeps the pairing, so the day is the hub level ten ticks on -/

theorem turn_pair (u v : Fin 8 → ℤ) : pair (Physics.Stack.Turn.turn u) (Physics.Stack.Turn.turn v) = pair u v := by
  unfold Physics.Stack.Turn.turn
  simp only [pair_refl]

/-- The matrix of the roof's turn keeps the pairing of E8, for every two vectors. -/
theorem mt_pair (u v : Fin 8 → ℤ) : pair (Physics.Stack.Turn.Mt *ᵥ u) (Physics.Stack.Turn.Mt *ᵥ v) = pair u v := by
  rw [← Physics.Stack.Turn.turn_eq_mulVec, ← Physics.Stack.Turn.turn_eq_mulVec]
  exact turn_pair u v

theorem mt_pow_pair (k : ℕ) (u v : Fin 8 → ℤ) :
    pair (Physics.Stack.Turn.Mt ^ k *ᵥ u) (Physics.Stack.Turn.Mt ^ k *ᵥ v) = pair u v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mt_pair, ih]

/-- **The day is the hub's level ten ticks on.** For every whole vector `alpha`:
`pair alpha beta = hubLevel (Mt^10 alpha)`. -/
theorem thirty_is_ten_on (α : Fin 8 → ℤ) :
    pair α Physics.Stack.Turn.beta = HubArms.hubLevel (Physics.Stack.Turn.Mt ^ 10 *ᵥ α) := by
  have e1 : Physics.Stack.Turn.Mt ^ 20 *ᵥ (Physics.Stack.Turn.Mt ^ 10 *ᵥ α) = α := by
    rw [Matrix.mulVec_mulVec, ← pow_add, show 20 + 10 = 30 by norm_num, Physics.Stack.Turn.Mt_pow.2.2.2.2.2.2,
      Matrix.one_mulVec]
  have key := mt_pow_pair 20 (Physics.Stack.Turn.Mt ^ 10 *ᵥ α) DayIsHub.hVec
  rw [e1, Mt20_h] at key
  rw [key, DayIsHub.hubLevel_eq_pair]

/-- With the sign and five ticks back: `pair alpha beta = - hubLevel (Mt^25 alpha)`. -/
theorem thirty_is_five_back (α : Fin 8 → ℤ) :
    pair α Physics.Stack.Turn.beta = -HubArms.hubLevel (Physics.Stack.Turn.Mt ^ 25 *ᵥ α) := by
  have e1 : Physics.Stack.Turn.Mt ^ 5 *ᵥ (Physics.Stack.Turn.Mt ^ 25 *ᵥ α) = α := by
    rw [Matrix.mulVec_mulVec, ← pow_add, show 5 + 25 = 30 by norm_num, Physics.Stack.Turn.Mt_pow.2.2.2.2.2.2,
      Matrix.one_mulVec]
  have n1 : pair α (-Physics.Stack.Turn.beta) = -pair α Physics.Stack.Turn.beta := by
    simp [pair, Matrix.mulVec_neg, dotProduct_neg]
  have key := mt_pow_pair 5 (Physics.Stack.Turn.Mt ^ 25 *ᵥ α) DayIsHub.hVec
  rw [e1, Mt5_h, n1, ← DayIsHub.hubLevel_eq_pair] at key
  linarith

/-- **What a day does to a frame count**: for every `alpha` and `n`, thirty nine-turns keep the
E8 part and send the frame count to `n + hubLevel (Mt^10 alpha)`. -/
theorem day_moves_by_ten_on (α : Fin 8 → ℤ) (n : ℤ) :
    wOf (Physics.Stack.Turn.step9^[30] (ofPair α n)) = α ∧
      frameOf (Physics.Stack.Turn.step9^[30] (ofPair α n)) = n + HubArms.hubLevel (Physics.Stack.Turn.Mt ^ 10 *ᵥ α) := by
  rw [← thirty_is_ten_on]
  exact Physics.Stack.Turn.thirty_on_root α n

end Physics.Tick.DayIsHubSixthOn
