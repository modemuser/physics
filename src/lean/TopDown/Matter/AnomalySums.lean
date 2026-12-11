import TopDown.Matter.ComplementCharge

/-!
# The sums that must vanish over one generation (the anomaly sums) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-155
**Shows:**
- `sixteen_sums`: over the sixteen, the sum of `Q`, of `Q³`; of `Y` (the sum against gravity), of `Y³`; of `T₃`, `T₃³`, `T₃²Y`, `T₃Y²`; and, for each of the diagonal colour weights `H3`, `H8`: the sum of `H`, `H·Y²`, `H·T₃²`...
- `doublets_even`: the number of kinds with `T₃ = +1/2` is 4 (an even number of doublets).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.AnomalySums

open Finset TopDown.Matter.ComplementCharge

/-- Scaled charges: `3Q`, `6Y`, `2 T₃`, and two colour weights, on the five slots. -/
def Q3 : Fin 5 → ℤ := ![-1, -1, -1, 3, 0]
def Y6 : Fin 5 → ℤ := ![-2, -2, -2, 3, 3]
def T2 : Fin 5 → ℤ := ![0, 0, 0, 1, -1]
def H3 : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
def H8 : Fin 5 → ℤ := ![1, 1, -2, 0, 0]

/-- The charge of a kind under a weight `f`: the sum of the weights over the choice. -/
def ch (f : Fin 5 → ℤ) (s : Finset (Fin 5)) : ℤ := ∑ a ∈ s, f a

theorem Q3_is_Q : ∀ a, (Q3 a : ℚ) = 3 * TopDown.Matter.MatterNumbers.Q a := by
  intro a; fin_cases a <;> simp [Q3, TopDown.Matter.MatterNumbers.Q] <;> norm_num
theorem Y6_is_Y : ∀ a, (Y6 a : ℚ) = 6 * TopDown.Matter.MatterNumbers.Y a := by
  intro a; fin_cases a <;> simp [Y6, TopDown.Matter.MatterNumbers.Y] <;> norm_num
theorem T2_is_T3 : ∀ a, (T2 a : ℚ) = 2 * TopDown.Matter.MatterNumbers.T3 a := by
  intro a; fin_cases a <;> simp [T2, TopDown.Matter.MatterNumbers.T3] <;> norm_num
/-- `Q = T₃ + Y` in these units: `2·Q3 = 3·T2 + Y6`. -/
theorem two_Q3 : ∀ a, 2 * Q3 a = 3 * T2 a + Y6 a := by
  intro a; fin_cases a <;> simp [Q3, T2, Y6]
/-- `Q3` is `ComplementCharge`'s weight `w5`. -/
theorem Q3_is_w5 : Q3 = TopDown.Matter.HubCount.w5 := rfl
/-- Colour weights add to nothing over the three alike. -/
theorem H_traceless : ∑ a, H3 a = 0 ∧ ∑ a, H8 a = 0 := by decide

/-- The sixteen kinds' hypercharges in sixths, counted: `−4` three times, `−3` twice, `0` once,
`1` six times, `2` three times, `6` once (the one-hand list in the header). -/
theorem Y6_counts :
    (evens.filter (fun s => ch Y6 s = -4)).card = 3 ∧ (evens.filter (fun s => ch Y6 s = -3)).card = 2 ∧
    (evens.filter (fun s => ch Y6 s = 0)).card = 1 ∧ (evens.filter (fun s => ch Y6 s = 1)).card = 6 ∧
    (evens.filter (fun s => ch Y6 s = 2)).card = 3 ∧ (evens.filter (fun s => ch Y6 s = 6)).card = 1 := by
  decide

/-- Kinds with `T₃ = +1/2`: four, an even number of doublets. -/
theorem doublets_even : (evens.filter (fun s => ch T2 s = 1)).card = 4 := by decide

/-- **The sums over the sixteen.** Charges `Q3`, `Y6`, weak `T2`, colour `H3`, `H8`: every one of
these vanishes. -/
theorem sixteen_sums :
    -- electric charge
    ∑ s ∈ evens, ch Q3 s = 0 ∧ ∑ s ∈ evens, ch Q3 s ^ 3 = 0 ∧
    -- against gravity, and hypercharge cubed
    ∑ s ∈ evens, ch Y6 s = 0 ∧ ∑ s ∈ evens, ch Y6 s ^ 3 = 0 ∧
    -- weak isospin
    ∑ s ∈ evens, ch T2 s = 0 ∧ ∑ s ∈ evens, ch T2 s ^ 3 = 0 ∧
    ∑ s ∈ evens, ch T2 s ^ 2 * ch Y6 s = 0 ∧ ∑ s ∈ evens, ch T2 s * ch Y6 s ^ 2 = 0 ∧
    -- colour, linear and against hypercharge
    ∑ s ∈ evens, ch H3 s = 0 ∧ ∑ s ∈ evens, ch H8 s = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch Y6 s ^ 2 = 0 ∧ ∑ s ∈ evens, ch H8 s * ch Y6 s ^ 2 = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch T2 s ^ 2 = 0 ∧ ∑ s ∈ evens, ch H8 s * ch T2 s ^ 2 = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch T2 s * ch Y6 s = 0 ∧ ∑ s ∈ evens, ch H8 s * ch T2 s * ch Y6 s = 0 ∧
    -- colour squared with hypercharge, all three pairs
    ∑ s ∈ evens, ch H3 s ^ 2 * ch Y6 s = 0 ∧ ∑ s ∈ evens, ch H3 s * ch H8 s * ch Y6 s = 0 ∧
    ∑ s ∈ evens, ch H8 s ^ 2 * ch Y6 s = 0 ∧
    -- colour cubed, all four
    ∑ s ∈ evens, ch H3 s ^ 3 = 0 ∧ ∑ s ∈ evens, ch H3 s ^ 2 * ch H8 s = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch H8 s ^ 2 = 0 ∧ ∑ s ∈ evens, ch H8 s ^ 3 = 0 := by
  decide

/-- **The same sums over the fifteen** (the sixteen less the neutral one `∅`). -/
theorem fifteen_sums :
    ∑ s ∈ evens.erase ∅, ch Q3 s = 0 ∧ ∑ s ∈ evens.erase ∅, ch Q3 s ^ 3 = 0 ∧
    ∑ s ∈ evens.erase ∅, ch Y6 s = 0 ∧ ∑ s ∈ evens.erase ∅, ch Y6 s ^ 3 = 0 ∧
    ∑ s ∈ evens.erase ∅, ch T2 s ^ 2 * ch Y6 s = 0 ∧ ∑ s ∈ evens.erase ∅, ch T2 s * ch Y6 s ^ 2 = 0 ∧
    ∑ s ∈ evens.erase ∅, ch H3 s ^ 2 * ch Y6 s = 0 ∧ ∑ s ∈ evens.erase ∅, ch H3 s * ch H8 s * ch Y6 s = 0 ∧
    ∑ s ∈ evens.erase ∅, ch H8 s ^ 2 * ch Y6 s = 0 ∧
    ∑ s ∈ evens.erase ∅, ch H3 s ^ 3 = 0 ∧ ∑ s ∈ evens.erase ∅, ch H8 s ^ 3 = 0 := by
  decide

/-- **The neutral kind adds nothing to any such sum**: every weight is zero on `∅`, so any
product of charges of at least one factor is zero. This is why the fifteen still cancel. -/
theorem neutral_adds_nothing (f g h : Fin 5 → ℤ) :
    ch f ∅ = 0 ∧ ch f ∅ * ch g ∅ = 0 ∧ ch f ∅ * ch g ∅ * ch h ∅ = 0 := by
  simp [ch]

/-- **The five alone** (every single χ, not the choices): the charge and the hypercharge add to
nothing, but the cubes and the mixed colour and weak sums do not. -/
theorem five_alone :
    ∑ a, Q3 a = 0 ∧ ∑ a, Y6 a = 0 ∧
    ∑ a, Q3 a ^ 3 = 24 ∧ ∑ a, Y6 a ^ 3 = 30 ∧ ∑ a, T2 a ^ 2 * Y6 a = 6 ∧
    ∑ a, H3 a ^ 2 * Y6 a = -4 := by
  decide

end TopDown.Matter.AnomalySums
