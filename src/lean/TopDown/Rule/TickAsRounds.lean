import Mathlib

/-!
# The tick at a place as rounds of meetings of two (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-056
**Shows:**
- Formalises top-down statements including bounce_is_round_not_round, rounds_commute, scatter is rounds step rounds, step is the mirror, step plus step.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.TickAsRounds

open Matrix

/-- A link of the eight: three signs. `false` is plus, `true` is minus. -/
abbrev Link := Bool × Bool × Bool

/-- Plus one unless both are minus. -/
def sgn (a b : Bool) : ℤ := if a && b then -1 else 1

/-- The round for the first sign: links that differ in the first sign only meet; sum and
difference. -/
def round1 : Matrix Link Link ℤ := fun s t => if s.2 = t.2 then sgn s.1 t.1 else 0

/-- The round for the second sign. -/
def round2 : Matrix Link Link ℤ :=
  fun s t => if s.1 = t.1 ∧ s.2.2 = t.2.2 then sgn s.2.1 t.2.1 else 0

/-- The round for the third sign. -/
def round3 : Matrix Link Link ℤ :=
  fun s t => if s.1 = t.1 ∧ s.2.1 = t.2.1 then sgn s.2.2 t.2.2 else 0

/-- The NOR of the three signs as a sign: plus where all three are plus, minus elsewhere. -/
def norSign : Link → ℤ := fun s => if s = (false, false, false) then 1 else -1

/-- The NAND of the three signs as a sign: minus where all three are minus, plus elsewhere. -/
def nandSign : Link → ℤ := fun s => if s = (true, true, true) then -1 else 1

/-- Eight times the scattering rule at a place of eight links: `2·(sum) − 8·(own)`. -/
def scatter8 : Matrix Link Link ℤ := fun s t => 2 - if s = t then 8 else 0

/-- The sign of a link: the product of its three signs. -/
def par (s : Link) : ℤ := (if s.1 then -1 else 1) * (if s.2.1 then -1 else 1) * (if s.2.2 then -1 else 1)

/-- The mirror rule: keep the own amount, take away a quarter of the sum counted with signs. -/
def mirror8 : Matrix Link Link ℤ := fun s t => (if s = t then 8 else 0) - 2 * par s * par t

/-- **Two links: the rule is the bounce**, and twice the bounce is round, NOT, round. -/
theorem bounce_is_round_not_round :
    (2 : ℤ) • !![(0 : ℤ), 1; 1, 0] = !![1, 1; 1, -1] * !![1, 0; 0, -1] * !![1, 1; 1, -1] ∧
      ∀ i j : Fin 2, (!![(0 : ℤ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j =
        1 - if i = j then 1 else 0 := by
  constructor
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

/-- **The three rounds can be taken in any order.** -/
theorem rounds_commute :
    round1 * round2 = round2 * round1 ∧ round1 * round3 = round3 * round1 ∧
      round2 * round3 = round3 * round2 := by
  decide

/-- **Eight links: the scattering rule is rounds, a NOR, rounds.** -/
theorem scatter_is_rounds_nor_rounds :
    (round1 * round2 * round3) * diagonal norSign * (round1 * round2 * round3) = scatter8 := by
  decide

/-- **With a NAND in place of the NOR it is the mirror rule.** -/
theorem nand_is_the_mirror :
    (round1 * round2 * round3) * diagonal nandSign * (round1 * round2 * round3) = mirror8 := by
  decide

/-- **The two together.** -/
theorem nor_plus_nand (s t : Link) : scatter8 s t + mirror8 s t = 2 - 2 * par s * par t := by
  simp only [scatter8, mirror8]
  ring

end TopDown.Rule.TickAsRounds
