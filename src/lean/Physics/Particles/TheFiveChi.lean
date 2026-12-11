import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Masses.TheHiggsTypeRoots

/-!
# The Five χ (`TheFiveChi`)

**Records:** CRY-1676
**Shows:**
- Proves the main results (toV8_chiFive, ofV8_chiFiveV8, E8_mulVec_chiFive, pair_chiFive_eq_dotV8, pair_b_eq_neg_bDay, b_eq_sum_chiFive, bDay_eq_neg_sum_chiFive, chiFive_mutual_prod) on the module's objects.
**Does not show:**
- Uniqueness among all mutually-`+1` five-root sets (`TheFiveAreUnique`, F2).
- The `W`-orbit and differences (`TheTickTurnsTheFive`, F3).
- Other orders of the nine reflections (`InAllOrders`, F8). No `sorry`, no `axiom`, no `native_decide`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheFiveChi

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W b pair_b_b)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Masses.TheHiggsTypeRoots (yp5 placesOf cB5Tick)

/-- The day vector `bDay = -TickIsThreeClocks.b = ![3, 6, 8, 15, 10, 6, 3, 1]`
    matching `core.tick.day_vector()`, so `daySum α = pair α bDay`. -/
def bDay : Vec8 := -b

/-- The five right-handed-electron roots `χ_0 .. χ_4` (paper's places `1, 2, 3, 4, X`),
    ordered so `W *ᵥ chiFive k = chiFive (k + 1)`. -/
def chiFive : Fin 5 → Vec8
  | 0 => ![-1, -1, -2, -3, -2, -1,  0,  0]
  | 1 => ![ 0, -1, -1, -2, -1,  0,  0,  0]
  | 2 => ![ 0,  0,  0, -1,  0,  0,  0,  0]
  | 3 => ![-1, -2, -3, -5, -4, -3, -2, -1]
  | 4 => ![-1, -2, -2, -4, -3, -2, -1,  0]

/-- Fast `V8` representation of `chiFive`. -/
def chiFiveV8 : Fin 5 → V8
  | 0 => ⟨-1, -1, -2, -3, -2, -1,  0,  0⟩
  | 1 => ⟨ 0, -1, -1, -2, -1,  0,  0,  0⟩
  | 2 => ⟨ 0,  0,  0, -1,  0,  0,  0,  0⟩
  | 3 => ⟨-1, -2, -3, -5, -4, -3, -2, -1⟩
  | 4 => ⟨-1, -2, -2, -4, -3, -2, -1,  0⟩

lemma toV8_chiFive (k : Fin 5) : toV8 (chiFive k) = chiFiveV8 k := by
  fin_cases k <;> rfl

lemma ofV8_chiFiveV8 (k : Fin 5) : ofV8 (chiFiveV8 k) = chiFive k := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

/-- Dual covectors `E8 *ᵥ chiFive k` in `V8` for fast pairing evaluation. -/
def chiFiveDualV8 : Fin 5 → V8
  | 0 => ⟨0, 1, 0, -1, 0, 0, 1, 0⟩
  | 1 => ⟨1, 0, 0, -1, 0, 1, 0, 0⟩
  | 2 => ⟨0, 1, 1, -2, 1, 0, 0, 0⟩
  | 3 => ⟨1, 1, 0, -1, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 1, -1, 0, 0, 0, 1⟩

private lemma E8_mulVec_chiFive (k : Fin 5) :
    E8 *ᵥ chiFive k = ofV8 (chiFiveDualV8 k) := by
  fin_cases k <;> ext j <;> fin_cases j <;> decide

lemma pair_chiFive_eq_dotV8 (r : Vec8) (k : Fin 5) :
    pair r (chiFive k) = dotV8 (toV8 r) (chiFiveDualV8 k) := by
  unfold pair
  rw [E8_mulVec_chiFive k]
  simp only [dotProduct, dotV8, toV8, ofV8, Fin.sum_univ_eight]

private lemma pair_b_eq_neg_bDay (α : Vec8) : pair α bDay = daySum α := by
  unfold bDay daySum pair
  simp [Matrix.mulVec_neg, dotProduct_neg]

private lemma b_eq_sum_chiFive : b = ∑ k : Fin 5, chiFive k := by
  ext i
  fin_cases i <;> decide

private lemma bDay_eq_neg_sum_chiFive : bDay = -(∑ k : Fin 5, chiFive k) := by
  rw [bDay, b_eq_sum_chiFive]

private lemma chiFive_mutual_prod (j k : Fin 5) :
    pair (chiFive j) (chiFive k) = if j = k then 2 else 1 := by
  fin_cases j <;> fin_cases k <;> decide

private lemma chiFive_mem_rl (k : Fin 5) : chiFive k ∈ rl := by
  fin_cases k <;> decide +kernel

private lemma chiFive_tickKind (k : Fin 5) : tickKind (chiFive k) = .eC := by
  fin_cases k <;> decide +kernel

private lemma eC_iff_chiFive (r : Vec8) (hr : r ∈ rl) :
    tickKind r = .eC ↔ ∃ k : Fin 5, r = chiFive k := by
  constructor
  · intro hk
    have hcheck : (rl.all fun x => !decide (tickKind x = .eC) ||
        decide (x = chiFive 0 ∨ x = chiFive 1 ∨ x = chiFive 2 ∨
                x = chiFive 3 ∨ x = chiFive 4)) = true := by
      decide +kernel
    have hx := List.all_eq_true.mp hcheck r hr
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hx
    rcases hx with hne | (h0 | h1 | h2 | h3 | h4)
    · exact absurd hk hne
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  · rintro ⟨k, rfl⟩
    exact chiFive_tickKind k

private lemma chiFive_inj : Function.Injective chiFive := by
  intro j k h
  have h1 := chiFive_mutual_prod j k
  have h2 := chiFive_mutual_prod k k
  rw [h] at h1
  rw [h1] at h2
  by_contra hne
  simp [hne] at h2

private lemma chiFive_places (k : Fin 5) :
    yp5 (chiFive k) k = -4 ∧ (∀ a : Fin 5, a ≠ k → yp5 (chiFive k) a = 1) := by
  fin_cases k <;> exact ⟨by decide, fun a ha => by fin_cases a <;> first | exact absurd rfl ha | decide⟩

private lemma daySum_eq_neg_sum_pair (α : Vec8) :
    daySum α = -∑ k : Fin 5, pair α (chiFive k) := by
  rw [← pair_b_eq_neg_bDay, bDay_eq_neg_sum_chiFive]
  unfold pair
  simp only [Matrix.mulVec_neg, Matrix.mulVec_sum, dotProduct_neg, dotProduct_sum]

/-- **Main theorem (`F1`, `CRY-1624` L1):**
    The five right-handed-electron roots `chiFive : Fin 5 → Vec8` are the exact `5` distinct
    roots in `rl` with `tickKind = .eC`, one at each place (`yp5 (chiFive k) k = -4`, `1` elsewhere);
    all mutual pairings are `+1`; their sum is `-bDay` (`b`); `pair bDay bDay = 30`; and
    for every `α : Vec8`, `daySum α = pair α bDay = -∑ k, pair α (chiFive k)`. -/
theorem the_five_chi :
    (∀ k : Fin 5, chiFive k ∈ rl ∧ tickKind (chiFive k) = .eC) ∧
    (∀ r ∈ rl, tickKind r = .eC ↔ ∃ k : Fin 5, r = chiFive k) ∧
    Function.Injective chiFive ∧
    (∀ k : Fin 5, yp5 (chiFive k) k = -4 ∧ ∀ a : Fin 5, a ≠ k → yp5 (chiFive k) a = 1) ∧
    (∀ j k : Fin 5, pair (chiFive j) (chiFive k) = if j = k then 2 else 1) ∧
    bDay = -(∑ k : Fin 5, chiFive k) ∧
    pair bDay bDay = 30 ∧
    (∀ α : Vec8, daySum α = pair α bDay ∧ daySum α = -∑ k : Fin 5, pair α (chiFive k)) := by
  refine ⟨fun k => ⟨chiFive_mem_rl k, chiFive_tickKind k⟩,
    eC_iff_chiFive, chiFive_inj, chiFive_places, chiFive_mutual_prod,
    bDay_eq_neg_sum_chiFive, ?_, fun α => ⟨(pair_b_eq_neg_bDay α).symm, daySum_eq_neg_sum_pair α⟩⟩
  rw [bDay, ← pair_b_b]
  unfold pair
  simp [Matrix.mulVec_neg, dotProduct_neg]

end Physics.Particles.TheFiveChi
