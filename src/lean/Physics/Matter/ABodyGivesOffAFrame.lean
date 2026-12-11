import Physics.E8.Basic
import Mathlib

/-!
# A body gives off a frame of light: the rule on the four links

**Records:** CRY-1705
**Shows:**
- `light_is_null`: `c n_j` has squared length 0.
- `product_with_a_link`: `⟨v, c n_j⟩ = -c p_j`, with `p_j = T - f_j` the sum of the other three day sums.
- `a_body_gives_off_a_frame`: if the body after is the body before less `c` on link `j`, then `m_A² - m_B² = 2 c p_j`, with `m² = -⟨v, v⟩`; and `2 c p_j = -2 ⟨v_A, c n_j⟩`.
- `lighter_iff`: the body after is lighter exactly when `c p_j > 0`.
- `nothing_given_off_keeps_the_mass`: the mass is unchanged exactly when `c = 0` or `p_j = 0` (CRY-1631's "a free body gives off no light" as a statement about the same mass).
**Does not show:**
- Which bodies exist (the frames of roots and of sets of roots: computed, run 1970); that the frame given off is a root's own day on that link; any rate; that `ω` so defined is what a measured frequency is.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.ABodyGivesOffAFrame

open Finset

/-- The form on the four links: `⟨∑ f_i n_i, ∑ g_i n_i⟩ = ∑ f_i g_i - (∑ f_i)(∑ g_i)`. -/
def pair (f g : Fin 4 → ℤ) : ℤ := ∑ i, f i * g i - (∑ i, f i) * (∑ i, g i)

/-- `c` on link `j`: one frame of light. -/
def onLink (c : ℤ) (j : Fin 4) : Fin 4 → ℤ := fun i => if i = j then c else 0

/-- The body's own time `T`, the sum of its four day sums. -/
def ownTime (f : Fin 4 → ℤ) : ℤ := ∑ i, f i

/-- The squared mass `m² = -⟨v, v⟩`. -/
def massSq (f : Fin 4 → ℤ) : ℤ := -pair f f

theorem light_is_null (c : ℤ) (j : Fin 4) : pair (onLink c j) (onLink c j) = 0 := by
  fin_cases j <;> simp [pair, onLink]

theorem product_with_a_link (f : Fin 4 → ℤ) (c : ℤ) (j : Fin 4) :
    pair f (onLink c j) = -(c * (ownTime f - f j)) := by
  fin_cases j <;> simp [pair, onLink, ownTime, Fin.sum_univ_four] <;> ring

/-- **The rule.** The body before is the body after plus `c` on link `j`. -/
theorem a_body_gives_off_a_frame (A B : Fin 4 → ℤ) (c : ℤ) (j : Fin 4)
    (h : ∀ i, A i = B i + onLink c j i) :
    massSq A - massSq B = 2 * c * (ownTime A - A j) ∧
    2 * c * (ownTime A - A j) = -2 * pair A (onLink c j) := by
  have hA : A = fun i => B i + onLink c j i := funext h
  subst hA
  refine ⟨?_, ?_⟩
  · fin_cases j <;> simp [massSq, pair, onLink, ownTime, Fin.sum_univ_four] <;> ring
  · rw [product_with_a_link]; ring

theorem lighter_iff (A B : Fin 4 → ℤ) (c : ℤ) (j : Fin 4)
    (h : ∀ i, A i = B i + onLink c j i) :
    massSq B < massSq A ↔ 0 < c * (ownTime A - A j) := by
  have := (a_body_gives_off_a_frame A B c j h).1
  constructor <;> intro hh <;> nlinarith

theorem nothing_given_off_keeps_the_mass (A B : Fin 4 → ℤ) (c : ℤ) (j : Fin 4)
    (h : ∀ i, A i = B i + onLink c j i) :
    massSq A = massSq B ↔ c = 0 ∨ ownTime A - A j = 0 := by
  have h1 := (a_body_gives_off_a_frame A B c j h).1
  constructor
  · intro hh
    have : 2 * c * (ownTime A - A j) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · left; rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · right; exact h2
  · rintro (h2 | h2)
    · rw [h2] at h1; linarith
    · rw [h2] at h1; linarith

/-- The ladder of day sums `F, F+1, F+2, F+3`. -/
def ladder (F : ℤ) : Fin 4 → ℤ := ![F, F + 1, F + 2, F + 3]

theorem ladder_levels (F : ℤ) :
    ownTime (ladder F) = 4 * F + 6 ∧
    4 * massSq (ladder F) = 3 * (ownTime (ladder F)) ^ 2 - 20 ∧
    (∀ i, (![F + 4, F + 1, F + 2, F + 3] : Fin 4 → ℤ) i = ladder F i + onLink 4 0 i) ∧
    ownTime (![F + 4, F + 1, F + 2, F + 3] : Fin 4 → ℤ) = ownTime (ladder F) + 4 ∧
    massSq (![F + 4, F + 1, F + 2, F + 3] : Fin 4 → ℤ) = massSq (ladder (F + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ownTime, ladder, Fin.sum_univ_four]; ring
  · simp [massSq, pair, ownTime, ladder, Fin.sum_univ_four]; ring
  · intro i; fin_cases i <;> simp [ladder, onLink]
  · simp [ownTime, ladder, Fin.sum_univ_four]; ring
  · simp [massSq, pair, ladder, Fin.sum_univ_four]; ring

end Physics.Matter.ABodyGivesOffAFrame

#print axioms Physics.Matter.ABodyGivesOffAFrame.a_body_gives_off_a_frame
#print axioms Physics.Matter.ABodyGivesOffAFrame.ladder_levels
