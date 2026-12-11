import Mathlib
import TopDown.Rule.RuleForms

/-!
# The small cases of `alike_forces_form`: no link and one link (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-016
**Shows:**
- Formalises top-down statements including alike_forces_form_one, alike_form_not_unique_one, alike_form_shift_one, alike_forces_form_zero, table_zero_unique, one_link_keeps_total_and_squares_iff.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RuleFormsSmall
open TopDown.Rule.RuleForms

open Finset TopDown.Charge.LightStreams TopDown.Rule.RuleInTime

/-- BOTTOM. For one link, a table unchanged by every reordering of the links (there is only the
identity reordering) is `a J + b 1` for some `a, b`. -/
theorem alike_forces_form_one (M : Matrix (Fin 1) (Fin 1) ℝ)
    (_hM : ∀ σ : Equiv.Perm (Fin 1), ∀ i j, M (σ i) (σ j) = M i j) :
    ∃ a b : ℝ, M = a • allOnes 1 + b • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨M 0 0, 0, ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  simp [allOnes]

/-- BOTTOM. For one link the pair `(a, b)` is not unique: `(1, 0)` and `(0, 1)` give the same
table (both are the `1 × 1` table with entry `1`). -/
theorem alike_form_not_unique_one :
    ((1 : ℝ), (0 : ℝ)) ≠ (0, 1) ∧
      (1 : ℝ) • allOnes 1 + (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (0 : ℝ) • allOnes 1 + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨by simp [Prod.ext_iff], ?_⟩
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  simp [allOnes]

/-- BOTTOM. More generally, for one link `(a, b)` and `(a + c, b − c)` give the same table. -/
theorem alike_form_shift_one (a b c : ℝ) :
    a • allOnes 1 + b • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (a + c) • allOnes 1 + (b - c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  simp [allOnes]

/-- BOTTOM. For no links the table is the empty one, so every table is `a J + b 1` for every
`a, b`. -/
theorem alike_forces_form_zero (M : Matrix (Fin 0) (Fin 0) ℝ) (a b : ℝ) :
    M = a • allOnes 0 + b • (1 : Matrix (Fin 0) (Fin 0) ℝ) := by
  ext i
  exact i.elim0

/-- BOTTOM. For no links there is exactly one table. -/
theorem table_zero_unique (M N : Matrix (Fin 0) (Fin 0) ℝ) : M = N := by
  ext i
  exact i.elim0

/-- BOTTOM. For one link, the rule `cellRule 1 a b` keeps the total and keeps the squares, for
every arriving amount, exactly when `a + b = 1`. -/
theorem one_link_keeps_total_and_squares_iff (a b : ℝ) :
    ((∀ x : Fin 1 → ℝ, ∑ i, cellRule 1 a b x i = ∑ i, x i) ∧
      (∀ x : Fin 1 → ℝ, ∑ i, (cellRule 1 a b x i) ^ 2 = ∑ i, (x i) ^ 2)) ↔ a + b = 1 := by
  constructor
  · rintro ⟨h, -⟩
    have := (cell_keeps_total_iff 1 le_rfl a b).1 h
    simpa using this
  · intro h
    have hb : b = 1 - a := by linarith
    subst hb
    refine ⟨?_, ?_⟩
    · intro x; simp [cellRule]; ring
    · intro x; simp [cellRule]; ring

/-- BOTTOM. For one link, whenever the total is kept the table `a J + b 1` is the identity
matrix: only the identity is left. -/
theorem one_link_table_is_identity (a b : ℝ) (h : a + b = 1) :
    a • allOnes 1 + b • (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  simp [allOnes, h]

/-- BOTTOM. On one link, keeping the total and the squares leaves only the identity table, and
every `(a, b)` with `a + b = 1` gives it. -/
theorem one_link_only_identity (a b : ℝ) :
    ((∀ x : Fin 1 → ℝ, ∑ i, cellRule 1 a b x i = ∑ i, x i) ∧
      (∀ x : Fin 1 → ℝ, ∑ i, (cellRule 1 a b x i) ^ 2 = ∑ i, (x i) ^ 2)) ↔
      a • allOnes 1 + b • (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [one_link_keeps_total_and_squares_iff]
  constructor
  · exact one_link_table_is_identity a b
  · intro h
    have := congrFun (congrFun h 0) 0
    simpa [allOnes] using this

/-- BOTTOM. The parent's condition `b² = 1 ∧ a (a q + 2b) = 0` for keeping the squares needs
`2 ≤ q`: at `q = 1` it fails. `(1/2, 1/2)` keeps the squares and the total, but `b² ≠ 1`. -/
theorem cell_keeps_squares_iff_fails_one :
    ¬ ((∀ x : Fin 1 → ℝ, ∑ i, (cellRule 1 (1/2) (1/2) x i) ^ 2 = ∑ i, (x i) ^ 2) ↔
      ((1/2 : ℝ) ^ 2 = 1 ∧ (1/2 : ℝ) * ((1/2 : ℝ) * (1 : ℕ) + 2 * (1/2)) = 0)) := by
  intro h
  have hs : ∀ x : Fin 1 → ℝ, ∑ i, (cellRule 1 (1/2) (1/2) x i) ^ 2 = ∑ i, (x i) ^ 2 := by
    intro x; simp [cellRule]; ring
  have := (h.1 hs).1
  norm_num at this

end TopDown.Rule.RuleFormsSmall
