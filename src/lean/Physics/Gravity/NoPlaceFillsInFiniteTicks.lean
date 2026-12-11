import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Physics.E8.Basic

/-!
# NoPlaceFillsInFiniteTicks

**Records:** CRY-1261
**Shows:**
- `no_place_fills_continuous`: for `0 < lam`, `lam < Q_0`, `Q_0 < B`, we have `Q_slowed B lam Q_0 t < B` and `lam < Q_slowed B lam Q_0 t` for all `t : ℕ`.
- `Q_unslowed_eq_min`: `Q_unslowed B lam Q_0 t = min B (Q_0 + t * lam)` for `lam ≥ 0`.
- `unslowed_fills_in_finite_ticks`: for `lam > 0`, there exists `t : ℕ` with `Q_unslowed B lam Q_0 t = B`.
- `smallest_fill_example`: `Q_unslowed 2 1 1 1 = 2`.
**Does not show:**
- Does not treat the multi-site 3D BCC spatial transport where `slow_all` still hits `B` while `slow_link_min` avoids `B` (`B4`), step discrete integer Poisson `+1` jumps (which hit `B` a.s.).
**Rests on:** ClockAndRulerRules, CountsNonNegative, HarmonicShares
-/

namespace Physics.Gravity.NoPlaceFillsInFiniteTicks

noncomputable def Q_slowed (B lam Q_0 : ℝ) : ℕ → ℝ
  | 0 => Q_0
  | t + 1 => Q_slowed B lam Q_0 t + lam * (B - Q_slowed B lam Q_0 t) / Q_slowed B lam Q_0 t

lemma slowed_bounds (B lam Q_0 : ℝ) (h_lam : 0 < lam) (h_lamQ : lam < Q_0) (h_QB : Q_0 < B) :
    ∀ t : ℕ, lam < Q_slowed B lam Q_0 t ∧ Q_slowed B lam Q_0 t < B := by
  intro t
  induction t with
  | zero => exact ⟨h_lamQ, h_QB⟩
  | succ t ih =>
    rcases ih with ⟨h1, h2⟩
    have hQ : 0 < Q_slowed B lam Q_0 t := lt_trans h_lam h1
    have hQ_ne : Q_slowed B lam Q_0 t ≠ 0 := ne_of_gt hQ
    have h_step_pos : 0 < lam * (B - Q_slowed B lam Q_0 t) / Q_slowed B lam Q_0 t :=
      div_pos (mul_pos h_lam (sub_pos.mpr h2)) hQ
    constructor
    · unfold Q_slowed
      linarith
    · unfold Q_slowed
      have h_rem : B - (Q_slowed B lam Q_0 t + lam * (B - Q_slowed B lam Q_0 t) / Q_slowed B lam Q_0 t) =
          (B - Q_slowed B lam Q_0 t) * (Q_slowed B lam Q_0 t - lam) / Q_slowed B lam Q_0 t := by
        field_simp [hQ_ne]
        ring
      have h_rem_pos : 0 < (B - Q_slowed B lam Q_0 t) * (Q_slowed B lam Q_0 t - lam) / Q_slowed B lam Q_0 t :=
        div_pos (mul_pos (sub_pos.mpr h2) (sub_pos.mpr h1)) hQ
      linarith

theorem no_place_fills_continuous (B lam Q_0 : ℝ)
    (h_lam : 0 < lam) (h_lamQ : lam < Q_0) (h_QB : Q_0 < B) (t : ℕ) :
    Q_slowed B lam Q_0 t < B :=
  (slowed_bounds B lam Q_0 h_lam h_lamQ h_QB t).2

noncomputable def Q_unslowed (B lam Q_0 : ℝ) : ℕ → ℝ
  | 0 => min B Q_0
  | t + 1 => min B (Q_unslowed B lam Q_0 t + lam)

theorem Q_unslowed_eq_min (B lam Q_0 : ℝ) (h_lam : 0 ≤ lam) :
    ∀ t : ℕ, Q_unslowed B lam Q_0 t = min B (Q_0 + (t : ℝ) * lam) := by
  intro t
  induction t with
  | zero =>
    unfold Q_unslowed
    simp
  | succ t ih =>
    unfold Q_unslowed
    rw [ih]
    push_cast
    simp only [min_def]
    split_ifs <;> linarith

theorem unslowed_fills_in_finite_ticks (B lam Q_0 : ℝ) (h_lam : 0 < lam) :
    ∃ t : ℕ, Q_unslowed B lam Q_0 t = B := by
  obtain ⟨t, ht⟩ := exists_nat_ge ((B - Q_0) / lam)
  refine ⟨t, ?_⟩
  rw [Q_unslowed_eq_min B lam Q_0 (le_of_lt h_lam)]
  have h1 : B - Q_0 ≤ (t : ℝ) * lam := (div_le_iff₀ h_lam).mp ht
  exact min_eq_left (by linarith)

theorem smallest_fill_example : Q_unslowed 2 1 1 1 = 2 := by
  simp [Q_unslowed]
  norm_num

#print axioms no_place_fills_continuous
#print axioms Q_unslowed_eq_min
#print axioms unslowed_fills_in_finite_ticks
#print axioms smallest_fill_example

end Physics.Gravity.NoPlaceFillsInFiniteTicks
