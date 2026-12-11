import Mathlib

/-!
# Records and place: what a mark that records where a body is does to it (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-030
**Shows:**
- Formalises top-down statements including ties_after, cross_block_dies, squeeze.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.RecordsAndPlace

/-- One record: a tie inside a block is kept, a tie across blocks is multiplied by `1 − p`. -/
noncomputable def recorded (p : ℝ) (same : Prop) [Decidable same] (a : ℂ) : ℂ :=
  if same then a else ((1 - p : ℝ) : ℂ) * a

/-- **After `n` records.** -/
theorem ties_after (p : ℝ) (same : Prop) [Decidable same] (a : ℂ) (n : ℕ) :
    (recorded p same)^[n] a = if same then a else (((1 - p) ^ n : ℝ) : ℂ) * a := by
  induction n with
  | zero => by_cases h : same <;> simp [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold recorded
    by_cases h : same
    · simp [h]
    · simp only [h, ite_false]
      push_cast; ring

/-- **A tie across blocks goes to nothing.** -/
theorem cross_block_dies (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    Filter.Tendsto (fun n : ℕ => (1 - p) ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- **The squeeze on the size of a record.** -/
theorem squeeze (B ds dg : ℝ) (h : dg ≤ ds) : ¬ (ds < B ∧ B < dg) := by
  rintro ⟨h1, h2⟩; linarith

end TopDown.Quantum.RecordsAndPlace
