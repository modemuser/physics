import TopDown.Chi.ChiFromQuaternion
import TopDown.Chi.ChiOnLinks
import TopDown.Chi.Rungs

/-!
# A pair of χ: its two directions, one χ alone in ticks and bits, and the phase (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-106
**Shows:**
- Formalises top-down statements including dirs_meet, cross norm, dir_len, opposite_iff_dot, same_iff_dot, opposite_gap.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Chi.PairOfChi

open Quaternion TopDown.Chi.ManyChi TopDown.Chi.ChiFromQuaternion TopDown.Chi.ChiOnLinks

noncomputable section

/-- **The two directions of a pair meet with `c_re² + c_i² − c_j² − c_k²`**, `c = P̄·M`. -/
theorem dirs_meet (P M : ℍ[ℝ]) :
    dot (dirOf P) (dirOf M)
      = (star P * M).re ^ 2 + (star P * M).imI ^ 2 - (star P * M).imJ ^ 2
          - (star P * M).imK ^ 2 := by
  simp [dot, dirOf, TopDown.Dynamics.Body.DiracWalk.Iq]
  ring

/-- **The cross has size `|P|²|M|²`.** -/
theorem cross_norm (P M : ℍ[ℝ]) :
    (star P * M).re ^ 2 + (star P * M).imI ^ 2 + (star P * M).imJ ^ 2 + (star P * M).imK ^ 2
      = normSq P * normSq M := by
  simp [Quaternion.normSq_def']
  ring

/-- **A direction has length `|q|²`.** -/
theorem dir_len (q : ℍ[ℝ]) : dot (dirOf q) (dirOf q) = normSq q ^ 2 := by
  have h := one_hand_null q
  unfold det4 at h
  linarith

/-- **Opposite, as the meeting of the directions.** -/
theorem opposite_iff_dot (P M : ℍ[ℝ]) :
    dot (dirOf P) (dirOf M) = -(normSq P * normSq M)
      ↔ (star P * M).re = 0 ∧ (star P * M).imI = 0 := by
  rw [dirs_meet, ← cross_norm]
  constructor
  · intro h
    have h2 : (star P * M).re ^ 2 + (star P * M).imI ^ 2 = 0 := by linarith
    constructor <;> nlinarith [sq_nonneg (star P * M).re, sq_nonneg (star P * M).imI]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; ring

/-- **Same way, as the meeting of the directions.** -/
theorem same_iff_dot (P M : ℍ[ℝ]) :
    dot (dirOf P) (dirOf M) = normSq P * normSq M
      ↔ (star P * M).imJ = 0 ∧ (star P * M).imK = 0 := by
  rw [dirs_meet, ← cross_norm]
  constructor
  · intro h
    have h2 : (star P * M).imJ ^ 2 + (star P * M).imK ^ 2 = 0 := by linarith
    constructor <;> nlinarith [sq_nonneg (star P * M).imJ, sq_nonneg (star P * M).imK]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; ring

/-- The weighted sum `|M|²·dirOf P + |P|²·dirOf M`: nothing exactly when opposite. -/
def oppSum (P M : ℍ[ℝ]) : Fin 3 → ℝ := fun n => normSq M * dirOf P n + normSq P * dirOf M n

/-- The weighted difference `|M|²·dirOf P − |P|²·dirOf M`: nothing exactly when the same way. -/
def sameDiff (P M : ℍ[ℝ]) : Fin 3 → ℝ := fun n => normSq M * dirOf P n - normSq P * dirOf M n

/-- **How far from opposite**: `|oppSum|² = 4|P|²|M|²(c_re² + c_i²)`. -/
theorem opposite_gap (P M : ℍ[ℝ]) :
    dot (oppSum P M) (oppSum P M)
      = 4 * normSq P * normSq M * ((star P * M).re ^ 2 + (star P * M).imI ^ 2) := by
  have e : dot (oppSum P M) (oppSum P M)
      = normSq M ^ 2 * dot (dirOf P) (dirOf P) + normSq P ^ 2 * dot (dirOf M) (dirOf M)
        + 2 * normSq P * normSq M * dot (dirOf P) (dirOf M) := by
    simp only [oppSum, dot]; ring
  rw [e, dir_len, dir_len, dirs_meet]
  have := cross_norm P M
  linear_combination (-2 * normSq P * normSq M) * this

/-- **How far from the same way**: `|sameDiff|² = 4|P|²|M|²(c_j² + c_k²)`. -/
theorem same_gap (P M : ℍ[ℝ]) :
    dot (sameDiff P M) (sameDiff P M)
      = 4 * normSq P * normSq M * ((star P * M).imJ ^ 2 + (star P * M).imK ^ 2) := by
  have e : dot (sameDiff P M) (sameDiff P M)
      = normSq M ^ 2 * dot (dirOf P) (dirOf P) + normSq P ^ 2 * dot (dirOf M) (dirOf M)
        - 2 * normSq P * normSq M * dot (dirOf P) (dirOf M) := by
    simp only [sameDiff, dot]; ring
  rw [e, dir_len, dir_len, dirs_meet]
  have := cross_norm P M
  linear_combination (-2 * normSq P * normSq M) * this

lemma vec_zero_iff (v : Fin 3 → ℝ) : v = 0 ↔ dot v v = 0 := by
  constructor
  · rintro rfl; simp [dot]
  · intro h
    unfold dot at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    funext n; fin_cases n <;> simp [h0, h1, h2]

lemma two_sq_zero (a b : ℝ) : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h; constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  · rintro ⟨rfl, rfl⟩; ring

/-- **Exactly opposite, as vectors**, for nonzero halves: iff `P̄·M` has only `j`, `k` parts. -/
theorem opposite_iff (P M : ℍ[ℝ]) (hP : P ≠ 0) (hM : M ≠ 0) :
    oppSum P M = 0 ↔ (star P * M).re = 0 ∧ (star P * M).imI = 0 := by
  have hp : normSq P ≠ 0 := by simpa using hP
  have hm : normSq M ≠ 0 := by simpa using hM
  rw [vec_zero_iff, opposite_gap, ← two_sq_zero]
  constructor
  · intro h
    have h4 : (4 * normSq P * normSq M) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left h4
  · intro h; rw [h]; ring

/-- **The same way, as vectors**, for nonzero halves: iff `P̄·M` has no `j`, `k` parts. -/
theorem same_iff (P M : ℍ[ℝ]) (hP : P ≠ 0) (hM : M ≠ 0) :
    sameDiff P M = 0 ↔ (star P * M).imJ = 0 ∧ (star P * M).imK = 0 := by
  have hp : normSq P ≠ 0 := by simpa using hP
  have hm : normSq M ≠ 0 := by simpa using hM
  rw [vec_zero_iff, same_gap, ← two_sq_zero]
  constructor
  · intro h
    have h4 : (4 * normSq P * normSq M) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left h4
  · intro h; rw [h]; ring

/-- **Pointing the same way, the pair is light-like**: its determinant is nothing. -/
theorem same_no_mass (P M : ℍ[ℝ]) (h : (star P * M).imJ = 0 ∧ (star P * M).imK = 0) :
    det4 (normSq P + normSq M) (fun n => dirOf P n + dirOf M n) = 0 := by
  rw [pair_det, h.1, h.2]; ring

/-- **A pair has a mass exactly when its two χ do not point the same way** (nonzero halves). -/
theorem mass_iff_not_same (P M : ℍ[ℝ]) (hP : P ≠ 0) (hM : M ≠ 0) :
    det4 (normSq P + normSq M) (fun n => dirOf P n + dirOf M n) ≠ 0 ↔ sameDiff P M ≠ 0 := by
  rw [pair_det, Ne, Ne, same_iff P M hP hM, ← two_sq_zero]
  constructor
  · intro h h'; exact h (by rw [h']; ring)
  · intro h h'; exact h (by linarith)

/-- **Opposite, the pair's square is a line** (`ChiOnLinks`): `|P|²` along a unit `n`, `|M|²`
along `−n`, with determinant `4|P|²|M|²`. -/
theorem opposite_is_line (P M : ℍ[ℝ]) (hP : P ≠ 0) (hM : M ≠ 0)
    (h : (star P * M).re = 0 ∧ (star P * M).imI = 0) :
    let n : Fin 3 → ℝ := fun i => dirOf P i / normSq P
    dot n n = 1 ∧
      normSq P + normSq M = nullT (normSq P) + nullT (normSq M) ∧
      (∀ i, dirOf P i + dirOf M i = nullX (normSq P) n i + nullX (normSq M) (fun j => -n j) i) ∧
      det4 (normSq P + normSq M) (fun i => dirOf P i + dirOf M i) = 4 * normSq P * normSq M := by
  intro n
  have hp : normSq P ≠ 0 := by simpa using hP
  have hz := (opposite_iff P M hP hM).mpr h
  refine ⟨?_, by simp [nullT], ?_, ?_⟩
  · have := dir_len P
    simp only [n, dot] at this ⊢
    field_simp
    linarith [this]
  · intro i
    have hi := congrFun hz i
    simp only [oppSum, Pi.zero_apply] at hi
    simp only [nullX, n]
    field_simp
    linear_combination hi
  · rw [pair_det]
    have := cross_norm P M
    rw [h.1, h.2] at this
    linear_combination 4 * this

/-- **Opposite, the pair's own values are `2|P|²` and `2|M|²`** (the lower is `α`); no nonzero halves needed. -/
theorem opposite_own_values (P M : ℍ[ℝ])
    (h : (star P * M).re = 0 ∧ (star P * M).imI = 0) :
    let c : Rungs.Chi := ⟨normSq P + normSq M, fun i => dirOf P i + dirOf M i⟩
    c.α = 2 * min (normSq P) (normSq M) ∧ c.ω = 2 * max (normSq P) (normSq M) := by
  intro c
  have hx : dot c.x c.x = (normSq P - normSq M) ^ 2 := by
    have e : dot c.x c.x = dot (dirOf P) (dirOf P) + dot (dirOf M) (dirOf M)
        + 2 * dot (dirOf P) (dirOf M) := by simp only [c, dot]; ring
    rw [e, dir_len, dir_len, (opposite_iff_dot P M).mpr h]; ring
  have hl : c.len = |normSq P - normSq M| := by
    unfold Rungs.Chi.len; rw [hx, Real.sqrt_sq_eq_abs]
  simp only [Rungs.Chi.α, Rungs.Chi.ω, hl]
  rcases le_total (normSq P) (normSq M) with hle | hle
  · rw [abs_of_nonpos (by linarith), min_eq_left hle, max_eq_right hle]
    simp only [c]; constructor <;> ring
  · rw [abs_of_nonneg (by linarith), min_eq_right hle, max_eq_left hle]
    simp only [c]; constructor <;> ring

/-! ## One χ alone in ticks and bits -/

/-- **One χ alone: `α = 0`, `ω = 2|q|²`** (the crystal's own values, `Rungs`): a light-like
`(t; x⃗)` has `t = |x⃗|`, so the lower own value is nothing. -/
theorem alone_alpha_omega (q : ℍ[ℝ]) :
    let c : Rungs.Chi := ⟨normSq q, dirOf q⟩
    c.α = 0 ∧ c.ω = 2 * normSq q := by
  intro c
  have hl : c.len = normSq q := by
    unfold Rungs.Chi.len
    simp only [c]
    rw [dir_len, Real.sqrt_sq (Quaternion.normSq_nonneg)]
  simp only [Rungs.Chi.α, Rungs.Chi.ω, hl, c]
  constructor <;> ring

/-- **One χ alone is one amount going along its own direction**, nothing against: in
`chi_is_two_null` with `t = r = |q|²` the part along is `|q|²`, the part against nothing. -/
theorem alone_is_one_null (q : ℍ[ℝ]) (hq : q ≠ 0) :
    let n : Fin 3 → ℝ := fun i => dirOf q i / normSq q
    dot n n = 1 ∧ (normSq q + normSq q) / 2 = normSq q ∧ (normSq q - normSq q) / 2 = 0 ∧
      ∀ i, dirOf q i = nullX (normSq q) n i := by
  intro n
  have hp : normSq q ≠ 0 := by simpa using hq
  refine ⟨?_, by ring, by ring, fun i => ?_⟩
  · have := dir_len q
    simp only [n, dot] at this ⊢
    field_simp
    linarith [this]
  · simp only [nullX, n]; field_simp

/-- **Read along the other way, the shares swap** (a change of sign of the amount and direction): with `r = −|q|²` along `−n`, the part going
along is nothing and the part going against is the whole. -/
theorem alone_other_way (q : ℍ[ℝ]) (hq : q ≠ 0) :
    let n : Fin 3 → ℝ := fun i => dirOf q i / normSq q
    (∀ i, dirOf q i = (-normSq q) * (fun j => -n j) i) ∧
      normSq q + (-normSq q) = 0 ∧ normSq q - (-normSq q) = 2 * normSq q := by
  intro n
  have hp : normSq q ≠ 0 := by simpa using hq
  refine ⟨fun i => ?_, by ring, by ring⟩
  simp only [n]; field_simp

/-! ## The pair's square and the phase -/

/-- **The pair's square sees neither phase**: turning each half by its own phase leaves it. -/
theorem pair_square_phase_free (P M : ℍ[ℝ]) (a b : ℝ) :
    normSq (P * TopDown.Dynamics.Body.DiracWalk.cexp a) + normSq (M * TopDown.Dynamics.Body.DiracWalk.cexp b) = normSq P + normSq M ∧
      (fun n => dirOf (P * TopDown.Dynamics.Body.DiracWalk.cexp a) n + dirOf (M * TopDown.Dynamics.Body.DiracWalk.cexp b) n)
        = (fun n => dirOf P n + dirOf M n) := by
  obtain ⟨h1, h2⟩ := one_hand_phase_free P a
  obtain ⟨h3, h4⟩ := one_hand_phase_free M b
  rw [h1, h2, h3, h4]
  exact ⟨rfl, rfl⟩

/-- **The cross sees them**: turning `P` by `a` and `M` by `b`, the `(re, i)` part of `P̄·M` is
turned by `b − a`, the `(j, k)` part by `−(a + b)`. -/
theorem cross_phase (P M : ℍ[ℝ]) (a b : ℝ) :
    let c := star P * M
    let c' := star (P * TopDown.Dynamics.Body.DiracWalk.cexp a) * (M * TopDown.Dynamics.Body.DiracWalk.cexp b)
    c'.re = Real.cos (b - a) * c.re - Real.sin (b - a) * c.imI ∧
      c'.imI = Real.sin (b - a) * c.re + Real.cos (b - a) * c.imI ∧
      c'.imJ = Real.cos (a + b) * c.imJ + Real.sin (a + b) * c.imK ∧
      c'.imK = Real.cos (a + b) * c.imK - Real.sin (a + b) * c.imJ := by
  intro c c'
  simp only [c, c', Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [TopDown.Dynamics.Body.DiracWalk.cexp] <;> ring

/-- **The sizes of the two parts of the cross keep**; so do the meeting and the determinant. -/
theorem cross_sizes_keep (P M : ℍ[ℝ]) (a b : ℝ) :
    let c := star P * M
    let c' := star (P * TopDown.Dynamics.Body.DiracWalk.cexp a) * (M * TopDown.Dynamics.Body.DiracWalk.cexp b)
    c'.re ^ 2 + c'.imI ^ 2 = c.re ^ 2 + c.imI ^ 2 ∧
      c'.imJ ^ 2 + c'.imK ^ 2 = c.imJ ^ 2 + c.imK ^ 2 := by
  intro c c'
  obtain ⟨h1, h2, h3, h4⟩ := cross_phase P M a b
  have s1 := Real.sin_sq_add_cos_sq (b - a)
  have s2 := Real.sin_sq_add_cos_sq (a + b)
  simp only [c, c'] at *
  rw [h1, h2, h3, h4]
  constructor
  · linear_combination ((star P * M).re ^ 2 + (star P * M).imI ^ 2) * s1
  · linear_combination ((star P * M).imJ ^ 2 + (star P * M).imK ^ 2) * s2

end

end TopDown.Chi.PairOfChi
