import TopDown.Dynamics.Body.MassLaw

/-!
# Handed matter on the slab: the model's runs 600 to 602, redone

**Records:** MAT-119, MAT-120, MAT-122, MAT-123
**Shows:**
- Proves the main results (weyl3, doubler_is_reflected, pi_point, antidoubler, fcc_shift_01, fcc_shift_02, fcc_shift_12, reflection_det) on the module's objects.
**Does not show:**
- That the machine has a step whose effect is the term `1 − cos p₀ cos p₁ cos p₂`: no local walk is built here (the model's runs 603 and 604 found none). That the shift `W` of the slab rule is how a walk on the net feels that term.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Particles.HandedSlab

open Quaternion TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.MassLaw Filter Topology

noncomputable section

/-! ## The walk near its massless points -/

lemma weyl3 (a b c : ℝ) : weyl ![a, b, c] = qx a * qy b * qz c := rfl

/-- **The doubler is the particle with one axis reversed.** -/
theorem doubler_is_reflected (a b c : ℝ) :
    weyl ![Real.pi / 2 + a, Real.pi / 2 + b, Real.pi / 2 + c] = weyl ![a, -b, c] := by
  rw [weyl3, weyl3]
  ext <;> simp [qx, qy, qz, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg] <;> ring

/-- At `(π, 0, 0)`: minus the particle. -/
theorem pi_point (a b c : ℝ) : weyl ![Real.pi + a, b, c] = -weyl ![a, b, c] := by
  rw [weyl3, weyl3]
  ext <;> simp [qx, qy, qz, Real.cos_add, Real.sin_add] <;> ring

/-- At `(−π/2)³`: minus the reflected particle. -/
theorem antidoubler (a b c : ℝ) :
    weyl ![-(Real.pi / 2) + a, -(Real.pi / 2) + b, -(Real.pi / 2) + c] = -weyl ![a, -b, c] := by
  rw [weyl3, weyl3]
  ext <;> simp [qx, qy, qz, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg]

/-- The reciprocal net of the body-centred net: half turns in two coordinates change nothing. -/
theorem fcc_shift_01 (a b c : ℝ) : weyl ![Real.pi + a, Real.pi + b, c] = weyl ![a, b, c] := by
  rw [weyl3, weyl3]
  ext <;> simp [qx, qy, qz, Real.cos_add, Real.sin_add]

theorem fcc_shift_02 (a b c : ℝ) : weyl ![Real.pi + a, b, Real.pi + c] = weyl ![a, b, c] := by
  rw [weyl3, weyl3]
  ext <;> simp [qx, qy, qz, Real.cos_add, Real.sin_add]

theorem fcc_shift_12 (a b c : ℝ) : weyl ![a, Real.pi + b, Real.pi + c] = weyl ![a, b, c] := by
  rw [weyl3, weyl3]
  ext <;> simp [qx, qy, qz, Real.cos_add, Real.sin_add]

/-- The reflection `(δ₀, δ₁, δ₂) ↦ (δ₀, −δ₁, δ₂)` turns the hand: determinant `−1`. -/
theorem reflection_det :
    (Matrix.diagonal ![(1 : ℝ), -1, 1]).det = -1 := by
  simp [Matrix.det_diagonal, Fin.prod_univ_three]

/-- **The doubler's law is the mirror body's law** (`MassLaw.weylMirror`). -/
theorem doubler_law_is_mirror (a b c : ℝ) :
    (weyl ![Real.pi / 2 + a, Real.pi / 2 + b, Real.pi / 2 + c]).re = (weylMirror ![a, b, c]).re := by
  rw [doubler_is_reflected, weyl_re, weylMirror_re]
  simp [Real.sin_neg, Real.cos_neg]
  ring

/-- **The map's flip gives the doubler the particle's law** (with reflected momentum). -/
theorem doubler_same_mass (θ a b c : ℝ) :
    step θ (weyl ![Real.pi / 2 + a, Real.pi / 2 + b, Real.pi / 2 + c]) +
        stepInv θ (weyl ![Real.pi / 2 + a, Real.pi / 2 + b, Real.pi / 2 + c]) =
      step θ (weyl ![a, -b, c]) + stepInv θ (weyl ![a, -b, c]) := by
  rw [doubler_is_reflected]

/-- At the doubler point itself the body's law is the law at rest: `U + U⁻¹ = 2 cos θ`. -/
theorem doubler_point_law (θ : ℝ) :
    step θ (weyl ![Real.pi / 2, Real.pi / 2, Real.pi / 2]) +
        stepInv θ (weyl ![Real.pi / 2, Real.pi / 2, Real.pi / 2]) =
      (2 * Real.cos θ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [step_trace, weyl_re]
  simp

/-! ## Exactly where the two phases meet -/

lemma key (ca sa cb sb cc sc : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hb : cb ^ 2 + sb ^ 2 = 1)
    (hc : cc ^ 2 + sc ^ 2 = 1) (h : ca * cb * cc + sa * sb * sc = 1) :
    (sa = 0 ∧ sb = 0 ∧ sc = 0 ∧ ca * cb * cc = 1) ∨ (ca = 0 ∧ cb = 0 ∧ cc = 0 ∧ sa * sb * sc = 1) := by
  have hid : (ca * cb * cc + sa * sb * sc) ^ 2 + (ca * cb * sc - sa * sb * cc) ^ 2
      + (ca * sb) ^ 2 + (sa * cb) ^ 2 = 1 := by
    have : (ca * cb * cc + sa * sb * sc) ^ 2 + (ca * cb * sc - sa * sb * cc) ^ 2
        + (ca * sb) ^ 2 + (sa * cb) ^ 2 = (ca ^ 2 + sa ^ 2) * (cb ^ 2 + sb ^ 2) * (cc ^ 2 + sc ^ 2)
          + (ca * sb) ^ 2 * (1 - (cc ^ 2 + sc ^ 2)) + (sa * cb) ^ 2 * (1 - (cc ^ 2 + sc ^ 2)) := by
      ring
    rw [this, ha, hb, hc]; ring
  rw [h] at hid
  have q1 := sq_nonneg (ca * cb * sc - sa * sb * cc)
  have q2 := sq_nonneg (ca * sb)
  have q3 := sq_nonneg (sa * cb)
  have h1 : ca * sb = 0 := by
    have : (ca * sb) ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have h2 : sa * cb = 0 := by
    have : (sa * cb) ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have h3 : ca * cb * sc - sa * sb * cc = 0 := by
    have : (ca * cb * sc - sa * sb * cc) ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rcases mul_eq_zero.1 h1 with hca | hsb
  · subst hca
    have hsa : sa ≠ 0 := by intro h0; rw [h0] at ha; norm_num at ha
    have hcb : cb = 0 := by rcases mul_eq_zero.1 h2 with h' | h'; exact absurd h' hsa; exact h'
    subst hcb
    have hsb : sb ≠ 0 := by intro h0; rw [h0] at hb; norm_num at hb
    have hcc : cc = 0 := by
      have : sa * sb * cc = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (mul_ne_zero hsa hsb)
      · exact h'
    right; refine ⟨rfl, rfl, hcc, by linarith⟩
  · subst hsb
    have hcb : cb ≠ 0 := by intro h0; rw [h0] at hb; norm_num at hb
    have hsa : sa = 0 := by rcases mul_eq_zero.1 h2 with h' | h'; exact h'; exact absurd h' hcb
    subst hsa
    have hca : ca ≠ 0 := by intro h0; rw [h0] at ha; norm_num at ha
    have hsc : sc = 0 := by
      have : ca * cb * sc = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (mul_ne_zero hca hcb)
      · exact h'
    left; refine ⟨rfl, rfl, hsc, by linarith⟩

/-- **Quasi-energy 0: exactly where.** -/
theorem re_eq_one_iff (a b c : ℝ) :
    (weyl ![a, b, c]).re = 1 ↔
      (Real.sin a = 0 ∧ Real.sin b = 0 ∧ Real.sin c = 0 ∧ Real.cos a * Real.cos b * Real.cos c = 1) ∨
      (Real.cos a = 0 ∧ Real.cos b = 0 ∧ Real.cos c = 0 ∧ Real.sin a * Real.sin b * Real.sin c = 1) := by
  rw [weyl_re]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  constructor
  · intro h
    exact key _ _ _ _ _ _ (Real.cos_sq_add_sin_sq a) (Real.cos_sq_add_sin_sq b)
      (Real.cos_sq_add_sin_sq c) h
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · rw [h1, h2, h3, h4]; ring
    · rw [h1, h2, h3, h4]; ring

/-- **Quasi-energy π: exactly where.** -/
theorem re_eq_neg_one_iff (a b c : ℝ) :
    (weyl ![a, b, c]).re = -1 ↔
      (Real.sin a = 0 ∧ Real.sin b = 0 ∧ Real.sin c = 0 ∧ Real.cos a * Real.cos b * Real.cos c = -1) ∨
      (Real.cos a = 0 ∧ Real.cos b = 0 ∧ Real.cos c = 0 ∧ Real.sin a * Real.sin b * Real.sin c = -1) := by
  rw [weyl_re]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  constructor
  · intro h
    have hk := key (-Real.cos a) (-Real.sin a) (Real.cos b) (Real.sin b) (Real.cos c) (Real.sin c)
      (by nlinarith [Real.cos_sq_add_sin_sq a]) (Real.cos_sq_add_sin_sq b) (Real.cos_sq_add_sin_sq c)
      (by linarith)
    rcases hk with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; exact ⟨by linarith, h2, h3, by linarith⟩
    · right; exact ⟨by linarith, h2, h3, by linarith⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · rw [h1, h2, h3, h4]; ring
    · rw [h1, h2, h3, h4]; ring

/-- A unit quaternion is `1` exactly when its real part is `1`. -/
theorem weyl_eq_one_iff_re (p : Fin 3 → ℝ) : weyl p = 1 ↔ (weyl p).re = 1 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have hn := weyl_normSq p
    rw [normSq_def'] at hn
    rw [h] at hn
    have q1 := sq_nonneg (weyl p).imI
    have q2 := sq_nonneg (weyl p).imJ
    have q3 := sq_nonneg (weyl p).imK
    have h1 : (weyl p).imI = 0 := by
      have : (weyl p).imI ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have h2 : (weyl p).imJ = 0 := by
      have : (weyl p).imJ ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have h3 : (weyl p).imK = 0 := by
      have : (weyl p).imK ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    ext <;> simp [h, h1, h2, h3]

/-- A unit quaternion is `−1` exactly when its real part is `−1`. -/
theorem weyl_eq_neg_one_iff_re (p : Fin 3 → ℝ) : weyl p = -1 ↔ (weyl p).re = -1 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have hn := weyl_normSq p
    rw [normSq_def'] at hn
    rw [h] at hn
    have q1 := sq_nonneg (weyl p).imI
    have q2 := sq_nonneg (weyl p).imJ
    have q3 := sq_nonneg (weyl p).imK
    have h1 : (weyl p).imI = 0 := by
      have : (weyl p).imI ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have h2 : (weyl p).imJ = 0 := by
      have : (weyl p).imJ ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have h3 : (weyl p).imK = 0 := by
      have : (weyl p).imK ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    ext <;> simp [h, h1, h2, h3]

/-! ## The count on the quarter-turn points

By `re_eq_one_iff` every massless point has, in each coordinate, `(cos, sin)` one of
`(1, 0), (0, 1), (−1, 0), (0, −1)`: the quarter turns `0, π/2, π, 3π/2`, numbered `0, 1, 2, 3`.
Adding two to a number is a half turn (`cos` and `sin` change sign). -/

/-- Cosine and sine of the quarter turns. -/
def cq : Fin 4 → ℤ := ![1, 0, -1, 0]
def sq : Fin 4 → ℤ := ![0, 1, 0, -1]

/-- The walk's half trace on the quarter-turn points. -/
def uq (n : Fin 4 × Fin 4 × Fin 4) : ℤ :=
  cq n.1 * cq n.2.1 * cq n.2.2 + sq n.1 * sq n.2.1 * sq n.2.2

/-- The reciprocal net of the body-centred net, on the quarter-turn points: half turns in two
coordinates. -/
def Lfcc : Finset (Fin 4 × Fin 4 × Fin 4) := {(0, 0, 0), (2, 2, 0), (2, 0, 2), (0, 2, 2)}

theorem quarter_shift_invariant : ∀ n : Fin 4 × Fin 4 × Fin 4,
    uq (n + (2, 2, 0)) = uq n ∧ uq (n + (2, 0, 2)) = uq n ∧ uq (n + (0, 2, 2)) = uq n := by decide

/-- **Quasi-energy 0: two classes**, of `0` and of `(π/2)³`; eight points of the cube. -/
theorem massless_zero : ∀ n : Fin 4 × Fin 4 × Fin 4,
    uq n = 1 ↔ (n ∈ Lfcc ∨ n - (1, 1, 1) ∈ Lfcc) := by decide

/-- **Quasi-energy π: two classes**, of `(π, 0, 0)` and of `(−π/2)³ = (3π/2)³`. -/
theorem massless_pi : ∀ n : Fin 4 × Fin 4 × Fin 4,
    uq n = -1 ↔ (n - (2, 0, 0) ∈ Lfcc ∨ n - (3, 3, 3) ∈ Lfcc) := by decide

/-- The two classes at each quasi-energy are different classes. -/
theorem classes_disjoint : ∀ n : Fin 4 × Fin 4 × Fin 4,
    ¬ (n ∈ Lfcc ∧ n - (1, 1, 1) ∈ Lfcc) ∧ ¬ (n - (2, 0, 0) ∈ Lfcc ∧ n - (3, 3, 3) ∈ Lfcc) := by
  decide

theorem cube_counts :
    (Finset.univ.filter (fun n => uq n = 1)).card = 8 ∧
    (Finset.univ.filter (fun n => uq n = -1)).card = 8 := by decide

/-! ## The slab -/

/-- **A mode that dies out on both sides.** `up n = ψ(n)`, `down n = ψ(−n)`; above the slab
`ψ(s+1) = A·ψ(s)`, below `ψ(s+1) = B·ψ(s)`. -/
theorem bound_mode_iff (A B : ℝ) :
    (∃ up down : ℕ → ℝ, (∀ n, up (n + 1) = A * up n) ∧ (∀ n, down n = B * down (n + 1)) ∧
      up 0 = down 0 ∧ up 0 ≠ 0 ∧ Tendsto up atTop (𝓝 0) ∧ Tendsto down atTop (𝓝 0)) ↔
      |A| < 1 ∧ 1 < |B| := by
  constructor
  · rintro ⟨up, down, hu, hd, h0, hne, tu, td⟩
    have hup : ∀ n, up n = A ^ n * up 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [hu, ih, pow_succ]; ring
    have hdown : ∀ n, down 0 = B ^ n * down n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [ih, hd n, pow_succ]; ring
    have hpos : 0 < |up 0| := abs_pos.2 hne
    constructor
    · by_contra hA
      push Not at hA
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 tu (|up 0|) hpos
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, hup, abs_mul, abs_pow] at this
      have : 1 ≤ |A| ^ N := one_le_pow₀ hA
      nlinarith
    · by_contra hB
      push Not at hB
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 td (|up 0|) hpos
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero] at h1
      have h2 := congrArg abs (hdown N)
      rw [abs_mul, abs_pow, ← h0] at h2
      have : |B| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg B) hB
      have : |B| ^ N * |down N| ≤ |down N| := by
        nlinarith [abs_nonneg (down N), pow_nonneg (abs_nonneg B) N]
      linarith
  · rintro ⟨hA, hB⟩
    have hB0 : B ≠ 0 := by intro h; rw [h, abs_zero] at hB; linarith
    refine ⟨fun n => A ^ n, fun n => B⁻¹ ^ n, fun n => by show A ^ (n + 1) = A * A ^ n; ring,
      fun n => by
        show B⁻¹ ^ n = B * B⁻¹ ^ (n + 1)
        rw [pow_succ, mul_comm B, mul_assoc, inv_mul_cancel₀ hB0, mul_one],
      by simp, by simp, tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA,
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one ?_⟩
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hB

/-- The slab rule's criterion for the one hand: `A = 1 − m − W` above, `B = 1 + m − W` below. -/
def bindsL (m W : ℝ) : Prop := |1 - m - W| < 1 ∧ 1 < |1 + m - W|

/-- The other hand (the adjoint rule `ψ(s) = (1 − M − W)·ψ(s+1)`). -/
def bindsR (m W : ℝ) : Prop := 1 < |1 - m - W| ∧ |1 + m - W| < 1

/-- **The other hand's bound mode.** With `ψ(s) = A·ψ(s+1)` above and `ψ(s) = B·ψ(s+1)` below,
`ψ(−n−1) = B⁻¹ψ(−n)` and `ψ(n) = Aψ(n+1)`: the first theorem with the two sides exchanged. -/
theorem bound_mode_iff_right (A B : ℝ) :
    (∃ up down : ℕ → ℝ, (∀ n, up n = A * up (n + 1)) ∧ (∀ n, down (n + 1) = B * down n) ∧
      up 0 = down 0 ∧ up 0 ≠ 0 ∧ Tendsto up atTop (𝓝 0) ∧ Tendsto down atTop (𝓝 0)) ↔
      |B| < 1 ∧ 1 < |A| := by
  rw [← bound_mode_iff B A]
  constructor
  · rintro ⟨up, down, h1, h2, h3, h4, h5, h6⟩
    exact ⟨down, up, h2, h1, h3.symm, h3 ▸ h4, h6, h5⟩
  · rintro ⟨up, down, h1, h2, h3, h4, h5, h6⟩
    exact ⟨down, up, h2, h1, h3.symm, h3 ▸ h4, h6, h5⟩

/-- **The criterion in closed form**, for `m > 0`: `|W| < m < 2 − W`. -/
theorem bindsL_iff {m W : ℝ} (hm : 0 < m) : bindsL m W ↔ |W| < m ∧ m < 2 - W := by
  unfold bindsL
  rw [abs_lt, lt_abs, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · exact absurd h3 (by linarith)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩

/-- **The other hand**, for `m > 0`: `|2 − W| < m < W`. -/
theorem bindsR_iff {m W : ℝ} (hm : 0 < m) : bindsR m W ↔ |2 - W| < m ∧ m < W := by
  unfold bindsR
  rw [lt_abs, abs_lt, abs_lt]
  constructor
  · rintro ⟨h1 | h1, ⟨h2, h3⟩⟩
    · exact absurd h1 (by linarith)
    · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Or.inr (by linarith), ⟨by linarith, by linarith⟩⟩

theorem not_both (m W : ℝ) : ¬ (bindsL m W ∧ bindsR m W) := by
  rintro ⟨⟨h1, _⟩, ⟨h3, _⟩⟩; linarith

/-- **The particle** (`W = 0`) binds the one hand exactly for `0 < m < 2`. -/
theorem physical_binds {m : ℝ} (hm : 0 < m) : bindsL m 0 ↔ m < 2 := by
  rw [bindsL_iff hm]; simp [hm]

theorem physical_right_never {m : ℝ} (hm : 0 < m) : ¬ bindsR m 0 := by
  rw [bindsR_iff hm]; rintro ⟨_, h⟩; linarith

/-- **Run 602's doubler** (`W = 2·1·(1/2) = 1`) binds neither hand, for every `m`. -/
theorem doubler_never_binds (m : ℝ) : ¬ bindsL m 1 ∧ ¬ bindsR m 1 := by
  unfold bindsL bindsR
  have e1 : (1 : ℝ) - m - 1 = -m := by ring
  have e2 : (1 : ℝ) + m - 1 = m := by ring
  rw [e1, e2, abs_neg]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro ⟨h1, h2⟩; linarith

/-- **The coefficient one is the threshold.** With the doubler's shift `W = r` (that is
`2·r·d`, `d = 1/2`), the doubler binds on no slab with `m > 0` exactly when `r ≥ 1`. -/
theorem threshold (r : ℝ) : (∀ m, 0 < m → ¬ bindsL m r) ↔ 1 ≤ r := by
  constructor
  · intro h
    by_contra hr
    push Not at hr
    have hlt : |r| < 2 - r := by
      rcases le_or_gt 0 r with h0 | h0
      · rw [abs_of_nonneg h0]; linarith
      · rw [abs_of_neg h0]; linarith
    have hpos : 0 < (|r| + (2 - r)) / 2 := by linarith [abs_nonneg r]
    apply h _ hpos
    rw [bindsL_iff hpos]
    constructor <;> linarith
  · intro hr m hm hb
    rw [bindsL_iff hm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)] at hb
    linarith [hb.1, hb.2]

/-- **Run 601's doublers of the cubic net** (`W = 2`): the other hand binds for every `0 < m < 2`. -/
theorem cubic_doubler_right_binds {m : ℝ} (hm : 0 < m) (h2 : m < 2) : bindsR m 2 := by
  rw [bindsR_iff hm]; simp [hm, h2]

/-! ## The mismatch share -/

/-- **The mean over the eight neighbours** of `(1 − cos (p·h))/2` is `(1 − cos p₀ cos p₁ cos p₂)/2`. -/
theorem mismatch_mean (a b c : ℝ) :
    ((1 - Real.cos (a + b + c)) / 2 + (1 - Real.cos (a + b - c)) / 2 + (1 - Real.cos (a - b + c)) / 2
      + (1 - Real.cos (a - b - c)) / 2 + (1 - Real.cos (-a + b + c)) / 2
      + (1 - Real.cos (-a + b - c)) / 2 + (1 - Real.cos (-a - b + c)) / 2
      + (1 - Real.cos (-a - b - c)) / 2) / 8 = (1 - Real.cos a * Real.cos b * Real.cos c) / 2 := by
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg]
  ring

/-- **`(1 − cos θ)/2` is the difference's share** in an event of two between the amounts `1` and
`e^{iθ}`: the difference `(1 − e^{iθ})/√2` has size squared `|1 − e^{iθ}|²/2`, out of the total `2`. -/
theorem diff_share (θ : ℝ) :
    (((1 - Real.cos θ) ^ 2 + (0 - Real.sin θ) ^ 2) / 2) / 2 = (1 - Real.cos θ) / 2 := by
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- The mismatch share at the four points. -/
theorem mismatch_values :
    (1 - Real.cos 0 * Real.cos 0 * Real.cos 0) / 2 = 0 ∧
    (1 - Real.cos (Real.pi / 2) * Real.cos (Real.pi / 2) * Real.cos (Real.pi / 2)) / 2 = 1 / 2 ∧
    (1 - Real.cos (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2))) / 2
      = 1 / 2 ∧
    (1 - Real.cos Real.pi * Real.cos 0 * Real.cos 0) / 2 = 1 := by
  simp only [Real.cos_zero, Real.cos_pi_div_two, Real.cos_neg, Real.cos_pi]
  norm_num

/-- A neighbour's step in quarter turns: `+1` or `−1` along each axis, as a number mod 4. -/
def sgn4 (i : Fin 2) : Fin 4 := if i = 0 then 1 else 3

/-- The doubler's square wave in whole bits: one where the quarter-turn phase is 0 or 1. -/
def bit (s : Fin 4) : Bool := decide (s.val < 2)

/-- **Whole bits at the doubler**: from every place exactly four of the eight neighbours disagree. -/
theorem bit_share_doubler : ∀ s : Fin 4,
    (Finset.univ.filter (fun h : Fin 2 × Fin 2 × Fin 2 =>
      bit (s + sgn4 h.1 + sgn4 h.2.1 + sgn4 h.2.2) ≠ bit s)).card = 4 := by decide

end

end Mixed.Particles.HandedSlab
