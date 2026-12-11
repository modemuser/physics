import TopDown.Body.SpeedLimit

/-!
# A wall that takes off what arrives sends back `(1 − v)/(1 + v)` of a body's squares (WAL-126) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-136
**Shows:**
- `speed_is_share_difference`: for a stationary state with `0 < m < π/2`, the share of its squares in `f` minus the share in `b` is `v = cos m·sin k/√(1 − cos² m·cos² k)`, the very value of `SpeedLimit.speed_formula` (also given there as the derivative of `E = arccos (cos m·cos k)`, the theorem `speed_is_derivative`).
- `back_over_forward`: the ratio `|b|²/|f|²` of the state is `(1 − v)/(1 + v)`. `speed_range`: for `0 < k < π` the speed is between `0` and `1`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WallSendsBack

open Complex

/-- **The amounts `(F, B)` of a stationary wave at one place** (wave number `k`, time factor
`e^{−iE}`): one tick of the plane wave, turn then move, gives the same amounts times `e^{−iE}`. -/
def Stationary (m k E : ℝ) (F B : ℂ) : Prop :=
  cexp (-(k * I)) * ((Real.cos m : ℂ) * F - I * (Real.sin m : ℂ) * B) = cexp (-(E * I)) * F ∧
  cexp (k * I) * (-I * (Real.sin m : ℂ) * F + (Real.cos m : ℂ) * B) = cexp (-(E * I)) * B

/-- The first equation of a stationary wave, with the phase moved across. -/
lemma first_eq (m k E : ℝ) (F B : ℂ)
    (h : cexp (-(k * I)) * ((Real.cos m : ℂ) * F - I * (Real.sin m : ℂ) * B)
      = cexp (-(E * I)) * F) :
    (cexp (((k - E : ℝ) : ℂ) * I) - (Real.cos m : ℂ)) * F = -I * (Real.sin m : ℂ) * B := by
  have e1 : cexp (k * I) * cexp (-(k * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have e2 : cexp (((k - E : ℝ) : ℂ) * I) = cexp (k * I) * cexp (-(E * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e2]
  linear_combination (-(cexp (k * I))) * h
    + ((Real.cos m : ℂ) * F - I * (Real.sin m : ℂ) * B) * e1

/-- Sizes: from the first equation, `sin² m·|B|² = (1 − 2 cos m·cos(k−E) + cos² m)·|F|²`. -/
lemma size_eq (m k E : ℝ) (F B : ℂ)
    (h : cexp (-(k * I)) * ((Real.cos m : ℂ) * F - I * (Real.sin m : ℂ) * B)
      = cexp (-(E * I)) * F) :
    Real.sin m ^ 2 * normSq B
      = (1 - 2 * Real.cos m * Real.cos (k - E) + Real.cos m ^ 2) * normSq F := by
  have h1 := congrArg normSq (first_eq m k E F B h)
  rw [normSq_mul, normSq_mul, normSq_mul, normSq_neg] at h1
  have hI : normSq I = 1 := by simp
  have hs : normSq ((Real.sin m : ℝ) : ℂ) = Real.sin m ^ 2 := by
    rw [normSq_ofReal]; ring
  have hw : normSq (cexp (((k - E : ℝ) : ℂ) * I) - (Real.cos m : ℂ))
      = 1 - 2 * Real.cos m * Real.cos (k - E) + Real.cos m ^ 2 := by
    rw [normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have := Real.sin_sq_add_cos_sq (k - E)
    nlinarith
  rw [hw, hI, hs] at h1
  linarith

/-- The same, for the second equation (the first one at `−k` with the amounts swapped). -/
lemma size_eq' (m k E : ℝ) (F B : ℂ)
    (h : cexp (k * I) * (-I * (Real.sin m : ℂ) * F + (Real.cos m : ℂ) * B)
      = cexp (-(E * I)) * B) :
    Real.sin m ^ 2 * normSq F
      = (1 - 2 * Real.cos m * Real.cos (-k - E) + Real.cos m ^ 2) * normSq B := by
  have h' : cexp (-(((-k : ℝ) : ℂ) * I)) * ((Real.cos m : ℂ) * B - I * (Real.sin m : ℂ) * F)
      = cexp (-(E * I)) * B := by
    have : -(((-k : ℝ) : ℂ) * I) = k * I := by push_cast; ring
    rw [this, ← h]; congr 1; ring
  exact size_eq m (-k) E B F h'

/-- Plain trig algebra: `cos E = cos m·cos k` makes `(1−c²)(sE − c·sk)` equal
`a·(sE + c·sk)`. -/
lemma key_alg (c ck sk cE sE : ℝ) (h1 : cE = c * ck) (h2 : sk ^ 2 + ck ^ 2 = 1)
    (h3 : sE ^ 2 + cE ^ 2 = 1) :
    (1 - c ^ 2) * (sE - c * sk) - (1 - 2 * c * (ck * cE + sk * sE) + c ^ 2) * (sE + c * sk) = 0 := by
  subst h1
  linear_combination (2 * c ^ 2 * sE) * h2 + (2 * c * sk) * h3

/-- The two size factors multiply to `sin⁴ m`. -/
lemma factors_mul (c ck sk cE sE : ℝ) (h1 : cE = c * ck) (h2 : sk ^ 2 + ck ^ 2 = 1)
    (h3 : sE ^ 2 + cE ^ 2 = 1) :
    (1 - 2 * c * (ck * cE + sk * sE) + c ^ 2) * (1 - 2 * c * (ck * cE - sk * sE) + c ^ 2)
      = (1 - c ^ 2) ^ 2 := by
  subst h1
  linear_combination (-4 * c ^ 2 * sE ^ 2) * h2 + (-4 * c ^ 2 * (1 - ck ^ 2)) * h3

section law

variable (m k : ℝ)

/-- The speed of `SpeedLimit.speed_formula`. -/
noncomputable def speed : ℝ := Real.cos m * Real.sin k / √(1 - (Real.cos m * Real.cos k) ^ 2)

/-- The energy: the root `E = arccos (cos m·cos k)` used in `SpeedLimit`. -/
noncomputable def energy : ℝ := Real.arccos (Real.cos m * Real.cos k)

lemma cos_energy (hm0 : 0 < m) (hm1 : m < Real.pi / 2) : Real.cos (energy m k) = Real.cos m * Real.cos k := by
  have hc0 : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm1⟩
  have hc1 : Real.cos m < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hm1.le hm0
  have := Real.abs_cos_le_one k
  unfold energy
  apply Real.cos_arccos <;> [skip; skip]
  · rw [abs_le] at this
    nlinarith [this.1, this.2]
  · rw [abs_le] at this
    nlinarith [this.1, this.2]

lemma sin_energy : Real.sin (energy m k) = √(1 - (Real.cos m * Real.cos k) ^ 2) := by
  unfold energy; exact Real.sin_arccos _

lemma sin_energy_pos (hm0 : 0 < m) (hm1 : m < Real.pi / 2) : 0 < Real.sin (energy m k) := by
  have hc0 : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm1⟩
  have hc1 : Real.cos m < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hm1.le hm0
  rw [sin_energy]
  apply Real.sqrt_pos.mpr
  have := Real.cos_sq_le_one k
  have h2 : (Real.cos m * Real.cos k) ^ 2 ≤ Real.cos m ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (Real.cos m)]
  nlinarith

lemma sin_m_pos (hm0 : 0 < m) (hm1 : m < Real.pi / 2) : 0 < Real.sin m :=
  Real.sin_pos_of_pos_of_lt_pi hm0 (by linarith [Real.pi_pos])

/-- **The speed is the derivative of the energy** (`SpeedLimit.speed_formula`). -/
theorem speed_is_derivative (hm0 : 0 < m) (hm1 : m < Real.pi / 2) :
    HasDerivAt (fun k => energy m k) (speed m k) k :=
  TopDown.Body.SpeedLimit.speed_formula m hm0 hm1 k

/-- The sent-back branch (wave number `−k`) has the speed `−v`. -/
theorem reflected_speed : speed m (-k) = -speed m k := by
  unfold speed; rw [Real.sin_neg, Real.cos_neg]; ring

/-- The sizes of one stationary state: `P = |F|²`, `Q = |B|²`,
`(P − Q)·sin E = cos m·sin k·(P + Q)`. -/
lemma share_core (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F B : ℂ)
    (h : Stationary m k (energy m k) F B) :
    (normSq F - normSq B) * Real.sin (energy m k)
      = Real.cos m * Real.sin k * (normSq F + normSq B) := by
  have hs := sin_m_pos m hm0 hm1
  have hs2 : Real.sin m ^ 2 ≠ 0 := by positivity
  have h1 := size_eq m k (energy m k) F B h.1
  have hcE := cos_energy m k hm0 hm1
  have hk2 := Real.sin_sq_add_cos_sq k
  have hE2 := Real.sin_sq_add_cos_sq (energy m k)
  have ha := key_alg (Real.cos m) (Real.cos k) (Real.sin k) (Real.cos (energy m k))
    (Real.sin (energy m k)) hcE hk2 hE2
  have hm2 : Real.sin m ^ 2 = 1 - Real.cos m ^ 2 := by
    have := Real.sin_sq_add_cos_sq m; linarith
  rw [Real.cos_sub] at h1
  have : Real.sin m ^ 2 * ((normSq F - normSq B) * Real.sin (energy m k)
      - Real.cos m * Real.sin k * (normSq F + normSq B)) = 0 := by
    rw [hm2]
    rw [hm2] at h1
    linear_combination (normSq F) * ha + (-(Real.sin (energy m k) + Real.cos m * Real.sin k)) * h1
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hs2
  · linarith

/-- **1. The speed is the share in `f` minus the share in `b`.** -/
theorem speed_is_share_difference (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F B : ℂ)
    (h : Stationary m k (energy m k) F B) (hne : F ≠ 0 ∨ B ≠ 0) :
    (normSq F - normSq B) / (normSq F + normSq B) = speed m k := by
  have hpos : 0 < normSq F + normSq B := by
    rcases hne with hF | hB
    · have := normSq_pos.mpr hF; nlinarith [normSq_nonneg B]
    · have := normSq_pos.mpr hB; nlinarith [normSq_nonneg F]
  have hsE := sin_energy_pos m k hm0 hm1
  have := share_core m k hm0 hm1 F B h
  unfold speed
  rw [← sin_energy]
  rw [div_eq_div_iff hpos.ne' hsE.ne']
  linarith

/-- A nonzero state has `F ≠ 0`. -/
lemma F_ne (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F B : ℂ)
    (h : Stationary m k (energy m k) F B) (hne : F ≠ 0 ∨ B ≠ 0) : F ≠ 0 := by
  intro hF
  have hs := sin_m_pos m hm0 hm1
  have h1 := size_eq m k (energy m k) F B h.1
  rw [hF] at h1
  simp at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hs.ne'
  · rcases hne with h2 | h2
    · exact h2 hF
    · exact h2 h1

/-- **2. Back over forward is `(1 − v)/(1 + v)`.** -/
theorem back_over_forward (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F B : ℂ)
    (h : Stationary m k (energy m k) F B) (hne : F ≠ 0 ∨ B ≠ 0) :
    normSq B / normSq F = (1 - speed m k) / (1 + speed m k) := by
  have hF := normSq_pos.mpr (F_ne m k hm0 hm1 F B h hne)
  have hv := speed_is_share_difference m k hm0 hm1 F B h hne
  have hpos : 0 < normSq F + normSq B := by nlinarith [normSq_nonneg B]
  have h1v : 0 < 1 + speed m k := by
    rw [← hv]
    have : 1 + (normSq F - normSq B) / (normSq F + normSq B)
        = 2 * normSq F / (normSq F + normSq B) := by field_simp; ring
    rw [this]; positivity
  rw [div_eq_div_iff hF.ne' h1v.ne']
  rw [← hv]
  field_simp
  ring

/-- **3. The hand step `|r r'| = 1`**: the arriving branch (`k`) and the sent-back branch
(`−k`, same `E`) have `|B|²·|B'|² = |F|²·|F'|²`. -/
theorem product_of_sizes (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F B F' B' : ℂ)
    (h : Stationary m k (energy m k) F B) (h' : Stationary m (-k) (energy m k) F' B') :
    normSq B * normSq B' = normSq F * normSq F' := by
  have hs := sin_m_pos m hm0 hm1
  have hs4 : Real.sin m ^ 2 * Real.sin m ^ 2 ≠ 0 := by positivity
  have h1 := size_eq m k (energy m k) F B h.1
  have h2 := size_eq m (-k) (energy m k) F' B' h'.1
  have hcE := cos_energy m k hm0 hm1
  have hk2 := Real.sin_sq_add_cos_sq k
  have hE2 := Real.sin_sq_add_cos_sq (energy m k)
  have hf := factors_mul (Real.cos m) (Real.cos k) (Real.sin k) (Real.cos (energy m k))
    (Real.sin (energy m k)) hcE hk2 hE2
  have hm2 : Real.sin m ^ 2 = 1 - Real.cos m ^ 2 := by
    have := Real.sin_sq_add_cos_sq m; linarith
  rw [Real.cos_sub] at h1
  have e2 : Real.cos (-k - energy m k)
      = Real.cos k * Real.cos (energy m k) - Real.sin k * Real.sin (energy m k) := by
    rw [show -k - energy m k = -(k + energy m k) by ring, Real.cos_neg, Real.cos_add]
  rw [e2] at h2
  have : (Real.sin m ^ 2 * Real.sin m ^ 2) * (normSq B * normSq B' - normSq F * normSq F') = 0 := by
    have hh : (Real.sin m ^ 2 * normSq B) * (Real.sin m ^ 2 * normSq B')
        = ((1 - 2 * Real.cos m * (Real.cos k * Real.cos (energy m k)
            + Real.sin k * Real.sin (energy m k)) + Real.cos m ^ 2) * normSq F) *
          ((1 - 2 * Real.cos m * (Real.cos k * Real.cos (energy m k)
            - Real.sin k * Real.sin (energy m k)) + Real.cos m ^ 2) * normSq F') := by
      rw [h1, h2]
    have hf' : (1 - 2 * Real.cos m * (Real.cos k * Real.cos (energy m k)
          + Real.sin k * Real.sin (energy m k)) + Real.cos m ^ 2) *
        (1 - 2 * Real.cos m * (Real.cos k * Real.cos (energy m k)
          - Real.sin k * Real.sin (energy m k)) + Real.cos m ^ 2) = (Real.sin m ^ 2) ^ 2 := by
      rw [hm2]; exact hf
    linear_combination hh + (normSq F * normSq F') * hf'
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hs4
  · linarith

/-- **4. The wall.** The wall takes off what arrives at the last place, so the back-going
amounts of the arriving branch (`k`) and the sent-back branch (`−k`) there add to nothing
(`hwall`, put in). Then the squares sent back over the squares that arrive are `|B|²/|F|²`,
which is `(1 − v)/(1 + v)`. -/
theorem wall_sends_back (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F B F' B' : ℂ)
    (h : Stationary m k (energy m k) F B) (h' : Stationary m (-k) (energy m k) F' B')
    (hne : F ≠ 0 ∨ B ≠ 0) (hwall : B + B' = 0) :
    (normSq F' + normSq B') / (normSq F + normSq B) = (1 - speed m k) / (1 + speed m k) := by
  have hF := normSq_pos.mpr (F_ne m k hm0 hm1 F B h hne)
  have hB' : B' = -B := by linear_combination hwall
  have hprod := product_of_sizes m k hm0 hm1 F B F' B' h h'
  have hn : normSq B' = normSq B := by rw [hB', normSq_neg]
  have hpos : 0 < normSq F + normSq B := by nlinarith [normSq_nonneg B]
  rw [← back_over_forward m k hm0 hm1 F B h hne, hn]
  rw [div_eq_div_iff hpos.ne' hF.ne']
  rw [hn] at hprod
  nlinarith [hprod]

/-- **7a. The ends and the range.** -/
theorem ends : (1 - (1 : ℝ)) / (1 + 1) = 0 ∧ (1 - (0 : ℝ)) / (1 + 0) = 1 := by
  constructor <;> norm_num

theorem share_between (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    0 ≤ (1 - v) / (1 + v) ∧ (1 - v) / (1 + v) ≤ 1 := by
  have : 0 < 1 + v := by linarith
  constructor
  · exact div_nonneg (by linarith) this.le
  · rw [div_le_one this]; linarith

/-- The speed is positive for `0 < k < π`, and below one. -/
theorem speed_range (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (hk0 : 0 < k) (hk1 : k < Real.pi) :
    0 < speed m k ∧ speed m k < 1 := by
  have hc0 : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hm1⟩
  have hc1 : Real.cos m < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hm1.le hm0
  have hsk : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hk1
  have hsE := sin_energy_pos m k hm0 hm1
  rw [sin_energy] at hsE
  have hv : 0 < speed m k := by unfold speed; positivity
  have hle : |speed m k| ≤ Real.cos m := TopDown.Body.SpeedLimit.speed_le m k hc0.le hc1
  rw [abs_of_pos hv] at hle
  exact ⟨hv, by linarith⟩

end law

/-- A stationary light amount: `e^{ik}·X = e^{−ik}·X` with `0 < k < π` forces `X = 0`. -/
lemma phase_zero (k : ℝ) (hk0 : 0 < k) (hk1 : k < Real.pi) (X : ℂ)
    (h : cexp (k * I) * X = cexp (-(k * I)) * X) : X = 0 := by
  have hsk : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hk1
  have e3 : (cexp (k * I) - cexp (((-k : ℝ) : ℂ) * I)) * X = 0 := by
    have : cexp (((-k : ℝ) : ℂ) * I) = cexp (-(k * I)) := by congr 1; push_cast; ring
    rw [this]; linear_combination h
  rcases mul_eq_zero.mp e3 with h0 | h0
  · exfalso
    have him := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im] at him
    have : (cexp (((-k : ℝ) : ℂ) * I)).im = Real.sin (-k) := Complex.exp_ofReal_mul_I_im _
    rw [this, Real.sin_neg] at him
    simp at him
    linarith
  · exact h0

/-- **6. Light.** At `m = 0` the turn is nothing. For a stationary state with `0 < k < π`
(time factor `e^{−ik}`, since `cos E = cos k`, `E = k`) the back-going amount is nothing;
for the sent-back branch (`−k`) the forward amount is nothing, and with the wall
(`B + B' = 0`) the whole sent-back branch is nothing. -/
theorem light_nothing_back (k : ℝ) (hk0 : 0 < k) (hk1 : k < Real.pi)
    (F B F' B' : ℂ) (h : Stationary 0 k k F B) (h' : Stationary 0 (-k) k F' B')
    (hwall : B + B' = 0) : B = 0 ∧ B' = 0 ∧ F' = 0 := by
  have hB : B = 0 := by
    have h2 := h.2
    simp only [Real.sin_zero, Real.cos_zero, ofReal_zero, ofReal_one, mul_zero, zero_mul,
      zero_add, one_mul] at h2
    exact phase_zero k hk0 hk1 B h2
  have hF' : F' = 0 := by
    have h1 := h'.1
    simp only [Real.sin_zero, Real.cos_zero, ofReal_zero, ofReal_one, mul_zero, zero_mul,
      sub_zero, one_mul, ofReal_neg, neg_mul, neg_neg] at h1
    exact phase_zero k hk0 hk1 F' h1
  refine ⟨hB, ?_, hF'⟩
  rw [hB] at hwall; simpa using hwall

end TopDown.Horizon.WallSendsBack
