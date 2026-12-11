import Mathlib
import TopDown.Horizon.WallSendsBack
import TopDown.Einstein.LightConeCounts
import TopDown.Dynamics.Field.Shares

/-!
# The two parts of a plane wave of the walk, exactly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-126
**Shows:**
- amounts of an eigenvector for `e^{−iE}`; `f = |F|²/(|F|²+|G|²)`, `b = |G|²/(|F|²+|G|²)`):
- `eigenvector_exists`: the eigenvector exists for every `k` (so the rest is not about nothing): `F = sin m`, `G = i(e^{i(k−E)} − cos m)`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.MovingParts

open Complex TopDown.Horizon.WallSendsBack

/-! ### The step on a line, and its action on a plane wave -/

/-- the right-going amount after one tick: the coin, then one link right -/
noncomputable def stepA (m : ℝ) (a b : ℤ → ℂ) (x : ℤ) : ℂ :=
  (Real.cos m : ℂ) * a (x - 1) - I * (Real.sin m : ℂ) * b (x - 1)

/-- the left-going amount after one tick: the coin, then one link left -/
noncomputable def stepB (m : ℝ) (a b : ℤ → ℂ) (x : ℤ) : ℂ :=
  -I * (Real.sin m : ℂ) * a (x + 1) + (Real.cos m : ℂ) * b (x + 1)

/-- the plane wave `e^{ikx}` -/
noncomputable def ph (k : ℝ) (x : ℤ) : ℂ := cexp (((k * x : ℝ) : ℂ) * I)

theorem ph_pred (k : ℝ) (x : ℤ) : ph k (x - 1) = ph k x * cexp (-(k * I)) := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_succ (k : ℝ) (x : ℤ) : ph k (x + 1) = ph k x * cexp (k * I) := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **The step on a plane wave** is the momentum form `Stationary` uses. -/
theorem step_on_wave (m k : ℝ) (F G : ℂ) (x : ℤ) :
    stepA m (fun y => F * ph k y) (fun y => G * ph k y) x
      = ph k x * (cexp (-(k * I)) * ((Real.cos m : ℂ) * F - I * (Real.sin m : ℂ) * G)) ∧
    stepB m (fun y => F * ph k y) (fun y => G * ph k y) x
      = ph k x * (cexp (k * I) * (-I * (Real.sin m : ℂ) * F + (Real.cos m : ℂ) * G)) := by
  constructor
  · unfold stepA; simp only [ph_pred]; ring
  · unfold stepB; simp only [ph_succ]; ring

/-- `Stationary` is the step returning the plane wave times `e^{−iE}`. -/
theorem stationary_iff_step (m k E : ℝ) (F G : ℂ) :
    Stationary m k E F G ↔ ∀ x : ℤ,
      stepA m (fun y => F * ph k y) (fun y => G * ph k y) x = cexp (-(E * I)) * (F * ph k x) ∧
      stepB m (fun y => F * ph k y) (fun y => G * ph k y) x = cexp (-(E * I)) * (G * ph k x) := by
  have hne : ∀ x, ph k x ≠ 0 := fun x => Complex.exp_ne_zero _
  constructor
  · rintro ⟨h1, h2⟩ x
    rw [(step_on_wave m k F G x).1, (step_on_wave m k F G x).2, h1, h2]
    constructor <;> ring
  · intro h
    have := h 0
    rw [(step_on_wave m k F G 0).1, (step_on_wave m k F G 0).2] at this
    have h0 : ph k 0 = 1 := by simp [ph]
    rw [h0] at this
    obtain ⟨a, b⟩ := this
    constructor
    · simpa using a
    · simpa using b

/-! ### Real trigonometric algebra -/

section alg
variable {m k : ℝ}

theorem sinE_pos (hm0 : 0 < m) (hm1 : m < Real.pi / 2) : 0 < Real.sin (energy m k) :=
  sin_energy_pos m k hm0 hm1

theorem speed_eq :
    speed m k = Real.cos m * Real.sin k / Real.sin (energy m k) := by
  unfold speed; rw [sin_energy]

/-- **(v)** `1 − v² = sin² m / sin² E`. -/
theorem one_sub_v_sq (hm0 : 0 < m) (hm1 : m < Real.pi / 2) :
    1 - speed m k ^ 2 = Real.sin m ^ 2 / Real.sin (energy m k) ^ 2 := by
  rw [speed_eq]
  exact TopDown.Einstein.LightConeCounts.root_is_sin_ratio m k (energy m k) (cos_energy m k hm0 hm1)
    (sinE_pos hm0 hm1).ne'

end alg

/-! ### The eigenvector and its two squares -/

section eig
variable {m k : ℝ}

/-- the shares of the squares -/
noncomputable def fShare (F G : ℂ) : ℝ := normSq F / (normSq F + normSq G)
noncomputable def bShare (F G : ℂ) : ℝ := normSq G / (normSq F + normSq G)

theorem tot_pos (F G : ℂ) (hne : F ≠ 0 ∨ G ≠ 0) : 0 < normSq F + normSq G := by
  rcases hne with hF | hB
  · have := normSq_pos.mpr hF; nlinarith [normSq_nonneg G]
  · have := normSq_pos.mpr hB; nlinarith [normSq_nonneg F]

/-- **The eigenvector exists** for every `k` (`0 < m < π/2`): `F = sin m`, `G = i(e^{i(k−E)} − cos m)`. -/
theorem eigenvector_exists (hm0 : 0 < m) (hm1 : m < Real.pi / 2) :
    Stationary m k (energy m k) (Real.sin m : ℂ)
      (I * (cexp (((k - energy m k : ℝ) : ℂ) * I) - (Real.cos m : ℂ))) := by
  set E := energy m k with hE
  have hcE := cos_energy m k hm0 hm1
  rw [← hE] at hcE
  have hs : (Real.sin m : ℂ) ≠ 0 := by exact_mod_cast (sin_m_pos m hm0 hm1).ne'
  -- exponential facts
  set u := cexp (k * I) with hu
  set v := cexp (-(k * I)) with hv
  set z := cexp (E * I) with hz
  set y := cexp (-(E * I)) with hy
  have huv : u * v = 1 := by rw [hu, hv, ← Complex.exp_add]; simp
  have hzy : z * y = 1 := by rw [hz, hy, ← Complex.exp_add]; simp
  have hw : cexp (((k - E : ℝ) : ℂ) * I) = u * y := by
    rw [hu, hy, ← Complex.exp_add]; congr 1; push_cast; ring
  -- 2 cos k and 2 cos E
  have hck : u + v = 2 * (Real.cos k : ℂ) := by
    rw [hu, hv]
    have := Complex.two_cos (k : ℂ)
    rw [show (Real.cos k : ℂ) = Complex.cos (k : ℂ) from (Complex.ofReal_cos k)]
    rw [this]; ring_nf
  have hcE2 : z + y = 2 * (Real.cos E : ℂ) := by
    rw [hz, hy]
    rw [show (Real.cos E : ℂ) = Complex.cos (E : ℂ) from (Complex.ofReal_cos E)]
    rw [Complex.two_cos]; ring_nf
  have hcEc : (Real.cos E : ℂ) = (Real.cos m : ℂ) * (Real.cos k : ℂ) := by exact_mod_cast hcE
  have hsc : (Real.sin m : ℂ) ^ 2 + (Real.cos m : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq m
  rw [hw]
  constructor
  · linear_combination ((Real.sin m : ℂ) * y) * huv
      - (v * (Real.sin m : ℂ) * (u * y - (Real.cos m : ℂ))) * Complex.I_sq
  · linear_combination I * (u * y * ((Real.cos m : ℂ) * hck - hcE2 - 2 * hcEc)
      - (Real.cos m : ℂ) * y * huv + u * hzy - u * hsc)

/-! ### The two squares -/

theorem f_add_b (F G : ℂ) (hne : F ≠ 0 ∨ G ≠ 0) : fShare F G + bShare F G = 1 := by
  have := (tot_pos F G hne).ne'
  unfold fShare bShare; field_simp

/-- **(i)** `f − b = v` (WAL-136, `speed_is_share_difference`). -/
theorem f_sub_b (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    fShare F G - bShare F G = speed m k := by
  rw [← speed_is_share_difference m k hm0 hm1 F G h hne]
  unfold fShare bShare; rw [← sub_div]

theorem f_eq (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    fShare F G = (1 + speed m k) / 2 := by
  have h1 := f_add_b F G hne
  have h2 := f_sub_b hm0 hm1 F G h hne
  linarith

theorem b_eq (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    bShare F G = (1 - speed m k) / 2 := by
  have h1 := f_add_b F G hne
  have h2 := f_sub_b hm0 hm1 F G h hne
  linarith

/-- **(ii)** `4 f b = 1 − v²`: STA-011's `4αω = 1 − u²` for the shares `f`, `b`. -/
theorem four_fb (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    4 * (fShare F G * bShare F G) = 1 - speed m k ^ 2 := by
  rw [f_eq hm0 hm1 F G h hne, b_eq hm0 hm1 F G h hne]; ring

/-- **(ii)** `2√(f b) = √(1 − v²)`, by `Shares.geometric_mean`. -/
theorem two_sqrt_fb_eq_root (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    2 * √(fShare F G * bShare F G) = √(1 - speed m k ^ 2) := by
  rw [f_eq hm0 hm1 F G h hne, b_eq hm0 hm1 F G h hne, mul_comm ((1 + speed m k) / 2)]
  exact TopDown.Dynamics.Field.Shares.geometric_mean (speed m k)

/-- **(ii)** `2√(f b) = sin m / sin E`. -/
theorem two_sqrt_fb_eq_sin (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    2 * √(fShare F G * bShare F G) = Real.sin m / Real.sin (energy m k) := by
  rw [two_sqrt_fb_eq_root hm0 hm1 F G h hne, one_sub_v_sq hm0 hm1, ← div_pow]
  exact Real.sqrt_sq (div_nonneg (sin_m_pos m hm0 hm1).le (sinE_pos hm0 hm1 (k := k)).le)

/-- **(ii)** `4 f b = sin² m / sin² E`. -/
theorem four_fb_sin (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    4 * (fShare F G * bShare F G) = Real.sin m ^ 2 / Real.sin (energy m k) ^ 2 := by
  rw [four_fb hm0 hm1 F G h hne, one_sub_v_sq hm0 hm1]

/-! ### The meeting `2 conj F · G` -/

theorem meet_key (F G : ℂ) (h : Stationary m k (energy m k) F G) :
    (Real.sin m : ℂ) * ((starRingEnd ℂ) F * G)
      = I * (cexp (((k - energy m k : ℝ) : ℂ) * I) - (Real.cos m : ℂ)) * (normSq F : ℂ) := by
  have h1 := first_eq m k (energy m k) F G h.1
  have hmc := Complex.mul_conj F
  linear_combination (-I * (starRingEnd ℂ) F) * h1
    + ((Real.sin m : ℂ) * ((starRingEnd ℂ) F * G)) * Complex.I_sq
    + (I * (cexp (((k - energy m k : ℝ) : ℂ) * I) - (Real.cos m : ℂ))) * hmc

theorem meet_re_key (F G : ℂ) (h : Stationary m k (energy m k) F G) :
    Real.sin m * ((starRingEnd ℂ) F * G).re = Real.sin (energy m k - k) * normSq F := by
  have := congrArg Complex.re (meet_key F G h)
  generalize (starRingEnd ℂ) F * G = M at this ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_zero, zero_mul, sub_zero, zero_sub, zero_add, one_mul] at this
  rw [show Real.sin (energy m k - k) = -Real.sin (k - energy m k) by
    rw [← Real.sin_neg]; congr 1; ring]
  linarith

theorem meet_im_key (F G : ℂ) (h : Stationary m k (energy m k) F G) :
    Real.sin m * ((starRingEnd ℂ) F * G).im
      = (Real.cos (k - energy m k) - Real.cos m) * normSq F := by
  have := congrArg Complex.im (meet_key F G h)
  generalize (starRingEnd ℂ) F * G = M at this ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_zero, zero_mul, sub_zero, zero_sub, zero_add, one_mul] at this
  linarith

/-- the squares of `f` in terms of the total: `2 sin E · |F|² = (|F|²+|G|²)(sin E + cos m sin k)` -/
theorem twoP (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) :
    2 * Real.sin (energy m k) * normSq F
      = (normSq F + normSq G) * (Real.sin (energy m k) + Real.cos m * Real.sin k) := by
  have := share_core m k hm0 hm1 F G h
  linarith

/-- **(iii)** the real part of the meeting: `2 Re(conj F·G)/(|F|²+|G|²) = cos k · sin m / sin E`. -/
theorem meeting_re (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    2 * ((starRingEnd ℂ) F * G).re / (normSq F + normSq G)
      = Real.cos k * Real.sin m / Real.sin (energy m k) := by
  have hT := (tot_pos F G hne).ne'
  have hsE := (sinE_pos hm0 hm1 (k := k)).ne'
  have hs := (sin_m_pos m hm0 hm1).ne'
  rw [div_eq_div_iff hT hsE]
  have h1 := meet_re_key F G h
  have h2 := twoP hm0 hm1 F G h
  have hcE := cos_energy m k hm0 hm1
  have hE2 := Real.sin_sq_add_cos_sq (energy m k)
  have hk2 := Real.sin_sq_add_cos_sq k
  have hm2 := Real.sin_sq_add_cos_sq m
  rw [Real.sin_sub, hcE] at h1
  apply mul_left_cancel₀ hs
  have e1 : Real.sin m * (2 * ((starRingEnd ℂ) F * G).re * Real.sin (energy m k))
      = 2 * Real.sin (energy m k) * (Real.sin m * ((starRingEnd ℂ) F * G).re) := by ring
  rw [e1, h1]
  have e2 : 2 * Real.sin (energy m k) * ((Real.sin (energy m k) * Real.cos k
      - Real.cos m * Real.cos k * Real.sin k) * normSq F)
      = (Real.sin (energy m k) * Real.cos k - Real.cos m * Real.cos k * Real.sin k)
        * (2 * Real.sin (energy m k) * normSq F) := by ring
  rw [e2, h2]
  have hmain : (Real.sin (energy m k) * Real.cos k - Real.cos m * Real.cos k * Real.sin k)
      * (Real.sin (energy m k) + Real.cos m * Real.sin k)
      = Real.cos k * Real.sin m ^ 2 := by
    have hE2' : Real.sin (energy m k) ^ 2 = 1 - Real.cos m ^ 2 * Real.cos k ^ 2 := by
      have := hE2; rw [hcE] at this; linear_combination this
    linear_combination (Real.cos k) * hE2' - (Real.cos k * Real.cos m ^ 2) * hk2
      - (Real.cos k) * hm2
  linear_combination (normSq F + normSq G) * hmain

/-- **(iii)** the imaginary part: `2 Im(conj F·G)/(|F|²+|G|²) = sin k · sin m / sin E`. -/
theorem meeting_im (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    2 * ((starRingEnd ℂ) F * G).im / (normSq F + normSq G)
      = Real.sin k * Real.sin m / Real.sin (energy m k) := by
  have hT := (tot_pos F G hne).ne'
  have hsE := (sinE_pos hm0 hm1 (k := k)).ne'
  have hs := (sin_m_pos m hm0 hm1).ne'
  rw [div_eq_div_iff hT hsE]
  have h1 := meet_im_key F G h
  have h2 := twoP hm0 hm1 F G h
  have hcE := cos_energy m k hm0 hm1
  have hE2 := Real.sin_sq_add_cos_sq (energy m k)
  have hk2 := Real.sin_sq_add_cos_sq k
  have hm2 := Real.sin_sq_add_cos_sq m
  rw [Real.cos_sub, hcE] at h1
  apply mul_left_cancel₀ hs
  have e1 : Real.sin m * (2 * ((starRingEnd ℂ) F * G).im * Real.sin (energy m k))
      = 2 * Real.sin (energy m k) * (Real.sin m * ((starRingEnd ℂ) F * G).im) := by ring
  rw [e1, h1]
  have e2 : 2 * Real.sin (energy m k) * ((Real.cos k * (Real.cos m * Real.cos k)
      + Real.sin k * Real.sin (energy m k) - Real.cos m) * normSq F)
      = (Real.cos k * (Real.cos m * Real.cos k)
      + Real.sin k * Real.sin (energy m k) - Real.cos m)
        * (2 * Real.sin (energy m k) * normSq F) := by ring
  rw [e2, h2]
  have hmain : (Real.cos k * (Real.cos m * Real.cos k)
      + Real.sin k * Real.sin (energy m k) - Real.cos m)
      * (Real.sin (energy m k) + Real.cos m * Real.sin k)
      = Real.sin k * Real.sin m ^ 2 := by
    have hE2' : Real.sin (energy m k) ^ 2 = 1 - Real.cos m ^ 2 * Real.cos k ^ 2 := by
      have := hE2; rw [hcE] at this; linear_combination this
    linear_combination (Real.sin k) * hE2' + (Real.cos m * Real.sin (energy m k)) * hk2
      - (Real.sin k) * hm2
  linear_combination (normSq F + normSq G) * hmain

/-- the meeting has size `sin m / sin E = 2√(f b)`: its two parts' squares add to the square of that. -/
theorem meeting_size (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    (2 * ((starRingEnd ℂ) F * G).re / (normSq F + normSq G)) ^ 2
      + (2 * ((starRingEnd ℂ) F * G).im / (normSq F + normSq G)) ^ 2
      = (2 * √(fShare F G * bShare F G)) ^ 2 := by
  rw [meeting_re hm0 hm1 F G h hne, meeting_im hm0 hm1 F G h hne,
    two_sqrt_fb_eq_sin hm0 hm1 F G h hne]
  have hsE := (sinE_pos hm0 hm1 (k := k)).ne'
  have hk2 := Real.sin_sq_add_cos_sq k
  field_simp
  linear_combination (Real.sin m ^ 2) * hk2

/-- **(iii)** `2 conj F·G/(|F|²+|G|²) = (sin m/sin E)·e^{ik}`: the relative phase of the two parts is `k`. -/
theorem meeting_is_phase (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    2 * ((starRingEnd ℂ) F * G) / ((normSq F + normSq G : ℝ) : ℂ)
      = ((Real.sin m / Real.sin (energy m k) : ℝ) : ℂ) * cexp ((k : ℂ) * I) := by
  have hTr := (tot_pos F G hne).ne'
  have hT : ((normSq F + normSq G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTr
  have hsE := (sinE_pos hm0 hm1 (k := k)).ne'
  have hre := meeting_re hm0 hm1 F G h hne
  have him := meeting_im hm0 hm1 F G h hne
  rw [div_eq_iff hTr] at hre him
  generalize (starRingEnd ℂ) F * G = M at *
  have hre' : 2 * (M.re : ℂ) = ((Real.sin m / Real.sin (energy m k) : ℝ) : ℂ) * (Real.cos k : ℂ)
      * ((normSq F + normSq G : ℝ) : ℂ) := by
    have : 2 * M.re = Real.sin m / Real.sin (energy m k) * Real.cos k * (normSq F + normSq G) := by
      rw [hre]; ring
    exact_mod_cast this
  have him' : 2 * (M.im : ℂ) = ((Real.sin m / Real.sin (energy m k) : ℝ) : ℂ) * (Real.sin k : ℂ)
      * ((normSq F + normSq G : ℝ) : ℂ) := by
    have : 2 * M.im = Real.sin m / Real.sin (energy m k) * Real.sin k * (normSq F + normSq G) := by
      rw [him]; ring
    exact_mod_cast this
  have hM : M = (M.re : ℂ) + (M.im : ℂ) * I := (Complex.re_add_im M).symm
  have hex : cexp ((k : ℂ) * I) = (Real.cos k : ℂ) + (Real.sin k : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hex, div_eq_iff hT, hM]
  linear_combination hre' + I * him'

/-! ### (iv) the share turned by the coin -/

/-- **(iv)** the coin's off-diagonal part carries `sin² m` of the squares of any `F`, `G`. -/
theorem turned_share (m : ℝ) (F G : ℂ) (hne : F ≠ 0 ∨ G ≠ 0) :
    (normSq (-I * (Real.sin m : ℂ) * G) + normSq (-I * (Real.sin m : ℂ) * F))
        / (normSq F + normSq G) = Real.sin m ^ 2 := by
  have hT := (tot_pos F G hne).ne'
  have hI : normSq I = 1 := by simp
  have hs : normSq ((Real.sin m : ℝ) : ℂ) = Real.sin m ^ 2 := by
    rw [normSq_ofReal]; ring
  rw [normSq_mul, normSq_mul, normSq_mul, normSq_mul, normSq_neg, hI, hs]
  field_simp; ring

end eig

end TopDown.Body.MovingParts
