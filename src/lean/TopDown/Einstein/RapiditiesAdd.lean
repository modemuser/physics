import Mathlib
import TopDown.Body.BodyTwoAmounts
import TopDown.Body.MovingParts

/-!
# The boost as the maps that keep the product of the two light-cone counts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-127
**Shows:**
- `keeps_product_iff`: the linear maps `(a, b) ↦ (p a + q b, r a + s b)` with `p > 0`, `s > 0` that keep `a·b` for all `a, b` are exactly `q = 0`, `r = 0`, `s = 1/p`: that is `(a, b) ↦ (k a, b/k)`, `k = p > 0`. (Why linear is put in: `nonlinear_keeps_product` shows that without it many maps keep the product, e.g.
- `boost_form`: in `(t, x)` the map `(a, b) ↦ (k a, b/k)` is `t' = γ(t - u x)`, `x' = γ(x - u t)` with `u = (k² - 1)/(k² + 1)`, `γ = (k + 1/k)/2`, `γ² (1 - u²) = 1`, `γ > 0`, `|u| < 1`; and `k² = (1 + u)/(1 - u)` (`factor_sq`, `speed_lt_one`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.RapiditiesAdd

open Real

/-! ### The maps that keep the product -/

/-- the linear maps of the pair of counts that keep the product (hypothesis, put in): exactly the
`(k a, b/k)` -/
theorem keeps_product_iff (p q r s : ℝ) (hp : 0 < p) (hs : 0 < s) :
    (∀ a b : ℝ, (p * a + q * b) * (r * a + s * b) = a * b) ↔ (q = 0 ∧ r = 0 ∧ s = 1 / p) := by
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    have hr : r = 0 := by
      have : p * r = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp.ne'
      · exact h
    have hq : q = 0 := by
      have : q * s = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hs.ne'
    subst hr; subst hq
    refine ⟨rfl, rfl, ?_⟩
    have : p * s = 1 := by nlinarith
    field_simp; linarith
  · rintro ⟨rfl, rfl, rfl⟩ a b
    field_simp
    ring

/-- without linearity many maps keep the product: the class has to be put in -/
theorem nonlinear_keeps_product (a b : ℝ) (ha : a ≠ 0) :
    a ^ 3 * (b / a ^ 2) = a * b := by
  field_simp

/-! ### The boost, in light-cone counts and in `(t, x)` -/

/-- the map `(a, b) ↦ (k a, b / k)` -/
noncomputable def lc (k : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ := (k * ab.1, ab.2 / k)

/-- the speed belonging to the factor `k` -/
noncomputable def speed (k : ℝ) : ℝ := (k ^ 2 - 1) / (k ^ 2 + 1)

/-- `γ` of the factor `k` -/
noncomputable def gam (k : ℝ) : ℝ := (k + 1 / k) / 2

theorem lc_keeps_product (k : ℝ) (hk : k ≠ 0) (ab : ℝ × ℝ) :
    (lc k ab).1 * (lc k ab).2 = ab.1 * ab.2 := by
  unfold lc; simp only; field_simp

theorem speed_lt_one {k : ℝ} (hk : 0 < k) : |speed k| < 1 := by
  unfold speed
  have h : 0 < k ^ 2 + 1 := by positivity
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ h]; nlinarith [sq_nonneg k, pow_pos hk 2]
  · rw [div_lt_one h]; linarith

/-- `k² = (1 + u)/(1 - u)` -/
theorem factor_sq {k : ℝ} (hk : 0 < k) :
    k ^ 2 = (1 + speed k) / (1 - speed k) := by
  have h : 0 < k ^ 2 + 1 := by positivity
  have h1 : 1 - speed k = 2 / (k ^ 2 + 1) := by unfold speed; field_simp; ring
  have h2 : 1 + speed k = 2 * k ^ 2 / (k ^ 2 + 1) := by unfold speed; field_simp; ring
  rw [h1, h2]; field_simp

theorem gam_pos {k : ℝ} (hk : 0 < k) : 0 < gam k := by unfold gam; positivity

theorem gam_sq {k : ℝ} (hk : 0 < k) : gam k ^ 2 * (1 - speed k ^ 2) = 1 := by
  unfold gam speed; field_simp; ring

/-- **The boost in `(t, x)`.** With `a = t - x`, `b = t + x`, `(a', b') = (k a, b/k)` and
`t' = (a' + b')/2`, `x' = (b' - a')/2` this is `t' = γ(t - u x)`, `x' = γ(x - u t)`. -/
theorem boost_form {k : ℝ} (hk : 0 < k) (t x : ℝ) :
    ((lc k (t - x, t + x)).1 + (lc k (t - x, t + x)).2) / 2 = gam k * (t - speed k * x) ∧
    ((lc k (t - x, t + x)).2 - (lc k (t - x, t + x)).1) / 2 = gam k * (x - speed k * t) := by
  have h : 0 < k ^ 2 + 1 := by positivity
  unfold lc gam speed
  constructor <;> (simp only; field_simp; ring)

/-! ### Composing -/

theorem compose (k₁ k₂ : ℝ) (hk₂ : k₂ ≠ 0) (ab : ℝ × ℝ) :
    lc k₁ (lc k₂ ab) = lc (k₁ * k₂) ab := by
  unfold lc
  ext <;> simp only
  · ring
  · field_simp

/-- **Speeds add** by `(u₁ + u₂)/(1 + u₁ u₂)` -/
theorem speed_add {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    speed (k₁ * k₂) = (speed k₁ + speed k₂) / (1 + speed k₁ * speed k₂) := by
  have a : 0 < k₁ ^ 2 + 1 := by positivity
  have b : 0 < k₂ ^ 2 + 1 := by positivity
  have c : 0 < (k₁ * k₂) ^ 2 + 1 := by positivity
  unfold speed
  have hd : 1 + (k₁ ^ 2 - 1) / (k₁ ^ 2 + 1) * ((k₂ ^ 2 - 1) / (k₂ ^ 2 + 1))
      = 2 * ((k₁ * k₂) ^ 2 + 1) / ((k₁ ^ 2 + 1) * (k₂ ^ 2 + 1)) := by
    field_simp; ring
  have hn : (k₁ ^ 2 - 1) / (k₁ ^ 2 + 1) + (k₂ ^ 2 - 1) / (k₂ ^ 2 + 1)
      = 2 * ((k₁ * k₂) ^ 2 - 1) / ((k₁ ^ 2 + 1) * (k₂ ^ 2 + 1)) := by
    field_simp; ring
  rw [hd, hn]; field_simp

/-- **Rapidities add**: `log (k₁ k₂) = log k₁ + log k₂` -/
theorem rapidity_add {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    Real.log (k₁ * k₂) = Real.log k₁ + Real.log k₂ :=
  Real.log_mul h₁.ne' h₂.ne'

/-- the speed of the factor `k` is the tanh of its rapidity, by BOD-002 with the two amounts `k²`, `1` -/
theorem speed_is_tanh_rapidity {k : ℝ} (hk : 0 < k) : speed k = tanh (Real.log k) := by
  have h := TopDown.Body.BodyTwoAmounts.speed_is_tanh (k ^ 2) 1 (by positivity) one_pos
  have hl : Real.log (k ^ 2 / 1) / 2 = Real.log k := by
    rw [div_one, Real.log_pow]; push_cast; ring
  rw [hl] at h
  unfold speed; rw [← h]

/-! ### The body's two parts -/

/-- the boost factor of a speed `v` with `|v| < 1` -/
noncomputable def factor (v : ℝ) : ℝ := √((1 + v) / (1 - v))

theorem factor_pos {v : ℝ} (hv : |v| < 1) : 0 < factor v := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hv
  unfold factor; apply Real.sqrt_pos.mpr; apply div_pos <;> linarith

theorem factor_sq' {v : ℝ} (hv : |v| < 1) : factor v ^ 2 = (1 + v) / (1 - v) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hv
  unfold factor; rw [Real.sq_sqrt]; apply div_nonneg <;> linarith

/-- the factor of the speed `v` has the speed `v` -/
theorem speed_factor {v : ℝ} (hv : |v| < 1) : speed (factor v) = v := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hv
  have h3 : 1 - v ≠ 0 := by linarith
  unfold speed; rw [factor_sq' hv]
  have : (1 + v) / (1 - v) + 1 = 2 / (1 - v) := by field_simp; ring
  have h4 : (1 + v) / (1 - v) - 1 = 2 * v / (1 - v) := by field_simp; ring
  rw [this, h4]; field_simp

/-- two amounts `f, b > 0` with `f + b = 1`: their ratio is the square of the boost factor of their
difference -/
theorem ratio_is_factor_sq {f b : ℝ} (hf : 0 < f) (hb : 0 < b) (h : f + b = 1) :
    f / b = factor (f - b) ^ 2 := by
  have hv : |f - b| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [factor_sq' hv]
  have : 1 + (f - b) = 2 * f := by linarith
  have h' : 1 - (f - b) = 2 * b := by linarith
  rw [this, h']; field_simp

open TopDown.Body.MovingParts TopDown.Horizon.WallSendsBack in
/-- **The walk's two parts.** For the walk's eigenvector (`m` in `(0, π/2)`, any `k`), the ratio of the
two parts is `(1 + v)/(1 - v)`, the square of the boost factor of the speed `v`. -/
theorem walk_parts_ratio {m k : ℝ} (hm0 : 0 < m) (hm1 : m < Real.pi / 2) (F G : ℂ)
    (h : Stationary m k (energy m k) F G) (hne : F ≠ 0 ∨ G ≠ 0) :
    fShare F G / bShare F G = factor (TopDown.Horizon.WallSendsBack.speed m k) ^ 2 ∧
    fShare F G / bShare F G = (1 + TopDown.Horizon.WallSendsBack.speed m k) / (1 - TopDown.Horizon.WallSendsBack.speed m k) := by
  have hv : |TopDown.Horizon.WallSendsBack.speed m k| < 1 := by
    have h1 := one_sub_v_sq (k := k) hm0 hm1
    have hs : 0 < Real.sin (energy m k) := sinE_pos hm0 hm1
    have hsm : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi hm0 (by linarith [Real.pi_pos])
    have : 0 < 1 - TopDown.Horizon.WallSendsBack.speed m k ^ 2 := by rw [h1]; positivity
    rw [abs_lt]; constructor <;> nlinarith
  have hf := f_eq hm0 hm1 F G h hne
  have hb := b_eq hm0 hm1 F G h hne
  obtain ⟨h1, h2⟩ := abs_lt.mp hv
  have hq : fShare F G / bShare F G = (1 + TopDown.Horizon.WallSendsBack.speed m k) / (1 - TopDown.Horizon.WallSendsBack.speed m k) := by
    rw [hf, hb]
    have : 1 - TopDown.Horizon.WallSendsBack.speed m k ≠ 0 := by linarith
    field_simp
  exact ⟨by rw [hq, factor_sq' hv], hq⟩

/-- **The rest frame.** A path `x = v t` has counts `a = (1 - v) t`, `b = (1 + v) t`; the boost with
`k = factor v` makes the two counts equal (the body at rest), and `b/a = k²`. -/
theorem rest_frame {v : ℝ} (hv : |v| < 1) (t : ℝ) :
    (lc (factor v) ((1 - v) * t, (1 + v) * t)).1 = (lc (factor v) ((1 - v) * t, (1 + v) * t)).2 ∧
    (1 + v) * t / ((1 - v) * t) = factor v ^ 2 ∨ t = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hv
  have hk := factor_pos hv
  have hs := factor_sq' hv
  by_cases ht : t = 0
  · exact Or.inr ht
  · left
    constructor
    · unfold lc; simp only
      have h3 : 1 - v ≠ 0 := by linarith
      have : factor v ^ 2 * (1 - v) = 1 + v := by rw [hs]; field_simp
      field_simp
      nlinarith [this]
    · rw [hs]
      have h3 : 1 - v ≠ 0 := by linarith
      field_simp

end TopDown.Einstein.RapiditiesAdd
