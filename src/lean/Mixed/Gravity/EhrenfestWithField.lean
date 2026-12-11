import Mathlib
import Physics.Gravity.MatterWaveInGravity
import Mixed.Gravity.CowOnTheTowerPair

/-!
# The force half of Ehrenfest: a position-dependent rest-phase rate

**Records:** CRY-771
**Shows:**
- `shift_after_field`: exact identity for one field tick with phases `θ x`, `d_x = θ(x+1) - θ x`: `⟨S⟩' = Σ_x conj ψ(x) ψ(x+1) e^{-i d_x}`, i.e. `Σ a'_x = Σ (cos d_x a_x + sin d_x b_x)`, `Σ b'_x = Σ (cos d_x b_x - sin d_x a_x)`.
- `sin_p_first_order`: if `|d_x| ≤ δ ≤ 1` then `|Δ⟨sin p⟩ + Σ_x d_x a_x| ≤ (3/4) δ² ‖ψ‖²`.
- `bond_vs_density`, `bond_weight_vs_density`: `a_x = (|ψ x|² + |ψ(x+1)|²)/2 - |ψ(x+1) - ψ x|²/2`, hence for any bond function `D` with `|D| ≤ M`: `|Σ a_x D_x - Σ w_x D_x| ≤ (M/2) Σ |ψ(x+1) - ψ x|²` with `w_x = (|ψ x|² + |ψ(x+1)|²)/2`.
- `ehrenfest_force`: with `θ x = μ N(Φ x)`, `0 ≤ Φ`, `|N(Φ(x+1)) - N(Φ x)| ≤ M`, `μ M ≤ 1`: `|Δ⟨sin p⟩ - μ Σ_x a_x (Φ(x+1) - Φ x)| ≤ (3/4) μ² M² ‖ψ‖² + μ Σ_x |a_x| (Φ x² + Φ(x+1)²)/2`.
- `shift_commutes_free`: a free tick `F` that commutes with the shift and with `K` and keeps the inner product leaves `Σ a_x`, `Σ b_x` unchanged; so over a full tick (free step then field step) the change of `⟨sin p⟩` is the field step's, evaluated on `F ψ` (`full_tick_change`).
**Does not show:**
- That the field acts by `R(μ N(Φ x))` (assumed: the model's dealing); that the model's actual free tick `U₀`-walk is of the form `F` (the hypotheses on `F` are stated, not proved for the model's 16-dimensional tick; the pair-space `U₀` is pointwise, so the translation part is not modelled here); a continuum limit `Δt →.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.EhrenfestWithField

open scoped BigOperators
open Physics.Gravity.TwoRulesGiveSchwarzschild (N)
open Physics.Masses.ThreeFamiliesOneClock (rot rot_add)

noncomputable section

variable {n : ℕ} [NeZero n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The field tick: at each place, turn by `θ x`. -/
def fieldStep (K : Module.End ℝ E) (θ : ZMod n → ℝ) (ψ : ZMod n → E) : ZMod n → E :=
  fun x => rot K (θ x) (ψ x)

/-- `a_x = ⟨ψ x, ψ(x+1)⟩`. -/
def bondRe (ψ : ZMod n → E) (x : ZMod n) : ℝ := inner ℝ (ψ x) (ψ (x + 1))

/-- `b_x = ⟨K ψ x, ψ(x+1)⟩`. -/
def bondIm (K : Module.End ℝ E) (ψ : ZMod n → E) (x : ZMod n) : ℝ :=
  inner ℝ (K (ψ x)) (ψ (x + 1))

/-- `⟨cos p⟩`. -/
def cosP (ψ : ZMod n → E) : ℝ := ∑ x, bondRe ψ x

/-- `⟨sin p⟩`. -/
def sinP (K : Module.End ℝ E) (ψ : ZMod n → E) : ℝ := ∑ x, bondIm K ψ x

/-- `‖ψ‖² = Σ ‖ψ x‖²`. -/
def normSq (ψ : ZMod n → E) : ℝ := ∑ x, ‖ψ x‖ ^ 2

section Algebra

variable (K : Module.End ℝ E) (hK : K * K = -1)
  (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))

include hK in
theorem KK_apply (u : E) : K (K u) = -u := by
  have := congrArg (fun f : Module.End ℝ E => f u) hK
  simpa using this

include hK hskew in
theorem inner_K_K (v w : E) : inner ℝ (K v) (K w) = inner ℝ v w := by
  rw [hskew, KK_apply K hK, inner_neg_right, neg_neg]

include hK hskew in
theorem norm_K (v : E) : ‖K v‖ = ‖v‖ := by
  have h : ‖K v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_K_K K hK hskew]
  have := norm_nonneg (K v); have := norm_nonneg v
  nlinarith [sq_nonneg (‖K v‖ - ‖v‖), sq_nonneg (‖K v‖ + ‖v‖)]

theorem K_rot (a : ℝ) (v : E) : K (rot K a v) = rot K a (K v) := by
  simp [rot]

include hK hskew in
/-- `⟨R(a) v, R(b) w⟩ = cos(b - a) ⟨v, w⟩ + sin(b - a) ⟨K v, w⟩`. -/
theorem inner_rot_rot (a b : ℝ) (v w : E) :
    inner ℝ (rot K a v) (rot K b w)
      = Real.cos (b - a) * inner ℝ v w + Real.sin (b - a) * inner ℝ (K v) w := by
  have e1 : inner ℝ v (K w) = - inner ℝ (K v) w := by rw [hskew]; ring
  have e2 := inner_K_K K hK hskew v w
  have e : ∀ (c : ℝ) (u : E), rot K c u = Real.cos c • u - Real.sin c • K u := by
    intro c u; simp [rot]
  rw [e, e]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e1, e2,
    Real.cos_sub, Real.sin_sub]
  ring

include hK hskew in
/-- `⟨K R(a) v, R(b) w⟩ = cos(b - a) ⟨K v, w⟩ - sin(b - a) ⟨v, w⟩`. -/
theorem inner_K_rot_rot (a b : ℝ) (v w : E) :
    inner ℝ (K (rot K a v)) (rot K b w)
      = Real.cos (b - a) * inner ℝ (K v) w - Real.sin (b - a) * inner ℝ v w := by
  rw [K_rot, inner_rot_rot K hK hskew, KK_apply K hK, inner_neg_left]
  ring

end Algebra

/-! ### 1. The exact identity for the shift after a field tick -/

section Exact

variable (K : Module.End ℝ E) (hK : K * K = -1)
  (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))

include hK hskew in
/-- Bond by bond, with `d_x = θ(x+1) - θ x`:
`a'_x = cos d_x a_x + sin d_x b_x`, `b'_x = cos d_x b_x - sin d_x a_x`; that is
`conj ψ'(x) ψ'(x+1) = conj ψ(x) ψ(x+1) e^{-i d_x}`. -/
theorem bond_after_field (θ : ZMod n → ℝ) (ψ : ZMod n → E) (x : ZMod n) :
    bondRe (fieldStep K θ ψ) x
        = Real.cos (θ (x + 1) - θ x) * bondRe ψ x + Real.sin (θ (x + 1) - θ x) * bondIm K ψ x ∧
    bondIm K (fieldStep K θ ψ) x
        = Real.cos (θ (x + 1) - θ x) * bondIm K ψ x - Real.sin (θ (x + 1) - θ x) * bondRe ψ x := by
  constructor
  · exact inner_rot_rot K hK hskew _ _ _ _
  · exact inner_K_rot_rot K hK hskew _ _ _ _

include hK hskew in
/-- The expectation of the shift after one field tick (sums of the bond identities). -/
theorem shift_after_field (θ : ZMod n → ℝ) (ψ : ZMod n → E) :
    cosP (fieldStep K θ ψ)
        = ∑ x, (Real.cos (θ (x + 1) - θ x) * bondRe ψ x + Real.sin (θ (x + 1) - θ x) * bondIm K ψ x) ∧
    sinP K (fieldStep K θ ψ)
        = ∑ x, (Real.cos (θ (x + 1) - θ x) * bondIm K ψ x - Real.sin (θ (x + 1) - θ x) * bondRe ψ x) := by
  constructor
  · exact Finset.sum_congr rfl fun x _ => (bond_after_field K hK hskew θ ψ x).1
  · exact Finset.sum_congr rfl fun x _ => (bond_after_field K hK hskew θ ψ x).2

end Exact

/-! ### 2. First order -/

section FirstOrder

/-- `|sin d - d| ≤ |d|³/6 ≤ |d|³/4` for `|d| ≤ 1` (the `1/6` needs no such bound). -/
theorem abs_sin_sub_le {d : ℝ} (_h : |d| ≤ 1) : |Real.sin d - d| ≤ |d| ^ 3 / 4 := by
  have h0 := abs_nonneg d
  have hc : 0 ≤ |d| ^ 3 := by positivity
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have a := Real.sin_gt_sub_cube (neg_pos.mpr hd)
    have b := Real.sin_lt (neg_pos.mpr hd)
    rw [Real.sin_neg] at a b
    rw [abs_of_neg hd] at hc ⊢
    rw [abs_le]; constructor <;> nlinarith
  · subst hd; simp
  · have a := Real.sin_gt_sub_cube hd
    have b := Real.sin_lt hd
    rw [abs_of_pos hd] at hc ⊢
    rw [abs_le]; constructor <;> nlinarith

theorem abs_cos_sub_one_le (d : ℝ) : |Real.cos d - 1| ≤ d ^ 2 / 2 := by
  have a := Real.one_sub_sq_div_two_le_cos (x := d)
  have b := Real.cos_le_one d
  rw [abs_le]; constructor <;> linarith

variable (K : Module.End ℝ E) (hK : K * K = -1)
  (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))

include hK hskew in
theorem abs_bondRe_le (ψ : ZMod n → E) (x : ZMod n) :
    |bondRe ψ x| ≤ (‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2 := by
  have h := abs_real_inner_le_norm (ψ x) (ψ (x + 1))
  have := sq_nonneg (‖ψ x‖ - ‖ψ (x + 1)‖)
  unfold bondRe; nlinarith

include hK hskew in
theorem abs_bondIm_le (ψ : ZMod n → E) (x : ZMod n) :
    |bondIm K ψ x| ≤ (‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2 := by
  have h := abs_real_inner_le_norm (K (ψ x)) (ψ (x + 1))
  rw [norm_K K hK hskew] at h
  have := sq_nonneg (‖ψ x‖ - ‖ψ (x + 1)‖)
  unfold bondIm; nlinarith

theorem sum_norm_shift (ψ : ZMod n → E) : ∑ x, ‖ψ (x + 1)‖ ^ 2 = normSq ψ :=
  Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun x => rfl)

theorem sum_bound_half (ψ : ZMod n → E) :
    ∑ x, (‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2 = normSq ψ := by
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_shift]
  unfold normSq; ring

include hK hskew in
/-- **First order.** If every phase difference `d_x = θ(x+1) - θ x` has `|d_x| ≤ δ ≤ 1`, then
`|Δ⟨sin p⟩ + Σ d_x a_x| ≤ (3/4) δ² ‖ψ‖²`. -/
theorem sin_p_first_order (θ : ZMod n → ℝ) (ψ : ZMod n → E) {δ : ℝ} (hδ : δ ≤ 1)
    (hd : ∀ x, |θ (x + 1) - θ x| ≤ δ) :
    |sinP K (fieldStep K θ ψ) - sinP K ψ + ∑ x, (θ (x + 1) - θ x) * bondRe ψ x|
      ≤ 3 / 4 * δ ^ 2 * normSq ψ := by
  have hsum : sinP K (fieldStep K θ ψ) - sinP K ψ + ∑ x, (θ (x + 1) - θ x) * bondRe ψ x
      = ∑ x, ((Real.cos (θ (x + 1) - θ x) - 1) * bondIm K ψ x
              - (Real.sin (θ (x + 1) - θ x) - (θ (x + 1) - θ x)) * bondRe ψ x) := by
    rw [(shift_after_field K hK hskew θ ψ).2]
    unfold sinP
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  have hx : ∀ x, |(Real.cos (θ (x + 1) - θ x) - 1) * bondIm K ψ x
              - (Real.sin (θ (x + 1) - θ x) - (θ (x + 1) - θ x)) * bondRe ψ x|
      ≤ 3 / 4 * δ ^ 2 * ((‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2) := by
    intro x
    set d := θ (x + 1) - θ x with hdd
    have hdx : |d| ≤ δ := hd x
    have hd1 : |d| ≤ 1 := hdx.trans hδ
    have c1 := abs_cos_sub_one_le d
    have c2 := abs_sin_sub_le hd1
    have bi := abs_bondIm_le K hK hskew ψ x
    have br := abs_bondRe_le K hK hskew ψ x
    have hd2 : d ^ 2 ≤ δ ^ 2 := by
      have := sq_abs d; nlinarith [abs_nonneg d]
    have hd3 : |d| ^ 3 ≤ δ ^ 2 := by
      have h0 := abs_nonneg d
      have : |d| ^ 3 ≤ |d| ^ 2 := by nlinarith [sq_nonneg |d|]
      have := sq_abs d
      linarith
    set W := (‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2
    have hW : 0 ≤ W := by positivity
    calc _ ≤ |(Real.cos d - 1) * bondIm K ψ x| + |(Real.sin d - d) * bondRe ψ x| := abs_sub _ _
      _ = |Real.cos d - 1| * |bondIm K ψ x| + |Real.sin d - d| * |bondRe ψ x| := by
          rw [abs_mul, abs_mul]
      _ ≤ (d ^ 2 / 2) * W + (|d| ^ 3 / 4) * W := by
          gcongr
      _ ≤ (δ ^ 2 / 2) * W + (δ ^ 2 / 4) * W := by gcongr <;> linarith
      _ = _ := by ring
  calc _ ≤ ∑ x, |(Real.cos (θ (x + 1) - θ x) - 1) * bondIm K ψ x
              - (Real.sin (θ (x + 1) - θ x) - (θ (x + 1) - θ x)) * bondRe ψ x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, 3 / 4 * δ ^ 2 * ((‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2) := Finset.sum_le_sum fun x _ => hx x
    _ = 3 / 4 * δ ^ 2 * normSq ψ := by rw [← Finset.mul_sum, sum_bound_half]

end FirstOrder

/-! ### 3. Bond weight versus density -/

section Weight

theorem bond_vs_density (ψ : ZMod n → E) (x : ZMod n) :
    bondRe ψ x = (‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2 - ‖ψ (x + 1) - ψ x‖ ^ 2 / 2 := by
  unfold bondRe
  rw [norm_sub_sq_real, real_inner_comm (ψ (x + 1)) (ψ x)]
  ring

/-- For a bond function `D` with `|D| ≤ M`: the bond-weighted mean differs from the `|ψ|²`-weighted
mean by at most `(M/2)` times the packet's Dirichlet energy. -/
theorem bond_weight_vs_density (ψ : ZMod n → E) (D : ZMod n → ℝ) {M : ℝ} (hD : ∀ x, |D x| ≤ M) :
    |∑ x, bondRe ψ x * D x - ∑ x, ((‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2) * D x|
      ≤ M / 2 * ∑ x, ‖ψ (x + 1) - ψ x‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have : ∀ x, bondRe ψ x * D x - ((‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2) * D x
      = -(‖ψ (x + 1) - ψ x‖ ^ 2 / 2 * D x) := by
    intro x; rw [bond_vs_density]; ring
  simp_rw [this, Finset.sum_neg_distrib, abs_neg]
  calc |∑ x, ‖ψ (x + 1) - ψ x‖ ^ 2 / 2 * D x|
      ≤ ∑ x, |‖ψ (x + 1) - ψ x‖ ^ 2 / 2 * D x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, M / 2 * ‖ψ (x + 1) - ψ x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖ψ (x + 1) - ψ x‖ ^ 2 / 2)]
        have := hD x
        have h0 : 0 ≤ ‖ψ (x + 1) - ψ x‖ ^ 2 := by positivity
        nlinarith
    _ = _ := by rw [← Finset.mul_sum]

end Weight

/-! ### 4. The force with the tower's clock -/

section Force

variable (K : Module.End ℝ E) (hK : K * K = -1)
  (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))

include hK hskew in
/-- **The force half of Ehrenfest's theorem for the tower's field step.** Phase per tick at a place
of potential `Φ x` is `μ N(Φ x)`. If `Φ ≥ 0`, `|N(Φ(x+1)) - N(Φ x)| ≤ M` and `μ M ≤ 1`, `0 ≤ μ`:
`|Δ⟨sin p⟩ - μ Σ a_x (Φ(x+1) - Φ x)| ≤ (3/4) μ² M² ‖ψ‖² + μ Σ |a_x| (Φ x² + Φ(x+1)²)/2`. -/
theorem ehrenfest_force (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {M : ℝ}
    (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1) (ψ : ZMod n → E) :
    |sinP K (fieldStep K (fun x => μ * N (Φ x)) ψ) - sinP K ψ
        - μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)|
      ≤ 3 / 4 * (μ * M) ^ 2 * normSq ψ
        + μ * ∑ x, |bondRe ψ x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) := by
  have h1 := sin_p_first_order K hK hskew (fun x => μ * N (Φ x)) ψ hμM
    (fun x => by
      have : μ * N (Φ (x + 1)) - μ * N (Φ x) = μ * (N (Φ (x + 1)) - N (Φ x)) := by ring
      rw [this, abs_mul, abs_of_nonneg hμ]
      exact mul_le_mul_of_nonneg_left (hM x) hμ)
  -- the remainder of the clock
  have h2 : |∑ x, (μ * N (Φ (x + 1)) - μ * N (Φ x)) * bondRe ψ x
              + μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)|
      ≤ μ * ∑ x, |bondRe ψ x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) := by
    have e : ∑ x, (μ * N (Φ (x + 1)) - μ * N (Φ x)) * bondRe ψ x
              + μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)
        = μ * ∑ x, bondRe ψ x * (N (Φ (x + 1)) - N (Φ x) + (Φ (x + 1) - Φ x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, abs_mul, abs_of_nonneg hμ]
    refine mul_le_mul_of_nonneg_left ?_ hμ
    calc |∑ x, bondRe ψ x * (N (Φ (x + 1)) - N (Φ x) + (Φ (x + 1) - Φ x))|
        ≤ ∑ x, |bondRe ψ x * (N (Φ (x + 1)) - N (Φ x) + (Φ (x + 1) - Φ x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, |bondRe ψ x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := Physics.Gravity.MatterWaveInGravity.clock_difference_bound (hΦ (x + 1)) (hΦ x)
          have e2 : N (Φ (x + 1)) - N (Φ x) + (Φ (x + 1) - Φ x)
              = N (Φ (x + 1)) - N (Φ x) + (Φ (x + 1) - Φ x) := rfl
          calc _ ≤ (Φ (x + 1) ^ 2 + Φ x ^ 2) / 2 := this
            _ = _ := by ring
  have h3 : sinP K (fieldStep K (fun x => μ * N (Φ x)) ψ) - sinP K ψ
        - μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)
      = (sinP K (fieldStep K (fun x => μ * N (Φ x)) ψ) - sinP K ψ
          + ∑ x, (μ * N (Φ (x + 1)) - μ * N (Φ x)) * bondRe ψ x)
        - (∑ x, (μ * N (Φ (x + 1)) - μ * N (Φ x)) * bondRe ψ x
              + μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)) := by ring
  rw [h3]
  calc _ ≤ |sinP K (fieldStep K (fun x => μ * N (Φ x)) ψ) - sinP K ψ
          + ∑ x, (μ * N (Φ (x + 1)) - μ * N (Φ x)) * bondRe ψ x|
        + |∑ x, (μ * N (Φ (x + 1)) - μ * N (Φ x)) * bondRe ψ x
              + μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

include hK hskew in
/-- With `Φ ≤ ε` the clock remainder is `≤ μ ε² ‖ψ‖²`. -/
theorem ehrenfest_force_small (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) {ε M : ℝ}
    (hε : ∀ x, Φ x ≤ ε) (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → E) :
    |sinP K (fieldStep K (fun x => μ * N (Φ x)) ψ) - sinP K ψ
        - μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)|
      ≤ 3 / 4 * (μ * M) ^ 2 * normSq ψ + μ * ε ^ 2 * normSq ψ := by
  refine (ehrenfest_force K hK hskew μ hμ Φ hΦ hM hμM ψ).trans ?_
  have : μ * ∑ x, |bondRe ψ x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) ≤ μ * ε ^ 2 * normSq ψ := by
    have hx : ∀ x, |bondRe ψ x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2)
        ≤ ε ^ 2 * ((‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2) := by
      intro x
      have a := abs_bondRe_le K hK hskew ψ x
      have p1 : Φ x ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (hΦ x) (hε x) 2
      have p2 : Φ (x + 1) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (hΦ _) (hε _) 2
      have hW : 0 ≤ (‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2 := by positivity
      calc _ ≤ ((‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2) * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right a (by positivity)
        _ ≤ ((‖ψ x‖ ^ 2 + ‖ψ (x + 1)‖ ^ 2) / 2) * ε ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith) hW
        _ = _ := by ring
    have := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hx x)
    rw [← Finset.mul_sum, sum_bound_half] at this
    nlinarith
  linarith

end Force

/-! ### 5. The free tick does not change the shift -/

section Free

variable (K : Module.End ℝ E)

/-- A free tick `F` that commutes with the shift `S ψ x = ψ(x+1)` and with `K` and preserves the
inner product `Σ_x ⟨ψ x, φ x⟩` leaves `⟨cos p⟩` and `⟨sin p⟩` unchanged. -/
theorem shift_commutes_free (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x)) (ψ : ZMod n → E) :
    cosP (F ψ) = cosP ψ ∧ sinP K (F ψ) = sinP K ψ := by
  constructor
  · unfold cosP bondRe
    simp_rw [hS]
    exact hiso ψ (fun y => ψ (y + 1))
  · unfold sinP bondIm
    simp_rw [hS, hKc]
    exact hiso (fun y => K (ψ y)) (fun y => ψ (y + 1))

/-- Over a full tick (free step `F`, then the field step) the change of `⟨sin p⟩` is the field
step's change on `F ψ`: the first-order law holds with the bonds of `F ψ`. -/
theorem full_tick_change (F : (ZMod n → E) → (ZMod n → E))
    (hS : ∀ ψ x, F ψ (x + 1) = F (fun y => ψ (y + 1)) x)
    (hKc : ∀ ψ x, K (F ψ x) = F (fun y => K (ψ y)) x)
    (hiso : ∀ ψ φ, ∑ x, inner ℝ (F ψ x) (F φ x) = ∑ x, inner ℝ (ψ x) (φ x)) (θ : ZMod n → ℝ)
    (ψ : ZMod n → E) :
    sinP K (fieldStep K θ (F ψ)) - sinP K ψ = sinP K (fieldStep K θ (F ψ)) - sinP K (F ψ) := by
  rw [(shift_commutes_free K F hS hKc hiso ψ).2]

end Free

/-! ### 6. On the tower's own pair -/

section Tower

open Mixed.Gravity.CowOnTheTowerPair
open Physics.SpaceTime.DiracOnThePair (P16 Kp)

/-- **The force half of Ehrenfest on the tower's pair space** `E = EuclideanSpace ℝ DP.P16`,
`K = toEuclideanLin DP.Kp`: all hypotheses on `K` discharged. -/
theorem ehrenfest_force_tower {n : ℕ} [NeZero n] (μ : ℝ) (hμ : 0 ≤ μ) (Φ : ZMod n → ℝ)
    (hΦ : ∀ x, 0 ≤ Φ x) {M : ℝ} (hM : ∀ x, |N (Φ (x + 1)) - N (Φ x)| ≤ M) (hμM : μ * M ≤ 1)
    (ψ : ZMod n → EuclideanSpace ℝ P16) :
    |sinP (Matrix.toEuclideanLin Kp)
          (fieldStep (Matrix.toEuclideanLin Kp) (fun x => μ * N (Φ x)) ψ)
        - sinP (Matrix.toEuclideanLin Kp) ψ - μ * ∑ x, bondRe ψ x * (Φ (x + 1) - Φ x)|
      ≤ 3 / 4 * (μ * M) ^ 2 * normSq ψ
        + μ * ∑ x, |bondRe ψ x| * ((Φ x ^ 2 + Φ (x + 1) ^ 2) / 2) :=
  ehrenfest_force _ Kp_lin_sq Kp_lin_skew μ hμ Φ hΦ hM hμM ψ

end Tower

end

end Mixed.Gravity.EhrenfestWithField

#print axioms Mixed.Gravity.EhrenfestWithField.ehrenfest_force_tower
