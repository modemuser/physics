import Mathlib
import Physics.SpaceTime.HeisenbergNumber

/-!
# The Massar and Spindel bound on the ring has Heisenberg's relation as its limit

**Records:** CRY-821
**Shows:**
- (`ms_bound_scaled_tendsto`) With the momentum unit `2π/n` (the clock's phase step per place), `(n/(2π))² · msConst n → 1/4` as `n → ∞`; and (`sum_bound_scaled_tendsto`) the additive constant satisfies `(n/(2π)) · sumConst n → 1`. These are statements about constants.
- (`heisenberg_from_the_ring`) Let `f : ℤ → ℂ` be a state on the integers with support in `[-R, R]` and `Σ|f k|² = 1`. Embed it in the ring of `n` places for every `n > 2R + 1` (`ringState`), by `ψ_n(x) = f(k)` if `x = k mod n`, `|k| ≤ R`, else `0`. Define
- `p_k = |f k|²`, `varX f R = Σ p_k k² - (Σ p_k k)²` (ordinary variance of place),
- `shiftExp f R = Σ_k conj(f k) f(k+1)` (the shift's expectation; the same number on every ring with `n > 2R + 1`, proved: `ring_shift`),
- `s = |shiftExp f R|²`. Then (a) on the ring, `n² (1 - |⟨Z⟩_n|²) / (4π²) → varX f R` (`clock_scaled_tendsto`): the circular variance of the clock, in units of the momentum quantum `2π/n`, converges to the ordinary variance of place; (b) passing the ring's inequality `massar_spindel_1d` to this limit (by.
**Does not show:**
- The shift on a fixed state does NOT scale with `n` (`ring_shift`): its circular variance `1 - s` is a fixed number, the circular variance of the state's quasi-momentum `θ ∈ [0, 2π)`.
- No weaker bound is silently used: the product bound with `|⟨Z⟩|²|⟨S⟩|²` on the right is the one passed to the limit.
- No continuum, no Hilbert space `L²(ℝ)`: the limit is of numbers `n → ∞`, at a fixed finite state. `hf : ∀ k, R < |k| → f k = 0`, `hnorm : Σ {k∈[-R,R]} |f k|² = 1`.
**Rests on:** none (mathematics only)
-/

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Topology Finset
open Physics.SpaceTime.HeisenbergNumber
open Physics.SpaceTime.KinematicsOnTheWalk
open Physics.SpaceTime.HeisenbergOnTheWalk

namespace Physics.SpaceTime.HeisenbergLimitOnTheRing

/-! ### 0. Calculus helpers -/

lemma tendsto_tan_div : Tendsto (fun t : ℝ => Real.tan t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp
    (by simpa using Real.hasDerivAt_tan (x := 0) (by simp)))
  refine h.congr fun t => ?_
  simp [slope_def_field]

lemma tendsto_sin_mul_div (c : ℝ) :
    Tendsto (fun t : ℝ => Real.sin (c * t) / t) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul c).sin
  have h := hasDerivAt_iff_tendsto_slope.mp hd
  refine h.congr fun t => ?_
  simp [slope_def_field]

lemma tendsto_const_div_nat {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    simpa using And.intro ha this.ne'

/-! ### 1. (a) The constants, scaled -/

theorem ms_bound_scaled_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) / (2 * Real.pi)) ^ 2 * msConst n) atTop (𝓝 (1 / 4)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 := (tendsto_tan_div.comp (tendsto_const_div_nat hπ))
  have h2 : Tendsto (fun n : ℕ => (Real.tan (Real.pi / n) / (Real.pi / n)) ^ 2 / 4) atTop
      (𝓝 (1 / 4)) := by
    have := (h1.pow 2).div_const 4
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have : ¬ n ≤ 3 := by omega
  simp only [msConst, this, if_false]
  field_simp
  ring

theorem sum_bound_scaled_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) / (2 * Real.pi)) * sumConst n) atTop (𝓝 1) := by
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hp := tendsto_const_div_nat hπ
  have h1 := (tendsto_tan_div.comp hp)
  have h0 : Tendsto (fun n : ℕ => Real.tan (Real.pi / n)) atTop (𝓝 0) := by
    have hc : ContinuousAt Real.tan 0 :=
      (Real.hasDerivAt_tan (x := 0) (by simp)).continuousAt
    have := hc.tendsto.comp (hp.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun n : ℕ =>
      (Real.tan (Real.pi / n) / (Real.pi / n)) / (1 + Real.tan (Real.pi / n))) atTop
      (𝓝 (1 / (1 + 0))) :=
    h1.div (tendsto_const_nhds.add h0) (by norm_num)
  rw [add_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have : ¬ n ≤ 4 := by omega
  have ht : 0 ≤ Real.tan (Real.pi / n) := by
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity)
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    nlinarith [Real.pi_pos]
  simp only [sumConst, this, if_false]
  have : (1 + Real.tan (Real.pi / n)) ≠ 0 := by linarith
  field_simp

/-! ### 2. The embedding of a state on the integers into the ring -/

section Embed

variable (R : ℕ) (f : ℤ → ℂ)

/-- The state `f` (support in `[-R, R]`) placed on the ring of `n` places. -/
noncomputable def ringState (n : ℕ) : ZMod n → ℂ := fun x =>
  ∑ k ∈ Icc (-(R:ℤ)) R, if ((k : ℤ) : ZMod n) = x then f k else 0

/-- Weights `p_k = |f k|²`. -/
noncomputable def wt (k : ℤ) : ℝ := ‖f k‖ ^ 2

/-- Ordinary variance of place of `f`: `Σ p_k k² - (Σ p_k k)²`. -/
noncomputable def varX : ℝ :=
  ∑ k ∈ Icc (-(R:ℤ)) R, wt f k * (k : ℝ) ^ 2 - (∑ k ∈ Icc (-(R:ℤ)) R, wt f k * (k : ℝ)) ^ 2

/-- Expectation of the shift on `f`: `Σ conj(f k) f(k+1)`. -/
noncomputable def shiftExp : ℂ := ∑ k ∈ Icc (-(R:ℤ)) R, star (f k) * f (k + 1)

variable {R f}

lemma cast_inj {n : ℕ} {a b : ℤ} (h : |a - b| < n) (hab : ((a : ℤ) : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
  have := Int.eq_zero_of_abs_lt_dvd hab (by rw [abs_sub_comm]; exact h)
  omega

lemma ringState_cast {n : ℕ} (hn : 2 * R + 1 < n) (hf : ∀ k : ℤ, (R:ℤ) < |k| → f k = 0)
    (m : ℤ) (hm : |m| ≤ R + 1) : ringState R f n (m : ZMod n) = f m := by
  have hinj : ∀ k ∈ Icc (-(R:ℤ)) R, ((k : ℤ) : ZMod n) = (m : ZMod n) → k = m := by
    intro k hk h
    apply cast_inj _ h
    rw [mem_Icc] at hk
    rw [abs_lt]; constructor <;> (cases abs_le.mp hm) <;> push_cast at * <;> omega
  unfold ringState
  by_cases hmem : m ∈ Icc (-(R:ℤ)) R
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k hk hkm
      rw [if_neg]; intro h; exact hkm (hinj k hk h)
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · symm; apply hf
      rw [mem_Icc] at hmem
      rw [lt_abs]; omega
    · intro k hk
      rw [if_neg]; intro h; exact hmem (hinj k hk h ▸ hk)

lemma ringState_zero {n : ℕ} [NeZero n] (hn : 2 * R + 1 < n) (x : ZMod n)
    (hx : x ∉ (Icc (-(R:ℤ)) R).image (fun k : ℤ => (k : ZMod n))) : ringState R f n x = 0 := by
  unfold ringState
  apply Finset.sum_eq_zero
  intro k hk
  rw [if_neg]; intro h; exact hx (mem_image.mpr ⟨k, hk, h⟩)

/-- Sums over the ring of a function vanishing where the state does reduce to sums over `[-R,R]`. -/
lemma sum_ring {n : ℕ} [NeZero n] (hn : 2 * R + 1 < n) (F : ZMod n → ℂ)
    (hF : ∀ x, ringState R f n x = 0 → F x = 0) :
    ∑ x : ZMod n, F x = ∑ k ∈ Icc (-(R:ℤ)) R, F ((k : ℤ) : ZMod n) := by
  have hinjOn : Set.InjOn (fun k : ℤ => (k : ZMod n)) (Icc (-(R:ℤ)) R : Set ℤ) := by
    intro a ha b hb h
    apply cast_inj _ h
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    rw [abs_lt]; constructor <;> push_cast at * <;> omega
  rw [← Finset.sum_image (f := F) hinjOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact hF x (ringState_zero hn x hx)

lemma ring_norm {n : ℕ} [NeZero n] (hn : 2 * R + 1 < n) (hf : ∀ k : ℤ, (R:ℤ) < |k| → f k = 0) :
    normSq (ringState R f n) = ∑ k ∈ Icc (-(R:ℤ)) R, wt f k := by
  unfold normSq
  have := sum_ring hn (f := f) (fun x => ((‖ringState R f n x‖ ^ 2 : ℝ) : ℂ))
    (fun x hx => by simp [hx])
  have h2 := congrArg Complex.re this
  simp only [Complex.re_sum, Complex.ofReal_re] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  rw [ringState_cast hn hf k (by rw [abs_le]; constructor <;> omega)]
  rfl

lemma ring_clock {n : ℕ} [NeZero n] (hn : 2 * R + 1 < n) (hf : ∀ k : ℤ, (R:ℤ) < |k| → f k = 0) :
    ∑ x : ZMod n, star (ringState R f n x) * clockZ n (ringState R f n) x =
      ∑ k ∈ Icc (-(R:ℤ)) R, ((wt f k : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n) := by
  rw [sum_ring hn (f := f) (fun x => star (ringState R f n x) * clockZ n (ringState R f n) x)
    (fun x hx => by simp [hx])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  have hk' : |k| ≤ R + 1 := by rw [abs_le]; constructor <;> omega
  simp only [clockZ]
  rw [ringState_cast hn hf k hk', ZMod.stdAddChar_coe]
  simp only [wt]
  have : star (f k) * f k = ((‖f k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [← this]; ring

lemma ring_shift {n : ℕ} [NeZero n] (hn : 2 * R + 1 < n) (hf : ∀ k : ℤ, (R:ℤ) < |k| → f k = 0) :
    ∑ x : ZMod n, star (ringState R f n x) * shiftS n (ringState R f n) x = shiftExp R f := by
  rw [sum_ring hn (f := f) (fun x => star (ringState R f n x) * shiftS n (ringState R f n) x)
    (fun x hx => by simp [hx])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  simp only [shiftS]
  have e : ((k : ℤ) : ZMod n) + 1 = ((k + 1 : ℤ) : ZMod n) := by push_cast; rfl
  rw [e, ringState_cast hn hf k (by rw [abs_le]; constructor <;> omega),
    ringState_cast hn hf (k+1) (by rw [abs_le]; constructor <;> omega)]

end Embed

/-! ### 3. The clock's circular variance in units of the momentum quantum -/

section Clock

variable {R : ℕ} {f : ℤ → ℂ}

lemma clock_norm_sq (n : ℕ) :
    ‖∑ k ∈ Icc (-(R:ℤ)) R, ((wt f k : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n)‖ ^ 2 =
      ∑ k ∈ Icc (-(R:ℤ)) R, ∑ l ∈ Icc (-(R:ℤ)) R,
        wt f k * wt f l * Real.cos (2 * Real.pi / n * ((k : ℝ) - l)) := by
  have hexp : ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n) =
      ((Real.cos (2 * Real.pi / n * k) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi / n * k) : ℝ) : ℂ) * Complex.I := by
    intro k
    have : (2 * Real.pi * Complex.I * (k : ℂ) / n) = ((2 * Real.pi / n * k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [hexp]
  have hz : (∑ k ∈ Icc (-(R:ℤ)) R, ((wt f k : ℝ) : ℂ) *
      (((Real.cos (2 * Real.pi / n * k) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi / n * k) : ℝ) : ℂ) * Complex.I)) =
      ((∑ k ∈ Icc (-(R:ℤ)) R, wt f k * Real.cos (2 * Real.pi / n * k) : ℝ) : ℂ) +
      ((∑ k ∈ Icc (-(R:ℤ)) R, wt f k * Real.sin (2 * Real.pi / n * k) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hz, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.mul_im,
    zero_mul, add_zero]
  simp only [zero_add]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro l _
  have : 2 * Real.pi / n * ((k : ℝ) - l) = 2 * Real.pi / n * k - 2 * Real.pi / n * l := by ring
  rw [this, Real.cos_sub]; ring


/-- The ring clock's expectation, as a function of `n`. -/
noncomputable def clockExp (R : ℕ) (f : ℤ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Icc (-(R:ℤ)) R, ((wt f k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n)

lemma one_sub_clock_norm_sq (hnorm : ∑ k ∈ Icc (-(R:ℤ)) R, wt f k = 1) (n : ℕ) :
    1 - ‖clockExp R f n‖ ^ 2 =
      ∑ k ∈ Icc (-(R:ℤ)) R, ∑ l ∈ Icc (-(R:ℤ)) R,
        wt f k * wt f l * (1 - Real.cos (2 * Real.pi / n * ((k : ℝ) - l))) := by
  rw [clockExp, clock_norm_sq]
  have h1 : (1:ℝ) = ∑ k ∈ Icc (-(R:ℤ)) R, ∑ l ∈ Icc (-(R:ℤ)) R, wt f k * wt f l := by
    rw [← Finset.sum_mul_sum, hnorm]; norm_num
  conv_lhs => rw [h1]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro l _
  ring

lemma scaled_term (n : ℕ) (hn : 1 ≤ n) (d : ℝ) :
    ((n : ℝ) / (2 * Real.pi)) ^ 2 * (1 - Real.cos (2 * Real.pi / n * d)) =
      2 * (Real.sin (d / 2 * (2 * Real.pi / n)) / (2 * Real.pi / n)) ^ 2 := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have hc : Real.cos (2 * Real.pi / n * d) = 1 - 2 * Real.sin (d / 2 * (2 * Real.pi / n)) ^ 2 := by
    have : 2 * Real.pi / n * d = 2 * (d / 2 * (2 * Real.pi / n)) := by ring
    rw [this, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (d / 2 * (2 * Real.pi / n))]
  rw [hc]
  field_simp
  ring

lemma term_tendsto (d : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) / (2 * Real.pi)) ^ 2 *
      (1 - Real.cos (2 * Real.pi / n * d))) atTop (𝓝 (d ^ 2 / 2)) := by
  have h := (tendsto_sin_mul_div (d / 2)).comp
    (tendsto_const_div_nat (a := 2 * Real.pi) (by positivity))
  have h2 := (h.pow 2).const_mul 2
  have h3 : (2:ℝ) * (d / 2) ^ 2 = d ^ 2 / 2 := by ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [scaled_term n hn d]; rfl

lemma varX_eq (hnorm : ∑ k ∈ Icc (-(R:ℤ)) R, wt f k = 1) :
    varX R f = ∑ k ∈ Icc (-(R:ℤ)) R, ∑ l ∈ Icc (-(R:ℤ)) R,
      wt f k * wt f l * (((k : ℝ) - l) ^ 2 / 2) := by
  have : ∀ k l : ℤ, wt f k * wt f l * (((k : ℝ) - l) ^ 2 / 2) =
      (1/2) * ((wt f k * (k:ℝ)^2) * wt f l + wt f k * (wt f l * (l:ℝ)^2)
        - 2 * ((wt f k * k) * (wt f l * l))) := by intro k l; ring
  simp_rw [this]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hnorm]
  unfold varX
  ring

lemma clock_scaled_tendsto (hnorm : ∑ k ∈ Icc (-(R:ℤ)) R, wt f k = 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) / (2 * Real.pi)) ^ 2 * (1 - ‖clockExp R f n‖ ^ 2)) atTop
      (𝓝 (varX R f)) := by
  rw [varX_eq hnorm]
  have : Tendsto (fun n : ℕ => ∑ k ∈ Icc (-(R:ℤ)) R, ∑ l ∈ Icc (-(R:ℤ)) R,
      wt f k * wt f l * (((n : ℝ) / (2 * Real.pi)) ^ 2 *
        (1 - Real.cos (2 * Real.pi / n * ((k : ℝ) - l))))) atTop
      (𝓝 (∑ k ∈ Icc (-(R:ℤ)) R, ∑ l ∈ Icc (-(R:ℤ)) R,
        wt f k * wt f l * (((k : ℝ) - l) ^ 2 / 2))) := by
    apply tendsto_finset_sum; intro k _
    apply tendsto_finset_sum; intro l _
    exact (term_tendsto _).const_mul _
  refine this.congr fun n => ?_
  rw [one_sub_clock_norm_sq hnorm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  ring

end Clock


/-! ### 4. (b) Heisenberg's relation as the limit of the ring's bound -/

section Main

variable {R : ℕ} {f : ℤ → ℂ}

lemma clock_norm_sq_tendsto_one (hnorm : ∑ k ∈ Icc (-(R:ℤ)) R, wt f k = 1) :
    Tendsto (fun n : ℕ => ‖clockExp R f n‖ ^ 2) atTop (𝓝 1) := by
  have hB := clock_scaled_tendsto hnorm
  have hθ : Tendsto (fun n : ℕ => (2 * Real.pi / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_const_div_nat (a := 2 * Real.pi) (by positivity)).mono_right
      nhdsWithin_le_nhds
    simpa using this.pow 2
  have h0 := hθ.mul hB
  rw [zero_mul] at h0
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have : (2 * Real.pi / (n : ℝ)) ^ 2 * (((n : ℝ) / (2 * Real.pi)) ^ 2 * (1 - ‖clockExp R f n‖ ^ 2))
      = 1 - ‖clockExp R f n‖ ^ 2 := by
    field_simp
  rw [this]; ring

/-- **The ring's Massar and Spindel bound has Heisenberg's relation as its `n → ∞` limit.**
For `f : ℤ → ℂ` with support in `[-R, R]` and `Σ_{|k| ≤ R} |f k|² = 1`, with `s = |⟨S⟩|²`
(`⟨S⟩ = Σ conj(f k) f(k+1)`, the value of the ring's shift on the embedded state, the same on every
ring with `n > 2R + 1`):
`s / 4 ≤ σ_x² · (1 - s)`, where `σ_x² = varX R f` is the ordinary variance of place. -/
theorem heisenberg_from_the_ring (hf : ∀ k : ℤ, (R:ℤ) < |k| → f k = 0)
    (hnorm : ∑ k ∈ Icc (-(R:ℤ)) R, wt f k = 1) :
    ‖shiftExp R f‖ ^ 2 / 4 ≤ varX R f * (1 - ‖shiftExp R f‖ ^ 2) := by
  set s := ‖shiftExp R f‖ ^ 2 with hs
  have hL : Tendsto (fun n : ℕ => ((n : ℝ) / (2 * Real.pi)) ^ 2 * msConst n *
      ‖clockExp R f n‖ ^ 2 * s) atTop (𝓝 (1 / 4 * 1 * s)) :=
    (ms_bound_scaled_tendsto.mul (clock_norm_sq_tendsto_one hnorm)).mul tendsto_const_nhds
  have hRt : Tendsto (fun n : ℕ => (((n : ℝ) / (2 * Real.pi)) ^ 2 * (1 - ‖clockExp R f n‖ ^ 2)) *
      (1 - s)) atTop (𝓝 (varX R f * (1 - s))) :=
    (clock_scaled_tendsto hnorm).mul tendsto_const_nhds
  have hle : (fun n : ℕ => ((n : ℝ) / (2 * Real.pi)) ^ 2 * msConst n *
      ‖clockExp R f n‖ ^ 2 * s) ≤ᶠ[atTop]
      (fun n : ℕ => (((n : ℝ) / (2 * Real.pi)) ^ 2 * (1 - ‖clockExp R f n‖ ^ 2)) * (1 - s)) := by
    filter_upwards [eventually_gt_atTop (2 * R + 1)] with n hn
    have : NeZero n := ⟨by omega⟩
    have hψ : normSq (ringState R f n) = 1 := by rw [ring_norm hn hf, hnorm]
    have h := massar_spindel_1d n (by omega) (ringState R f n) hψ
    rw [ring_clock hn hf, ring_shift hn hf] at h
    have hc : (0:ℝ) ≤ ((n : ℝ) / (2 * Real.pi)) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h hc
    have hce : ∑ k ∈ Icc (-(R:ℤ)) R, ((wt f k : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n) = clockExp R f n := rfl
    rw [hce] at this
    nlinarith [this]
  have := le_of_tendsto_of_tendsto hL hRt hle
  linarith

/-- The same in `σ_x σ_p ≥ 1/2` form: with `σ_p² := (1 - s)/s` (the exact "tangent" circular
momentum variance of the state, `s > 0`), `σ_x² σ_p² ≥ 1/4`. -/
theorem heisenberg_from_the_ring_sigma (hf : ∀ k : ℤ, (R:ℤ) < |k| → f k = 0)
    (hnorm : ∑ k ∈ Icc (-(R:ℤ)) R, wt f k = 1) (hs : 0 < ‖shiftExp R f‖ ^ 2) :
    1 / 4 ≤ varX R f * ((1 - ‖shiftExp R f‖ ^ 2) / ‖shiftExp R f‖ ^ 2) := by
  have h := heisenberg_from_the_ring hf hnorm
  rw [mul_div_assoc', le_div_iff₀ hs]
  linarith

/-- If the state is narrow in momentum (`s ≥ 1 - δ`), `σ_x² (1 - s) ≥ (1 - δ)/4`. -/
theorem heisenberg_small_momentum (hf : ∀ k : ℤ, (R:ℤ) < |k| → f k = 0)
    (hnorm : ∑ k ∈ Icc (-(R:ℤ)) R, wt f k = 1) {δ : ℝ} (hδ : 1 - δ ≤ ‖shiftExp R f‖ ^ 2) :
    (1 - δ) / 4 ≤ varX R f * (1 - ‖shiftExp R f‖ ^ 2) := by
  have h := heisenberg_from_the_ring hf hnorm
  linarith

end Main

#print axioms ms_bound_scaled_tendsto
#print axioms sum_bound_scaled_tendsto
#print axioms clock_scaled_tendsto
#print axioms heisenberg_from_the_ring
#print axioms heisenberg_from_the_ring_sigma
#print axioms heisenberg_small_momentum

end Physics.SpaceTime.HeisenbergLimitOnTheRing
