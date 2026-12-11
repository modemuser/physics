import Mathlib
import Physics.Gravity.SteadyCountsOnTheNet

/-!
# Far field of the visit counts on the axis

**Records:** CRY-834
**Shows:**
- Proves the main results (p_odd_axis_eq_zero, q_even_two_mul, q_even_two_mul_of_lt, p_even_axis, summable_p_even_axis, G_axis_eq_tsum_even, G_axis_eq_tsum_even_succ, a_eq) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.FarFieldOfTheCounts

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped Topology
open Physics.Gravity.SteadyCountsOnTheNet

/-! ## 1. Reduction of `G ![2 * k, 0, 0]` to even steps -/

/-- At odd step count `2 * j + 1`, the axis probability vanishes because `q (2 * j + 1) 0 = 0`. -/
lemma p_odd_axis_eq_zero (j : ℕ) (k : ℤ) :
    p (2 * j + 1) ![k, 0, 0] = 0 := by
  unfold p
  rw [Fin.prod_univ_three]
  simp [q_odd_zero]

/-- At even step count `2 * j`, `q (2 * j) (2 * k)` is `C(2j, j+k) / 4^j`. -/
lemma q_even_two_mul (j k : ℕ) :
    q (2 * j) (2 * (k : ℤ)) = ((2 * j).choose (j + k) : ℝ) / 4 ^ j := by
  have hd : 2 ∣ ((2 * j : ℕ) : ℤ) + 2 * (k : ℤ) := ⟨(j + k : ℤ), by push_cast; ring⟩
  have hdiv : (((2 * j : ℕ) : ℤ) + 2 * (k : ℤ)) / 2 = (j + k : ℤ) := by omega
  have hnonneg : (0 : ℤ) ≤ (j + k : ℤ) := by positivity
  have htoNat : ((j + k : ℤ)).toNat = j + k := by omega
  have h4 : (2 : ℝ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  unfold q bn
  simp only [hd, ↓reduceIte, hdiv, hnonneg, htoNat, h4]

/-- For `j < k`, `q (2 * j) (2 * k) = 0`. -/
lemma q_even_two_mul_of_lt {j k : ℕ} (hjk : j < k) :
    q (2 * j) (2 * (k : ℤ)) = 0 := by
  rw [q_even_two_mul, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- At even step count `2 * j`, `p (2 * j) ![2 * k, 0, 0] = q (2 * j) (2 * k) * (q (2 * j) 0) ^ 2`. -/
lemma p_even_axis (j k : ℕ) :
    p (2 * j) ![2 * (k : ℤ), 0, 0] = q (2 * j) (2 * (k : ℤ)) * (q (2 * j) 0) ^ 2 := by
  unfold p
  rw [Fin.prod_univ_three]
  simp [sq, mul_assoc]

/-- Summing `p (2 * j) ![2 * k, 0, 0]` over `j : ℕ` gives `G ![2 * k, 0, 0]`. -/
lemma summable_p_even_axis (k : ℕ) :
    Summable (fun j : ℕ => p (2 * j) ![2 * (k : ℤ), 0, 0]) :=
  (visit_summable ![2 * (k : ℤ), 0, 0]).comp_injective (fun _ _ h => by omega)

lemma G_axis_eq_tsum_even (k : ℕ) :
    G ![2 * (k : ℤ), 0, 0] = ∑' j : ℕ, p (2 * j) ![2 * (k : ℤ), 0, 0] := by
  have hs := visit_summable ![2 * (k : ℤ), 0, 0]
  have he := summable_p_even_axis k
  have ho : Summable (fun j : ℕ => p (2 * j + 1) ![2 * (k : ℤ), 0, 0]) :=
    hs.comp_injective (fun _ _ h => by omega)
  unfold G
  rw [← tsum_even_add_odd (f := fun m => p m ![2 * (k : ℤ), 0, 0]) he ho]
  have ho0 : ∀ j : ℕ, p (2 * j + 1) ![2 * (k : ℤ), 0, 0] = 0 :=
    fun j => p_odd_axis_eq_zero j (2 * (k : ℤ))
  rw [tsum_congr ho0, tsum_zero, add_zero]

lemma G_axis_eq_tsum_even_succ (k : ℕ) (hk : 1 ≤ k) :
    G ![2 * (k : ℤ), 0, 0] = ∑' j : ℕ, p (2 * (j + 1)) ![2 * (k : ℤ), 0, 0] := by
  rw [G_axis_eq_tsum_even k, (summable_p_even_axis k).tsum_eq_zero_add]
  have h0 : p (2 * 0) ![2 * (k : ℤ), 0, 0] = 0 := by
    rw [p_even_axis]
    have hq0 : q 0 (2 * (k : ℤ)) = 0 := by
      simpa using q_even_two_mul_of_lt (by omega : 0 < k)
    rw [mul_zero, hq0, zero_mul]
  rw [h0, zero_add]

/-! ## 2. Stirling asymptotics and global bound for `a j := q (2 * j) 0` -/

/-- Central binomial probability at `2 * j`. -/
def a (j : ℕ) : ℝ := q (2 * j) 0

lemma a_eq (j : ℕ) : a j = (Nat.centralBinom j : ℝ) / 4 ^ j := q_even_zero j

lemma a_nonneg (j : ℕ) : 0 ≤ a j := by
  rw [a_eq]; positivity

lemma a_pos (j : ℕ) : 0 < a j := by
  rw [a_eq]
  have : 0 < Nat.centralBinom j := Nat.centralBinom_pos j
  positivity

lemma a_sq_le (j : ℕ) : a j ^ 2 * (2 * (j : ℝ) + 1) ≤ 1 := by
  rw [a_eq]
  have hcb := cb_sq j
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
  calc
    (Nat.centralBinom j : ℝ) ^ 2 * (2 * (j : ℝ) + 1) ≤ 16 ^ j := hcb
    _ = (4 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma a_le_inv_sqrt (j : ℕ) : a j ≤ 1 / Real.sqrt (2 * (j : ℝ) + 1) := by
  have h1 : a j ≤ Real.sqrt (1 / (2 * (j : ℝ) + 1)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    exact a_sq_le j
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1

lemma a_cube_le (j : ℕ) (hj : 1 ≤ j) :
    a j ^ 3 ≤ 1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ))) := by
  have hjpos : (0 : ℝ) < j := by positivity
  have h1 : a j ≤ 1 / Real.sqrt (2 * (j : ℝ)) := by
    refine (a_le_inv_sqrt j).trans ?_
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith))
  have h3 : a j ^ 3 ≤ (1 / Real.sqrt (2 * (j : ℝ))) ^ 3 :=
    pow_le_pow_left₀ (a_nonneg j) h1 3
  refine h3.trans_eq ?_
  rw [div_pow, one_pow, pow_succ, Real.sq_sqrt (by positivity)]

lemma sqrt_mul_a_eq_stirling {j : ℕ} (hj : 1 ≤ j) :
    Real.sqrt (j : ℝ) * a j = Stirling.stirlingSeq (2 * j) / (Stirling.stirlingSeq j) ^ 2 := by
  have hjpos : (0 : ℝ) < j := by positivity
  rw [a_eq, Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega)]
  have hdvd : Nat.factorial j * Nat.factorial j ∣ Nat.factorial (2 * j) := by
    simpa [two_mul] using Nat.factorial_mul_factorial_dvd_factorial_add j j
  have hcast : (((Nat.factorial (2 * j)) / (Nat.factorial j * Nat.factorial (2 * j - j)) : ℕ) : ℝ) =
      ((Nat.factorial (2 * j) : ℝ) / ((Nat.factorial j : ℝ) ^ 2)) := by
    rw [show 2 * j - j = j by omega, Nat.cast_div hdvd (by positivity), Nat.cast_mul, sq]
  rw [hcast]
  have hs1 : Stirling.stirlingSeq j =
      (Nat.factorial j : ℝ) / (Real.sqrt (2 * j) * ((j : ℝ) / exp 1) ^ j) := rfl
  have hs2 : Stirling.stirlingSeq (2 * j) =
      (Nat.factorial (2 * j) : ℝ) /
        (Real.sqrt (2 * ((2 * j : ℕ) : ℝ)) * (((2 * j : ℕ) : ℝ) / exp 1) ^ (2 * j)) := rfl
  rw [hs1, hs2]
  have hpow : (((2 * j : ℕ) : ℝ) / exp 1) ^ (2 * j) =
      (4 : ℝ) ^ j * ((j : ℝ) / exp 1) ^ (2 * j) := by
    push_cast
    rw [mul_div_assoc, mul_pow, pow_mul (2 : ℝ) 2 j, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hsq : Real.sqrt (2 * ((2 * j : ℕ) : ℝ)) = 2 * Real.sqrt (j : ℝ) := by
    push_cast
    rw [show (2 : ℝ) * (2 * j) = 2 ^ 2 * j by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [hpow, hsq]
  have h1 : (Real.sqrt (2 * (j : ℝ))) ^ 2 = 2 * (j : ℝ) := Real.sq_sqrt (by positivity)
  have h2 : (((j : ℝ) / exp 1) ^ j) ^ 2 = ((j : ℝ) / exp 1) ^ (2 * j) := by
    rw [← pow_mul, mul_comm j 2]
  have h3 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h4 : exp 1 ≠ 0 := exp_ne_zero 1
  field_simp
  rw [h1, h2, Real.sq_sqrt hjpos.le]
  ring

lemma tendsto_sqrt_mul_a :
    Tendsto (fun j : ℕ => Real.sqrt (j : ℝ) * a j) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h2 : Tendsto (fun j : ℕ => 2 * j) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  have hlim : Tendsto (fun j : ℕ => Stirling.stirlingSeq (2 * j) / (Stirling.stirlingSeq j) ^ 2)
      atTop (𝓝 (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2).div
      (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2) (by positivity)
  have hval : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 / Real.sqrt Real.pi := by
    rw [Real.sq_sqrt Real.pi_pos.le]
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hval] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun j hj => (sqrt_mul_a_eq_stirling hj).symm⟩)

/-! ## 3. Exact product formula and Gaussian bounds for `R j k` -/

/-- Ratio `q (2j) (2k) / q (2j) 0 = C(2j, j+k) / C(2j, j)`. -/
def R (j k : ℕ) : ℝ := ((2 * j).choose (j + k) : ℝ) / ((2 * j).choose j : ℝ)

lemma q_even_two_mul_eq_R_mul_a (j k : ℕ) :
    q (2 * j) (2 * (k : ℤ)) = R j k * a j := by
  rw [q_even_two_mul, a_eq, Nat.centralBinom_eq_two_mul_choose, R]
  have hc : (0 : ℝ) < ((2 * j).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  field_simp

lemma R_eq_prod {j k : ℕ} (hkj : k ≤ j) :
    R j k = ∏ i ∈ Finset.range k, ((j : ℝ) - i) / ((j : ℝ) + 1 + i) := by
  induction k with
  | zero =>
    have hc : ((2 * j).choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp [R, div_self hc]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (by omega), R, R]
    have hstep : (2 * j).choose (j + k + 1) * (j + k + 1) = (2 * j).choose (j + k) * (j - k) := by
      have h := Nat.choose_succ_right_eq (2 * j) (j + k)
      rwa [show 2 * j - (j + k) = j - k by omega] at h
    have hstepR : ((2 * j).choose (j + k + 1) : ℝ) * ((j : ℝ) + 1 + k) =
        ((2 * j).choose (j + k) : ℝ) * ((j : ℝ) - k) := by
      have hk_le : k ≤ j := by omega
      have h' : (((2 * j).choose (j + k + 1) * (j + k + 1) : ℕ) : ℝ) =
          (((2 * j).choose (j + k) * (j - k) : ℕ) : ℝ) := by exact_mod_cast hstep
      push_cast [hk_le] at h'
      linarith
    have hc : (0 : ℝ) < ((2 * j).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hden : (0 : ℝ) < (j : ℝ) + 1 + k := by positivity
    rw [show j + (k + 1) = j + k + 1 by omega]
    field_simp
    linarith

lemma sum_two_mul_add_one (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma one_sub_div_one_add_le_exp {x : ℝ} (hx0 : 0 ≤ x) :
    (1 - x) / (1 + x) ≤ exp (-2 * x) := by
  let g : ℝ → ℝ := fun t => (1 + t) * exp (-2 * t) - (1 - t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - (1 + 2 * t) * exp (-2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => exp (-2 * s)) (exp (-2 * t) * (-2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    have h3 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    convert (h1.fun_mul h2).fun_sub h3 using 1
    ring
  have hmono : Monotone g := by
    refine monotone_of_hasDerivAt_nonneg hderiv (fun t => ?_)
    have hexp : 1 + 2 * t ≤ exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have hmul : (1 + 2 * t) * exp (-2 * t) ≤ exp (2 * t) * exp (-2 * t) :=
      mul_le_mul_of_nonneg_right hexp (exp_pos _).le
    rw [← exp_add, show 2 * t + -2 * t = 0 by ring, exp_zero] at hmul
    change (0 : ℝ) ≤ 1 - (1 + 2 * t) * exp (-2 * t)
    linarith
  have hg : 0 ≤ g x := by
    calc (0 : ℝ) = g 0 := by simp [g]
      _ ≤ g x := hmono hx0
  have h1x : 0 < 1 + x := by linarith
  rw [div_le_iff₀ h1x]
  dsimp [g] at hg
  linarith

lemma exp_le_one_sub_div_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    exp (-2 * x - x ^ 3) ≤ (1 - x) / (1 + x) := by
  let h : ℝ → ℝ := fun t => Real.log ((1 - t) / (1 + t)) + 2 * t + t ^ 3
  have hcont : ContinuousOn h (Icc 0 (1 / 2)) := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hdiv_ne : (1 - t) / (1 + t) ≠ 0 := (div_pos h1mt h1pt).ne'
    have hc1 : ContinuousAt (fun s : ℝ => (1 - s) / (1 + s)) t :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id) h1pt.ne'
    have hc2 : ContinuousAt (fun s : ℝ => Real.log ((1 - s) / (1 + s))) t :=
      hc1.log hdiv_ne
    have hc3 : ContinuousAt (fun s : ℝ => 2 * s) t := continuousAt_const.mul continuousAt_id
    have hc4 : ContinuousAt (fun s : ℝ => s ^ 3) t := continuousAt_id.pow 3
    exact ((hc2.add hc3).add hc4).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt h (t ^ 2 * (1 - 3 * t ^ 2) / (1 - t ^ 2)) (interior (Icc (0 : ℝ) (1 / 2))) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hdiv_pos : 0 < (1 - t) / (1 + t) := div_pos h1mt h1pt
    have hd1 : HasDerivAt (fun s : ℝ => (1 - s) / (1 + s)) (-2 / (1 + t) ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      convert ha.fun_div hb h1pt.ne' using 1
      ring
    have hdlog : HasDerivAt (fun s : ℝ => Real.log ((1 - s) / (1 + s)))
        ((-2 / (1 + t) ^ 2) / ((1 - t) / (1 + t))) t := hd1.log hdiv_pos.ne'
    have hd2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hsum : HasDerivAt h ((-2 / (1 + t) ^ 2) / ((1 - t) / (1 + t)) + 2 + 3 * t ^ 2) t :=
      (hdlog.fun_add hd2).fun_add hd3
    refine hsum.hasDerivWithinAt.congr_deriv ?_
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1mt.ne', h1pt.ne', hsq]
    ring
  have hnonneg : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 2)),
      0 ≤ t ^ 2 * (1 - 3 * t ^ 2) / (1 - t ^ 2) := by
    intro t ht
    rw [interior_Icc] at ht
    have h1 : 0 ≤ 1 - 3 * t ^ 2 := by nlinarith [ht.1, ht.2]
    have h2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    positivity
  have hmono : MonotoneOn h (Icc 0 (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) hcont hderiv hnonneg
  have hh0 : h 0 = 0 := by simp [h]
  have hhx : 0 ≤ h x := by
    rw [← hh0]
    exact hmono (left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx1⟩ hx0
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hlog : -2 * x - x ^ 3 ≤ Real.log ((1 - x) / (1 + x)) := by
    dsimp [h] at hhx
    linarith
  calc exp (-2 * x - x ^ 3) ≤ exp (Real.log ((1 - x) / (1 + x))) := exp_le_exp.mpr hlog
    _ = (1 - x) / (1 + x) := exp_log (div_pos h1mx h1px)

lemma R_le_exp {j k : ℕ} (hkj : k ≤ j) :
    R j k ≤ exp (-2 * (k : ℝ) ^ 2 / (2 * (j : ℝ) + 1)) := by
  rw [R_eq_prod hkj]
  have hterm : ∀ i ∈ Finset.range k,
      ((j : ℝ) - i) / ((j : ℝ) + 1 + i) ≤ exp (-2 * ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1))) := by
    intro i _
    have hx0 : 0 ≤ (2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1) := by positivity
    have hle := one_sub_div_one_add_le_exp hx0
    refine le_trans (le_of_eq ?_) hle
    field_simp
    ring
  have hnonneg : ∀ i ∈ Finset.range k, 0 ≤ ((j : ℝ) - i) / ((j : ℝ) + 1 + i) := by
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    have hj : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i ≤ j)
    have h1 : 0 ≤ (j : ℝ) - i := by linarith
    positivity
  calc ∏ i ∈ Finset.range k, ((j : ℝ) - i) / ((j : ℝ) + 1 + i)
      ≤ ∏ i ∈ Finset.range k, exp (-2 * ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1))) :=
        Finset.prod_le_prod₀ hnonneg hterm
    _ = exp (∑ i ∈ Finset.range k, (-2 * ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)))) := by
        rw [Real.exp_sum]
    _ = exp (-2 * (k : ℝ) ^ 2 / (2 * (j : ℝ) + 1)) := by
        congr 1
        have hmul : ∑ i ∈ Finset.range k, (-2 * ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1))) =
            (-2 / (2 * (j : ℝ) + 1)) * ∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hmul, sum_two_mul_add_one]
        ring

lemma exp_le_R {j k : ℕ} (hkj : 2 * k ≤ j) (hj : 1 ≤ j) :
    exp (-(k : ℝ) ^ 2 / (j : ℝ) - (k : ℝ) ^ 4 / (j : ℝ) ^ 3) ≤ R j k := by
  rw [R_eq_prod (by omega : k ≤ j)]
  have hjpos : (0 : ℝ) < j := by positivity
  have hterm : ∀ i ∈ Finset.range k,
      exp (-2 * ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) - ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ 3)
        ≤ ((j : ℝ) - i) / ((j : ℝ) + 1 + i) := by
    intro i hi
    have hi' : i < k := Finset.mem_range.mp hi
    have hx0 : 0 ≤ (2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1) := by positivity
    have hx1 : (2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hik : 2 * (i + 1) ≤ 2 * k := by omega
      have h2k : (2 * k : ℝ) ≤ j := by exact_mod_cast hkj
      have hi2 : (2 * (i : ℝ) + 1) ≤ 2 * k := by
        have : (2 * i + 2 : ℝ) ≤ 2 * k := by exact_mod_cast hik
        linarith
      linarith
    have hle := exp_le_one_sub_div_one_add hx0 hx1
    refine hle.trans (le_of_eq ?_)
    field_simp
    ring
  have hprod_le : ∏ i ∈ Finset.range k,
        exp (-2 * ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) - ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ 3)
      ≤ ∏ i ∈ Finset.range k, ((j : ℝ) - i) / ((j : ℝ) + 1 + i) :=
    Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le) hterm
  refine le_trans ?_ hprod_le
  rw [← Real.exp_sum]
  apply exp_le_exp.mpr
  have hsum1 : ∑ i ∈ Finset.range k, (-2 * ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) -
      ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ 3) =
      (-2 / (2 * (j : ℝ) + 1)) * (k : ℝ) ^ 2 -
      ∑ i ∈ Finset.range k, ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ 3 := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← sum_two_mul_add_one k, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum1]
  have hpart1 : -(k : ℝ) ^ 2 / (j : ℝ) ≤ (-2 / (2 * (j : ℝ) + 1)) * (k : ℝ) ^ 2 := by
    have : 2 * (j : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith
    have hle : 2 / (2 * (j : ℝ) + 1) ≤ 1 / (j : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hjpos]
      linarith
    have h1 : -(k : ℝ) ^ 2 / (j : ℝ) = -((1 / (j : ℝ)) * (k : ℝ) ^ 2) := by ring
    have h2 : (-2 / (2 * (j : ℝ) + 1)) * (k : ℝ) ^ 2 = -((2 / (2 * (j : ℝ) + 1)) * (k : ℝ) ^ 2) := by ring
    rw [h1, h2, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hpart2 : ∑ i ∈ Finset.range k, ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ 3 ≤
      (k : ℝ) ^ 4 / (j : ℝ) ^ 3 := by
    have hterm_cube : ∀ i ∈ Finset.range k,
        ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ 3 ≤ ((k : ℝ) / (j : ℝ)) ^ 3 := by
      intro i hi
      have hi' : i < k := Finset.mem_range.mp hi
      have hnum : 2 * (i : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have : (2 * i + 2 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 2 * (i + 1) ≤ 2 * k)
        linarith
      have hfrac : (2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1) ≤ (k : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hjpos]
        nlinarith
      exact pow_le_pow_left₀ (by positivity) hfrac 3
    calc ∑ i ∈ Finset.range k, ((2 * (i : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ 3
        ≤ ∑ _i ∈ Finset.range k, ((k : ℝ) / (j : ℝ)) ^ 3 := Finset.sum_le_sum hterm_cube
      _ = (k : ℝ) * ((k : ℝ) / (j : ℝ)) ^ 3 := by simp
      _ = (k : ℝ) ^ 4 / (j : ℝ) ^ 3 := by ring
  linarith

/-! ## 4. The Gaussian substitution integral `∫_{0}^∞ u^(-3/2) exp(-c / u) du = √(π / c)` -/

lemma integrableOn_rpow_neg_three_halves_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * exp (-c / u)) (Ioi 0) := by
  have himg : (fun x : ℝ => x ^ (-2 : ℝ)) '' (Ioi 0) = Ioi (0 : ℝ) := by
    ext y; rw [mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩; exact rpow_pos_of_pos hx _
    · exact fun hy => ⟨y ^ (-(1 / 2 : ℝ)), rpow_pos_of_pos hy _, by
        rw [← rpow_mul hy.le]; norm_num⟩
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => t ^ (-2 : ℝ)) (-2 * x ^ (-3 : ℝ)) (Ioi 0) x := by
    intro x hx
    have hxne : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hd : HasDerivWithinAt (fun t : ℝ => t ^ (-2 : ℝ)) (-2 * x ^ ((-2 : ℝ) - 1)) (Ioi 0) x :=
      (hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hxne)).hasDerivWithinAt
    refine hd.congr_deriv ?_
    norm_num
  have hinj : InjOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 0) :=
    (rpow_left_injOn (by norm_num : (-2 : ℝ) ≠ 0)).mono Ioi_subset_Ici_self
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hint : IntegrableOn (fun x : ℝ => 2 * exp (-c * x ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hc).const_mul 2).integrableOn
  refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hxpos : (0 : ℝ) < x := mem_Ioi.mp hx
  rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (rpow_pos_of_pos hxpos _)]
  have h1 : (x ^ (-2 : ℝ)) ^ (-(3 / 2 : ℝ)) = x ^ (3 : ℝ) := by
    rw [← rpow_mul hxpos.le]; norm_num
  have h2 : -c / (x ^ (-2 : ℝ)) = -c * x ^ 2 := by
    rw [rpow_neg hxpos.le, rpow_two, div_inv_eq_mul]
  have h3 : x ^ (-3 : ℝ) * x ^ (3 : ℝ) = 1 := by
    rw [← rpow_add hxpos]; norm_num
  rw [h1, h2]
  calc 2 * exp (-c * x ^ 2)
      = 2 * (x ^ (-3 : ℝ) * x ^ (3 : ℝ)) * exp (-c * x ^ 2) := by rw [h3, mul_one]
    _ = 2 * x ^ (-3 : ℝ) * (x ^ (3 : ℝ) * exp (-c * x ^ 2)) := by ring

lemma integral_rpow_neg_three_halves_mul_exp {c : ℝ} (_hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), u ^ (-(3 / 2 : ℝ)) * exp (-c / u) = Real.sqrt (Real.pi / c) := by
  have hsub := integral_comp_rpow_Ioi
    (fun u : ℝ => u ^ (-(3 / 2 : ℝ)) * exp (-c / u)) (p := (-2 : ℝ)) (by norm_num)
  rw [← hsub]
  have hcongr : ∫ x in Ioi (0 : ℝ),
      (|(-2 : ℝ)| * x ^ ((-2 : ℝ) - 1)) • ((x ^ (-2 : ℝ)) ^ (-(3 / 2 : ℝ)) * exp (-c / x ^ (-2 : ℝ)))
      = ∫ x in Ioi (0 : ℝ), 2 * exp (-c * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hxpos : (0 : ℝ) < x := mem_Ioi.mp hx
    rw [smul_eq_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (x ^ (-2 : ℝ)) ^ (-(3 / 2 : ℝ)) = x ^ (3 : ℝ) := by
      rw [← rpow_mul hxpos.le]; norm_num
    have h2 : -c / (x ^ (-2 : ℝ)) = -c * x ^ 2 := by
      rw [rpow_neg hxpos.le, rpow_two, div_inv_eq_mul]
    have h3 : x ^ ((-2 : ℝ) - 1) * x ^ (3 : ℝ) = 1 := by
      rw [← rpow_add hxpos]; norm_num
    rw [h1, h2]
    calc (2 * x ^ ((-2 : ℝ) - 1)) * (x ^ (3 : ℝ) * exp (-c * x ^ 2))
        = 2 * (x ^ ((-2 : ℝ) - 1) * x ^ (3 : ℝ)) * exp (-c * x ^ 2) := by ring
      _ = 2 * exp (-c * x ^ 2) := by rw [h3, mul_one]
  rw [hcongr, integral_const_mul, integral_gaussian_Ioi c]
  ring

/-! ## 5. Step-function representation and dominated convergence on `(0, ∞)` -/

/-- Step function on `(0, ∞)` whose integral equals `2 * k * G ![2 * k, 0, 0]`. -/
def F (k : ℕ) (u : ℝ) : ℝ :=
  if 0 < u then
    (k : ℝ) ^ 2 * (2 * (k : ℝ) * p (2 * Nat.ceil ((k : ℝ) ^ 2 * u)) ![2 * (k : ℤ), 0, 0])
  else 0

lemma F_nonneg (k : ℕ) (u : ℝ) : 0 ≤ F k u := by
  unfold F
  split_ifs
  · have := p_nonneg (2 * Nat.ceil ((k : ℝ) ^ 2 * u)) ![2 * (k : ℤ), 0, 0]
    positivity
  · exact le_refl 0

lemma measurable_F (k : ℕ) : Measurable (F k) := by
  unfold F
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine measurable_const.mul (measurable_const.mul ?_)
  have hp_meas : Measurable (fun n : ℕ => p (2 * n) ![2 * (k : ℤ), 0, 0]) := measurable_from_top
  exact hp_meas.comp (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))

/-- Partition of `(0, ∞)` into intervals `((j : ℝ)/k^2, (j+1 : ℝ)/k^2]`. -/
def S (k j : ℕ) : Set ℝ := Ioc ((j : ℝ) / (k : ℝ) ^ 2) (((j + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2)

lemma S_pairwise_disjoint (k : ℕ) (hk : 1 ≤ k) : Pairwise (Disjoint on S k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
    exact Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hle hkpos.le)
  · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
    exact (Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hle hkpos.le)).symm

lemma iUnion_S_eq_Ioi (k : ℕ) (hk : 1 ≤ k) : ⋃ j : ℕ, S k j = Ioi 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  ext u
  simp only [mem_iUnion, S, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨j, h1, _⟩
    have h0 : 0 ≤ (j : ℝ) / (k : ℝ) ^ 2 := by positivity
    linarith
  · intro hu
    let m : ℕ := Nat.ceil ((k : ℝ) ^ 2 * u)
    have hmpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
    refine ⟨m - 1, ?_, ?_⟩
    · rw [div_lt_iff₀ hkpos, mul_comm]
      exact Nat.lt_ceil.mp (by omega : m - 1 < m)
    · rw [le_div_iff₀ hkpos, mul_comm]
      have hm1 : (m - 1 + 1 : ℕ) = m := by omega
      rw [hm1]
      exact Nat.le_ceil ((k : ℝ) ^ 2 * u)

lemma F_eqOn_S (k j : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : u ∈ S k j) :
    F k u = (k : ℝ) ^ 2 * (2 * (k : ℝ) * p (2 * (j + 1)) ![2 * (k : ℤ), 0, 0]) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rcases hu with ⟨h1, h2⟩
  have hu0 : 0 < u := by
    have : 0 ≤ (j : ℝ) / (k : ℝ) ^ 2 := by positivity
    linarith
  have hlt : (j : ℝ) < (k : ℝ) ^ 2 * u := by
    rw [div_lt_iff₀ hkpos] at h1
    linarith
  have hle : (k : ℝ) ^ 2 * u ≤ ((j + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hkpos] at h2
    linarith
  have hceil : Nat.ceil ((k : ℝ) ^ 2 * u) = j + 1 := by
    have h1' : j < Nat.ceil ((k : ℝ) ^ 2 * u) := Nat.lt_ceil.mpr hlt
    have h2' : Nat.ceil ((k : ℝ) ^ 2 * u) ≤ j + 1 := Nat.ceil_le.mpr hle
    omega
  unfold F
  rw [ite_eq_left_iff.mpr (fun h => absurd hu0 h), hceil]

lemma integral_F_eq_two_mul_G (k : ℕ) (hk : 1 ≤ k) (hFi : IntegrableOn (F k) (Ioi 0)) :
    ∫ u in Ioi 0, F k u = 2 * (k : ℝ) * G ![2 * (k : ℤ), 0, 0] := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hU := iUnion_S_eq_Ioi k hk
  rw [← hU] at hFi ⊢
  rw [integral_iUnion (s := S k) (fun _ => measurableSet_Ioc) (S_pairwise_disjoint k hk) hFi]
  have hterm : ∀ j : ℕ,
      ∫ u in S k j, F k u = 2 * (k : ℝ) * p (2 * (j + 1)) ![2 * (k : ℤ), 0, 0] := by
    intro j
    rw [S, setIntegral_congr_fun measurableSet_Ioc (fun u hu => F_eqOn_S k j hk hu)]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]
    have hdiff : ((j + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 - (j : ℝ) / (k : ℝ) ^ 2 = 1 / (k : ℝ) ^ 2 := by
      push_cast; ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  simp_rw [hterm]
  have hs_succ : Summable (fun j : ℕ => p (2 * (j + 1)) ![2 * (k : ℤ), 0, 0]) :=
    (summable_p_even_axis k).comp_injective (fun _ _ h => by omega)
  rw [tsum_mul_left, G_axis_eq_tsum_even_succ k hk]

/-- Uniform dominating function `H(u) = u^(-3/2) * exp(-(1/3) / u)` for `k ≥ 2`. -/
def H (u : ℝ) : ℝ := u ^ (-(3 / 2 : ℝ)) * exp (-(1 / 3 : ℝ) / u)

lemma H_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ H u := by
  unfold H
  exact mul_nonneg (rpow_nonneg hu.le _) (exp_pos _).le

lemma F_le_H {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) :
    ‖F k u‖ ≤ H u := by
  have hu0 : 0 < u := mem_Ioi.mp hu
  rw [Real.norm_of_nonneg (F_nonneg k u)]
  unfold F
  rw [ite_eq_left_iff.mpr (fun h => absurd hu0 h)]
  set j : ℕ := Nat.ceil ((k : ℝ) ^ 2 * u)
  have hjpos : 1 ≤ j := Nat.ceil_pos.mpr (by positivity)
  rw [p_even_axis]
  by_cases hjk : j < k
  · rw [q_even_two_mul_of_lt hjk, zero_mul, mul_zero, mul_zero]
    exact H_nonneg hu0
  · have hkj : k ≤ j := Nat.le_of_not_lt hjk
    have hj2 : 2 ≤ j := le_trans hk hkj
    have hj_real : (0 : ℝ) < (j : ℝ) := by positivity
    have hk_real : (0 : ℝ) < (k : ℝ) := by positivity
    rw [q_even_two_mul_eq_R_mul_a, show q (2 * j) 0 = a j from rfl]
    have hF_eq : (k : ℝ) ^ 2 * (2 * (k : ℝ) * (R j k * a j * a j ^ 2)) =
        2 * (k : ℝ) ^ 3 * R j k * a j ^ 3 := by ring
    rw [hF_eq]
    have hR : R j k ≤ exp (-(1 / 3 : ℝ) / u) := by
      refine (R_le_exp hkj).trans (exp_le_exp.mpr ?_)
      have hceil_lt : (j : ℝ) - 1 < (k : ℝ) ^ 2 * u := by
        have hlt : j - 1 < j := by omega
        have := Nat.lt_ceil.mp hlt
        have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub hjpos, Nat.cast_one]
        linarith
      have hj_le_2 : (j : ℝ) ≤ 2 * ((j : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        linarith
      have h2j1 : 2 * (j : ℝ) + 1 ≤ 3 * (j : ℝ) := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
        linarith
      have h6 : 2 * (j : ℝ) + 1 < 6 * (k : ℝ) ^ 2 * u := by linarith
      rw [show -2 * (k : ℝ) ^ 2 / (2 * (j : ℝ) + 1) = -(2 * (k : ℝ) ^ 2 / (2 * (j : ℝ) + 1)) by ring,
        show -(1 / 3 : ℝ) / u = -(1 / (3 * u)) by ring, neg_le_neg_iff,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have ha : a j ^ 3 ≤ 1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ))) := a_cube_le j hjpos
    have hR0 : 0 ≤ R j k := by
      rw [R]
      positivity
    have hprod : 2 * (k : ℝ) ^ 3 * R j k * a j ^ 3 ≤
        2 * (k : ℝ) ^ 3 * exp (-(1 / 3 : ℝ) / u) * (1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ)))) := by
      have h1 : 2 * (k : ℝ) ^ 3 * R j k ≤ 2 * (k : ℝ) ^ 3 * exp (-(1 / 3 : ℝ) / u) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      have h2 : 2 * (k : ℝ) ^ 3 * R j k * a j ^ 3 ≤
          2 * (k : ℝ) ^ 3 * exp (-(1 / 3 : ℝ) / u) * a j ^ 3 :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (a_nonneg j) 3)
      exact h2.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    refine hprod.trans ?_
    have hj_ge_u : (k : ℝ) ^ 2 * u ≤ (j : ℝ) := Nat.le_ceil _
    have hkj_le : (k : ℝ) ^ 2 / (j : ℝ) ≤ 1 / u := by
      rw [div_le_div_iff₀ hj_real hu0]
      linarith
    have hsqrt_le : Real.sqrt ((k : ℝ) ^ 2 / (j : ℝ)) ≤ Real.sqrt (1 / u) :=
      Real.sqrt_le_sqrt hkj_le
    have halg : 2 * (k : ℝ) ^ 3 * exp (-(1 / 3 : ℝ) / u) *
        (1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ)))) =
        (1 / Real.sqrt 2) * (((k : ℝ) ^ 2 / (j : ℝ)) * Real.sqrt ((k : ℝ) ^ 2 / (j : ℝ))) *
          exp (-(1 / 3 : ℝ) / u) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hk_real.le,
        Real.sqrt_mul (by positivity)]
      field_simp
    rw [halg]
    have hsqrt2 : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hpow_le : ((k : ℝ) ^ 2 / (j : ℝ)) * Real.sqrt ((k : ℝ) ^ 2 / (j : ℝ)) ≤
        (1 / u) * Real.sqrt (1 / u) :=
      mul_le_mul hkj_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have hrpow : (1 / u) * Real.sqrt (1 / u) = u ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg_one,
        ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]
      norm_num
    rw [H, ← hrpow]
    calc (1 / Real.sqrt 2) * (((k : ℝ) ^ 2 / (j : ℝ)) * Real.sqrt ((k : ℝ) ^ 2 / (j : ℝ))) *
          exp (-(1 / 3 : ℝ) / u)
        ≤ 1 * ((1 / u) * Real.sqrt (1 / u)) * exp (-(1 / 3 : ℝ) / u) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          exact mul_le_mul hsqrt2 hpow_le (by positivity) zero_le_one
      _ = (1 / u) * Real.sqrt (1 / u) * exp (-(1 / 3 : ℝ) / u) := by ring

lemma tendsto_F_atTop {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) :
    Tendsto (fun k : ℕ => F k u) atTop
      (𝓝 ((2 / (Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ)) * exp (-1 / u)))) := by
  have hu0 : 0 < u := mem_Ioi.mp hu
  let j : ℕ → ℕ := fun k => Nat.ceil ((k : ℝ) ^ 2 * u)
  have hj_atTop : Tendsto j atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun M => ?_)
    have hk2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * u) atTop atTop := hk2.atTop_mul_const hu0
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hlim (M : ℝ)
    refine ⟨K, fun k hk => ?_⟩
    exact Nat.cast_le.mp ((hK k hk).trans (Nat.le_ceil _))
  have hj_div_k2 : Tendsto (fun k : ℕ => (j k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => u) (h := fun k : ℕ => u + 1 / (k : ℝ) ^ 2) tendsto_const_nhds ?_ ?_ ?_
    · have hk2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have h0 : Tendsto (fun k : ℕ => 1 / (k : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hk2
      simpa using tendsto_const_nhds.add h0
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hkpos, mul_comm]
      exact Nat.le_ceil _
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ 2 * u)
      rw [div_le_iff₀ hkpos]
      have : (u + 1 / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * u + 1 := by
        field_simp
      rw [this]
      exact hceil.le
  have hk2_div_j : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / (j k : ℝ)) atTop (𝓝 (1 / u)) := by
    have hinv := hj_div_k2.inv₀ hu0.ne'
    simpa [one_div, inv_div] using hinv
  have h2k_le_j : ∀ᶠ k : ℕ in atTop, 2 * k ≤ j k := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / u)
    filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
    have hkK : (2 / u) < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hk)
    have hle : (2 * k : ℝ) ≤ (k : ℝ) ^ 2 * u := by
      have : 2 < (k : ℝ) * u := by rwa [div_lt_iff₀ hu0] at hkK
      have hkpos : (0 : ℝ) < k := by positivity
      nlinarith
    have hle' : ((2 * k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * u := by
      push_cast
      exact hle
    exact Nat.cast_le.mp (hle'.trans (Nat.le_ceil _))
  have hR_lim : Tendsto (fun k : ℕ => R (j k) k) atTop (𝓝 (exp (-1 / u))) := by
    have h_ub : Tendsto (fun k : ℕ => exp (-2 * (k : ℝ) ^ 2 / (2 * (j k : ℝ) + 1)))
        atTop (𝓝 (exp (-1 / u))) := by
      have hexp : Tendsto (fun k : ℕ => -2 * (k : ℝ) ^ 2 / (2 * (j k : ℝ) + 1))
          atTop (𝓝 (-1 / u)) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) ^ 2 / (j k : ℝ)) * (-(2 * (j k : ℝ)) / (2 * (j k : ℝ) + 1)))
            atTop (𝓝 ((1 / u) * (-1))) := by
          refine hk2_div_j.mul ?_
          have h2j : Tendsto (fun n : ℕ => (2 * (n : ℝ)) / (2 * (n : ℝ) + 1)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun n : ℕ => 1 + 1 / (2 * (n : ℝ))) atTop (𝓝 (1 + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
                  (tendsto_natCast_atTop_atTop (R := ℝ))))
            have hinv' : Tendsto (fun n : ℕ => (1 + 1 / (2 * (n : ℝ)))⁻¹) atTop (𝓝 1) := by
              simpa using hinv.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
            refine hinv'.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
          simpa [neg_div] using (h2j.comp hj_atTop).neg
        have hval : (1 / u) * (-1 : ℝ) = -1 / u := by ring
        rw [hval] at h1
        refine h1.congr' (eventually_atTop.mpr ⟨1, fun k _ => ?_⟩)
        have hjk0 : (j k : ℝ) ≠ 0 := by
          have : 0 < j k := Nat.ceil_pos.mpr (by positivity)
          exact Nat.cast_ne_zero.mpr this.ne'
        field_simp
      exact Real.continuous_exp.continuousAt.tendsto.comp hexp
    have h_lb : Tendsto (fun k : ℕ => exp (-(k : ℝ) ^ 2 / (j k : ℝ) - (k : ℝ) ^ 4 / (j k : ℝ) ^ 3))
        atTop (𝓝 (exp (-1 / u))) := by
      have hexp : Tendsto (fun k : ℕ => -(k : ℝ) ^ 2 / (j k : ℝ) - (k : ℝ) ^ 4 / (j k : ℝ) ^ 3)
          atTop (𝓝 (-1 / u - 0)) := by
        have hneg : Tendsto (fun k : ℕ => -(k : ℝ) ^ 2 / (j k : ℝ)) atTop (𝓝 (-1 / u)) := by
          simpa [neg_div] using hk2_div_j.neg
        refine hneg.sub ?_
        have h0 : Tendsto (fun k : ℕ => ((k : ℝ) ^ 2 / (j k : ℝ)) ^ 2 / (j k : ℝ))
            atTop (𝓝 0) :=
          (hk2_div_j.pow 2).div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hj_atTop)
        exact h0.congr' (eventually_atTop.mpr ⟨1, fun k _ => by ring⟩)
      have hexp' : Tendsto (fun k : ℕ => -(k : ℝ) ^ 2 / (j k : ℝ) - (k : ℝ) ^ 4 / (j k : ℝ) ^ 3)
          atTop (𝓝 (-1 / u)) := by simpa using hexp
      exact Real.continuous_exp.continuousAt.tendsto.comp hexp'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb h_ub ?_ ?_
    · filter_upwards [h2k_le_j, eventually_ge_atTop 1] with k h2k _
      have hj1 : 1 ≤ j k := Nat.ceil_pos.mpr (by positivity)
      exact exp_le_R h2k hj1
    · filter_upwards [h2k_le_j] with k h2k
      exact R_le_exp (by omega)
  have ha_lim : Tendsto (fun k : ℕ => (Real.sqrt (j k : ℝ) * a (j k)) ^ 3)
      atTop (𝓝 ((1 / Real.sqrt Real.pi) ^ 3)) :=
    ((tendsto_sqrt_mul_a.pow 3).comp hj_atTop)
  have hpref : Tendsto (fun k : ℕ => 2 * ((k : ℝ) ^ 2 / (j k : ℝ)) * Real.sqrt ((k : ℝ) ^ 2 / (j k : ℝ)))
      atTop (𝓝 (2 * (1 / u) * Real.sqrt (1 / u))) :=
    (tendsto_const_nhds.mul hk2_div_j).mul (hk2_div_j.sqrt)
  have hprod : Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) ^ 2 / (j k : ℝ)) * Real.sqrt ((k : ℝ) ^ 2 / (j k : ℝ))) *
        (Real.sqrt (j k : ℝ) * a (j k)) ^ 3 * R (j k) k)
      atTop (𝓝 ((2 * (1 / u) * Real.sqrt (1 / u)) * (1 / Real.sqrt Real.pi) ^ 3 * exp (-1 / u))) :=
    (hpref.mul ha_lim).mul hR_lim
  have hlim_eq : (2 * (1 / u) * Real.sqrt (1 / u)) * (1 / Real.sqrt Real.pi) ^ 3 * exp (-1 / u) =
      (2 / (Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ)) * exp (-1 / u)) := by
    have hrpow : (1 / u) * Real.sqrt (1 / u) = u ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg_one,
        ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]
      norm_num
    have hpi : (1 / Real.sqrt Real.pi) ^ 3 = 1 / (Real.pi * Real.sqrt Real.pi) := by
      rw [div_pow, one_pow, pow_succ, Real.sq_sqrt Real.pi_pos.le]
    rw [hpi, show 2 * (1 / u) * Real.sqrt (1 / u) = 2 * ((1 / u) * Real.sqrt (1 / u)) by ring, hrpow]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by positivity
  have hjpos : (0 : ℝ) < j k := by
    have : 1 ≤ j k := Nat.ceil_pos.mpr (by positivity)
    positivity
  unfold F
  rw [ite_eq_left_iff.mpr (fun h => absurd hu0 h), p_even_axis, q_even_two_mul_eq_R_mul_a,
    show q (2 * (j k)) 0 = a (j k) from rfl]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hkpos.le]
  have hsqj : (Real.sqrt (j k : ℝ)) ^ 2 = (j k : ℝ) := Real.sq_sqrt hjpos.le
  have hsqj3 : (Real.sqrt (j k : ℝ)) ^ 3 * (Real.sqrt (j k : ℝ))⁻¹ = (j k : ℝ) := by
    have hne : Real.sqrt (j k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
    calc (Real.sqrt (j k : ℝ)) ^ 3 * (Real.sqrt (j k : ℝ))⁻¹
        = (Real.sqrt (j k : ℝ)) ^ 2 * (Real.sqrt (j k : ℝ) * (Real.sqrt (j k : ℝ))⁻¹) := by ring
      _ = (j k : ℝ) * 1 := by rw [hsqj, mul_inv_cancel₀ hne]
      _ = (j k : ℝ) := mul_one _
  calc (2 * ((k : ℝ) ^ 2 / (j k : ℝ)) * ((k : ℝ) / Real.sqrt (j k : ℝ))) *
        (Real.sqrt (j k : ℝ) * a (j k)) ^ 3 * R (j k) k
      = 2 * (k : ℝ) ^ 3 * ((j k : ℝ)⁻¹ * (Real.sqrt (j k : ℝ) ^ 3 * (Real.sqrt (j k : ℝ))⁻¹)) *
          R (j k) k * a (j k) ^ 3 := by ring
    _ = 2 * (k : ℝ) ^ 3 * ((j k : ℝ)⁻¹ * (j k : ℝ)) * R (j k) k * a (j k) ^ 3 := by rw [hsqj3]
    _ = 2 * (k : ℝ) ^ 3 * R (j k) k * a (j k) ^ 3 := by rw [inv_mul_cancel₀ hjpos.ne', mul_one]
    _ = (k : ℝ) ^ 2 * (2 * (k : ℝ) * (R (j k) k * a (j k) * a (j k) ^ 2)) := by ring

/-! ## 6. Main theorems -/

/-- Explicit `O(1 / k)` upper bound for `G ![2 * k, 0, 0]` for all `k ≥ 2`. -/
theorem axis_G_le_div (k : ℕ) (hk : 2 ≤ k) :
    G ![2 * (k : ℤ), 0, 0] ≤ Real.sqrt (3 * Real.pi) / (2 * (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hH_int : IntegrableOn H (Ioi 0) :=
    integrableOn_rpow_neg_three_halves_mul_exp (c := (1 / 3 : ℝ)) (by norm_num)
  have hF_int : IntegrableOn (F k) (Ioi 0) := by
    refine hH_int.mono' (measurable_F k).aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => F_le_H hk hu)
  have hint_le : ∫ u in Ioi 0, F k u ≤ ∫ u in Ioi 0, H u := by
    refine setIntegral_mono_on hF_int hH_int measurableSet_Ioi (fun u hu => ?_)
    have := F_le_H hk hu
    rwa [Real.norm_of_nonneg (F_nonneg k u)] at this
  rw [integral_F_eq_two_mul_G k hk1 hF_int] at hint_le
  have hH_val : ∫ u in Ioi 0, H u = Real.sqrt (3 * Real.pi) := by
    have := integral_rpow_neg_three_halves_mul_exp (c := (1 / 3 : ℝ)) (by norm_num)
    simpa [H, div_div, mul_comm Real.pi 3] using this
  rw [hH_val] at hint_le
  have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  rwa [le_div_iff₀ hkpos, mul_comm]

/-- Along the axis `n = ![2 * k, 0, 0]`, `|n| G n → 2 / π`. -/
theorem tendsto_two_mul_axis_G :
    Tendsto (fun k : ℕ => (2 * (k : ℝ)) * G ![2 * (k : ℤ), 0, 0]) atTop (𝓝 (2 / Real.pi)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hH_int : Integrable H μ :=
    integrableOn_rpow_neg_three_halves_mul_exp (c := (1 / 3 : ℝ)) (by norm_num)
  have hF_meas : ∀ᶠ k : ℕ in atTop, AEStronglyMeasurable (F k) μ :=
    Eventually.of_forall (fun k => (measurable_F k).aestronglyMeasurable)
  have h_bound : ∀ᶠ k : ℕ in atTop, ∀ᵐ u ∂μ, ‖F k u‖ ≤ H u := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => F_le_H hk hu)
  have h_lim : ∀ᵐ u ∂μ, Tendsto (fun k : ℕ => F k u) atTop
      (𝓝 ((2 / (Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ)) * exp (-1 / u)))) :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => tendsto_F_atTop hu)
  have hdct := tendsto_integral_filter_of_dominated_convergence H hF_meas h_bound hH_int h_lim
  have hlim_val : ∫ u in Ioi (0 : ℝ),
      (2 / (Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ)) * exp (-1 / u)) = 2 / Real.pi := by
    rw [integral_const_mul, integral_rpow_neg_three_halves_mul_exp (c := (1 : ℝ)) one_pos, div_one]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  rw [hlim_val] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hF_int : IntegrableOn (F k) (Ioi 0) :=
    hH_int.mono' (measurable_F k).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => F_le_H hk hu))
  exact integral_F_eq_two_mul_G k (by omega) hF_int

/-- Along the axis `n = ![2 * k, 0, 0]`, `G n → 0`. -/
theorem tendsto_axis_G_zero :
    Tendsto (fun k : ℕ => G ![2 * (k : ℤ), 0, 0]) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (1 / (2 * (k : ℝ))) * ((2 * (k : ℝ)) * G ![2 * (k : ℤ), 0, 0]))
      atTop (𝓝 (0 * (2 / Real.pi))) := by
    refine (tendsto_const_nhds.div_atTop ?_).mul tendsto_two_mul_axis_G
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (2 * (k : ℝ)) ≠ 0 := by positivity
  field_simp

/-- The Euclidean norm of `![2 * k, 0, 0]` is `2 * k`. -/
lemma norm_axis_eq (k : ℕ) :
    Real.sqrt (∑ i : Fin 3, ((![2 * (k : ℤ), 0, 0] i : ℝ)) ^ 2) = 2 * (k : ℝ) := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  push_cast
  norm_num

/-- Collected far-field statement for `SteadyCountsOnTheNet.G` along the axis `n = ![2 * k, 0, 0]`. -/
theorem far_field_of_the_counts :
    Tendsto (fun k : ℕ => (2 * (k : ℝ)) * G ![2 * (k : ℤ), 0, 0]) atTop (𝓝 (2 / Real.pi)) ∧
    Tendsto (fun k : ℕ =>
      Real.sqrt (∑ i : Fin 3, ((![2 * (k : ℤ), 0, 0] i : ℝ)) ^ 2) * G ![2 * (k : ℤ), 0, 0])
      atTop (𝓝 (2 / Real.pi)) ∧
    Tendsto (fun k : ℕ => G ![2 * (k : ℤ), 0, 0]) atTop (𝓝 0) ∧
    (∀ k : ℕ, 2 ≤ k → G ![2 * (k : ℤ), 0, 0] ≤ Real.sqrt (3 * Real.pi) / (2 * (k : ℝ))) :=
  ⟨tendsto_two_mul_axis_G,
    tendsto_two_mul_axis_G.congr (fun k => by rw [norm_axis_eq]),
    tendsto_axis_G_zero,
    axis_G_le_div⟩

end

end Physics.Gravity.FarFieldOfTheCounts

#print axioms Physics.Gravity.FarFieldOfTheCounts.far_field_of_the_counts
