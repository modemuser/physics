import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Reached.LorentzBoostOnTheWalk

/-!
# Lorentz Boosts of Walk Solutions without Boosted Smallness Hypotheses

**Records:** CRY-810
**Shows:**
- `omega_le_eps_of_H`: `H(ε)` implies `ω ≤ ε`.
- `boost freq norm bounds`: `H(ε)` and `|η| ≤ η₀` imply `|ω'| ≤ ε'` and `p' ⬝ᵥ p' ≤ ε' ^ 2` for `ε' = Real.exp η₀ * ε`.
- `link_momenta_bound_of_boost`: `|pᵢ a' b' c' m| ≤ 3 * ε'` for all `m` with `|m| ≤ ε'`.
- `boost_omega_nonneg_of_eta_le_one`, `boost_massless_of_nu_lower`: nonnegativity of `ω'` (for `|η| ≤ 1` unconditionally, and for all `η` when `2 / 5 * ε ^ 4 ≤ ν ^ 2`) and `cos ω' ≤ F a' b' c' 0` when `2 / 5 * ε ^ 4 + 5 / 48 * ε' ^ 4 ≤ ν ^ 2`.
- `boost_produces_state_unconditional` and `boost_produces_state_with_massless`: existence of `ν' ∈ [0, ω']` solving `cos ω' = F a' b' c' ν'`, full `H(3 * ε')` on `(a', b', c', ν', ω')`, and `|ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4`.
**Does not show:**
- A factor of `1` on `|pᵢ a' b' c' m|` (impossible, see item 2 above).
- Existence of `ν'` when `ν` is near `0` and `cos ω' > F a' b' c' 0` (impossible, see item 3 above).
- General `SO⁺(1,3)` rotations (as in `LorentzBoostOnTheWalk`).
- `hn : n ⬝ᵥ n = 1`: unit boost direction.
**Rests on:** WalkDispersion3D
-/

namespace Reached.LorentzBoostOfSolutions

open Real Matrix Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.WalkLawRates
open Reached.LorentzBoostOnTheWalk

/-! ### 1. Initial frequency bound `ω ≤ ε` and elementary 3-vector / hyperbolic helpers -/

/-- Under `H(ε)`, `cos ε ≤ F a b c ν = cos ω` gives `ω ≤ ε`. -/
theorem omega_le_eps_of_H {a b c ν ε ω : ℝ}
    (hε1 : ε ≤ 1) (_hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε) : ω ≤ ε := by
  have hpi : ε ≤ π := le_trans hε1 (by linarith [Real.pi_gt_three])
  have hwpi : ω ≤ π := le_trans hω1 (by linarith [Real.pi_gt_three])
  have hc : ∀ x : ℝ, |x| ≤ ε → cos ε ≤ cos x := fun x hx => by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hpi hx
  have hF : cos ε ≤ F a b c ν := by
    unfold F
    have := hc _ h1
    have := hc _ h2
    have := hc _ h3
    have := hc _ h4
    linarith
  rw [← hcos] at hF
  by_contra hlt
  push Not at hlt
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) h1
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hε0 hwpi hlt
  linarith

lemma cauchy_schwarz_dot_three (n p : Fin 3 → ℝ) :
    (n ⬝ᵥ p) ^ 2 ≤ (n ⬝ᵥ n) * (p ⬝ᵥ p) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (n 0 * p 1 - n 1 * p 0),
    sq_nonneg (n 0 * p 2 - n 2 * p 0),
    sq_nonneg (n 1 * p 2 - n 2 * p 1)]

lemma abs_dot_le_of_unit {n p : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {r : ℝ} (hr : 0 ≤ r)
    (hp : p ⬝ᵥ p ≤ r ^ 2) : |n ⬝ᵥ p| ≤ r := by
  have hcs := cauchy_schwarz_dot_three n p
  rw [hn, one_mul] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' (le_trans hcs hp) hr)

lemma cosh_add_abs_sinh_eq_exp_abs (η : ℝ) :
    cosh η + |sinh η| = Real.exp |η| := by
  rcases le_total 0 η with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
    exact Real.cosh_add_sinh η
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
    simpa [sub_eq_add_neg] using Real.cosh_sub_sinh η

lemma cosh_sub_abs_sinh_pos (η : ℝ) : 0 < cosh η - |sinh η| := by
  have hcs : cosh η ^ 2 - |sinh η| ^ 2 = 1 := by
    rw [sq_abs, Real.cosh_sq]; ring
  have hsum : 0 < cosh η + |sinh η| := by positivity [Real.cosh_pos η]
  have hprod : (cosh η - |sinh η|) * (cosh η + |sinh η|) = 1 := by linarith
  nlinarith

/-! ### 2. Exact `ε' = e^{η₀} ε` bounds on `boostω` and `boostp`, and `3 ε'` bound on `pᵢ` -/

/-- Under `H(ε)` and `|η| ≤ η₀`, both the boosted frequency `|ω'|` and the boosted 3-momentum
Euclidean norm `√(p' ⬝ᵥ p')` are bounded by `ε' = Real.exp η₀ * ε` (exact constant `1`). -/
theorem boost_freq_norm_bounds (η η₀ ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη : |η| ≤ η₀) :
    |boostω η n ω ![a, b, c]| ≤ Real.exp η₀ * ε ∧
    boostp η n ω ![a, b, c] ⬝ᵥ boostp η n ω ![a, b, c] ≤ (Real.exp η₀ * ε) ^ 2 := by
  set p := ![a, b, c]
  have hω_le : ω ≤ ε := omega_le_eps_of_H hε1 hω0 hω1 hcos h1 h2 h3 h4
  obtain ⟨-, -, hQ⟩ := size_control a b c ν ε hε0 h1 h2 h3 h4
  have hp_sq : p ⬝ᵥ p ≤ ε ^ 2 := by
    have hdot : p ⬝ᵥ p = a ^ 2 + b ^ 2 + c ^ 2 := by
      simp [p, dotProduct, Fin.sum_univ_three]; ring
    rw [hdot]
    nlinarith [sq_nonneg ν]
  have hndp : |n ⬝ᵥ p| ≤ ε := abs_dot_le_of_unit hn hε0 hp_sq
  have hexp : cosh η + |sinh η| ≤ Real.exp η₀ := by
    rw [cosh_add_abs_sinh_eq_exp_abs]
    exact Real.exp_le_exp.mpr hη
  have hcosh_nn : 0 ≤ cosh η := (Real.cosh_pos η).le
  refine ⟨?_, ?_⟩
  · unfold boostω
    have htri : |cosh η * ω + sinh η * (n ⬝ᵥ p)| ≤
        |cosh η * ω| + |sinh η * (n ⬝ᵥ p)| := abs_add_le _ _
    rw [abs_mul, abs_mul, abs_of_nonneg hcosh_nn, abs_of_nonneg hω0] at htri
    have h1' : cosh η * ω ≤ cosh η * ε := mul_le_mul_of_nonneg_left hω_le hcosh_nn
    have h2' : |sinh η| * |n ⬝ᵥ p| ≤ |sinh η| * ε :=
      mul_le_mul_of_nonneg_left hndp (abs_nonneg _)
    have h3' : (cosh η + |sinh η|) * ε ≤ Real.exp η₀ * ε :=
      mul_le_mul_of_nonneg_right hexp hε0
    linarith
  · have hpp : boostp η n ω p ⬝ᵥ boostp η n ω p =
        p ⬝ᵥ p - (n ⬝ᵥ p) ^ 2 + (cosh η * (n ⬝ᵥ p) + sinh η * ω) ^ 2 := by
      have := dot_shift p p n ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω)
        ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω)
      have hfun : boostp η n ω p =
          fun k => p k + ((cosh η - 1) * (n ⬝ᵥ p) + sinh η * ω) * n k := by
        funext k; simp only [boostp]; ring
      rw [hfun, this, hn]
      ring
    rw [hpp]
    have hlin : |cosh η * (n ⬝ᵥ p) + sinh η * ω| ≤
        cosh η * |n ⬝ᵥ p| + |sinh η| * ε := by
      have h1' : |cosh η * (n ⬝ᵥ p) + sinh η * ω| ≤
          |cosh η * (n ⬝ᵥ p)| + |sinh η * ω| := abs_add_le _ _
      rw [abs_mul, abs_mul, abs_of_nonneg hcosh_nn, abs_of_nonneg hω0] at h1'
      have h2' : |sinh η| * ω ≤ |sinh η| * ε := mul_le_mul_of_nonneg_left hω_le (abs_nonneg _)
      linarith
    have hsq : (cosh η * (n ⬝ᵥ p) + sinh η * ω) ^ 2 ≤
        (cosh η * |n ⬝ᵥ p| + |sinh η| * ε) ^ 2 := by
      rw [← sq_abs (cosh η * (n ⬝ᵥ p) + sinh η * ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlin 2
    have hx2 : (n ⬝ᵥ p) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs (n ⬝ᵥ p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hndp 2
    have hcs := Real.cosh_sq η
    have hstep1 : p ⬝ᵥ p - (n ⬝ᵥ p) ^ 2 + (cosh η * (n ⬝ᵥ p) + sinh η * ω) ^ 2 ≤
        sinh η ^ 2 * (n ⬝ᵥ p) ^ 2 + 2 * cosh η * |sinh η| * |n ⬝ᵥ p| * ε +
          cosh η ^ 2 * ε ^ 2 := by
      have hsq_exp : (cosh η * |n ⬝ᵥ p| + |sinh η| * ε) ^ 2 =
          cosh η ^ 2 * (n ⬝ᵥ p) ^ 2 + 2 * cosh η * |sinh η| * |n ⬝ᵥ p| * ε +
            sinh η ^ 2 * ε ^ 2 := by
        rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs]; ring
      nlinarith [hp_sq, hsq, hcs, hsq_exp]
    have hstep2 : sinh η ^ 2 * (n ⬝ᵥ p) ^ 2 + 2 * cosh η * |sinh η| * |n ⬝ᵥ p| * ε +
        cosh η ^ 2 * ε ^ 2 ≤ (cosh η + |sinh η|) ^ 2 * ε ^ 2 := by
      have hterm1 : sinh η ^ 2 * (n ⬝ᵥ p) ^ 2 ≤ sinh η ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
      have hterm2 : 2 * cosh η * |sinh η| * |n ⬝ᵥ p| * ε ≤
          2 * cosh η * |sinh η| * ε * ε := by
        have hc : 0 ≤ 2 * cosh η * |sinh η| * ε := by positivity
        have := mul_le_mul_of_nonneg_left hndp hc
        linarith
      have hid : (cosh η + |sinh η|) ^ 2 * ε ^ 2 =
          sinh η ^ 2 * ε ^ 2 + 2 * cosh η * |sinh η| * ε * ε + cosh η ^ 2 * ε ^ 2 := by
        rw [add_sq, sq_abs]; ring
      linarith
    have hstep3 : (cosh η + |sinh η|) ^ 2 * ε ^ 2 ≤ (Real.exp η₀ * ε) ^ 2 := by
      have hmul : (cosh η + |sinh η|) * ε ≤ Real.exp η₀ * ε :=
        mul_le_mul_of_nonneg_right hexp hε0
      have hpow := pow_le_pow_left₀ (by positivity) hmul 2
      have hre : ((cosh η + |sinh η|) * ε) ^ 2 = (cosh η + |sinh η|) ^ 2 * ε ^ 2 := by ring
      linarith
    exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Any 3-momentum `p'` with `p' ⬝ᵥ p' ≤ ε' ^ 2` and any candidate mass `|m| ≤ ε'` satisfy
`|pᵢ (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε'` for all four link momenta (and `|p' k| ≤ ε'`). -/
theorem link_momenta_bound_of_boost {p' : Fin 3 → ℝ} {m ε' : ℝ} (hε' : 0 ≤ ε')
    (hp' : p' ⬝ᵥ p' ≤ ε' ^ 2) (hm : |m| ≤ ε') :
    |p1 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
    |p2 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
    |p3 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
    |p4 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' := by
  have hdot : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 ≤ ε' ^ 2 := by
    have h := hp'
    simp only [dotProduct, Fin.sum_univ_three] at h
    linarith
  have hm2 : m ^ 2 ≤ ε' ^ 2 := by
    rw [← sq_abs m]
    exact pow_le_pow_left₀ (abs_nonneg m) hm 2
  have hsum4 : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 + m ^ 2 ≤ 2 * ε' ^ 2 := by linarith
  have bnd : ∀ q : ℝ, q ^ 2 ≤ 4 * (p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 + m ^ 2) → |q| ≤ 3 * ε' :=
    fun q hq => by
      have h9 : q ^ 2 ≤ (3 * ε') ^ 2 := by nlinarith [sq_nonneg ε']
      exact abs_le.mpr (abs_le_of_sq_le_sq' h9 (by positivity))
  refine ⟨bnd _ ?_, bnd _ ?_, bnd _ ?_, bnd _ ?_⟩
  · unfold p1
    nlinarith [sq_nonneg (p' 0 - p' 1), sq_nonneg (p' 0 - p' 2), sq_nonneg (p' 0 + m),
      sq_nonneg (p' 1 - p' 2), sq_nonneg (p' 1 + m), sq_nonneg (p' 2 + m)]
  · unfold p2
    nlinarith [sq_nonneg (p' 0 + p' 1), sq_nonneg (p' 0 + p' 2), sq_nonneg (p' 0 + m),
      sq_nonneg (p' 1 - p' 2), sq_nonneg (p' 1 - m), sq_nonneg (p' 2 - m)]
  · unfold p3
    nlinarith [sq_nonneg (p' 0 + p' 1), sq_nonneg (p' 0 - p' 2), sq_nonneg (p' 0 - m),
      sq_nonneg (p' 1 + p' 2), sq_nonneg (p' 1 + m), sq_nonneg (p' 2 - m)]
  · unfold p4
    nlinarith [sq_nonneg (p' 0 - p' 1), sq_nonneg (p' 0 + p' 2), sq_nonneg (p' 0 - m),
      sq_nonneg (p' 1 + p' 2), sq_nonneg (p' 1 - m), sq_nonneg (p' 2 + m)]

/-! ### 3. Nonnegativity of `ω'` and massless threshold `cos ω' ≤ F a' b' c' 0` -/

/-- When `|η| ≤ 1` (and `H(ε)` holds), `0 ≤ ω'` holds unconditionally for any `ν` (including
`ν = 0`), because `ω^2 ≥ (7/12)(ν^2 + ‖p‖^2)` while `tanh(1)^2 < 7/12`. -/
theorem boost_omega_nonneg_of_eta_le_one (η ν ε : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (_hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη1 : |η| ≤ 1) :
    0 ≤ boostω η n ω ![a, b, c] := by
  set p := ![a, b, c]
  have h1' := le_trans h1 hε1
  have h2' := le_trans h2 hε1
  have h3' := le_trans h3 hε1
  have h4' := le_trans h4 hε1
  have hge := one_sub_F_ge a b c ν h1' h2' h3' h4'
  have hq := sum_sq a b c ν
  have hle : 1 - cos ω ≤ ω ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := ω)
    linarith
  have hp4_le : p1 a b c ν ^ 4 + p2 a b c ν ^ 4 + p3 a b c ν ^ 4 + p4 a b c ν ^ 4 ≤
      p1 a b c ν ^ 2 + p2 a b c ν ^ 2 + p3 a b c ν ^ 2 + p4 a b c ν ^ 2 := by
    have s42 : ∀ q : ℝ, |q| ≤ 1 → q ^ 4 ≤ q ^ 2 := fun q hq1 => by
      have hq2 : q ^ 2 ≤ 1 := by
        rw [← sq_abs q]
        exact pow_le_one₀ (abs_nonneg q) hq1
      nlinarith [sq_nonneg q]
    have := s42 _ h1'
    have := s42 _ h2'
    have := s42 _ h3'
    have := s42 _ h4'
    linarith
  have hp_dot : p ⬝ᵥ p = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [p, dotProduct, Fin.sum_univ_three]; ring
  have hω_lb : 7 / 12 * (p ⬝ᵥ p) ≤ ω ^ 2 := by
    rw [← hcos] at hge
    rw [hp_dot]
    nlinarith [sq_nonneg ν]
  have hndp_sq : (n ⬝ᵥ p) ^ 2 ≤ p ⬝ᵥ p := by
    have hcs := cauchy_schwarz_dot_three n p
    rw [hn, one_mul] at hcs
    exact hcs
  have hsinh_le : |sinh η| ≤ sinh 1 := by
    have h1' : -1 ≤ η ∧ η ≤ 1 := abs_le.mp hη1
    rw [abs_le]
    exact ⟨by linarith [Real.sinh_le_sinh.mpr h1'.1, Real.sinh_neg 1], Real.sinh_le_sinh.mpr h1'.2⟩
  have hsinh1_sq : sinh 1 ^ 2 ≤ 7 / 5 := by
    have hexp_hi : Real.exp 1 < 273 / 100 := by linarith [Real.exp_one_lt_d9]
    have hexp_lo : 100 / 273 < Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
      linarith
    have hs1 : sinh 1 = (Real.exp 1 - Real.exp (-1)) / 2 := Real.sinh_eq 1
    have hs_pos : 0 ≤ sinh 1 := Real.sinh_nonneg_iff.mpr zero_le_one
    have hs_ub : sinh 1 ≤ (273 / 100 - 100 / 273) / 2 := by linarith
    have hsq := pow_le_pow_left₀ hs_pos hs_ub 2
    linarith [hsq, show ((273 / 100 - 100 / 273) / 2 : ℝ) ^ 2 ≤ 7 / 5 by norm_num]
  have hsinh_sq : sinh η ^ 2 ≤ 7 / 5 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hsinh_le 2
    rw [sq_abs] at this
    exact le_trans this hsinh1_sq
  have hcosh_sinh : 12 * sinh η ^ 2 ≤ 7 * cosh η ^ 2 := by
    have hcs := Real.cosh_sq η
    linarith
  have hprod_sq : (sinh η * (n ⬝ᵥ p)) ^ 2 ≤ (cosh η * ω) ^ 2 := by
    have h12 : 12 * (sinh η ^ 2 * (n ⬝ᵥ p) ^ 2) ≤ 7 * (cosh η ^ 2 * (p ⬝ᵥ p)) := by
      have h1a : 12 * sinh η ^ 2 * (n ⬝ᵥ p) ^ 2 ≤ 12 * sinh η ^ 2 * (p ⬝ᵥ p) :=
        mul_le_mul_of_nonneg_left hndp_sq (by positivity)
      have h1b : 12 * sinh η ^ 2 * (p ⬝ᵥ p) ≤ 7 * cosh η ^ 2 * (p ⬝ᵥ p) :=
        mul_le_mul_of_nonneg_right hcosh_sinh (by nlinarith [hp_dot, sq_nonneg a, sq_nonneg b, sq_nonneg c])
      linarith
    have h7 : 7 * (cosh η ^ 2 * (p ⬝ᵥ p)) ≤ 12 * (cosh η ^ 2 * ω ^ 2) := by
      have := mul_le_mul_of_nonneg_left hω_lb (sq_nonneg (cosh η))
      linarith
    linarith
  have hcosh_nn : 0 ≤ cosh η * ω := mul_nonneg (Real.cosh_pos η).le hω0
  have habs := (abs_le_of_sq_le_sq' hprod_sq hcosh_nn).1
  unfold boostω
  linarith

/-- Under `H(ε)`, `|η| ≤ η₀`, `ε' := Real.exp η₀ * ε ≤ 1`, and the initial mass condition
`2 / 5 * ε ^ 4 + 5 / 48 * ε' ^ 4 ≤ ν ^ 2`, both `0 ≤ ω'` and the massless threshold
`cos ω' ≤ F a' b' c' 0` hold automatically for ANY `η₀ ≥ 0`. -/
theorem boost_nonneg_and_massless_of_nu (η η₀ ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη : |η| ≤ η₀) (hε'_le : Real.exp η₀ * ε ≤ 1)
    (hν : 2 / 5 * ε ^ 4 + 5 / 48 * (Real.exp η₀ * ε) ^ 4 ≤ ν ^ 2) :
    0 ≤ boostω η n ω ![a, b, c] ∧
    cos (boostω η n ω ![a, b, c]) ≤
      F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1)
        (boostp η n ω ![a, b, c] 2) 0 := by
  set p := ![a, b, c]
  set ω' := boostω η n ω p
  set p' := boostp η n ω p
  have hr := rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have hε'pos : 0 ≤ (Real.exp η₀ * ε) ^ 4 := by positivity
  have hp_le_ω : p ⬝ᵥ p ≤ ω ^ 2 := by
    have hdot : p ⬝ᵥ p = a ^ 2 + b ^ 2 + c ^ 2 := by
      simp [p, dotProduct, Fin.sum_univ_three]; ring
    rw [hdot]
    rw [abs_le] at hr
    linarith
  have hndp_le_ω : |n ⬝ᵥ p| ≤ ω := abs_dot_le_of_unit hn hω0 hp_le_ω
  have hω'_nonneg : 0 ≤ ω' := by
    unfold ω' boostω
    have hpos := cosh_sub_abs_sinh_pos η
    have h1' : -(|sinh η| * ω) ≤ sinh η * (n ⬝ᵥ p) := by
      have hmul : |sinh η| * |n ⬝ᵥ p| ≤ |sinh η| * ω :=
        mul_le_mul_of_nonneg_left hndp_le_ω (abs_nonneg _)
      have hneg := (abs_le.mp (le_trans (le_of_eq (abs_mul (sinh η) (n ⬝ᵥ p))) hmul)).1
      linarith
    have h2' : 0 ≤ (cosh η - |sinh η|) * ω := mul_nonneg hpos.le hω0
    linarith
  refine ⟨hω'_nonneg, ?_⟩
  obtain ⟨hω'_abs, -⟩ := boost_freq_norm_bounds η η₀ ε ν n hn ω a b c hε0 hε1 hω0 hω1
    hcos h1 h2 h3 h4 hη
  have hω'1 : |ω'| ≤ 1 := le_trans hω'_abs hε'_le
  have hcos_ge : ω' ^ 2 / 2 - 5 / 96 * ω' ^ 4 ≤ 1 - cos ω' := cos_ge hω'1
  have hF0 : 1 - F (p' 0) (p' 1) (p' 2) 0 ≤
      1 / 2 * (p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2) := by
    have := one_sub_F_le (p' 0) (p' 1) (p' 2) 0
    have hsq0 := sum_sq (p' 0) (p' 1) (p' 2) 0
    linarith
  have hinv := boost_invariant_dir η n hn ω p
  have hp_sq : p ⬝ᵥ p = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [p, dotProduct, Fin.sum_univ_three]; ring
  have hp'_sq : p' ⬝ᵥ p' = p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hp_sq, hp'_sq] at hinv
  have hω'4 : ω' ^ 4 ≤ (Real.exp η₀ * ε) ^ 4 := by
    have h4 : ω' ^ 4 = |ω'| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [h4]
    exact pow_le_pow_left₀ (abs_nonneg _) hω'_abs 4
  have hgap : 5 / 48 * ω' ^ 4 ≤ ω' ^ 2 - (p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2) := by
    rw [abs_le] at hr
    linarith
  linarith

/-! ### 4. Core existence and defect theorems without boosted smallness hypotheses -/

private theorem boost_produces_state_core (η η₀ ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη : |η| ≤ η₀) (hε' : 3 * (Real.exp η₀ * ε) ≤ 1)
    (hω0' : 0 ≤ boostω η n ω ![a, b, c])
    (hmassless' : cos (boostω η n ω ![a, b, c]) ≤
      F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) 0) :
    let ω' := boostω η n ω ![a, b, c]
    let p' := boostp η n ω ![a, b, c]
    let ε' := Real.exp η₀ * ε
    0 ≤ ω' ∧ ω' ≤ ε' ∧ ω' ≤ 1 ∧ p' ⬝ᵥ p' ≤ ε' ^ 2 ∧
    (∀ m ∈ Set.Icc 0 ω',
      |p1 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p2 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p3 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p4 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε') ∧
    ∃ ν' ∈ Set.Icc 0 ω',
      cos ω' = F (p' 0) (p' 1) (p' 2) ν' ∧
      |p1 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p2 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p3 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p4 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4 := by
  set p := ![a, b, c]
  set ω' := boostω η n ω p
  set p' := boostp η n ω p
  set a' := p' 0
  set b' := p' 1
  set c' := p' 2
  set ε' := Real.exp η₀ * ε
  have hε'_nn : 0 ≤ ε' := mul_nonneg (Real.exp_pos η₀).le hε0
  have hε'1 : ε' ≤ 1 := by linarith
  obtain ⟨hω'_abs, hp'_sq⟩ := boost_freq_norm_bounds η η₀ ε ν n hn ω a b c
    hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4 hη
  have hω'_le : ω' ≤ ε' := (abs_le.mp hω'_abs).2
  have hω1' : ω' ≤ 1 := le_trans hω'_le hε'1
  have hH' : ∀ m ∈ Set.Icc 0 ω',
      |p1 a' b' c' m| ≤ 3 * ε' ∧ |p2 a' b' c' m| ≤ 3 * ε' ∧
      |p3 a' b' c' m| ≤ 3 * ε' ∧ |p4 a' b' c' m| ≤ 3 * ε' := fun m hm => by
    have hm_abs : |m| ≤ ε' := by
      rw [abs_of_nonneg hm.1]
      exact le_trans hm.2 hω'_le
    exact link_momenta_bound_of_boost hε'_nn hp'_sq hm_abs
  have hp_coords : |a'| ≤ 1 ∧ |b'| ≤ 1 ∧ |c'| ≤ 1 := by
    have hdot : a' ^ 2 + b' ^ 2 + c' ^ 2 ≤ ε' ^ 2 := by
      have h := hp'_sq
      simp only [a', b', c', dotProduct, Fin.sum_univ_three] at h ⊢
      linarith
    have bnd : ∀ x : ℝ, x ^ 2 ≤ ε' ^ 2 → |x| ≤ 1 := fun x hx =>
      le_trans (abs_le.mpr (abs_le_of_sq_le_sq' hx hε'_nn)) hε'1
    exact ⟨bnd a' (by nlinarith [sq_nonneg b', sq_nonneg c']),
      bnd b' (by nlinarith [sq_nonneg a', sq_nonneg c']),
      bnd c' (by nlinarith [sq_nonneg a', sq_nonneg b'])⟩
  have hF_ω' : F a' b' c' ω' ≤ cos ω' :=
    F_at_omega_le hp_coords.1 hp_coords.2.1 hp_coords.2.2 hω0' hω1' hmassless'
  have hcont : Continuous (fun m => F a' b' c' m) := by
    unfold F p1 p2 p3 p4
    fun_prop
  obtain ⟨ν', hν'_mem, hν'_eq⟩ :=
    intermediate_value_Icc' hω0' hcont.continuousOn ⟨hF_ω', hmassless'⟩
  obtain ⟨h1', h2', h3', h4'⟩ := hH' ν' hν'_mem
  have hw' := walk_law a' b' c' ν' ω' hω0' hω1' hν'_eq.symm
    (le_trans h1' hε') (le_trans h2' hε') (le_trans h3' hε') (le_trans h4' hε')
  have hsum_sq' := sum_sq a' b' c' ν'
  have hdot' : a' ^ 2 + b' ^ 2 + c' ^ 2 ≤ ε' ^ 2 := by
    have h := hp'_sq
    simp only [a', b', c', dotProduct, Fin.sum_univ_three] at h ⊢
    linarith
  have hν'2 : ν' ^ 2 ≤ ε' ^ 2 :=
    pow_le_pow_left₀ hν'_mem.1 (le_trans hν'_mem.2 hω'_le) 2
  have hsum2_le : p1 a' b' c' ν' ^ 2 + p2 a' b' c' ν' ^ 2 +
      p3 a' b' c' ν' ^ 2 + p4 a' b' c' ν' ^ 2 ≤ 8 * ε' ^ 2 := by
    linarith
  have hsum4_le : p1 a' b' c' ν' ^ 4 + p2 a' b' c' ν' ^ 4 +
      p3 a' b' c' ν' ^ 4 + p4 a' b' c' ν' ^ 4 ≤ 64 * ε' ^ 4 := by
    set x1 := p1 a' b' c' ν'
    set x2 := p2 a' b' c' ν'
    set x3 := p3 a' b' c' ν'
    set x4 := p4 a' b' c' ν'
    have h4le : x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 ≤ (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) ^ 2 := by
      have hid : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) ^ 2 - (x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4) =
          2 * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x1 ^ 2 * x4 ^ 2 +
            x2 ^ 2 * x3 ^ 2 + x2 ^ 2 * x4 ^ 2 + x3 ^ 2 * x4 ^ 2) := by ring
      have hpos : 0 ≤ 2 * (x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x1 ^ 2 * x4 ^ 2 +
          x2 ^ 2 * x3 ^ 2 + x2 ^ 2 * x4 ^ 2 + x3 ^ 2 * x4 ^ 2) := by positivity
      linarith
    have hsq_le : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) ^ 2 ≤ (8 * ε' ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum2_le 2
    linarith
  have hω'4 : ω' ^ 4 ≤ ε' ^ 4 := pow_le_pow_left₀ hω0' hω'_le 4
  have hr' : |ω' ^ 2 - (ν' ^ 2 + (a' ^ 2 + b' ^ 2 + c' ^ 2))| ≤ 85 / 48 * ε' ^ 4 := by
    linarith
  have hr := rate a b c ν ε ω hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
  have hinv := boost_invariant_dir η n hn ω p
  have hp_sq : p ⬝ᵥ p = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [p, dotProduct, Fin.sum_univ_three]; ring
  have hp'_sq_eq : p' ⬝ᵥ p' = a' ^ 2 + b' ^ 2 + c' ^ 2 := by
    simp [a', b', c', dotProduct, Fin.sum_univ_three]; ring
  rw [hp_sq, hp'_sq_eq] at hinv
  have hdef : |ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4 := by
    rw [abs_le] at hr hr' ⊢
    constructor <;> linarith
  exact ⟨hω0', hω'_le, hω1', hp'_sq, hH', ν', hν'_mem, hν'_eq.symm, h1', h2', h3', h4', hdef⟩

/-- Existence of `ν' ∈ [0, ω']`, full `H(3 * ε')` certificate on `(a', b', c', ν', ω')`, and
`(2/5) ε⁴ + (85/48) ε'⁴` mass-shell defect bound, assuming `hmassless'` and `|η| ≤ η₀ ≤ 1`
(no smallness hypothesis on the boosted state). -/
theorem boost_produces_state_with_massless (η η₀ ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη : |η| ≤ η₀) (hη₀ : η₀ ≤ 1) (hε' : 3 * (Real.exp η₀ * ε) ≤ 1)
    (hmassless' : cos (boostω η n ω ![a, b, c]) ≤
      F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) 0) :
    let ω' := boostω η n ω ![a, b, c]
    let p' := boostp η n ω ![a, b, c]
    let ε' := Real.exp η₀ * ε
    0 ≤ ω' ∧ ω' ≤ ε' ∧ ω' ≤ 1 ∧ p' ⬝ᵥ p' ≤ ε' ^ 2 ∧
    (∀ m ∈ Set.Icc 0 ω',
      |p1 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p2 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p3 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p4 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε') ∧
    ∃ ν' ∈ Set.Icc 0 ω',
      cos ω' = F (p' 0) (p' 1) (p' 2) ν' ∧
      |p1 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p2 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p3 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p4 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4 :=
  boost_produces_state_core η η₀ ε ν n hn ω a b c hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4 hη hε'
    (boost_omega_nonneg_of_eta_le_one η ν ε n hn ω a b c hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
      (le_trans hη hη₀))
    hmassless'

/-- Unconditional existence of boosted walk state `(ω', a', b', c', ν')` with **zero**
hypotheses on the boosted state, assuming only the initial-state mass lower bound
`2 / 5 * ε ^ 4 + 5 / 48 * ε' ^ 4 ≤ ν ^ 2` and `3 * ε' ≤ 1`. -/
theorem boost_produces_state_unconditional (η η₀ ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη : |η| ≤ η₀) (hε' : 3 * (Real.exp η₀ * ε) ≤ 1)
    (hν : 2 / 5 * ε ^ 4 + 5 / 48 * (Real.exp η₀ * ε) ^ 4 ≤ ν ^ 2) :
    let ω' := boostω η n ω ![a, b, c]
    let p' := boostp η n ω ![a, b, c]
    let ε' := Real.exp η₀ * ε
    0 ≤ ω' ∧ ω' ≤ ε' ∧ ω' ≤ 1 ∧ p' ⬝ᵥ p' ≤ ε' ^ 2 ∧
    (∀ m ∈ Set.Icc 0 ω',
      |p1 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p2 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p3 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
      |p4 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε') ∧
    ∃ ν' ∈ Set.Icc 0 ω',
      cos ω' = F (p' 0) (p' 1) (p' 2) ν' ∧
      |p1 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p2 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p3 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |p4 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
      |ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4 := by
  have hε'_nn : 0 ≤ Real.exp η₀ * ε := mul_nonneg (Real.exp_pos η₀).le hε0
  obtain ⟨hω0', hmassless'⟩ := boost_nonneg_and_massless_of_nu η η₀ ε ν n hn ω a b c
    hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4 hη (by linarith) hν
  exact boost_produces_state_core η η₀ ε ν n hn ω a b c hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4
    hη hε' hω0' hmassless'

/-! ### 5. Collecting theorems -/

/-- Companion collecting theorem for all `ν` (including `ν = 0`) when `|η| ≤ η₀ ≤ 1` and
`3 * Real.exp η₀ * ε ≤ 1`: removes all smallness hypotheses `hω0'`, `hω1'`, `hH'` from
`LorentzBoostOnTheWalk`, keeping only the genuine massless threshold `hmassless'`. -/
theorem lorentz_boost_of_solutions_with_massless (η η₀ ε ν : ℝ) (n : Fin 3 → ℝ)
    (hn : n ⬝ᵥ n = 1) (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη : |η| ≤ η₀) (hη₀ : η₀ ≤ 1) (hε' : 3 * (Real.exp η₀ * ε) ≤ 1)
    (hmassless' : cos (boostω η n ω ![a, b, c]) ≤
      F (boostp η n ω ![a, b, c] 0) (boostp η n ω ![a, b, c] 1) (boostp η n ω ![a, b, c] 2) 0) :
    (boostω η n ω ![a, b, c] ^ 2 -
        boostp η n ω ![a, b, c] ⬝ᵥ boostp η n ω ![a, b, c] =
      ω ^ 2 - ![a, b, c] ⬝ᵥ ![a, b, c]) ∧
    (∀ η₁ η₂ : ℝ,
      boostω η₂ n (boostω η₁ n ω ![a, b, c]) (boostp η₁ n ω ![a, b, c]) =
        boostω (η₁ + η₂) n ω ![a, b, c] ∧
      boostp η₂ n (boostω η₁ n ω ![a, b, c]) (boostp η₁ n ω ![a, b, c]) =
        boostp (η₁ + η₂) n ω ![a, b, c]) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      boostω η n ω ![a, b, c] * boostT_walk η n t x -
          2 * (boostp η n ω ![a, b, c] ⬝ᵥ boostX_walk η n t x) =
        ω * t - 2 * (![a, b, c] ⬝ᵥ x) ∧
      boostX_walk η n t x ⬝ᵥ boostX_walk η n t x - (1 / 4) * boostT_walk η n t x ^ 2 =
        x ⬝ᵥ x - (1 / 4) * t ^ 2) ∧
    (let ω' := boostω η n ω ![a, b, c]
     let p' := boostp η n ω ![a, b, c]
     let ε' := Real.exp η₀ * ε
     0 ≤ ω' ∧ ω' ≤ ε' ∧ ω' ≤ 1 ∧ p' ⬝ᵥ p' ≤ ε' ^ 2 ∧
     (∀ m ∈ Set.Icc 0 ω',
       |p1 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
       |p2 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
       |p3 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
       |p4 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε') ∧
     ∃ ν' ∈ Set.Icc 0 ω',
       cos ω' = F (p' 0) (p' 1) (p' 2) ν' ∧
       |p1 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |p2 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |p3 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |p4 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4) :=
  ⟨boost_invariant_dir η n hn ω ![a, b, c],
   fun η₁ η₂ => boost_compose_dir η₁ η₂ n hn ω ![a, b, c],
   fun t x => ⟨phase_invariant_dir η n hn ω ![a, b, c] t x,
               walk_light_cone_invariant η n hn t x⟩,
   boost_produces_state_with_massless η η₀ ε ν n hn ω a b c
     hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4 hη hη₀ hε' hmassless'⟩

/-- **Lorentz boost of walk solutions (`CRY-075`, `CRY-094`).**
For any unit direction `n : Fin 3 → ℝ` (`n ⬝ᵥ n = 1`), initial walk state `(ω, a, b, c, ν)` in
`H(ε)`, rapidity bound `|η| ≤ η₀` with `3 * (Real.exp η₀ * ε) ≤ 1`, and initial mass above
the quartic defect threshold `2 / 5 * ε ^ 4 + 5 / 48 * (Real.exp η₀ * ε) ^ 4 ≤ ν ^ 2`, with **no**
hypotheses on the boosted state `(ω', p') = (boostω η n ω p, boostp η n ω p)`:
* `(ω', p')` preserves `ω² - p ⬝ᵥ p`, composes by adding rapidities along `n`, and pairs with
  `(boostT_walk, boostX_walk)` to preserve phase and the `c_walk = 1/2` light cone;
* `0 ≤ ω' ≤ ε' ≤ 1` and `p' ⬝ᵥ p' ≤ ε' ^ 2` with `ε' = Real.exp η₀ * ε`, and the boosted link
  momenta satisfy `H(3 * ε')` for all `m ∈ [0, ω']`;
* there exists `ν' ∈ [0, ω']` such that `(ω', p' 0, p' 1, p' 2, ν')` is a walk state in `H(3 * ε')`
  (`cos ω' = F (p' 0) (p' 1) (p' 2) ν'`) with `|ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4`. -/
theorem lorentz_boost_of_solutions (η η₀ ε ν : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (ω a b c : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ ε) (h2 : |p2 a b c ν| ≤ ε)
    (h3 : |p3 a b c ν| ≤ ε) (h4 : |p4 a b c ν| ≤ ε)
    (hη : |η| ≤ η₀) (hε' : 3 * (Real.exp η₀ * ε) ≤ 1)
    (hν : 2 / 5 * ε ^ 4 + 5 / 48 * (Real.exp η₀ * ε) ^ 4 ≤ ν ^ 2) :
    (boostω η n ω ![a, b, c] ^ 2 -
        boostp η n ω ![a, b, c] ⬝ᵥ boostp η n ω ![a, b, c] =
      ω ^ 2 - ![a, b, c] ⬝ᵥ ![a, b, c]) ∧
    (∀ η₁ η₂ : ℝ,
      boostω η₂ n (boostω η₁ n ω ![a, b, c]) (boostp η₁ n ω ![a, b, c]) =
        boostω (η₁ + η₂) n ω ![a, b, c] ∧
      boostp η₂ n (boostω η₁ n ω ![a, b, c]) (boostp η₁ n ω ![a, b, c]) =
        boostp (η₁ + η₂) n ω ![a, b, c]) ∧
    (∀ (t : ℝ) (x : Fin 3 → ℝ),
      boostω η n ω ![a, b, c] * boostT_walk η n t x -
          2 * (boostp η n ω ![a, b, c] ⬝ᵥ boostX_walk η n t x) =
        ω * t - 2 * (![a, b, c] ⬝ᵥ x) ∧
      boostX_walk η n t x ⬝ᵥ boostX_walk η n t x - (1 / 4) * boostT_walk η n t x ^ 2 =
        x ⬝ᵥ x - (1 / 4) * t ^ 2) ∧
    (let ω' := boostω η n ω ![a, b, c]
     let p' := boostp η n ω ![a, b, c]
     let ε' := Real.exp η₀ * ε
     0 ≤ ω' ∧ ω' ≤ ε' ∧ ω' ≤ 1 ∧ p' ⬝ᵥ p' ≤ ε' ^ 2 ∧
     (∀ m ∈ Set.Icc 0 ω',
       |p1 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
       |p2 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
       |p3 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε' ∧
       |p4 (p' 0) (p' 1) (p' 2) m| ≤ 3 * ε') ∧
     ∃ ν' ∈ Set.Icc 0 ω',
       cos ω' = F (p' 0) (p' 1) (p' 2) ν' ∧
       |p1 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |p2 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |p3 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |p4 (p' 0) (p' 1) (p' 2) ν'| ≤ 3 * ε' ∧
       |ν' ^ 2 - ν ^ 2| ≤ 2 / 5 * ε ^ 4 + 85 / 48 * ε' ^ 4) :=
  ⟨boost_invariant_dir η n hn ω ![a, b, c],
   fun η₁ η₂ => boost_compose_dir η₁ η₂ n hn ω ![a, b, c],
   fun t x => ⟨phase_invariant_dir η n hn ω ![a, b, c] t x,
               walk_light_cone_invariant η n hn t x⟩,
   boost_produces_state_unconditional η η₀ ε ν n hn ω a b c
     hε0 hε1 hω0 hω1 hcos h1 h2 h3 h4 hη hε' hν⟩

#print axioms lorentz_boost_of_solutions

end Reached.LorentzBoostOfSolutions
