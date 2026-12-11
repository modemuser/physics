import Mathlib
import Physics.Gravity.TwoRulesGiveSchwarzschild
import Mixed.Gravity.LightBendingFromTheRay
import Mixed.Gravity.ThreeRecordsTightened

/-!
# Own Time per Tick vs Own Time per Event (`ClockCountsEvents`)

**Records:** CRY-1671
**Shows:**
- Proves the main results (cry1563_algebraic_identities, cry1563_on_shares, clock_deriv_for_gamma_one, clock_candidates_and_bending) on the module's objects.
**Does not show:**
- Does not derive from the machine's axioms why a measured clock counts events (`N = α/ω`) rather than uniform ticks (`2 α`).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Stack.ClockCountsEvents

open Physics.Gravity.TwoRulesGiveSchwarzschild (alpha omega N psi C shares_add C_eq_alpha C_eq_N_div)
open Mixed.Gravity.LightBendingFromTheRay (rayU0 rayDeflection bending_from_the_ray)
open Mixed.Gravity.ThreeRecordsTightened (cry086_tightened)

/-- **The four `CRY-1563` identities** for any shares `α, ω` with `α + ω = 1`, `ω ≠ 0`,
    defining `N := α/ω` and `ψ := 2ω`. -/
theorem cry1563_algebraic_identities (α ω : ℝ) (hω : ω ≠ 0) :
    let Nval := α / ω
    let ψval := 2 * ω
    α = Nval * ω ∧
    2 * α = Nval * ψval ∧
    Nval * ψval ^ 2 = 4 * α * ω ∧
    Nval / ψval ^ 2 = α / (4 * ω ^ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hω]; try ring)

/-- Same four identities on `TwoRulesGiveSchwarzschild` evaluated at `U = 2 * u` (`-1 < u < 1`). -/
theorem cry1563_on_shares (u : ℝ) (hu1 : -1 < u) (hu2 : u < 1) :
    let U := 2 * u
    alpha U = N U * omega U ∧
    2 * alpha U = N U * psi U ∧
    N U * psi U ^ 2 = 4 * alpha U * omega U ∧
    N U / psi U ^ 2 = alpha U / (4 * omega U ^ 3) ∧
    C U = N U / psi U ^ 2 ∧
    C U = alpha U / (4 * omega U ^ 3) := by
  have h1 : -2 < 2 * u := by linarith
  have h2 : 2 * u < 2 := by linarith
  have hω : omega (2 * u) ≠ 0 := by unfold omega; linarith
  obtain ⟨hA, hB, hC, hD⟩ := cry1563_algebraic_identities (alpha (2 * u)) (omega (2 * u)) hω
  have hN : N (2 * u) = alpha (2 * u) / omega (2 * u) := rfl
  have hψ : psi (2 * u) = 2 * omega (2 * u) := rfl
  refine ⟨?_, ?_, ?_, ?_, C_eq_N_div h1 h2, C_eq_alpha h1 h2⟩
  · simpa [hN] using hA
  · simpa [hN, hψ] using hB
  · simpa [hN, hψ] using hC
  · simpa [hN, hψ] using hD

/-- **General first-order optical index lemma with fixed ruler `ψ² = (1 + u)²`:**
    if `f : ℝ → ℝ` satisfies `f(0) = 1` and `HasDerivAt f (-c) 0`, then the optical index
    `n(u) = (1 + u)² / f(u)` has `n(0) = 1` and derivative `2 + c` at `u = 0`.
    Thus matching Einstein's `n(u) = 1 + 4u + O(u²)` (`γ = 1`) requires `c = 2`. -/
theorem clock_deriv_for_gamma_one (f : ℝ → ℝ) (c : ℝ)
    (hf0 : f 0 = 1) (hf' : HasDerivAt f (-c) 0) :
    HasDerivAt (fun u => (1 + u) ^ 2 / f u) (2 + c) 0 ∧
    (2 + c = 4 ↔ c = 2) := by
  have hnum : HasDerivAt (fun u : ℝ => (1 + u) ^ 2) 2 0 := by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 := h1.fun_pow 2
    refine h2.congr_deriv ?_
    norm_num
  have hdiv := hnum.fun_div hf' (by rw [hf0]; norm_num)
  refine ⟨hdiv.congr_deriv ?_, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  rw [hf0]
  ring

/-- **Comparison of candidate clocks at fixed ruler `ψ² = (1 + u)²` (`CRY-1563`):**
    1. Event-count clock `N(2u) = (1-u)/(1+u)` has slope `-2` at `u = 0`, giving optical-index
       slope `4` (`γ = 1`), and citing `cry086_tightened` gives deflection `4M/b` (+ `O(M²/b²)`).
    2. Tick-count clock `2 α(2u) = 1 - u` has slope `-1` at `u = 0`, giving optical-index slope `3`.
    3. `√(N(2u))` has slope `-1` at `u = 0`, giving optical-index slope `3`.
    4. `cos θ = √(1 - u²)` has slope `0` at `u = 0`, giving optical-index slope `2`. -/
theorem clock_candidates_and_bending :
    HasDerivAt (fun u => (1 + u) ^ 2 / N (2 * u)) 4 0 ∧
    HasDerivAt (fun u => (1 + u) ^ 2 / (2 * alpha (2 * u))) 3 0 ∧
    HasDerivAt (fun u => (1 + u) ^ 2 / Real.sqrt (N (2 * u))) 3 0 ∧
    HasDerivAt (fun u => (1 + u) ^ 2 / Real.sqrt (1 - u ^ 2)) 2 0 ∧
    (∀ M b : ℝ, 0 < M → 0 < b → 27 * M ^ 2 < b ^ 2 →
      (∫ x : ℝ, 2 * M * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 = 4 * M / b) ∧
      (∃ Δφ : ℝ, Δφ = rayDeflection (M * rayU0 M b) ∧
        0 ≤ Δφ - 4 * M / b ∧
        (6 * M ≤ b → |Δφ - 4 * M / b| ≤ (36 * Real.pi + 16) * (M / b) ^ 2))) := by
  have hN_eq : (fun u => N (2 * u)) = fun u => (1 - u) / (1 + u) := by
    ext u
    unfold N alpha omega
    have h1 : (1 - 2 * u / 2) / 2 = (1 - u) / 2 := by ring
    have h2 : (1 + 2 * u / 2) / 2 = (1 + u) / 2 := by ring
    rw [h1, h2]
    exact div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0) (1 - u) (1 + u)
  have hN_der : HasDerivAt (fun u => N (2 * u)) (-2) 0 := by
    rw [hN_eq]
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hd := h1.fun_div h2 (by norm_num)
    refine hd.congr_deriv ?_; field_simp; ring
  have hN0 : N (2 * 0) = 1 := by unfold N alpha omega; norm_num
  have h2a_eq : (fun u => 2 * alpha (2 * u)) = fun u => 1 - u := by
    ext u; unfold alpha; ring
  have h2a_der : HasDerivAt (fun u => 2 * alpha (2 * u)) (-1) 0 := by
    rw [h2a_eq]
    exact ((hasDerivAt_id (0 : ℝ)).const_sub 1).congr_deriv (by norm_num)
  have h2a0 : 2 * alpha (2 * 0) = 1 := by unfold alpha; norm_num
  have hsqN_der : HasDerivAt (fun u => Real.sqrt (N (2 * u))) (-1) 0 := by
    have hs := hN_der.sqrt (by rw [hN0]; norm_num)
    refine hs.congr_deriv ?_
    rw [hN0]; norm_num
  have hsqN0 : Real.sqrt (N (2 * 0)) = 1 := by rw [hN0]; norm_num
  have hcos_der : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2)) 0 0 := by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) 0 0 := by
      have hsq := hasDerivAt_pow 2 (0 : ℝ)
      refine (hsq.const_sub 1).congr_deriv ?_; norm_num
    have hs := h1.sqrt (by norm_num)
    refine hs.congr_deriv ?_; norm_num
  have hcos0 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, fun M b hM hbpos hb => cry086_tightened M b hM hbpos hb⟩
  · convert (clock_deriv_for_gamma_one (fun u => N (2 * u)) 2 hN0 hN_der).1 using 1; norm_num
  · convert (clock_deriv_for_gamma_one (fun u => 2 * alpha (2 * u)) 1 h2a0 h2a_der).1 using 1; norm_num
  · convert (clock_deriv_for_gamma_one (fun u => Real.sqrt (N (2 * u))) 1 hsqN0 hsqN_der).1 using 1; norm_num
  · convert (clock_deriv_for_gamma_one (fun u => Real.sqrt (1 - u ^ 2)) 0 hcos0
      (hcos_der.congr_deriv (by norm_num : (0 : ℝ) = -0))).1 using 1; norm_num

end Mixed.Stack.ClockCountsEvents
