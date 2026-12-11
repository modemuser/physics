import Mathlib
import Mixed.Gravity.ReissnerNordstromAtRest
import Mixed.Gravity.StressOfTwoBodiesAtRest

/-!
# Two charged bodies at rest in the model's shares (HL-37.2)

**Records:** CRY-927
**Shows:**
- **Shown (`#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no `axiom`, no `native_decide`).**
- **General harmonic `(u, τ)` `w`-factorization (`einstein4_00_sub_maxwell_CF`, `weightedFlux_CF`, `maxwellDiv4_CF_of_w_zero`):**
- With `w_a = τ ∂_a u - u ∂_a τ`, `G₀₀ - 8π T^{EM}₀₀ = (4 / ψ¹⁰) ∑_a w_a (2 NP ∂_a τ - (NP + 2u + 2) w_a)`, and `N ψ⁶ F^{a 0} = -2 ∂_a τ + 4 (1 + u) w_a / NP`.
- Whenever `w = 0` on `W`, `G₀₀ = 8π T^{EM}₀₀`, `G₀ᵢ = Gᵢ₀ = 8π T^{EM}₀ᵢ = 0`, `R⁽⁴⁾ = 0`, `maxwellWeightedDiv4 = 0`, and `∇_μ F^{μν} = 0` for all `ν : Fin 4`.
- **Proportional charges `τ = λ u` (`proportional_charged_field`):**
**Does not show:**
- The charged static share ansatz `ψ² = (1 + u)² - τ²`, `N ψ² = 1 - u² + τ²`, `A_t = 2τ / ψ²` (`CRY-873`, generalized from radial `M/(2ρ), Q/(2ρ)` in `Reissner Nordstrom At Rest` to general `C²` harmonic `(u, τ)` on an open domain `W ⊆ ℝ³`).
- The 4D Einstein tensor `einstein4`, Maxwell field strength/stress/divergence (`fieldStrength4`, `fieldStrengthUp4`, `fieldSq4`, `maxwellStress4`, `maxwellDiv4`, `maxwellWeightedDiv4`) from `Reissner Nordstrom At Rest`, and the two-body harmonic fields `U2, dU2, ddU2` from `StressOfTwoBodiesAtRest`.
- Existence of dynamic (non-static) two-charge solutions when `Q₁ M₂ ≠ Q₂ M₁` or `Qᵢ ≠ ±Mᵢ`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.TwoBodyChargedAtRest

open Real Filter Topology Finset
open Physics.Gravity.TwoRulesGiveSchwarzschild
open Mixed.Gravity.EinsteinAtRestFromTheShares
open Mixed.Gravity.EinsteinAtRestWithSource
open Mixed.Gravity.ReissnerNordstromAtRest
open Mixed.Gravity.StressOfTwoBodiesAtRest

/-! ## §1 General harmonic `(u, τ)` setup and calculus witnesses -/

/-- A `C²` harmonic pair `(u, τ)` on an open domain `W ⊆ ℝ³` with `ψ² > 0` and `N ψ² ≠ 0`. -/
structure HarmonicPair (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddu : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (τ : (Fin 3 → ℝ) → ℝ)
    (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (ddτ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (W : Set (Fin 3 → ℝ)) : Prop where
  isOpen : IsOpen W
  psiSq_pos : ∀ y ∈ W, 0 < (1 + u y) ^ 2 - τ y ^ 2
  NpsiSq_ne : ∀ y ∈ W, 1 - u y ^ 2 + τ y ^ 2 ≠ 0
  du1 : ∀ y ∈ W, ∀ a : Fin 3, HasDerivAt (fun s => u (update3 y a s)) (du y a) (y a)
  du2 : ∀ y ∈ W, ∀ a b : Fin 3, HasDerivAt (fun s => du (update3 y a s) b) (ddu y a b) (y a)
  dτ1 : ∀ y ∈ W, ∀ a : Fin 3, HasDerivAt (fun s => τ (update3 y a s)) (dτ y a) (y a)
  dτ2 : ∀ y ∈ W, ∀ a b : Fin 3, HasDerivAt (fun s => dτ (update3 y a s) b) (ddτ y a b) (y a)
  symU : ∀ y ∈ W, ∀ a b : Fin 3, ddu y a b = ddu y b a
  symτ : ∀ y ∈ W, ∀ a b : Fin 3, ddτ y a b = ddτ y b a
  harmU : ∀ y ∈ W, ddu y 0 0 + ddu y 1 1 + ddu y 2 2 = 0
  harmτ : ∀ y ∈ W, ddτ y 0 0 + ddτ y 1 1 + ddτ y 2 2 = 0

/-- Ruler squared `P = (1 + u)² - τ²`. -/
noncomputable def P_fn (u τ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (1 + u y) ^ 2 - τ y ^ 2

/-- Clock numerator `NP = 1 - u² + τ²`. -/
noncomputable def NP_fn (u τ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  1 - u y ^ 2 + τ y ^ 2

/-- Conformal factor `ψ = √P`. -/
noncomputable def psiCF (u τ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (P_fn u τ y)

/-- Clock `N = (1 - u² + τ²) / ((1 + u)² - τ²)`. -/
noncomputable def NCF (u τ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  NP_fn u τ y / P_fn u τ y

/-- Time component `A_t = 2τ / P`. -/
noncomputable def AtCF (u τ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  2 * τ y / P_fn u τ y

/-- Static 4-metric `diag(-N², ψ⁴ δ)`. -/
noncomputable abbrev gCF (u τ : (Fin 3 → ℝ) → ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4 (NCF u τ) (psiCF u τ)

/-- Inverse 4-metric. -/
noncomputable abbrev gCFInv (u τ : (Fin 3 → ℝ) → ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  static4Inv (NCF u τ) (psiCF u τ)

/-- 4-potential `(A_t, 0, 0, 0)`. -/
noncomputable def ACF (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Fin.cases (AtCF u τ (space4 X)) (fun _ => 0)

/-- Antisymmetric gradient mismatch `w_a = τ ∂_a u - u ∂_a τ`. -/
noncomputable def wVec (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (τ : (Fin 3 → ℝ) → ℝ) (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  τ y * du y a - u y * dτ y a

noncomputable def dP_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (τ : (Fin 3 → ℝ) → ℝ) (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  2 * (1 + u y) * du y a - 2 * τ y * dτ y a

noncomputable def ddP_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddu : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (τ : (Fin 3 → ℝ) → ℝ)
    (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (ddτ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  2 * (du y a * du y b - dτ y a * dτ y b) + 2 * (1 + u y) * ddu y a b - 2 * τ y * ddτ y a b

noncomputable def dNP_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (τ : (Fin 3 → ℝ) → ℝ) (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  -(2 * u y * du y a) + 2 * τ y * dτ y a

noncomputable def ddNP_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddu : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (τ : (Fin 3 → ℝ) → ℝ)
    (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (ddτ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  -2 * (du y a * du y b + u y * ddu y a b) + 2 * (dτ y a * dτ y b + τ y * ddτ y a b)

noncomputable def dpsiCF_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (τ : (Fin 3 → ℝ) → ℝ) (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  dP_fn u du τ dτ y a / (2 * psiCF u τ y)

noncomputable def ddpsiCF_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddu : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (τ : (Fin 3 → ℝ) → ℝ)
    (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (ddτ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ddP_fn u du ddu τ dτ ddτ y a b / (2 * psiCF u τ y) -
    dP_fn u du τ dτ y a * dP_fn u du τ dτ y b / (4 * psiCF u τ y ^ 3)

noncomputable def dNCF_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (τ : (Fin 3 → ℝ) → ℝ) (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  (dNP_fn u du τ dτ y a * P_fn u τ y - NP_fn u τ y * dP_fn u du τ dτ y a) / P_fn u τ y ^ 2

noncomputable def ddNCF_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ddu : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (τ : (Fin 3 → ℝ) → ℝ)
    (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (ddτ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  (ddNP_fn u du ddu τ dτ ddτ y a b * P_fn u τ y ^ 2 -
    (dNP_fn u du τ dτ y a * dP_fn u du τ dτ y b + dNP_fn u du τ dτ y b * dP_fn u du τ dτ y a) *
      P_fn u τ y +
    2 * NP_fn u τ y * dP_fn u du τ dτ y a * dP_fn u du τ dτ y b -
    NP_fn u τ y * P_fn u τ y * ddP_fn u du ddu τ dτ ddτ y a b) / P_fn u τ y ^ 3

noncomputable def dAtCF_fn (u : (Fin 3 → ℝ) → ℝ) (du : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (τ : (Fin 3 → ℝ) → ℝ) (dτ : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  (2 * dτ y a * P_fn u τ y - 2 * τ y * dP_fn u du τ dτ y a) / P_fn u τ y ^ 2

section GeneralCF

variable {u : (Fin 3 → ℝ) → ℝ} {du : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {ddu : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
  {τ : (Fin 3 → ℝ) → ℝ} {dτ : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {ddτ : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ} {W : Set (Fin 3 → ℝ)}

lemma P_fn_pos (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    0 < P_fn u τ y := hp.psiSq_pos y hy

lemma P_fn_ne (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    P_fn u τ y ≠ 0 := (P_fn_pos hp hy).ne'

lemma NP_fn_ne (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    NP_fn u τ y ≠ 0 := hp.NpsiSq_ne y hy

lemma psiCF_pos (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    0 < psiCF u τ y := Real.sqrt_pos.mpr (P_fn_pos hp hy)

lemma psiCF_ne (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    psiCF u τ y ≠ 0 := (psiCF_pos hp hy).ne'

lemma psiCF_sq (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    psiCF u τ y ^ 2 = P_fn u τ y := Real.sq_sqrt (P_fn_pos hp hy).le

lemma psiCF_pow4 (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    psiCF u τ y ^ 4 = P_fn u τ y ^ 2 := by
  calc psiCF u τ y ^ 4 = (psiCF u τ y ^ 2) ^ 2 := by ring
    _ = P_fn u τ y ^ 2 := by rw [psiCF_sq hp hy]

lemma NCF_ne (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ} (hy : y ∈ W) :
    NCF u τ y ≠ 0 := div_ne_zero (NP_fn_ne hp hy) (P_fn_ne hp hy)

lemma gCF_mul_inv (hp : HarmonicPair u du ddu τ dτ ddτ W) {X : Fin 4 → ℝ}
    (hx : space4 X ∈ W) : gCF u τ X * gCFInv u τ X = 1 :=
  static4_mul_inv (NCF_ne hp hx) (psiCF_ne hp hx)

private lemma hasDerivAt_P (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a : Fin 3) :
    HasDerivAt (fun s => P_fn u τ (update3 y a s)) (dP_fn u du τ dτ y a) (y a) := by
  have hu := ((hp.du1 y hy a).const_add 1).fun_pow 2
  have ht := (hp.dτ1 y hy a).fun_pow 2
  have h := hu.fun_sub ht
  refine h.congr_deriv ?_
  simp only [update3_eq_self, dP_fn]
  ring

private lemma hasDerivAt_dP (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    HasDerivAt (fun s => dP_fn u du τ dτ (update3 y a s) b)
      (ddP_fn u du ddu τ dτ ddτ y a b) (y a) := by
  have h1 := (((hp.du1 y hy a).const_add 1).const_mul 2).fun_mul (hp.du2 y hy a b)
  have h2 := ((hp.dτ1 y hy a).const_mul 2).fun_mul (hp.dτ2 y hy a b)
  have h := h1.fun_sub h2
  refine h.congr_deriv ?_
  simp only [update3_eq_self, ddP_fn]
  ring

private lemma hasDerivAt_NP (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a : Fin 3) :
    HasDerivAt (fun s => NP_fn u τ (update3 y a s)) (dNP_fn u du τ dτ y a) (y a) := by
  have h1 := (hasDerivAt_const (y a) (1 : ℝ)).fun_sub ((hp.du1 y hy a).fun_pow 2)
  have h2 := (hp.dτ1 y hy a).fun_pow 2
  have h := h1.fun_add h2
  refine h.congr_deriv ?_
  simp only [update3_eq_self, dNP_fn]
  ring

private lemma hasDerivAt_dNP (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    HasDerivAt (fun s => dNP_fn u du τ dτ (update3 y a s) b)
      (ddNP_fn u du ddu τ dτ ddτ y a b) (y a) := by
  have h1 := ((hp.du1 y hy a).const_mul 2).fun_mul (hp.du2 y hy a b)
  have h2 := ((hp.dτ1 y hy a).const_mul 2).fun_mul (hp.dτ2 y hy a b)
  have h := h1.fun_neg.fun_add h2
  refine h.congr_deriv ?_
  simp only [update3_eq_self, ddNP_fn]
  ring

private lemma hasDerivAt_psiCF (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a : Fin 3) :
    HasDerivAt (fun s => psiCF u τ (update3 y a s)) (dpsiCF_fn u du τ dτ y a) (y a) := by
  have h := (hasDerivAt_P hp hy a).sqrt (by simpa [update3_eq_self] using P_fn_ne hp hy)
  refine h.congr_deriv ?_
  simp only [update3_eq_self, dpsiCF_fn, psiCF]

private lemma hasDerivAt_dpsiCF (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    HasDerivAt (fun s => dpsiCF_fn u du τ dτ (update3 y a s) b)
      (ddpsiCF_fn u du ddu τ dτ ddτ y a b) (y a) := by
  have hψ := psiCF_ne hp hy
  have hden := (hasDerivAt_psiCF hp hy a).const_mul 2
  have hne : 2 * psiCF u τ (update3 y a (y a)) ≠ 0 := by
    rw [update3_eq_self]; exact mul_ne_zero (by norm_num) hψ
  have h := (hasDerivAt_dP hp hy a b).fun_div hden hne
  refine h.congr_deriv ?_
  simp only [update3_eq_self, ddpsiCF_fn, dpsiCF_fn]
  field_simp [hψ]
  ring

private lemma hasDerivAt_NCF (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a : Fin 3) :
    HasDerivAt (fun s => NCF u τ (update3 y a s)) (dNCF_fn u du τ dτ y a) (y a) := by
  have hP := P_fn_ne hp hy
  have h := (hasDerivAt_NP hp hy a).fun_div (hasDerivAt_P hp hy a)
    (by simpa [update3_eq_self] using hP)
  refine h.congr_deriv ?_
  simp only [update3_eq_self, dNCF_fn]

private lemma hasDerivAt_dNCF (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    HasDerivAt (fun s => dNCF_fn u du τ dτ (update3 y a s) b)
      (ddNCF_fn u du ddu τ dτ ddτ y a b) (y a) := by
  have hP := P_fn_ne hp hy
  have h1 := (hasDerivAt_dNP hp hy a b).fun_mul (hasDerivAt_P hp hy a)
  have h2 := (hasDerivAt_NP hp hy a).fun_mul (hasDerivAt_dP hp hy a b)
  have hnum := h1.fun_sub h2
  have hden := (hasDerivAt_P hp hy a).fun_pow 2
  have hq := hnum.fun_div hden (by simpa [update3_eq_self] using pow_ne_zero 2 hP)
  refine hq.congr_deriv ?_
  simp only [update3_eq_self, ddNCF_fn]
  field_simp [hP]
  ring

private lemma hasDerivAt_AtCF (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a : Fin 3) :
    HasDerivAt (fun s => AtCF u τ (update3 y a s)) (dAtCF_fn u du τ dτ y a) (y a) := by
  have hP := P_fn_ne hp hy
  have hnum := (hp.dτ1 y hy a).const_mul 2
  have hq := hnum.fun_div (hasDerivAt_P hp hy a) (by simpa [update3_eq_self] using hP)
  refine hq.congr_deriv ?_
  simp only [update3_eq_self, dAtCF_fn]

private lemma ddP_symm (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    ddP_fn u du ddu τ dτ ddτ y a b = ddP_fn u du ddu τ dτ ddτ y b a := by
  unfold ddP_fn
  rw [hp.symU y hy a b, hp.symτ y hy a b]
  ring

private lemma ddNP_symm (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    ddNP_fn u du ddu τ dτ ddτ y a b = ddNP_fn u du ddu τ dτ ddτ y b a := by
  unfold ddNP_fn
  rw [hp.symU y hy a b, hp.symτ y hy a b]
  ring

private lemma ddpsiCF_symm (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    ddpsiCF_fn u du ddu τ dτ ddτ y a b = ddpsiCF_fn u du ddu τ dτ ddτ y b a := by
  unfold ddpsiCF_fn
  rw [ddP_symm hp hy a b]
  ring

private lemma ddNCF_symm (hp : HarmonicPair u du ddu τ dτ ddτ W) {y : Fin 3 → ℝ}
    (hy : y ∈ W) (a b : Fin 3) :
    ddNCF_fn u du ddu τ dτ ddτ y a b = ddNCF_fn u du ddu τ dτ ddτ y b a := by
  unfold ddNCF_fn
  rw [ddP_symm hp hy a b, ddNP_symm hp hy a b]
  ring

/-! ## §2 Metric entries, Maxwell fields, Ricci & Einstein-Maxwell formulas -/

private lemma sum4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ x : Fin 4, f x) = f 0 + ∑ i : Fin 3, f i.succ :=
  Fin.sum_univ_succ f

private lemma gCF_zero_zero (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    gCF u τ X 0 0 = -(NCF u τ (space4 X) ^ 2) := by
  simp [gCF, static4]

private lemma gCF_zero_succ (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (j : Fin 3) :
    gCF u τ X 0 j.succ = 0 := by
  fin_cases j <;> simp [gCF, static4]

private lemma gCF_succ_zero (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i : Fin 3) :
    gCF u τ X i.succ 0 = 0 := by
  fin_cases i <;> simp [gCF, static4]

private lemma gCF_succ_succ (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i j : Fin 3) :
    gCF u τ X i.succ j.succ = if i = j then psiCF u τ (space4 X) ^ 4 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [gCF, static4]

private lemma gCFInv_zero_zero (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) :
    gCFInv u τ X 0 0 = -(NCF u τ (space4 X) ^ 2)⁻¹ := by
  simp [gCFInv, static4Inv]

private lemma gCFInv_zero_succ (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (j : Fin 3) :
    gCFInv u τ X 0 j.succ = 0 := by
  fin_cases j <;> simp [gCFInv, static4Inv]

private lemma gCFInv_succ_zero (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i : Fin 3) :
    gCFInv u τ X i.succ 0 = 0 := by
  fin_cases i <;> simp [gCFInv, static4Inv]

private lemma gCFInv_succ_succ (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (i j : Fin 3) :
    gCFInv u τ X i.succ j.succ = if i = j then (psiCF u τ (space4 X) ^ 4)⁻¹ else 0 := by
  fin_cases i <;> fin_cases j <;> simp [gCFInv, static4Inv]

private lemma gCF_symm (u τ : (Fin 3 → ℝ) → ℝ) (Y : Fin 4 → ℝ) (μ ν : Fin 4) :
    gCF u τ Y μ ν = gCF u τ Y ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [gCF, static4]

private lemma partialS4_ACF_succ_0 (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) (a : Fin 3) :
    partialS4 (fun Y => ACF u τ Y 0) a.succ X = dAtCF_fn u du τ dτ (space4 X) a := by
  unfold partialS4 ACF
  simp only [Fin.cases_zero, space4_update4_succ]
  exact (hasDerivAt_AtCF hp hx a).deriv

private lemma partialS4_ACF_spatial (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ)
    (μ : Fin 4) (j : Fin 3) :
    partialS4 (fun Y => ACF u τ Y j.succ) μ X = 0 := by
  unfold partialS4 ACF
  simp [deriv_const]

lemma fieldStrength4_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    fieldStrength4 (ACF u τ) X 0 0 = 0 ∧
    (∀ j : Fin 3, fieldStrength4 (ACF u τ) X 0 j.succ = -dAtCF_fn u du τ dτ x j) ∧
    (∀ i : Fin 3, fieldStrength4 (ACF u τ) X i.succ 0 = dAtCF_fn u du τ dτ x i) ∧
    (∀ i j : Fin 3, fieldStrength4 (ACF u τ) X i.succ j.succ = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fieldStrength4; ring
  · intro j; unfold fieldStrength4; rw [partialS4_ACF_spatial, partialS4_ACF_succ_0 hp hx j]; ring
  · intro i; unfold fieldStrength4; rw [partialS4_ACF_succ_0 hp hx i, partialS4_ACF_spatial]; ring
  · intro i j; unfold fieldStrength4; rw [partialS4_ACF_spatial, partialS4_ACF_spatial]; ring

lemma fieldStrengthUp4_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X 0 0 = 0 ∧
    (∀ j : Fin 3, fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X 0 j.succ =
      dAtCF_fn u du τ dτ x j / (NCF u τ x ^ 2 * P_fn u τ x ^ 2)) ∧
    (∀ i : Fin 3, fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X i.succ 0 =
      -(dAtCF_fn u du τ dτ x i / (NCF u τ x ^ 2 * P_fn u τ x ^ 2))) ∧
    (∀ i j : Fin 3, fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X i.succ j.succ = 0) := by
  dsimp only
  obtain ⟨h00, h0j, hi0, hij⟩ := fieldStrength4_CF hp hx
  have hP := P_fn_ne hp hx
  have hN := NCF_ne hp hx
  have hψ4 := psiCF_pow4 hp hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fieldStrengthUp4
    simp only [sum4, gCFInv_zero_succ, h00, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · intro j
    unfold fieldStrengthUp4
    simp only [sum4, gCFInv_zero_zero, gCFInv_zero_succ, gCFInv_succ_zero, gCFInv_succ_succ,
      h0j, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hψ4]
    field_simp [hP, hN]
  · intro i
    unfold fieldStrengthUp4
    simp only [sum4, gCFInv_zero_zero, gCFInv_zero_succ, gCFInv_succ_zero, gCFInv_succ_succ,
      hi0, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hψ4]
    field_simp [hP, hN]
  · intro i j
    unfold fieldStrengthUp4
    simp only [sum4, gCFInv_succ_zero, hij, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

lemma fieldSq4_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    fieldSq4 (gCFInv u τ) (ACF u τ) X =
      -2 * (dAtCF_fn u du τ dτ x 0 ^ 2 + dAtCF_fn u du τ dτ x 1 ^ 2 +
        dAtCF_fn u du τ dτ x 2 ^ 2) / (NCF u τ x ^ 2 * P_fn u τ x ^ 2) := by
  dsimp only
  obtain ⟨h00, h0j, hi0, hij⟩ := fieldStrength4_CF hp hx
  obtain ⟨u00, u0j, ui0, uij⟩ := fieldStrengthUp4_CF hp hx
  have hP := P_fn_ne hp hx
  have hN := NCF_ne hp hx
  unfold fieldSq4
  simp only [sum4, h00, h0j, hi0, hij, u00, u0j, ui0, uij,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  field_simp [hP, hN]
  ring

lemma maxwellStress4_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X 0 0 =
      (dAtCF_fn u du τ dτ x 0 ^ 2 + dAtCF_fn u du τ dτ x 1 ^ 2 +
        dAtCF_fn u du τ dτ x 2 ^ 2) / P_fn u τ x ^ 2 ∧
    (∀ j : Fin 3,
      8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X 0 j.succ = 0 ∧
      8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X j.succ 0 = 0) ∧
    (∀ i j : Fin 3,
      8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X i.succ j.succ =
        (-2 * dAtCF_fn u du τ dτ x i * dAtCF_fn u du τ dτ x j +
          (if i = j then
            dAtCF_fn u du τ dτ x 0 ^ 2 + dAtCF_fn u du τ dτ x 1 ^ 2 +
              dAtCF_fn u du τ dτ x 2 ^ 2
          else 0)) / NCF u τ x ^ 2) := by
  dsimp only
  obtain ⟨h00, h0j, hi0, hij⟩ := fieldStrength4_CF hp hx
  have hF2 := fieldSq4_CF hp hx
  dsimp only at hF2
  have hP := P_fn_ne hp hx
  have hN := NCF_ne hp hx
  have hψ4 := psiCF_pow4 hp hx
  refine ⟨?_, ?_, ?_⟩
  · unfold maxwellStress4
    simp only [sum4, gCFInv_succ_succ, gCF_zero_zero, h00, h0j, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hψ4]
    rw [hF2, Fin.sum_univ_three]
    field_simp [Real.pi_ne_zero, hP, hN]
    ring
  · intro j
    refine ⟨?_, ?_⟩
    · unfold maxwellStress4; simp [sum4, gCFInv_succ_zero, gCF_zero_succ, h00, hij]
    · unfold maxwellStress4; simp [sum4, gCFInv_zero_succ, gCF_succ_zero, h00, hij]
  · intro i j
    unfold maxwellStress4
    simp only [sum4, gCFInv_zero_zero, gCF_succ_succ, hi0, hij,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, hψ4]
    rw [hF2]
    by_cases heq : i = j
    · subst heq; simp only [ite_true]; field_simp [Real.pi_ne_zero, hP, hN]; ring
    · simp only [heq, ite_false]; field_simp [Real.pi_ne_zero, hP, hN]; ring

private lemma ricci4_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    ricci4 (gCF u τ) (gCFInv u τ) X 0 0 =
      (NCF u τ x / psiCF u τ x ^ 5) *
        (psiCF u τ x * (ddNCF_fn u du ddu τ dτ ddτ x 0 0 +
            ddNCF_fn u du ddu τ dτ ddτ x 1 1 + ddNCF_fn u du ddu τ dτ ddτ x 2 2) +
          2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
            dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
            dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2)) ∧
    (∀ j : Fin 3, ricci4 (gCF u τ) (gCFInv u τ) X 0 j.succ = 0) ∧
    (∀ i : Fin 3, ricci4 (gCF u τ) (gCFInv u τ) X i.succ 0 = 0) ∧
    (∀ i j : Fin 3, ricci4 (gCF u τ) (gCFInv u τ) X i.succ j.succ =
      (-ddNCF_fn u du ddu τ dτ ddτ x i j / NCF u τ x +
        2 * (dNCF_fn u du τ dτ x i * dpsiCF_fn u du τ dτ x j +
          dNCF_fn u du τ dτ x j * dpsiCF_fn u du τ dτ x i) / (NCF u τ x * psiCF u τ x) -
        2 * ddpsiCF_fn u du ddu τ dτ ddτ x i j / psiCF u τ x +
        6 * dpsiCF_fn u du τ dτ x i * dpsiCF_fn u du τ dτ x j / psiCF u τ x ^ 2) -
      (if i = j then
        2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
          dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
          dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2) / (NCF u τ x * psiCF u τ x) +
        2 * (ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 + ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 +
          ddpsiCF_fn u du ddu τ dτ ddτ x 2 2) / psiCF u τ x +
        2 * (dpsiCF_fn u du τ dτ x 0 ^ 2 + dpsiCF_fn u du τ dτ x 1 ^ 2 +
          dpsiCF_fn u du τ dτ x 2 ^ 2) / psiCF u τ x ^ 2
      else 0)) := by
  have key := fun μ ν => ricci4_static4 (Nfn := NCF u τ) (ψfn := psiCF u τ)
    (dN := dNCF_fn u du τ dτ) (dψ := dpsiCF_fn u du τ dτ)
    (ddN := ddNCF_fn u du ddu τ dτ ddτ) (ddψ := ddpsiCF_fn u du ddu τ dτ ddτ)
    hp.isOpen hx (fun _ hy => NCF_ne hp hy) (fun _ hy => psiCF_ne hp hy)
    (fun y hy a => hasDerivAt_NCF hp hy a)
    (fun y hy a => hasDerivAt_psiCF hp hy a)
    (fun y hy a b => hasDerivAt_dNCF hp hy a b)
    (fun y hy a b => hasDerivAt_dpsiCF hp hy a b)
    (ddNCF_symm hp hx) (ddpsiCF_symm hp hx) μ ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Fin.cases_zero] using key 0 0
  · intro j; simpa only [Fin.cases_zero, Fin.cases_succ] using key 0 j.succ
  · intro i; simpa only [Fin.cases_zero, Fin.cases_succ] using key i.succ 0
  · intro i j; simpa only [Fin.cases_succ] using key i.succ j.succ

theorem einstein4_00_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    einstein4 (gCF u τ) (gCFInv u τ) X 0 0 =
      -4 * NCF u τ x ^ 2 *
        (ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 + ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 +
          ddpsiCF_fn u du ddu τ dτ ddτ x 2 2) / psiCF u τ x ^ 5 := by
  dsimp only
  obtain ⟨hR00, -, -, hRij⟩ := ricci4_CF hp hx
  have hN := NCF_ne hp hx
  have hψ := psiCF_ne hp hx
  have hsc : scalarCurv4 (gCF u τ) (gCFInv u τ) X =
      -(ricci4 (gCF u τ) (gCFInv u τ) X 0 0 / NCF u τ (space4 X) ^ 2) +
        (ricci4 (gCF u τ) (gCFInv u τ) X (Fin.succ 0) (Fin.succ 0) +
          ricci4 (gCF u τ) (gCFInv u τ) X (Fin.succ 1) (Fin.succ 1) +
          ricci4 (gCF u τ) (gCFInv u τ) X (Fin.succ 2) (Fin.succ 2)) /
          psiCF u τ (space4 X) ^ 4 := by
    unfold scalarCurv4
    simp only [sum4, gCFInv_zero_zero, gCFInv_zero_succ, gCFInv_succ_zero, gCFInv_succ_succ,
      zero_mul, ite_mul, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fin.sum_univ_three]
    ring
  unfold einstein4
  rw [hsc, gCF_zero_zero, hR00, hRij 0 0, hRij 1 1, hRij 2 2]
  simp only [ite_true]
  field_simp [hN, hψ]
  ring

theorem einstein4_0i_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) (j : Fin 3) :
    einstein4 (gCF u τ) (gCFInv u τ) X 0 j.succ = 0 ∧
    einstein4 (gCF u τ) (gCFInv u τ) X j.succ 0 = 0 := by
  obtain ⟨-, h0j, hi0, -⟩ := ricci4_CF hp hx
  refine ⟨?_, ?_⟩
  · unfold einstein4; rw [h0j j, gCF_zero_succ]; ring
  · unfold einstein4; rw [hi0 j, gCF_succ_zero]; ring

private lemma poly_1D_diff00 (u tau NP P du_a dt_a : ℝ)
    (hP : P = (1 + u) ^ 2 - tau ^ 2) (hNP : NP = 1 - u ^ 2 + tau ^ 2) (hPz : P ≠ 0) :
    let dP_a := 2 * (1 + u) * du_a - 2 * tau * dt_a
    let dAt_a := (2 * dt_a * P - 2 * tau * dP_a) / P ^ 2
    let w_a := tau * du_a - u * dt_a
    NP ^ 2 * (-4 * P * (2 * (du_a ^ 2 - dt_a ^ 2)) + 2 * dP_a ^ 2) / (2 * P ^ 6) -
        dAt_a ^ 2 / P ^ 2 =
      4 * w_a * (2 * NP * dt_a - (NP + 2 * u + 2) * w_a) / P ^ 5 := by
  intro dP_a dAt_a w_a
  dsimp only [dP_a, dAt_a, w_a]
  rw [hP] at hPz
  rw [hP, hNP]
  field_simp [hPz]
  ring

/-- **Hamiltonian-Maxwell residual (`HL-37.2`):**
`G₀₀ - 8π T^{EM}₀₀ = (4 / ψ¹⁰) ∑_a w_a (2 NP ∂_a τ - (NP + 2u + 2) w_a)`. -/
theorem einstein4_00_sub_maxwell_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    einstein4 (gCF u τ) (gCFInv u τ) X 0 0 -
        8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X 0 0 =
      4 / P_fn u τ x ^ 5 * ∑ a : Fin 3,
        wVec u du τ dτ x a *
          (2 * NP_fn u τ x * dτ x a - (NP_fn u τ x + 2 * u x + 2) * wVec u du τ dτ x a) := by
  dsimp only
  set x := space4 X
  have hG := einstein4_00_CF hp hx
  dsimp only at hG
  have hT := (maxwellStress4_CF hp hx).1
  have hP := P_fn_ne hp hx
  have hψ := psiCF_ne hp hx
  have hψ2 := psiCF_sq hp hx
  have hlapP : ddP_fn u du ddu τ dτ ddτ x 0 0 +
      ddP_fn u du ddu τ dτ ddτ x 1 1 + ddP_fn u du ddu τ dτ ddτ x 2 2 =
      2 * (du x 0 ^ 2 - dτ x 0 ^ 2) + 2 * (du x 1 ^ 2 - dτ x 1 ^ 2) +
        2 * (du x 2 ^ 2 - dτ x 2 ^ 2) := by
    have hu := hp.harmU x hx
    have ht := hp.harmτ x hx
    unfold ddP_fn
    linear_combination 2 * (1 + u x) * hu - 2 * τ x * ht
  have hG3 : einstein4 (gCF u τ) (gCFInv u τ) X 0 0 =
      ∑ a : Fin 3, NP_fn u τ x ^ 2 *
        (-4 * P_fn u τ x * (2 * (du x a ^ 2 - dτ x a ^ 2)) +
          2 * dP_fn u du τ dτ x a ^ 2) / (2 * P_fn u τ x ^ 6) := by
    rw [hG, Fin.sum_univ_three]
    have hψ5 : psiCF u τ x ^ 5 = psiCF u τ x * P_fn u τ x ^ 2 := by
      calc psiCF u τ x ^ 5 = psiCF u τ x * (psiCF u τ x ^ 2) ^ 2 := by ring
        _ = psiCF u τ x * P_fn u τ x ^ 2 := by rw [hψ2]
    have hψ3 : psiCF u τ x ^ 3 = psiCF u τ x * P_fn u τ x := by
      calc psiCF u τ x ^ 3 = psiCF u τ x * psiCF u τ x ^ 2 := by ring
        _ = psiCF u τ x * P_fn u τ x := by rw [hψ2]
    have hlap_psi :
        ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 + ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 +
          ddpsiCF_fn u du ddu τ dτ ddτ x 2 2 =
        (ddP_fn u du ddu τ dτ ddτ x 0 0 + ddP_fn u du ddu τ dτ ddτ x 1 1 +
          ddP_fn u du ddu τ dτ ddτ x 2 2) / (2 * psiCF u τ x) -
        (dP_fn u du τ dτ x 0 ^ 2 + dP_fn u du τ dτ x 1 ^ 2 + dP_fn u du τ dτ x 2 ^ 2) /
          (4 * psiCF u τ x ^ 3) := by
      unfold ddpsiCF_fn; ring
    rw [hlap_psi, hlapP]
    dsimp only [x] at hψ5 hψ3 hψ2 ⊢
    rw [hψ5, hψ3]
    unfold NCF
    field_simp [hP, hψ]
    rw [hψ2]
    have hPx : P_fn u τ (space4 X) ≠ 0 := hP
    field_simp [hPx]
    ring
  have hT3 : 8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X 0 0 =
      ∑ a : Fin 3, dAtCF_fn u du τ dτ x a ^ 2 / P_fn u τ x ^ 2 := by
    rw [hT, Fin.sum_univ_three]; ring
  rw [hG3, hT3, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1D := poly_1D_diff00 (u x) (τ x) (NP_fn u τ x) (P_fn u τ x) (du x a) (dτ x a) rfl rfl hP
  dsimp only at h1D
  have hdP : dP_fn u du τ dτ x a = 2 * (1 + u x) * du x a - 2 * τ x * dτ x a := rfl
  have hdAt : dAtCF_fn u du τ dτ x a =
      (2 * dτ x a * P_fn u τ x - 2 * τ x * dP_fn u du τ dτ x a) / P_fn u τ x ^ 2 := rfl
  have hw : wVec u du τ dτ x a = τ x * du x a - u x * dτ x a := rfl
  rw [← hdP, ← hdAt, ← hw] at h1D
  rw [h1D]
  ring

private lemma poly_weightedFlux (u0 τ0 NP P du0 dτ0 : ℝ) (hP : P ≠ 0) (hNP : NP ≠ 0)
    (hNP_def : NP = 1 - u0 ^ 2 + τ0 ^ 2) (hP_def : P = (1 + u0) ^ 2 - τ0 ^ 2) :
    (NP / P) * P ^ 3 *
        (-(((2 * dτ0 * P - 2 * τ0 * (2 * (1 + u0) * du0 - 2 * τ0 * dτ0)) / P ^ 2) /
          ((NP / P) ^ 2 * P ^ 2))) =
      -2 * dτ0 + 4 * (1 + u0) * (τ0 * du0 - u0 * dτ0) / NP := by
  have hN : NP / P ≠ 0 := div_ne_zero hNP hP
  field_simp [hP, hNP, hN]
  rw [hNP_def, hP_def]
  ring

/-- **Maxwell weighted flux identity (`HL-37.2`):**
`N ψ⁶ F^{a 0} = -2 ∂_a τ + 4 (1 + u) w_a / NP`. -/
theorem weightedFlux_CF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) (a : Fin 3) :
    let x := space4 X
    NCF u τ x * P_fn u τ x ^ 3 * fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X a.succ 0 =
      -2 * dτ x a + 4 * (1 + u x) * wVec u du τ dτ x a / NP_fn u τ x := by
  dsimp only
  set x := space4 X
  rw [(fieldStrengthUp4_CF hp hx).2.2.1 a]
  have hP := P_fn_ne hp hx
  have hNP := NP_fn_ne hp hx
  unfold NCF dAtCF_fn dP_fn wVec
  exact poly_weightedFlux (u x) (τ x) (NP_fn u τ x) (P_fn u τ x) (du x a) (dτ x a)
    hP hNP rfl rfl

private lemma nhds_update4_mem_W (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) (a : Fin 3) :
    ∀ᶠ s in 𝓝 (X a.succ), space4 (update4 X a.succ s) ∈ W := by
  have heq : space4 X a = X a.succ := rfl
  have hmem : ∀ᶠ s in 𝓝 (X a.succ), update3 (space4 X) a s ∈ W := by
    rw [← heq]
    exact (continuous_update3 (space4 X) a).continuousAt.preimage_mem_nhds
      (hp.isOpen.mem_nhds (by simpa [update3_eq_self] using hx))
  filter_upwards [hmem] with s hs
  simpa [space4_update4_succ] using hs

private lemma partial4_gCF_zero (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (μ ν : Fin 4) :
    partial4 (gCF u τ) 0 X μ ν = 0 := by
  unfold partial4
  have hfun : (fun s => gCF u τ (update4 X 0 s) μ ν) = fun _ => gCF u τ X μ ν := by
    ext s; simp [gCF, static4, space4_update4_zero]
  rw [hfun, deriv_const]

private lemma partial4_gCF_succ_diag (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) (a : Fin 3) :
    partial4 (gCF u τ) a.succ X 0 0 =
      -(2 * NCF u τ (space4 X) * dNCF_fn u du τ dτ (space4 X) a) ∧
    (∀ k : Fin 3, partial4 (gCF u τ) a.succ X k.succ k.succ =
      4 * psiCF u τ (space4 X) ^ 3 * dpsiCF_fn u du τ dτ (space4 X) a) := by
  have hN1 := hasDerivAt_NCF hp hx a
  have hψ1 := hasDerivAt_psiCF hp hx a
  refine ⟨?_, ?_⟩
  · unfold partial4
    have hfun : (fun s => gCF u τ (update4 X a.succ s) 0 0) =
        fun s => -(NCF u τ (update3 (space4 X) a s) ^ 2) := by
      ext s; simp [gCF, static4, space4_update4_succ]
    rw [hfun]
    have hder := (hN1.fun_pow 2).fun_neg
    have heq : X a.succ = space4 X a := rfl
    rw [heq]
    refine (hder.congr_deriv ?_).deriv
    simp [update3_eq_self]
  · intro k
    unfold partial4
    have hfun : (fun s => gCF u τ (update4 X a.succ s) k.succ k.succ) =
        fun s => psiCF u τ (update3 (space4 X) a s) ^ 4 := by
      ext s; simp [gCF_succ_succ, space4_update4_succ]
    rw [hfun]
    have hder := hψ1.fun_pow 4
    have heq : X a.succ = space4 X a := rfl
    rw [heq]
    refine (hder.congr_deriv ?_).deriv
    simp [update3_eq_self]

private lemma christoffel4_gCF_symm (u τ : (Fin 3 → ℝ) → ℝ) (X : Fin 4 → ℝ) (κ μ α : Fin 4) :
    christoffel4 (gCF u τ) (gCFInv u τ) X κ μ α =
      christoffel4 (gCF u τ) (gCFInv u τ) X κ α μ := by
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hsym : partial4 (gCF u τ) lam X μ α = partial4 (gCF u τ) lam X α μ := by
    unfold partial4; congr 1; ext s; exact gCF_symm u τ (update4 X lam s) μ α
  rw [hsym]; ring

private lemma christoffel4_trace_gCF (hp : HarmonicPair u du ddu τ dτ ddτ W)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    (∑ μ : Fin 4, christoffel4 (gCF u τ) (gCFInv u τ) X μ μ 0) = 0 ∧
    (∀ a : Fin 3,
      (∑ μ : Fin 4, christoffel4 (gCF u τ) (gCFInv u τ) X μ μ a.succ) =
        dNCF_fn u du τ dτ (space4 X) a / NCF u τ (space4 X) +
        6 * dpsiCF_fn u du τ dτ (space4 X) a / psiCF u τ (space4 X)) := by
  have hterm : ∀ μ α : Fin 4,
      christoffel4 (gCF u τ) (gCFInv u τ) X μ μ α =
        (1 / 2) * gCFInv u τ X μ μ * partial4 (gCF u τ) α X μ μ := by
    intro μ α
    unfold christoffel4
    have hsum : (∑ lam : Fin 4, gCFInv u τ X μ lam *
        (partial4 (gCF u τ) μ X α lam + partial4 (gCF u τ) α X μ lam -
          partial4 (gCF u τ) lam X μ α)) =
        gCFInv u τ X μ μ * partial4 (gCF u τ) α X μ μ := by
      induction μ using Fin.cases with
      | zero =>
        have h00 : partial4 (gCF u τ) 0 X α 0 = partial4 (gCF u τ) 0 X 0 α := by
          unfold partial4; congr 1; ext s; exact gCF_symm u τ (update4 X 0 s) α 0
        simp only [sum4, gCFInv_zero_succ, zero_mul, Finset.sum_const_zero, add_zero, h00]
        ring
      | succ i =>
        have hii : ∀ j : Fin 3, partial4 (gCF u τ) i.succ X α j.succ =
            partial4 (gCF u τ) i.succ X j.succ α := by
          intro j; unfold partial4; congr 1; ext s; exact gCF_symm u τ (update4 X i.succ s) α j.succ
        simp only [sum4, gCFInv_succ_zero, gCFInv_succ_succ, zero_mul, zero_add, ite_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, hii]
        ring
    rw [hsum]; ring
  refine ⟨?_, ?_⟩
  · simp_rw [hterm, partial4_gCF_zero, mul_zero, Finset.sum_const_zero]
  · intro a
    have hN := NCF_ne hp hx
    have hψ := psiCF_ne hp hx
    obtain ⟨hd0, hdk⟩ := partial4_gCF_succ_diag hp hx a
    simp_rw [hterm]
    rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [gCFInv_zero_zero, gCFInv_succ_succ, ite_true, hd0, hdk]
    field_simp [hN, hψ]
    ring

/-- **Maxwell equations when `w = 0` on `W`:** both `maxwellWeightedDiv4 = 0` and full 4D
covariant `∇_μ F^{μν} = 0` hold identically for all `ν : Fin 4`. -/
theorem maxwellDiv4_CF_of_w_zero (hp : HarmonicPair u du ddu τ dτ ddτ W)
    (hw : ∀ y ∈ W, ∀ a : Fin 3, wVec u du τ dτ y a = 0)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) (ν : Fin 4) :
    maxwellWeightedDiv4 (fun Y => NCF u τ (space4 Y) * P_fn u τ (space4 Y) ^ 3)
      (gCFInv u τ) (ACF u τ) X ν = 0 ∧
    maxwellDiv4 (gCF u τ) (gCFInv u τ) (ACF u τ) X ν = 0 := by
  have hwFlux : ∀ y ∈ W, ∀ a : Fin 3, ∀ Y : Fin 4 → ℝ, space4 Y = y →
      NCF u τ y * P_fn u τ y ^ 3 * fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y a.succ 0 =
        -2 * dτ y a := by
    intro y hy a Y hY
    have hYs : space4 Y ∈ W := hY ▸ hy
    have h := weightedFlux_CF hp hYs a
    dsimp only at h
    rw [hY, hw y hy a] at h
    simpa using h
  have hflux_zero_succ : ∀ {Y : Fin 4 → ℝ}, space4 Y ∈ W → ∀ j : Fin 3,
      fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y 0 j.succ =
        -fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y j.succ 0 := by
    intro Y hYs j
    exact fieldStrengthUp4_antisymm (gCFInv u τ) (ACF u τ) Y j.succ 0
  constructor
  · -- Weighted divergence
    unfold maxwellWeightedDiv4
    induction ν using Fin.cases with
    | zero =>
      rw [sum4]
      have h0 : partialS4 (fun Y => NCF u τ (space4 Y) * P_fn u τ (space4 Y) ^ 3 *
          fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y 0 0) 0 X = 0 := by
        unfold partialS4
        have hzero : (fun s => NCF u τ (space4 (update4 X 0 s)) *
            P_fn u τ (space4 (update4 X 0 s)) ^ 3 *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X 0 s) 0 0) = fun _ => 0 := by
          ext s
          have hs : space4 (update4 X 0 s) ∈ W := by simpa [space4_update4_zero] using hx
          rw [(fieldStrengthUp4_CF hp hs).1, mul_zero]
        rw [hzero, deriv_const]
      have hi : ∀ i : Fin 3,
          partialS4 (fun Y => NCF u τ (space4 Y) * P_fn u τ (space4 Y) ^ 3 *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y i.succ 0) i.succ X =
            -2 * ddτ (space4 X) i i := by
        intro i
        unfold partialS4
        have hev : (fun s => NCF u τ (space4 (update4 X i.succ s)) *
            P_fn u τ (space4 (update4 X i.succ s)) ^ 3 *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X i.succ s) i.succ 0) =ᶠ[𝓝 (X i.succ)]
            fun s => -2 * dτ (update3 (space4 X) i s) i := by
          filter_upwards [nhds_update4_mem_W hp hx i] with s hs
          exact hwFlux _ hs i _ rfl |>.trans (by simp [space4_update4_succ])
        rw [Filter.EventuallyEq.deriv_eq hev]
        have hder := (hp.dτ2 (space4 X) hx i i).const_mul (-2)
        have heq : X i.succ = space4 X i := rfl
        rw [heq]; exact hder.deriv
      rw [h0, zero_add]
      simp_rw [hi, Fin.sum_univ_three]
      have ht := hp.harmτ (space4 X) hx
      linear_combination -2 * ht
    | succ j =>
      rw [sum4]
      have h0 : partialS4 (fun Y => NCF u τ (space4 Y) * P_fn u τ (space4 Y) ^ 3 *
          fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y 0 j.succ) 0 X = 0 := by
        unfold partialS4
        have hconst : (fun s => NCF u τ (space4 (update4 X 0 s)) *
            P_fn u τ (space4 (update4 X 0 s)) ^ 3 *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X 0 s) 0 j.succ) =
            fun _ => NCF u τ (space4 X) * P_fn u τ (space4 X) ^ 3 *
              fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X 0 j.succ := by
          ext s
          have hs : space4 (update4 X 0 s) ∈ W := by simpa [space4_update4_zero] using hx
          rw [(fieldStrengthUp4_CF hp hs).2.1 j, (fieldStrengthUp4_CF hp hx).2.1 j]
          simp [space4_update4_zero]
        rw [hconst, deriv_const]
      have hi : ∀ i : Fin 3,
          partialS4 (fun Y => NCF u τ (space4 Y) * P_fn u τ (space4 Y) ^ 3 *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y i.succ j.succ) i.succ X = 0 := by
        intro i
        unfold partialS4
        have hev : (fun s => NCF u τ (space4 (update4 X i.succ s)) *
            P_fn u τ (space4 (update4 X i.succ s)) ^ 3 *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X i.succ s) i.succ j.succ) =ᶠ[𝓝 (X i.succ)]
            fun _ => (0 : ℝ) := by
          filter_upwards [nhds_update4_mem_W hp hx i] with s hs
          rw [(fieldStrengthUp4_CF hp hs).2.2.2 i j, mul_zero]
        rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
      simp_rw [h0, hi, Finset.sum_const_zero, add_zero]
  · -- Covariant divergence
    have hanti : ∀ ν' : Fin 4,
        (∑ μ : Fin 4, ∑ α : Fin 4,
          christoffel4 (gCF u τ) (gCFInv u τ) X ν' μ α *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X μ α) = 0 := by
      intro ν'
      set S := ∑ μ : Fin 4, ∑ α : Fin 4,
        christoffel4 (gCF u τ) (gCFInv u τ) X ν' μ α *
          fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X μ α
      have hS : S = -S := by
        calc S = ∑ α : Fin 4, ∑ μ : Fin 4,
                christoffel4 (gCF u τ) (gCFInv u τ) X ν' μ α *
                  fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X μ α := Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ μ : Fin 4,
                -(christoffel4 (gCF u τ) (gCFInv u τ) X ν' α μ *
                  fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X α μ) := by
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => ?_
              rw [christoffel4_gCF_symm u τ X ν' μ α,
                fieldStrengthUp4_antisymm (gCFInv u τ) (ACF u τ) X α μ]
              ring
          _ = -S := by simp only [S, Finset.sum_neg_distrib]
      linarith
    obtain ⟨htr0, htra⟩ := christoffel4_trace_gCF hp hx
    obtain ⟨u00, u0j, ui0, uij⟩ := fieldStrengthUp4_CF hp hx
    have hP := P_fn_ne hp hx
    have hN := NCF_ne hp hx
    have hψ := psiCF_ne hp hx
    unfold maxwellDiv4
    have hsum_anti : (∑ μ : Fin 4, ∑ α : Fin 4,
        (christoffel4 (gCF u τ) (gCFInv u τ) X μ μ α *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X α ν +
          christoffel4 (gCF u τ) (gCFInv u τ) X ν μ α *
            fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X μ α)) =
        ∑ α : Fin 4, (∑ μ : Fin 4, christoffel4 (gCF u τ) (gCFInv u τ) X μ μ α) *
          fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X α ν := by
      simp_rw [Finset.sum_add_distrib, hanti ν, add_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_mul]
    rw [hsum_anti]
    induction ν using Fin.cases with
    | zero =>
      rw [sum4, sum4]
      have hp0 : partialS4 (fun Y => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y 0 0) 0 X = 0 := by
        unfold partialS4
        have hzero : (fun s => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X 0 s) 0 0) =
            fun _ => 0 := by
          ext s
          have hs : space4 (update4 X 0 s) ∈ W := by simpa [space4_update4_zero] using hx
          exact (fieldStrengthUp4_CF hp hs).1
        rw [hzero, deriv_const]
      have hpi : ∀ i : Fin 3,
          partialS4 (fun Y => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y i.succ 0) i.succ X =
            (-2 * ddτ (space4 X) i i) / (NCF u τ (space4 X) * P_fn u τ (space4 X) ^ 3) -
              (dNCF_fn u du τ dτ (space4 X) i / NCF u τ (space4 X) +
                6 * dpsiCF_fn u du τ dτ (space4 X) i / psiCF u τ (space4 X)) *
                fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X i.succ 0 := by
        intro i
        unfold partialS4
        have hev : (fun s => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X i.succ s) i.succ 0) =ᶠ[𝓝 (X i.succ)]
            fun s => (-2 * dτ (update3 (space4 X) i s) i) /
              (NCF u τ (update3 (space4 X) i s) * P_fn u τ (update3 (space4 X) i s) ^ 3) := by
          filter_upwards [nhds_update4_mem_W hp hx i] with s hs
          have hfl := hwFlux _ hs i _ rfl
          simp only [space4_update4_succ] at hs hfl ⊢
          have hNs := NCF_ne hp hs
          have hPs := P_fn_ne hp hs
          rw [← hfl]
          field_simp [hNs, hPs]
        rw [Filter.EventuallyEq.deriv_eq hev]
        have hnum : HasDerivAt (fun s => -2 * dτ (update3 (space4 X) i s) i)
            (-2 * ddτ (space4 X) i i) (X i.succ) := by
          have heq : X i.succ = space4 X i := rfl
          rw [heq]; exact (hp.dτ2 (space4 X) hx i i).const_mul (-2)
        have hN1 : HasDerivAt (fun s => NCF u τ (update3 (space4 X) i s))
            (dNCF_fn u du τ dτ (space4 X) i) (X i.succ) := by
          have heq : X i.succ = space4 X i := rfl
          rw [heq]; exact hasDerivAt_NCF hp hx i
        have hP1 : HasDerivAt (fun s => P_fn u τ (update3 (space4 X) i s))
            (dP_fn u du τ dτ (space4 X) i) (X i.succ) := by
          have heq : X i.succ = space4 X i := rfl
          rw [heq]; exact hasDerivAt_P hp hx i
        have hP3 : HasDerivAt (fun s => P_fn u τ (update3 (space4 X) i s) ^ 3)
            (3 * P_fn u τ (update3 (space4 X) i (X i.succ)) ^ 2 * dP_fn u du τ dτ (space4 X) i) (X i.succ) := by
          simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using hP1.fun_pow 3
        have hden := hN1.fun_mul hP3
        have hq := hnum.fun_div hden
          (by simpa [show X i.succ = space4 X i from rfl, update3_eq_self] using
            mul_ne_zero hN (pow_ne_zero 3 hP))
        refine (hq.congr_deriv ?_).deriv
        simp only [show X i.succ = space4 X i from rfl, update3_eq_self]
        have hF := hwFlux _ hx i X rfl
        have hdP_eq : dP_fn u du τ dτ (space4 X) i =
            2 * psiCF u τ (space4 X) * dpsiCF_fn u du τ dτ (space4 X) i := by
          unfold dpsiCF_fn; field_simp [hψ]
        have hnum_eq : -2 * dτ (space4 X) i =
            NCF u τ (space4 X) * P_fn u τ (space4 X) ^ 3 *
              fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X i.succ 0 := hF.symm
        have hψ2 : psiCF u τ (space4 X) ^ 2 = P_fn u τ (space4 X) := psiCF_sq hp hx
        rw [hdP_eq, hnum_eq]
        field_simp [hP, hN, hψ]
        ring_nf
        rw [hψ2]
        ring
      rw [hp0, zero_add, htr0, zero_mul, zero_add]
      simp_rw [hpi, htra]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have ht := hp.harmτ (space4 X) hx
      calc ((-2 * ddτ (space4 X) 0 0) / (NCF u τ (space4 X) * P_fn u τ (space4 X) ^ 3) -
              (dNCF_fn u du τ dτ (space4 X) 0 / NCF u τ (space4 X) +
                6 * dpsiCF_fn u du τ dτ (space4 X) 0 / psiCF u τ (space4 X)) *
                fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X (0 : Fin 3).succ 0) +
            ((-2 * ddτ (space4 X) 1 1) / (NCF u τ (space4 X) * P_fn u τ (space4 X) ^ 3) -
              (dNCF_fn u du τ dτ (space4 X) 1 / NCF u τ (space4 X) +
                6 * dpsiCF_fn u du τ dτ (space4 X) 1 / psiCF u τ (space4 X)) *
                fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X (1 : Fin 3).succ 0) +
            ((-2 * ddτ (space4 X) 2 2) / (NCF u τ (space4 X) * P_fn u τ (space4 X) ^ 3) -
              (dNCF_fn u du τ dτ (space4 X) 2 / NCF u τ (space4 X) +
                6 * dpsiCF_fn u du τ dτ (space4 X) 2 / psiCF u τ (space4 X)) *
                fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X (2 : Fin 3).succ 0) +
            ((dNCF_fn u du τ dτ (space4 X) 0 / NCF u τ (space4 X) +
                6 * dpsiCF_fn u du τ dτ (space4 X) 0 / psiCF u τ (space4 X)) *
                fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X (0 : Fin 3).succ 0 +
              (dNCF_fn u du τ dτ (space4 X) 1 / NCF u τ (space4 X) +
                6 * dpsiCF_fn u du τ dτ (space4 X) 1 / psiCF u τ (space4 X)) *
                fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X (1 : Fin 3).succ 0 +
              (dNCF_fn u du τ dτ (space4 X) 2 / NCF u τ (space4 X) +
                6 * dpsiCF_fn u du τ dτ (space4 X) 2 / psiCF u τ (space4 X)) *
                fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X (2 : Fin 3).succ 0)
          = (-2 * (ddτ (space4 X) 0 0 + ddτ (space4 X) 1 1 + ddτ (space4 X) 2 2)) /
              (NCF u τ (space4 X) * P_fn u τ (space4 X) ^ 3) := by ring
        _ = 0 := by rw [ht, mul_zero, zero_div]
    | succ j =>
      rw [sum4, sum4]
      have hp0 : partialS4 (fun Y => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y 0 j.succ) 0 X = 0 := by
        unfold partialS4
        have hconst : (fun s => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X 0 s) 0 j.succ) =
            fun _ => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) X 0 j.succ := by
          ext s
          have hs : space4 (update4 X 0 s) ∈ W := by simpa [space4_update4_zero] using hx
          rw [(fieldStrengthUp4_CF hp hs).2.1 j, (fieldStrengthUp4_CF hp hx).2.1 j]
          simp [space4_update4_zero]
        rw [hconst, deriv_const]
      have hpi : ∀ i : Fin 3,
          partialS4 (fun Y => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) Y i.succ j.succ) i.succ X = 0 := by
        intro i
        unfold partialS4
        have hev : (fun s => fieldStrengthUp4 (gCFInv u τ) (ACF u τ) (update4 X i.succ s) i.succ j.succ) =ᶠ[𝓝 (X i.succ)]
            fun _ => (0 : ℝ) := by
          filter_upwards [nhds_update4_mem_W hp hx i] with s hs
          exact (fieldStrengthUp4_CF hp hs).2.2.2 i j
        rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
      rw [hp0, zero_add, htr0, zero_mul, zero_add]
      simp_rw [hpi, uij, mul_zero, Finset.sum_const_zero]
      ring

/-! ## §3 Proportional charges `τ = λ u` and Majumdar-Papapetrou `λ = ±1` -/

private lemma poly_scalarCurv_P (P NP ψ dP0 dP1 dP2 dNP0 dNP1 dNP2 ddP00 ddP11 ddP22 ddNP00 ddNP11 ddNP22 : ℝ)
    (hψ : ψ ≠ 0) (hP : P ≠ 0) (hNP : NP ≠ 0) (hψ2 : ψ ^ 2 = P) :
    let N := NP / P
    let dN0 := (dNP0 * P - NP * dP0) / P ^ 2
    let dN1 := (dNP1 * P - NP * dP1) / P ^ 2
    let dN2 := (dNP2 * P - NP * dP2) / P ^ 2
    let ddN00 := (ddNP00 * P ^ 2 - (dNP0 * dP0 + dNP0 * dP0) * P + 2 * NP * dP0 * dP0 - NP * P * ddP00) / P ^ 3
    let ddN11 := (ddNP11 * P ^ 2 - (dNP1 * dP1 + dNP1 * dP1) * P + 2 * NP * dP1 * dP1 - NP * P * ddP11) / P ^ 3
    let ddN22 := (ddNP22 * P ^ 2 - (dNP2 * dP2 + dNP2 * dP2) * P + 2 * NP * dP2 * dP2 - NP * P * ddP22) / P ^ 3
    let dψ0 := dP0 / (2 * ψ)
    let dψ1 := dP1 / (2 * ψ)
    let dψ2 := dP2 / (2 * ψ)
    let ddψ00 := ddP00 / (2 * ψ) - dP0 * dP0 / (4 * ψ ^ 3)
    let ddψ11 := ddP11 / (2 * ψ) - dP1 * dP1 / (4 * ψ ^ 3)
    let ddψ22 := ddP22 / (2 * ψ) - dP2 * dP2 / (4 * ψ ^ 3)
    let R00 := (N / ψ ^ 5) * (ψ * (ddN00 + ddN11 + ddN22) + 2 * (dN0 * dψ0 + dN1 * dψ1 + dN2 * dψ2))
    let sumTr := 2 * (dN0 * dψ0 + dN1 * dψ1 + dN2 * dψ2) / (N * ψ) +
        2 * (ddψ00 + ddψ11 + ddψ22) / ψ + 2 * (dψ0 ^ 2 + dψ1 ^ 2 + dψ2 ^ 2) / ψ ^ 2
    let R11 := (-ddN00 / N + 2 * (dN0 * dψ0 + dN0 * dψ0) / (N * ψ) - 2 * ddψ00 / ψ + 6 * dψ0 * dψ0 / ψ ^ 2) - sumTr
    let R22 := (-ddN11 / N + 2 * (dN1 * dψ1 + dN1 * dψ1) / (N * ψ) - 2 * ddψ11 / ψ + 6 * dψ1 * dψ1 / ψ ^ 2) - sumTr
    let R33 := (-ddN22 / N + 2 * (dN2 * dψ2 + dN2 * dψ2) / (N * ψ) - 2 * ddψ22 / ψ + 6 * dψ2 * dψ2 / ψ ^ 2) - sumTr;
    -(R00 / N ^ 2) + (R11 + R22 + R33) / ψ ^ 4 =
      -2 * (NP * (ddP00 + ddP11 + ddP22) + P * (ddNP00 + ddNP11 + ddNP22) -
        dNP0 * dP0 - dNP1 * dP1 - dNP2 * dP2) / (NP * P ^ 3) := by
  have hN : NP / P ≠ 0 := div_ne_zero hNP hP
  field_simp [hψ, hP, hNP, hN]
  have hψ8 : ψ ^ 8 = P ^ 4 := by calc ψ ^ 8 = (ψ ^ 2) ^ 4 := by ring
    _ = P ^ 4 := by rw [hψ2]
  rw [hψ8, hψ2]
  ring

private lemma poly_Rii_P (P NP ψ dPi dP0 dP1 dP2 dNPi dNP0 dNP1 dNP2 ddPii ddP00 ddP11 ddP22 ddNPii : ℝ)
    (hψ : ψ ≠ 0) (hP : P ≠ 0) (hNP : NP ≠ 0) (hψ2 : ψ ^ 2 = P) :
    let N := NP / P
    let dNi := (dNPi * P - NP * dPi) / P ^ 2
    let dN0 := (dNP0 * P - NP * dP0) / P ^ 2
    let dN1 := (dNP1 * P - NP * dP1) / P ^ 2
    let dN2 := (dNP2 * P - NP * dP2) / P ^ 2
    let ddNii := (ddNPii * P ^ 2 - (dNPi * dPi + dNPi * dPi) * P + 2 * NP * dPi * dPi - NP * P * ddPii) / P ^ 3
    let dψi := dPi / (2 * ψ)
    let dψ0 := dP0 / (2 * ψ)
    let dψ1 := dP1 / (2 * ψ)
    let dψ2 := dP2 / (2 * ψ)
    let ddψii := ddPii / (2 * ψ) - dPi * dPi / (4 * ψ ^ 3)
    let ddψ00 := ddP00 / (2 * ψ) - dP0 * dP0 / (4 * ψ ^ 3)
    let ddψ11 := ddP11 / (2 * ψ) - dP1 * dP1 / (4 * ψ ^ 3)
    let ddψ22 := ddP22 / (2 * ψ) - dP2 * dP2 / (4 * ψ ^ 3);
    (-ddNii / N + 2 * (dNi * dψi + dNi * dψi) / (N * ψ) - 2 * ddψii / ψ + 6 * dψi * dψi / ψ ^ 2) -
      (2 * (dN0 * dψ0 + dN1 * dψ1 + dN2 * dψ2) / (N * ψ) +
        2 * (ddψ00 + ddψ11 + ddψ22) / ψ + 2 * (dψ0 ^ 2 + dψ1 ^ 2 + dψ2 ^ 2) / ψ ^ 2) =
      -(NP * P * (ddP00 + ddP11 + ddP22) + 2 * NP * dPi ^ 2 - NP * (dP0 ^ 2 + dP1 ^ 2 + dP2 ^ 2) +
        P ^ 2 * ddNPii - 4 * P * dNPi * dPi + P * (dNP0 * dP0 + dNP1 * dP1 + dNP2 * dP2)) / (NP * P ^ 2) := by
  have hN : NP / P ≠ 0 := div_ne_zero hNP hP
  field_simp [hψ, hP, hNP, hN]
  have hψ4 : ψ ^ 4 = P ^ 2 := by calc ψ ^ 4 = (ψ ^ 2) ^ 2 := by ring
    _ = P ^ 2 := by rw [hψ2]
  rw [hψ4, hψ2]
  ring

private lemma poly_Rij_P (P NP ψ dPi dPj dNPi dNPj ddPij ddNPij : ℝ)
    (hψ : ψ ≠ 0) (hP : P ≠ 0) (hNP : NP ≠ 0) (hψ2 : ψ ^ 2 = P) :
    let N := NP / P
    let dNi := (dNPi * P - NP * dPi) / P ^ 2
    let dNj := (dNPj * P - NP * dPj) / P ^ 2
    let ddNij := (ddNPij * P ^ 2 - (dNPi * dPj + dNPj * dPi) * P + 2 * NP * dPi * dPj - NP * P * ddPij) / P ^ 3
    let dψi := dPi / (2 * ψ)
    let dψj := dPj / (2 * ψ)
    let ddψij := ddPij / (2 * ψ) - dPi * dPj / (4 * ψ ^ 3);
    -ddNij / N + 2 * (dNi * dψj + dNj * dψi) / (N * ψ) - 2 * ddψij / ψ + 6 * dψi * dψj / ψ ^ 2 =
      -(2 * NP * dPi * dPj + P ^ 2 * ddNPij - 2 * P * dNPi * dPj - 2 * P * dNPj * dPi) / (NP * P ^ 2) := by
  have hN : NP / P ≠ 0 := div_ne_zero hNP hP
  field_simp [hψ, hP, hNP, hN]
  have hψ4 : ψ ^ 4 = P ^ 2 := by calc ψ ^ 4 = (ψ ^ 2) ^ 2 := by ring
    _ = P ^ 2 := by rw [hψ2]
  rw [hψ4, hψ2]
  ring

private lemma poly_diff_diag_prop (u0 lam P NP du0 du1 du2 dui dduii : ℝ)
    (hP : P ≠ 0) (hNP : NP ≠ 0)
    (hP_def : P = (1 + u0) ^ 2 - (lam * u0) ^ 2)
    (hNP_def : NP = 1 - u0 ^ 2 + (lam * u0) ^ 2) :
    let dPi := 2 * (1 + (1 - lam ^ 2) * u0) * dui
    let dP0 := 2 * (1 + (1 - lam ^ 2) * u0) * du0
    let dP1 := 2 * (1 + (1 - lam ^ 2) * u0) * du1
    let dP2 := 2 * (1 + (1 - lam ^ 2) * u0) * du2
    let dNPi := -2 * (1 - lam ^ 2) * u0 * dui
    let dNP0 := -2 * (1 - lam ^ 2) * u0 * du0
    let dNP1 := -2 * (1 - lam ^ 2) * u0 * du1
    let dNP2 := -2 * (1 - lam ^ 2) * u0 * du2
    let sumddP := 2 * (1 - lam ^ 2) * (du0 ^ 2 + du1 ^ 2 + du2 ^ 2)
    let ddNPii := -2 * (1 - lam ^ 2) * (dui ^ 2 + u0 * dduii)
    let dAti := 2 * lam * NP * dui / P ^ 2
    let dAt0 := 2 * lam * NP * du0 / P ^ 2
    let dAt1 := 2 * lam * NP * du1 / P ^ 2
    let dAt2 := 2 * lam * NP * du2 / P ^ 2;
    -(NP * P * sumddP + 2 * NP * dPi ^ 2 - NP * (dP0 ^ 2 + dP1 ^ 2 + dP2 ^ 2) +
        P ^ 2 * ddNPii - 4 * P * dNPi * dPi + P * (dNP0 * dP0 + dNP1 * dP1 + dNP2 * dP2)) / (NP * P ^ 2) -
      (-2 * dAti * dAti + (dAt0 ^ 2 + dAt1 ^ 2 + dAt2 ^ 2)) / (NP / P) ^ 2 =
      (2 * (1 - lam ^ 2) / NP) *
        (u0 * dduii - 3 * dui * dui + (du0 ^ 2 + du1 ^ 2 + du2 ^ 2)) := by
  have hN : NP / P ≠ 0 := div_ne_zero hNP hP
  field_simp [hP, hNP, hN]
  rw [hP_def, hNP_def]
  ring

private lemma poly_diff_off_prop (u0 lam P NP dui duj dduij : ℝ)
    (hP : P ≠ 0) (hNP : NP ≠ 0)
    (hP_def : P = (1 + u0) ^ 2 - (lam * u0) ^ 2)
    (hNP_def : NP = 1 - u0 ^ 2 + (lam * u0) ^ 2) :
    let dPi := 2 * (1 + (1 - lam ^ 2) * u0) * dui
    let dPj := 2 * (1 + (1 - lam ^ 2) * u0) * duj
    let dNPi := -2 * (1 - lam ^ 2) * u0 * dui
    let dNPj := -2 * (1 - lam ^ 2) * u0 * duj
    let ddNPij := -2 * (1 - lam ^ 2) * (dui * duj + u0 * dduij)
    let dAti := 2 * lam * NP * dui / P ^ 2
    let dAtj := 2 * lam * NP * duj / P ^ 2;
    -(2 * NP * dPi * dPj + P ^ 2 * ddNPij - 2 * P * dNPi * dPj - 2 * P * dNPj * dPi) / (NP * P ^ 2) -
      (-2 * dAti * dAtj) / (NP / P) ^ 2 =
      (2 * (1 - lam ^ 2) / NP) * (u0 * dduij - 3 * dui * duj) := by
  have hN : NP / P ≠ 0 := div_ne_zero hNP hP
  field_simp [hP, hNP, hN]
  rw [hP_def, hNP_def]
  ring

private lemma scalarCurv4_CF_of_prop (hp : HarmonicPair u du ddu τ dτ ddτ W)
    (lam : ℝ)
    (hτ : ∀ y ∈ W, τ y = lam * u y)
    (hdτ : ∀ y ∈ W, ∀ a : Fin 3, dτ y a = lam * du y a)
    (_hddτ : ∀ y ∈ W, ∀ a b : Fin 3, ddτ y a b = lam * ddu y a b)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    scalarCurv4 (gCF u τ) (gCFInv u τ) X = 0 := by
  set x := space4 X
  obtain ⟨hR00, -, -, hRij⟩ := ricci4_CF hp hx
  have hP := P_fn_ne hp hx
  have hNP := NP_fn_ne hp hx
  have hψ := psiCF_ne hp hx
  have hψ2 := psiCF_sq hp hx
  have hsc : scalarCurv4 (gCF u τ) (gCFInv u τ) X =
      -(ricci4 (gCF u τ) (gCFInv u τ) X 0 0 / NCF u τ x ^ 2) +
        (ricci4 (gCF u τ) (gCFInv u τ) X (Fin.succ 0) (Fin.succ 0) +
          ricci4 (gCF u τ) (gCFInv u τ) X (Fin.succ 1) (Fin.succ 1) +
          ricci4 (gCF u τ) (gCFInv u τ) X (Fin.succ 2) (Fin.succ 2)) /
          psiCF u τ x ^ 4 := by
    unfold scalarCurv4
    simp only [sum4, gCFInv_zero_zero, gCFInv_zero_succ, gCFInv_succ_zero, gCFInv_succ_succ,
      zero_mul, ite_mul, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fin.sum_univ_three]
    ring
  have hRed := poly_scalarCurv_P (P_fn u τ x) (NP_fn u τ x) (psiCF u τ x)
    (dP_fn u du τ dτ x 0) (dP_fn u du τ dτ x 1) (dP_fn u du τ dτ x 2)
    (dNP_fn u du τ dτ x 0) (dNP_fn u du τ dτ x 1) (dNP_fn u du τ dτ x 2)
    (ddP_fn u du ddu τ dτ ddτ x 0 0) (ddP_fn u du ddu τ dτ ddτ x 1 1) (ddP_fn u du ddu τ dτ ddτ x 2 2)
    (ddNP_fn u du ddu τ dτ ddτ x 0 0) (ddNP_fn u du ddu τ dτ ddτ x 1 1) (ddNP_fn u du ddu τ dτ ddτ x 2 2)
    hψ hP hNP hψ2
  dsimp only at hRed
  rw [hsc, hR00, hRij 0 0, hRij 1 1, hRij 2 2]
  simp only [ite_true]
  have hL :
      -(NCF u τ x / psiCF u τ x ^ 5 *
            (psiCF u τ x * (ddNCF_fn u du ddu τ dτ ddτ x 0 0 +
                ddNCF_fn u du ddu τ dτ ddτ x 1 1 + ddNCF_fn u du ddu τ dτ ddτ x 2 2) +
              2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
                dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
                dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2)) / NCF u τ x ^ 2) +
        ((-ddNCF_fn u du ddu τ dτ ddτ x 0 0 / NCF u τ x +
              2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
                dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0) / (NCF u τ x * psiCF u τ x) -
              2 * ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 / psiCF u τ x +
              6 * dpsiCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 / psiCF u τ x ^ 2 -
            (2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
                dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
                dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2) / (NCF u τ x * psiCF u τ x) +
              2 * (ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 + ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 +
                ddpsiCF_fn u du ddu τ dτ ddτ x 2 2) / psiCF u τ x +
              2 * (dpsiCF_fn u du τ dτ x 0 ^ 2 + dpsiCF_fn u du τ dτ x 1 ^ 2 +
                dpsiCF_fn u du τ dτ x 2 ^ 2) / psiCF u τ x ^ 2)) +
          (-ddNCF_fn u du ddu τ dτ ddτ x 1 1 / NCF u τ x +
              2 * (dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
                dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1) / (NCF u τ x * psiCF u τ x) -
              2 * ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 / psiCF u τ x +
              6 * dpsiCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 / psiCF u τ x ^ 2 -
            (2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
                dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
                dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2) / (NCF u τ x * psiCF u τ x) +
              2 * (ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 + ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 +
                ddpsiCF_fn u du ddu τ dτ ddτ x 2 2) / psiCF u τ x +
              2 * (dpsiCF_fn u du τ dτ x 0 ^ 2 + dpsiCF_fn u du τ dτ x 1 ^ 2 +
                dpsiCF_fn u du τ dτ x 2 ^ 2) / psiCF u τ x ^ 2)) +
          (-ddNCF_fn u du ddu τ dτ ddτ x 2 2 / NCF u τ x +
              2 * (dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2 +
                dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2) / (NCF u τ x * psiCF u τ x) -
              2 * ddpsiCF_fn u du ddu τ dτ ddτ x 2 2 / psiCF u τ x +
              6 * dpsiCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2 / psiCF u τ x ^ 2 -
            (2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
                dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
                dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2) / (NCF u τ x * psiCF u τ x) +
              2 * (ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 + ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 +
                ddpsiCF_fn u du ddu τ dτ ddτ x 2 2) / psiCF u τ x +
              2 * (dpsiCF_fn u du τ dτ x 0 ^ 2 + dpsiCF_fn u du τ dτ x 1 ^ 2 +
                dpsiCF_fn u du τ dτ x 2 ^ 2) / psiCF u τ x ^ 2))) /
          psiCF u τ x ^ 4 =
      -2 * (NP_fn u τ x * (ddP_fn u du ddu τ dτ ddτ x 0 0 + ddP_fn u du ddu τ dτ ddτ x 1 1 +
            ddP_fn u du ddu τ dτ ddτ x 2 2) +
          P_fn u τ x * (ddNP_fn u du ddu τ dτ ddτ x 0 0 + ddNP_fn u du ddu τ dτ ddτ x 1 1 +
            ddNP_fn u du ddu τ dτ ddτ x 2 2) -
          dNP_fn u du τ dτ x 0 * dP_fn u du τ dτ x 0 - dNP_fn u du τ dτ x 1 * dP_fn u du τ dτ x 1 -
          dNP_fn u du τ dτ x 2 * dP_fn u du τ dτ x 2) / (NP_fn u τ x * P_fn u τ x ^ 3) := by
    unfold NCF ddNCF_fn dNCF_fn dpsiCF_fn ddpsiCF_fn; exact hRed
  rw [hL]
  have hNum : NP_fn u τ x * (ddP_fn u du ddu τ dτ ddτ x 0 0 + ddP_fn u du ddu τ dτ ddτ x 1 1 +
          ddP_fn u du ddu τ dτ ddτ x 2 2) +
        P_fn u τ x * (ddNP_fn u du ddu τ dτ ddτ x 0 0 + ddNP_fn u du ddu τ dτ ddτ x 1 1 +
          ddNP_fn u du ddu τ dτ ddτ x 2 2) -
        dNP_fn u du τ dτ x 0 * dP_fn u du τ dτ x 0 - dNP_fn u du τ dτ x 1 * dP_fn u du τ dτ x 1 -
        dNP_fn u du τ dτ x 2 * dP_fn u du τ dτ x 2 = 0 := by
    have hu_harm := hp.harmU x hx
    have ht_harm := hp.harmτ x hx
    have hτx := hτ x hx
    have hdτ0 := hdτ x hx 0; have hdτ1 := hdτ x hx 1; have hdτ2 := hdτ x hx 2
    have hddPsum : ddP_fn u du ddu τ dτ ddτ x 0 0 + ddP_fn u du ddu τ dτ ddτ x 1 1 +
        ddP_fn u du ddu τ dτ ddτ x 2 2 =
        2 * (1 - lam ^ 2) * (du x 0 ^ 2 + du x 1 ^ 2 + du x 2 ^ 2) := by
      unfold ddP_fn
      rw [hdτ0, hdτ1, hdτ2]
      linear_combination 2 * (1 + u x) * hu_harm - 2 * τ x * ht_harm
    have hddNPsum : ddNP_fn u du ddu τ dτ ddτ x 0 0 + ddNP_fn u du ddu τ dτ ddτ x 1 1 +
        ddNP_fn u du ddu τ dτ ddτ x 2 2 =
        -2 * (1 - lam ^ 2) * (du x 0 ^ 2 + du x 1 ^ 2 + du x 2 ^ 2) := by
      unfold ddNP_fn
      rw [hdτ0, hdτ1, hdτ2]
      linear_combination -2 * u x * hu_harm + 2 * τ x * ht_harm
    rw [hddPsum, hddNPsum]
    unfold NP_fn P_fn dP_fn dNP_fn
    rw [hτx, hdτ0, hdτ1, hdτ2]
    ring
  rw [hNum, mul_zero, zero_div]

private lemma einstein4_ij_sub_maxwell_prop (hp : HarmonicPair u du ddu τ dτ ddτ W)
    (lam : ℝ)
    (hτ : ∀ y ∈ W, τ y = lam * u y)
    (hdτ : ∀ y ∈ W, ∀ a : Fin 3, dτ y a = lam * du y a)
    (hddτ : ∀ y ∈ W, ∀ a b : Fin 3, ddτ y a b = lam * ddu y a b)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) (i j : Fin 3) :
    let x := space4 X
    einstein4 (gCF u τ) (gCFInv u τ) X i.succ j.succ -
        8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X i.succ j.succ =
      (2 * (1 - lam ^ 2) / (1 - (1 - lam ^ 2) * u x ^ 2)) *
        (u x * ddu x i j - 3 * du x i * du x j +
          (if i = j then du x 0 ^ 2 + du x 1 ^ 2 + du x 2 ^ 2 else 0)) := by
  dsimp only
  set x := space4 X
  have hR4 := scalarCurv4_CF_of_prop hp lam hτ hdτ hddτ hx
  have hEij : einstein4 (gCF u τ) (gCFInv u τ) X i.succ j.succ =
      ricci4 (gCF u τ) (gCFInv u τ) X i.succ j.succ := by
    unfold einstein4; rw [hR4]; ring
  rw [hEij, (ricci4_CF hp hx).2.2.2 i j, (maxwellStress4_CF hp hx).2.2 i j]
  have hP := P_fn_ne hp hx
  have hNP := NP_fn_ne hp hx
  have hψ := psiCF_ne hp hx
  have hψ2 := psiCF_sq hp hx
  have hτx := hτ x hx
  have hP' : (1 + u x) ^ 2 - (lam * u x) ^ 2 ≠ 0 := by
    simpa [P_fn, hτx] using hP
  have hNP' : 1 - (1 - lam ^ 2) * u x ^ 2 ≠ 0 := by
    have heq : 1 - (1 - lam ^ 2) * u x ^ 2 = NP_fn u τ x := by unfold NP_fn; rw [hτx]; ring
    rwa [heq]
  have hdP_val : ∀ k : Fin 3, dP_fn u du τ dτ x k = 2 * (1 + (1 - lam ^ 2) * u x) * du x k := by
    intro k; unfold dP_fn; rw [hτx, hdτ x hx k]; ring
  have hdNP_val : ∀ k : Fin 3, dNP_fn u du τ dτ x k = -2 * (1 - lam ^ 2) * u x * du x k := by
    intro k; unfold dNP_fn; rw [hτx, hdτ x hx k]; ring
  have hdAt_val : ∀ k : Fin 3,
      dAtCF_fn u du τ dτ x k = 2 * lam * (1 - u x ^ 2 + (lam * u x) ^ 2) * du x k /
        ((1 + u x) ^ 2 - (lam * u x) ^ 2) ^ 2 := by
    intro k; unfold dAtCF_fn dP_fn P_fn; rw [hτx, hdτ x hx k]; ring
  have hP_val : P_fn u τ x = (1 + u x) ^ 2 - (lam * u x) ^ 2 := by unfold P_fn; rw [hτx]
  have hNP_val : NP_fn u τ x = 1 - u x ^ 2 + (lam * u x) ^ 2 := by unfold NP_fn; rw [hτx]
  have hN_val : NCF u τ x = (1 - u x ^ 2 + (lam * u x) ^ 2) / ((1 + u x) ^ 2 - (lam * u x) ^ 2) := by
    unfold NCF; rw [hNP_val, hP_val]
  by_cases hij : i = j
  · subst hij
    have hR := poly_Rii_P (P_fn u τ x) (NP_fn u τ x) (psiCF u τ x)
      (dP_fn u du τ dτ x i) (dP_fn u du τ dτ x 0) (dP_fn u du τ dτ x 1) (dP_fn u du τ dτ x 2)
      (dNP_fn u du τ dτ x i) (dNP_fn u du τ dτ x 0) (dNP_fn u du τ dτ x 1) (dNP_fn u du τ dτ x 2)
      (ddP_fn u du ddu τ dτ ddτ x i i) (ddP_fn u du ddu τ dτ ddτ x 0 0)
      (ddP_fn u du ddu τ dτ ddτ x 1 1) (ddP_fn u du ddu τ dτ ddτ x 2 2)
      (ddNP_fn u du ddu τ dτ ddτ x i i) hψ hP hNP hψ2
    dsimp only at hR
    simp only [ite_true] at hR ⊢
    change _ - (-2 * dAtCF_fn u du τ dτ x i * dAtCF_fn u du τ dτ x i + _) / NCF u τ x ^ 2 = _
    have hddPsum : ddP_fn u du ddu τ dτ ddτ x 0 0 + ddP_fn u du ddu τ dτ ddτ x 1 1 +
        ddP_fn u du ddu τ dτ ddτ x 2 2 =
        2 * (1 - lam ^ 2) * (du x 0 ^ 2 + du x 1 ^ 2 + du x 2 ^ 2) := by
      have hu_harm := hp.harmU x hx
      have ht_harm := hp.harmτ x hx
      unfold ddP_fn
      rw [hdτ x hx 0, hdτ x hx 1, hdτ x hx 2]
      linear_combination 2 * (1 + u x) * hu_harm - 2 * τ x * ht_harm
    have hddNPii : ddNP_fn u du ddu τ dτ ddτ x i i =
        -2 * (1 - lam ^ 2) * (du x i ^ 2 + u x * ddu x i i) := by
      unfold ddNP_fn; rw [hτx, hdτ x hx i, hddτ x hx i i]; ring
    have hLHS :
        (-ddNCF_fn u du ddu τ dτ ddτ x i i / NCF u τ x +
            2 * (dNCF_fn u du τ dτ x i * dpsiCF_fn u du τ dτ x i +
              dNCF_fn u du τ dτ x i * dpsiCF_fn u du τ dτ x i) / (NCF u τ x * psiCF u τ x) -
            2 * ddpsiCF_fn u du ddu τ dτ ddτ x i i / psiCF u τ x +
            6 * dpsiCF_fn u du τ dτ x i * dpsiCF_fn u du τ dτ x i / psiCF u τ x ^ 2) -
          (2 * (dNCF_fn u du τ dτ x 0 * dpsiCF_fn u du τ dτ x 0 +
              dNCF_fn u du τ dτ x 1 * dpsiCF_fn u du τ dτ x 1 +
              dNCF_fn u du τ dτ x 2 * dpsiCF_fn u du τ dτ x 2) / (NCF u τ x * psiCF u τ x) +
            2 * (ddpsiCF_fn u du ddu τ dτ ddτ x 0 0 + ddpsiCF_fn u du ddu τ dτ ddτ x 1 1 +
              ddpsiCF_fn u du ddu τ dτ ddτ x 2 2) / psiCF u τ x +
            2 * (dpsiCF_fn u du τ dτ x 0 ^ 2 + dpsiCF_fn u du τ dτ x 1 ^ 2 +
              dpsiCF_fn u du τ dτ x 2 ^ 2) / psiCF u τ x ^ 2) =
          -(NP_fn u τ x * P_fn u τ x * (ddP_fn u du ddu τ dτ ddτ x 0 0 +
              ddP_fn u du ddu τ dτ ddτ x 1 1 + ddP_fn u du ddu τ dτ ddτ x 2 2) +
            2 * NP_fn u τ x * dP_fn u du τ dτ x i ^ 2 -
            NP_fn u τ x * (dP_fn u du τ dτ x 0 ^ 2 + dP_fn u du τ dτ x 1 ^ 2 +
              dP_fn u du τ dτ x 2 ^ 2) +
            P_fn u τ x ^ 2 * ddNP_fn u du ddu τ dτ ddτ x i i -
            4 * P_fn u τ x * dNP_fn u du τ dτ x i * dP_fn u du τ dτ x i +
            P_fn u τ x * (dNP_fn u du τ dτ x 0 * dP_fn u du τ dτ x 0 +
              dNP_fn u du τ dτ x 1 * dP_fn u du τ dτ x 1 +
              dNP_fn u du τ dτ x 2 * dP_fn u du τ dτ x 2)) / (NP_fn u τ x * P_fn u τ x ^ 2) := by
      unfold NCF ddNCF_fn dNCF_fn dpsiCF_fn ddpsiCF_fn; exact hR
    rw [hLHS, hddPsum, hddNPii, hdP_val i, hdP_val 0, hdP_val 1, hdP_val 2,
      hdNP_val i, hdNP_val 0, hdNP_val 1, hdNP_val 2,
      hdAt_val i, hdAt_val 0, hdAt_val 1, hdAt_val 2, hP_val, hNP_val, hN_val]
    have hNP_eq : 1 - (1 - lam ^ 2) * u x ^ 2 = 1 - u x ^ 2 + (lam * u x) ^ 2 := by ring
    have hNP'' : 1 - u x ^ 2 + (lam * u x) ^ 2 ≠ 0 := by rwa [← hNP_eq]
    rw [hNP_eq]
    exact poly_diff_diag_prop (u x) lam ((1 + u x) ^ 2 - (lam * u x) ^ 2)
      (1 - u x ^ 2 + (lam * u x) ^ 2) (du x 0) (du x 1) (du x 2) (du x i) (ddu x i i)
      hP' hNP'' rfl rfl
  · have hR := poly_Rij_P (P_fn u τ x) (NP_fn u τ x) (psiCF u τ x)
      (dP_fn u du τ dτ x i) (dP_fn u du τ dτ x j)
      (dNP_fn u du τ dτ x i) (dNP_fn u du τ dτ x j)
      (ddP_fn u du ddu τ dτ ddτ x i j) (ddNP_fn u du ddu τ dτ ddτ x i j) hψ hP hNP hψ2
    dsimp only at hR
    simp only [hij, ite_false] at hR ⊢
    have hddNPij : ddNP_fn u du ddu τ dτ ddτ x i j =
        -2 * (1 - lam ^ 2) * (du x i * du x j + u x * ddu x i j) := by
      unfold ddNP_fn; rw [hτx, hdτ x hx i, hdτ x hx j, hddτ x hx i j]; ring
    have hLHS :
        (-ddNCF_fn u du ddu τ dτ ddτ x i j / NCF u τ x +
            2 * (dNCF_fn u du τ dτ x i * dpsiCF_fn u du τ dτ x j +
              dNCF_fn u du τ dτ x j * dpsiCF_fn u du τ dτ x i) / (NCF u τ x * psiCF u τ x) -
            2 * ddpsiCF_fn u du ddu τ dτ ddτ x i j / psiCF u τ x +
            6 * dpsiCF_fn u du τ dτ x i * dpsiCF_fn u du τ dτ x j / psiCF u τ x ^ 2) =
          -(2 * NP_fn u τ x * dP_fn u du τ dτ x i * dP_fn u du τ dτ x j +
            P_fn u τ x ^ 2 * ddNP_fn u du ddu τ dτ ddτ x i j -
            2 * P_fn u τ x * dNP_fn u du τ dτ x i * dP_fn u du τ dτ x j -
            2 * P_fn u τ x * dNP_fn u du τ dτ x j * dP_fn u du τ dτ x i) /
            (NP_fn u τ x * P_fn u τ x ^ 2) := by
      unfold NCF ddNCF_fn dNCF_fn dpsiCF_fn ddpsiCF_fn; exact hR
    rw [sub_zero, hLHS, hddNPij, hdP_val i, hdP_val j, hdNP_val i, hdNP_val j,
      hdAt_val i, hdAt_val j, hP_val, hNP_val, hN_val]
    have hNP_eq : 1 - (1 - lam ^ 2) * u x ^ 2 = 1 - u x ^ 2 + (lam * u x) ^ 2 := by ring
    have hNP'' : 1 - u x ^ 2 + (lam * u x) ^ 2 ≠ 0 := by rwa [← hNP_eq]
    rw [hNP_eq]
    simpa [hij, add_zero] using
      poly_diff_off_prop (u x) lam ((1 + u x) ^ 2 - (lam * u x) ^ 2)
        (1 - u x ^ 2 + (lam * u x) ^ 2) (du x i) (du x j) (ddu x i j) hP' hNP'' rfl rfl

/-- **Proportional-charge theorem (`HL-37.2`):** when `τ = λ u` on `W`, `R⁽⁴⁾ = 0`,
`G₀₀ = 8π T^{EM}₀₀`, `G₀ᵢ = Gᵢ₀ = 8π T^{EM}₀ᵢ = 0`, `∇_μ F^{μν} = 0`, and spatial
residual scales with `(1 - λ²)`. -/
theorem proportional_charged_field (hp : HarmonicPair u du ddu τ dτ ddτ W) (lam : ℝ)
    (hτ : ∀ y ∈ W, τ y = lam * u y)
    (hdτ : ∀ y ∈ W, ∀ a : Fin 3, dτ y a = lam * du y a)
    (hddτ : ∀ y ∈ W, ∀ a b : Fin 3, ddτ y a b = lam * ddu y a b)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    let x := space4 X
    gCF u τ X * gCFInv u τ X = 1 ∧
    scalarCurv4 (gCF u τ) (gCFInv u τ) X = 0 ∧
    einstein4 (gCF u τ) (gCFInv u τ) X 0 0 =
      8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X 0 0 ∧
    (∀ j : Fin 3,
      einstein4 (gCF u τ) (gCFInv u τ) X 0 j.succ = 0 ∧
      8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X 0 j.succ = 0 ∧
      einstein4 (gCF u τ) (gCFInv u τ) X j.succ 0 = 0 ∧
      8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X j.succ 0 = 0) ∧
    (∀ i j : Fin 3,
      einstein4 (gCF u τ) (gCFInv u τ) X i.succ j.succ -
          8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X i.succ j.succ =
        (2 * (1 - lam ^ 2) / (1 - (1 - lam ^ 2) * u x ^ 2)) *
          (u x * ddu x i j - 3 * du x i * du x j +
            (if i = j then du x 0 ^ 2 + du x 1 ^ 2 + du x 2 ^ 2 else 0))) ∧
    (∀ ν : Fin 4,
      maxwellWeightedDiv4 (fun Y => NCF u τ (space4 Y) * P_fn u τ (space4 Y) ^ 3)
        (gCFInv u τ) (ACF u τ) X ν = 0 ∧
      maxwellDiv4 (gCF u τ) (gCFInv u τ) (ACF u τ) X ν = 0) := by
  have hw : ∀ y ∈ W, ∀ a : Fin 3, wVec u du τ dτ y a = 0 := by
    intro y hy a
    unfold wVec
    rw [hτ y hy, hdτ y hy a]
    ring
  refine ⟨gCF_mul_inv hp hx, scalarCurv4_CF_of_prop hp lam hτ hdτ hddτ hx, ?_, ?_, ?_, ?_⟩
  · have h0 := einstein4_00_sub_maxwell_CF hp hx
    dsimp only at h0
    have hsum : (∑ a : Fin 3, wVec u du τ dτ (space4 X) a *
        (2 * NP_fn u τ (space4 X) * dτ (space4 X) a -
          (NP_fn u τ (space4 X) + 2 * u (space4 X) + 2) *
            wVec u du τ dτ (space4 X) a)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hw (space4 X) hx a, zero_mul]
    rw [hsum, mul_zero] at h0
    exact sub_eq_zero.mp h0
  · intro j
    obtain ⟨hE1, hE2⟩ := einstein4_0i_CF hp hx j
    obtain ⟨hT1, hT2⟩ := (maxwellStress4_CF hp hx).2.1 j
    exact ⟨hE1, hT1, hE2, hT2⟩
  · exact einstein4_ij_sub_maxwell_prop hp lam hτ hdτ hddτ hx
  · exact fun ν => maxwellDiv4_CF_of_w_zero hp hw hx ν

/-- **Majumdar-Papapetrou theorem (`HL-37.2`):** for any harmonic `u` and `τ = s • u` (`s = 1` or
`s = -1`), ALL 16 Einstein-Maxwell equations `G_{μν} = 8π T^{EM}_{μν}` and all 4 Maxwell
equations `∇_μ F^{μν} = 0` hold identically on `W`. -/
theorem majumdar_papapetrou (hp : HarmonicPair u du ddu τ dτ ddτ W) (s : ℝ)
    (hs : s = 1 ∨ s = -1)
    (hτ : ∀ y ∈ W, τ y = s * u y)
    (hdτ : ∀ y ∈ W, ∀ a : Fin 3, dτ y a = s * du y a)
    (hddτ : ∀ y ∈ W, ∀ a b : Fin 3, ddτ y a b = s * ddu y a b)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W) :
    gCF u τ X * gCFInv u τ X = 1 ∧
    scalarCurv4 (gCF u τ) (gCFInv u τ) X = 0 ∧
    (∀ μ ν : Fin 4,
      einstein4 (gCF u τ) (gCFInv u τ) X μ ν =
        8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X μ ν) ∧
    (∀ ν : Fin 4, maxwellDiv4 (gCF u τ) (gCFInv u τ) (ACF u τ) X ν = 0) := by
  obtain ⟨hg, hR4, h00, h0i, hij, hmax⟩ := proportional_charged_field hp s hτ hdτ hddτ hx
  have hs2 : 1 - s ^ 2 = 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨hg, hR4, fun μ ν => ?_, fun ν => (hmax ν).2⟩
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact h00
  · rw [(h0i j).1, (h0i j).2.1]
  · rw [(h0i i).2.2.1, (h0i i).2.2.2]
  · have hd := hij i j
    rw [hs2, mul_zero, zero_div, zero_mul] at hd
    exact sub_eq_zero.mp hd

/-! ## §4 Two-body harmonic specialization -/

private lemma hasDerivAt_r3_shift_loc {y c : Fin 3 → ℝ} (hyc : y ≠ c) (k : Fin 3) :
    HasDerivAt (fun s => r3 (update3 y k s - c)) ((y k - c k) / r3 (y - c)) (y k) := by
  have hfun : (fun s => r3 (update3 y k s - c)) = fun s => r3 (update3 (y - c) k (s - c k)) := by
    ext s; congr 1; ext i; by_cases hi : i = k <;> simp [update3, hi]
  rw [hfun]
  have h1 := hasDerivAt_r3 (sub_ne_zero.mpr hyc) k
  have h2 : HasDerivAt (fun s : ℝ => s - c k) 1 (y k) := (hasDerivAt_id (y k)).sub_const (c k)
  refine (h1.comp (y k) h2).congr_deriv ?_
  change ((y - c) k / r3 (y - c)) * 1 = (y k - c k) / r3 (y - c)
  simp [Pi.sub_apply]

private lemma hasDerivAt_u1_loc {M : ℝ} {c y : Fin 3 → ℝ} (hyc : y ≠ c) (k : Fin 3) :
    HasDerivAt (fun s => M / r3 (update3 y k s - c)) (du1 M c y k) (y k) := by
  have hrpos : 0 < r3 (y - c) := r3_shift_pos hyc
  have hdiv := (hasDerivAt_const (y k) M).fun_div (hasDerivAt_r3_shift_loc hyc k)
    (by simpa [update3_eq_self] using hrpos.ne')
  refine hdiv.congr_deriv ?_
  simp only [update3_eq_self, du1]
  field_simp [hrpos.ne']
  ring

private lemma hasDerivAt_du1_loc {M : ℝ} {c y : Fin 3 → ℝ} (hyc : y ≠ c) (k l : Fin 3) :
    HasDerivAt (fun s => du1 M c (update3 y k s) l) (ddu1 M c y k l) (y k) := by
  have hrpos : 0 < r3 (y - c) := r3_shift_pos hyc
  have hr3_der : HasDerivAt (fun s => r3 (update3 y k s - c) ^ 3)
      (3 * r3 (y - c) ^ 2 * ((y k - c k) / r3 (y - c))) (y k) := by
    have h := (hasDerivAt_r3_shift_loc hyc k).fun_pow 3
    refine h.congr_deriv ?_
    simp [update3_eq_self]
  have hnum : HasDerivAt (fun s => -(M * (update3 y k s l - c l)))
      (if l = k then -M else 0) (y k) := by
    by_cases hlk : l = k
    · subst hlk
      have h : (fun s => -(M * (update3 y l s l - c l))) = fun s => -(M * (s - c l)) := by
        ext s; simp
      rw [h]
      have hd := (((hasDerivAt_id (y l)).sub_const (c l)).const_mul M).fun_neg
      refine hd.congr_deriv ?_; simp only [ite_true]; ring
    · have h : (fun s => -(M * (update3 y k s l - c l))) = fun _ => -(M * (y l - c l)) := by
        ext s; simp [update3_of_ne y hlk]
      rw [h]
      simpa [hlk] using hasDerivAt_const (y k) (-(M * (y l - c l)))
  have hfun : (fun s => du1 M c (update3 y k s) l) =
      fun s => -(M * (update3 y k s l - c l)) / r3 (update3 y k s - c) ^ 3 := rfl
  rw [hfun]
  have hq := hnum.fun_div hr3_der
    (by simpa [update3_eq_self] using (pow_ne_zero 3 hrpos.ne'))
  refine hq.congr_deriv ?_
  unfold ddu1
  by_cases hkl : k = l
  · subst hkl; simp only [ite_true, update3_eq_self]; field_simp [hrpos.ne']; ring
  · have hlk : l ≠ k := Ne.symm hkl
    simp only [hkl, hlk, ite_false, update3_eq_self]; field_simp [hrpos.ne']; ring

/-- Two-body non-degenerate domain `y ≠ a ∧ y ≠ b ∧ ψ² > 0 ∧ N ψ² ≠ 0` for half-scaled potentials
`u = M₁/(2|x-a|) + M₂/(2|x-b|)` and `τ = Q₁/(2|x-a|) + Q₂/(2|x-b|)`. -/
def W2CF (M1 M2 Q1 Q2 : ℝ) (a b : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | y ≠ a ∧ y ≠ b ∧
    0 < (1 + U2 (M1 / 2) (M2 / 2) a b y) ^ 2 - U2 (Q1 / 2) (Q2 / 2) a b y ^ 2 ∧
    1 - U2 (M1 / 2) (M2 / 2) a b y ^ 2 + U2 (Q1 / 2) (Q2 / 2) a b y ^ 2 ≠ 0}

lemma isOpen_W2CF (M1 M2 Q1 Q2 : ℝ) (a b : Fin 3 → ℝ) : IsOpen (W2CF M1 M2 Q1 Q2 a b) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨hya, hyb, hP, hNP⟩
  have hcu := continuousAt_U2 (M1 := M1 / 2) (M2 := M2 / 2) hya hyb
  have hct := continuousAt_U2 (M1 := Q1 / 2) (M2 := Q2 / 2) hya hyb
  have hcP : ContinuousAt (fun z => (1 + U2 (M1 / 2) (M2 / 2) a b z) ^ 2 -
      U2 (Q1 / 2) (Q2 / 2) a b z ^ 2) y :=
    ((continuousAt_const.add hcu).pow 2).sub (hct.pow 2)
  have hcNP : ContinuousAt (fun z => 1 - U2 (M1 / 2) (M2 / 2) a b z ^ 2 +
      U2 (Q1 / 2) (Q2 / 2) a b z ^ 2) y :=
    (continuousAt_const.sub (hcu.pow 2)).add (hct.pow 2)
  filter_upwards [isOpen_ne.mem_nhds hya, isOpen_ne.mem_nhds hyb,
    hcP.preimage_mem_nhds (isOpen_Ioi.mem_nhds hP),
    hcNP.preimage_mem_nhds (isOpen_ne.mem_nhds hNP)] with z hza hzb hzP hzNP
  exact ⟨hza, hzb, hzP, hzNP⟩

lemma twoBodyHarmonicPair (M1 M2 Q1 Q2 : ℝ) (a b : Fin 3 → ℝ) :
    HarmonicPair (U2 (M1 / 2) (M2 / 2) a b) (dU2 (M1 / 2) (M2 / 2) a b)
      (ddU2 (M1 / 2) (M2 / 2) a b) (U2 (Q1 / 2) (Q2 / 2) a b)
      (dU2 (Q1 / 2) (Q2 / 2) a b) (ddU2 (Q1 / 2) (Q2 / 2) a b) (W2CF M1 M2 Q1 Q2 a b) where
  isOpen := isOpen_W2CF M1 M2 Q1 Q2 a b
  psiSq_pos := fun _ hy => hy.2.2.1
  NpsiSq_ne := fun _ hy => hy.2.2.2
  du1 := fun _ hy k => (hasDerivAt_u1_loc hy.1 k).fun_add (hasDerivAt_u1_loc hy.2.1 k)
  du2 := fun _ hy k l => (hasDerivAt_du1_loc hy.1 k l).fun_add (hasDerivAt_du1_loc hy.2.1 k l)
  dτ1 := fun _ hy k => (hasDerivAt_u1_loc hy.1 k).fun_add (hasDerivAt_u1_loc hy.2.1 k)
  dτ2 := fun _ hy k l => (hasDerivAt_du1_loc hy.1 k l).fun_add (hasDerivAt_du1_loc hy.2.1 k l)
  symU := fun _ _ i j => ddU2_symm (M1 / 2) (M2 / 2) a b _ i j
  symτ := fun _ _ i j => ddU2_symm (Q1 / 2) (Q2 / 2) a b _ i j
  harmU := fun _ hy => lapU_ddU2 (M1 / 2) (M2 / 2) a b hy.1 hy.2.1
  harmτ := fun _ hy => lapU_ddU2 (Q1 / 2) (Q2 / 2) a b hy.1 hy.2.1

private lemma twoBody_prop_hyp (M1 M2 s : ℝ) (a b : Fin 3 → ℝ) (y : Fin 3 → ℝ) :
    U2 (s * M1 / 2) (s * M2 / 2) a b y = s * U2 (M1 / 2) (M2 / 2) a b y ∧
    (∀ k : Fin 3, dU2 (s * M1 / 2) (s * M2 / 2) a b y k = s * dU2 (M1 / 2) (M2 / 2) a b y k) ∧
    (∀ k l : Fin 3, ddU2 (s * M1 / 2) (s * M2 / 2) a b y k l = s * ddU2 (M1 / 2) (M2 / 2) a b y k l) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold U2; ring
  · intro k; unfold dU2 du1; ring
  · intro k l; unfold ddU2 ddu1; by_cases hkl : k = l <;> simp [hkl] <;> ring

/-- **Two-body Majumdar-Papapetrou equilibrium (`HL-37.2`):** for `M₁, M₂ ≥ 0` and `Q₁ = s M₁,
Q₂ = s M₂` (`s = ±1`), ALL 16 Einstein-Maxwell equations and all 4 Maxwell equations hold everywhere
away from the point sources `a, b` (zero horizon!). -/
theorem two_body_majumdar_papapetrou {M1 M2 s : ℝ} {a b : Fin 3 → ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hs : s = 1 ∨ s = -1)
    {X : Fin 4 → ℝ} (hxa : space4 X ≠ a) (hxb : space4 X ≠ b) :
    let u := U2 (M1 / 2) (M2 / 2) a b
    let τ := U2 (s * M1 / 2) (s * M2 / 2) a b
    gCF u τ X * gCFInv u τ X = 1 ∧
    scalarCurv4 (gCF u τ) (gCFInv u τ) X = 0 ∧
    (∀ μ ν : Fin 4,
      einstein4 (gCF u τ) (gCFInv u τ) X μ ν =
        8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X μ ν) ∧
    (∀ ν : Fin 4, maxwellDiv4 (gCF u τ) (gCFInv u τ) (ACF u τ) X ν = 0) := by
  intro u τ
  have hu_nn : 0 ≤ u (space4 X) := by
    have ha : 0 < r3 (space4 X - a) := r3_shift_pos hxa
    have hb : 0 < r3 (space4 X - b) := r3_shift_pos hxb
    unfold u U2
    positivity
  have hP : 0 < (1 + u (space4 X)) ^ 2 - τ (space4 X) ^ 2 := by
    have ht : τ (space4 X) = s * u (space4 X) := (twoBody_prop_hyp M1 M2 s a b (space4 X)).1
    rw [ht]
    rcases hs with rfl | rfl <;> nlinarith
  have hNP : 1 - u (space4 X) ^ 2 + τ (space4 X) ^ 2 ≠ 0 := by
    have ht : τ (space4 X) = s * u (space4 X) := (twoBody_prop_hyp M1 M2 s a b (space4 X)).1
    rw [ht]
    rcases hs with rfl | rfl <;> nlinarith
  have hx : space4 X ∈ W2CF M1 M2 (s * M1) (s * M2) a b := ⟨hxa, hxb, hP, hNP⟩
  exact majumdar_papapetrou (twoBodyHarmonicPair M1 M2 (s * M1) (s * M2) a b) s hs
    (fun y _ => (twoBody_prop_hyp M1 M2 s a b y).1)
    (fun y _ => (twoBody_prop_hyp M1 M2 s a b y).2.1)
    (fun y _ => (twoBody_prop_hyp M1 M2 s a b y).2.2) hx

/-- **Two-body proportional-charge midpoint stress (`HL-37.2`):** when `Q₁ = λ M₁, Q₂ = λ M₂`
(`x = midpoint3 a b` with `a ≠ b`), Maxwell and `(0, 0), (0, i)` equations hold while the
spatial residual scales by `(1 - λ²)`. -/
theorem two_body_proportional_midpoint {M1 M2 lam : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    {X : Fin 4 → ℝ} (hx : space4 X ∈ W2CF M1 M2 (lam * M1) (lam * M2) a b)
    (hm : space4 X = midpoint3 a b) (i j : Fin 3) :
    let u := U2 (M1 / 2) (M2 / 2) a b
    let τ := U2 (lam * M1 / 2) (lam * M2 / 2) a b
    let d := r3 (b - a)
    einstein4 (gCF u τ) (gCFInv u τ) X i.succ j.succ -
        8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X i.succ j.succ =
      (1 - lam ^ 2) *
        (32 * M1 * M2 * (3 * (b i - a i) * (b j - a j) - (if i = j then d ^ 2 else 0)) /
          (d ^ 4 * (d ^ 2 - (1 - lam ^ 2) * (M1 + M2) ^ 2))) := by
  intro u τ d
  have hprop := (proportional_charged_field (twoBodyHarmonicPair M1 M2 (lam * M1) (lam * M2) a b)
    lam (fun y _ => (twoBody_prop_hyp M1 M2 lam a b y).1)
    (fun y _ => (twoBody_prop_hyp M1 M2 lam a b y).2.1)
    (fun y _ => (twoBody_prop_hyp M1 M2 lam a b y).2.2) hx).2.2.2.2.1 i j
  rw [hprop, hm]
  have hdpos : 0 < d := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : d ≠ 0 := hdpos.ne'
  have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 = d ^ 2 := by
    simpa [d, Pi.sub_apply] using (r3_sq (x := b - a)).symm
  have hum : u (midpoint3 a b) = (M1 + M2) / d := by
    have := U2_midpoint (M1 := M1 / 2) (M2 := M2 / 2) hab
    unfold u; rw [this]; ring
  have hDen1 : 1 - (1 - lam ^ 2) * u (midpoint3 a b) ^ 2 ≠ 0 := by
    have hNP := hx.2.2.2
    rw [hm] at hNP
    have ht : τ (midpoint3 a b) = lam * u (midpoint3 a b) :=
      (twoBody_prop_hyp M1 M2 lam a b (midpoint3 a b)).1
    have heq : 1 - (1 - lam ^ 2) * u (midpoint3 a b) ^ 2 =
        1 - u (midpoint3 a b) ^ 2 + τ (midpoint3 a b) ^ 2 := by rw [ht]; ring
    rw [heq]; exact hNP
  have hdr : r3 (b - a) ≠ 0 := hd
  have hEq : 1 - (1 - lam ^ 2) * ((M1 + M2) / d) ^ 2 =
      (d ^ 2 - (1 - lam ^ 2) * (M1 + M2) ^ 2) / d ^ 2 := by
    dsimp only [d]; field_simp [hdr]
  have hDen2 : d ^ 2 - (1 - lam ^ 2) * (M1 + M2) ^ 2 ≠ 0 := by
    rw [hum] at hDen1
    rw [hEq] at hDen1
    exact (div_ne_zero_iff.mp hDen1).1
  have hum' : U2 (M1 / 2) (M2 / 2) a b (midpoint3 a b) = (M1 + M2) / d := hum
  rw [hum', hEq]
  have hma : ∀ k' : Fin 3, midpoint3 a b k' - a k' = (b k' - a k') / 2 := fun k' => by
    simp [midpoint3]; ring
  have hmb : ∀ k' : Fin 3, midpoint3 a b k' - b k' = -((b k' - a k') / 2) := fun k' => by
    simp [midpoint3]; ring
  have hdum0 : dU2 (M1 / 2) (M2 / 2) a b (midpoint3 a b) 0 =
      2 * (M2 - M1) * (b 0 - a 0) / d ^ 3 := by
    unfold dU2 du1; rw [r3_midpoint_a, r3_midpoint_b, hma 0, hmb 0]; dsimp only [d]; field_simp [hdr]; ring
  have hdum1 : dU2 (M1 / 2) (M2 / 2) a b (midpoint3 a b) 1 =
      2 * (M2 - M1) * (b 1 - a 1) / d ^ 3 := by
    unfold dU2 du1; rw [r3_midpoint_a, r3_midpoint_b, hma 1, hmb 1]; dsimp only [d]; field_simp [hdr]; ring
  have hdum2 : dU2 (M1 / 2) (M2 / 2) a b (midpoint3 a b) 2 =
      2 * (M2 - M1) * (b 2 - a 2) / d ^ 3 := by
    unfold dU2 du1; rw [r3_midpoint_a, r3_midpoint_b, hma 2, hmb 2]; dsimp only [d]; field_simp [hdr]; ring
  have hdumi : dU2 (M1 / 2) (M2 / 2) a b (midpoint3 a b) i =
      2 * (M2 - M1) * (b i - a i) / d ^ 3 := by
    unfold dU2 du1; rw [r3_midpoint_a, r3_midpoint_b, hma i, hmb i]; dsimp only [d]; field_simp [hdr]; ring
  have hdumj : dU2 (M1 / 2) (M2 / 2) a b (midpoint3 a b) j =
      2 * (M2 - M1) * (b j - a j) / d ^ 3 := by
    unfold dU2 du1; rw [r3_midpoint_a, r3_midpoint_b, hma j, hmb j]; dsimp only [d]; field_simp [hdr]; ring
  have hddumij : ddU2 (M1 / 2) (M2 / 2) a b (midpoint3 a b) i j =
      4 * (M1 + M2) * (3 * (b i - a i) * (b j - a j) - (if i = j then d ^ 2 else 0)) / d ^ 5 := by
    unfold ddU2 ddu1
    rw [r3_midpoint_a, r3_midpoint_b, hma i, hmb i, hma j, hmb j]
    dsimp only [d]
    by_cases heq : i = j
    · subst heq; simp only [ite_true]; field_simp [hdr]; ring
    · simp only [heq, ite_false]; field_simp [hdr]; ring
  rw [hdum0, hdum1, hdum2, hdumi, hdumj, hddumij]
  by_cases heq : i = j
  · subst heq
    simp only [ite_true]
    dsimp only [d] at hDen2 ⊢
    field_simp [hdr, hDen2]
    rw [show (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 = r3 (b - a) ^ 2 from hsq]
    ring
  · simp only [heq, ite_false]
    dsimp only [d] at hDen2 ⊢
    field_simp [hdr, hDen2]
    ring

/-- **Unequal charge-to-mass ratio (`HL-37.2`):** at the midpoint `m = (a + b) / 2`,
`w_k(m) = 4 (Q₁ M₂ - Q₂ M₁) (b_k - a_k) / d⁴` (nonzero whenever `Q₁ M₂ ≠ Q₂ M₁` and `a ≠ b`),
and in the opposite-charge sub-horizon slice (`M₁ = M₂ = M > 0`, `Q₁ = Q ≠ 0`, `Q₂ = -Q`, `2M < d`),
`G₀₀(m) - 8π T^{EM}₀₀(m) < 0` strictly. -/
theorem two_body_unequal_ratio_midpoint {M1 M2 Q1 Q2 : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (k : Fin 3) :
    let u := U2 (M1 / 2) (M2 / 2) a b
    let τ := U2 (Q1 / 2) (Q2 / 2) a b
    let du := dU2 (M1 / 2) (M2 / 2) a b
    let dτ := dU2 (Q1 / 2) (Q2 / 2) a b
    let d := r3 (b - a)
    wVec u du τ dτ (midpoint3 a b) k =
      4 * (Q1 * M2 - Q2 * M1) * (b k - a k) / d ^ 4 := by
  intro u τ du dτ d
  have hd : d ≠ 0 := (r3_pos (sub_ne_zero.mpr hab.symm)).ne'
  have hma : midpoint3 a b k - a k = (b k - a k) / 2 := by simp [midpoint3]; ring
  have hmb : midpoint3 a b k - b k = -((b k - a k) / 2) := by simp [midpoint3]; ring
  unfold wVec u τ du dτ U2 dU2 du1
  rw [r3_midpoint_a, r3_midpoint_b, hma, hmb]
  dsimp only [d]
  field_simp [hd]
  ring

theorem two_body_opposite_charge_violates_00 {M Q : ℝ} {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (hM : 0 < M) (hQ : Q ≠ 0) (hsub : 2 * M < r3 (b - a))
    {X : Fin 4 → ℝ} (hm : space4 X = midpoint3 a b) :
    let u := U2 (M / 2) (M / 2) a b
    let τ := U2 (Q / 2) (-Q / 2) a b
    einstein4 (gCF u τ) (gCFInv u τ) X 0 0 -
        8 * π * maxwellStress4 (gCF u τ) (gCFInv u τ) (ACF u τ) X 0 0 < 0 := by
  intro u τ
  set d := r3 (b - a)
  have hdpos : 0 < d := r3_pos (sub_ne_zero.mpr hab.symm)
  have hd : d ≠ 0 := hdpos.ne'
  have hum : u (midpoint3 a b) = 2 * M / d := by
    have := U2_midpoint (M1 := M / 2) (M2 := M / 2) hab
    unfold u; rw [this]; ring
  have hτm : τ (midpoint3 a b) = 0 := by
    have := U2_midpoint (M1 := Q / 2) (M2 := -Q / 2) hab
    unfold τ; rw [this]; ring
  have hNP_pos : 0 < 1 - u (midpoint3 a b) ^ 2 + τ (midpoint3 a b) ^ 2 := by
    rw [hum, hτm]
    have hlt1 : 2 * M / d < 1 := (div_lt_one hdpos).2 hsub
    have hgt0 : 0 < 2 * M / d := div_pos (by positivity) hdpos
    nlinarith
  have hP_pos : 0 < (1 + u (midpoint3 a b)) ^ 2 - τ (midpoint3 a b) ^ 2 := by
    rw [hum, hτm]
    have hgt0 : 0 < 2 * M / d := div_pos (by positivity) hdpos
    nlinarith
  have hx : space4 X ∈ W2CF M M Q (-Q) a b := by
    rw [hm]
    refine ⟨midpoint3_ne_a hab, midpoint3_ne_b hab, hP_pos, hNP_pos.ne'⟩
  have hres := einstein4_00_sub_maxwell_CF (twoBodyHarmonicPair M M Q (-Q) a b) hx
  dsimp only at hres
  have hτ_eq : U2 (Q / 2) ((-Q) / 2) a b = τ := by
    ext z; unfold τ U2; rw [show (-Q) / 2 = -Q / 2 by ring]
  have hdτ_eq : dU2 (Q / 2) ((-Q) / 2) a b = dU2 (Q / 2) (-Q / 2) a b := by
    ext z k; unfold dU2 du1; rw [show (-Q) / 2 = -Q / 2 by ring]
  rw [hτ_eq, hdτ_eq, hm] at hres
  have hma : ∀ a' : Fin 3, midpoint3 a b a' - a a' = (b a' - a a') / 2 := fun a' => by
    simp [midpoint3]; ring
  have hmb : ∀ a' : Fin 3, midpoint3 a b a' - b a' = -((b a' - a a') / 2) := fun a' => by
    simp [midpoint3]; ring
  have hdum : ∀ a' : Fin 3, dU2 (M / 2) (M / 2) a b (midpoint3 a b) a' = 0 := by
    intro a'; unfold dU2 du1; rw [r3_midpoint_a, r3_midpoint_b, hma a', hmb a']
    field_simp [hd]; ring
  have hdτm : ∀ a' : Fin 3, dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) a' =
      -4 * Q * (b a' - a a') / d ^ 3 := by
    intro a'; unfold dU2 du1; rw [r3_midpoint_a, r3_midpoint_b, hma a', hmb a']
    dsimp only [d]; field_simp [hd]; ring
  have hterm : ∀ a' : Fin 3,
      wVec u (dU2 (M / 2) (M / 2) a b) τ (dU2 (Q / 2) (-Q / 2) a b) (midpoint3 a b) a' *
        (2 * NP_fn u τ (midpoint3 a b) * dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) a' -
          (NP_fn u τ (midpoint3 a b) + 2 * u (midpoint3 a b) + 2) *
            wVec u (dU2 (M / 2) (M / 2) a b) τ (dU2 (Q / 2) (-Q / 2) a b) (midpoint3 a b) a') =
      -(u (midpoint3 a b) * (2 - u (midpoint3 a b)) * (1 + u (midpoint3 a b)) ^ 2 *
        dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) a' ^ 2) := by
    intro a'
    unfold wVec NP_fn
    dsimp only [u] at hτm ⊢
    rw [hτm, hdum a']
    ring
  rw [hres]
  rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  have hgrad_pos : 0 < dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 0 ^ 2 +
      dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 1 ^ 2 +
      dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 2 ^ 2 := by
    rw [hdτm 0, hdτm 1, hdτm 2]
    have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2 = d ^ 2 := by
      simpa [d, Pi.sub_apply] using (r3_sq (x := b - a)).symm
    have hcalc : (-4 * Q * (b 0 - a 0) / d ^ 3) ^ 2 + (-4 * Q * (b 1 - a 1) / d ^ 3) ^ 2 +
        (-4 * Q * (b 2 - a 2) / d ^ 3) ^ 2 = 16 * Q ^ 2 / d ^ 4 := by
      calc (-4 * Q * (b 0 - a 0) / d ^ 3) ^ 2 + (-4 * Q * (b 1 - a 1) / d ^ 3) ^ 2 +
          (-4 * Q * (b 2 - a 2) / d ^ 3) ^ 2
          = 16 * Q ^ 2 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 + (b 2 - a 2) ^ 2) / d ^ 6 := by ring
        _ = 16 * Q ^ 2 * d ^ 2 / d ^ 6 := by rw [hsq]
        _ = 16 * Q ^ 2 / d ^ 4 := by field_simp [hd]
    rw [hcalc]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hQ)) (pow_pos hdpos 4)
  have hu_pos : 0 < u (midpoint3 a b) := by rw [hum]; exact div_pos (by positivity) hdpos
  have h2mu : 0 < 2 - u (midpoint3 a b) := by
    rw [hum]; have : 2 * M / d < 1 := (div_lt_one hdpos).2 hsub; linarith
  have hP5 : 0 < P_fn u τ (midpoint3 a b) ^ 5 := pow_pos hP_pos 5
  have hfac_pos : 0 < 4 / P_fn u τ (midpoint3 a b) ^ 5 := div_pos (by norm_num) hP5
  have hneg_sum : -(u (midpoint3 a b) * (2 - u (midpoint3 a b)) * (1 + u (midpoint3 a b)) ^ 2 *
        dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 0 ^ 2) +
      -(u (midpoint3 a b) * (2 - u (midpoint3 a b)) * (1 + u (midpoint3 a b)) ^ 2 *
        dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 1 ^ 2) +
      -(u (midpoint3 a b) * (2 - u (midpoint3 a b)) * (1 + u (midpoint3 a b)) ^ 2 *
        dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 2 ^ 2) < 0 := by
    have hpos : 0 < u (midpoint3 a b) * (2 - u (midpoint3 a b)) * (1 + u (midpoint3 a b)) ^ 2 *
        (dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 0 ^ 2 +
         dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 1 ^ 2 +
         dU2 (Q / 2) (-Q / 2) a b (midpoint3 a b) 2 ^ 2) := by positivity
    linarith
  exact mul_neg_of_pos_of_neg hfac_pos hneg_sum

end GeneralCF

#print axioms einstein4_00_sub_maxwell_CF
#print axioms weightedFlux_CF
#print axioms maxwellDiv4_CF_of_w_zero
#print axioms proportional_charged_field
#print axioms majumdar_papapetrou
#print axioms two_body_majumdar_papapetrou
#print axioms two_body_proportional_midpoint
#print axioms two_body_unequal_ratio_midpoint
#print axioms two_body_opposite_charge_violates_00

end Mixed.Gravity.TwoBodyChargedAtRest
