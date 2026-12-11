import Mathlib
import Physics.SpaceTime.KinematicsOnTheWalk
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.HeisenbergOnTheWalk

/-!
# State-Independent Heisenberg Number for Clock and Shift

**Records:** CRY-811
**Shows:**
- **Why the un-normalized product `(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²) ≥ c(n) > 0` fails on eigenstates (`naive_product_zero_at_eigenstate_1d`, `naive_product_zero_at_eigenstate_4d`):** For every `n ≥ 1`, the localized state `δ₀ = Pi.single 0 1` on `ZMod n → ℂ` (and on `RT.Place n → ℂ`) is a unit eigenstate of `clockZ n` (`clockOp.
- **Trigonometric Massar–Spindel and additive constants (`msConst`, `sumConst`):** For `n ≥ 2`:
- `msConst n := if n ≤ 3 then 1 else Real.tan (Real.pi / n) ^ 2 > 0` (note `Real.tan (π / 2) = 0` in Mathlib and `tan²(π/3) = 3` exceeds the true 3-state minimum `≈ 1.3078`, while `1` holds sharply at `n = 2, 4` and holds at `n = 3`).
- `sumConst n := if n ≤ 4 then 1 else 2 * Real.tan (Real.pi / n) / (1 + Real.tan (Real.pi / n)) > 0` (equals `2 √(msConst n) / (1 + √(msConst n))` for all `n ≥ 2`, and equals `1` sharply at `n = 2, 3, 4`).
- **General unitary Weyl Massar–Spindel theorem (`massar_spindel_unitary`, `massar_spindel_ratio_unitary`, `additive_uncertainty_unitary`):** On any finite `L²` space `ι → ℂ` and for any unitary pair `Z, S` with `S ∘ₗ Z = wN n • (Z ∘ₗ S)` (`n ≥ 2`) and any unit vector `ψ`:
**Does not show:**
- Any strictly positive lower bound on `(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²)` without `|⟨Z⟩|² |⟨S⟩|²` (false, refuted by `δ₀`).
- The exact discrete-spectrum minima for `n = 3` (`417 - 240√3 ≈ 1.3078` for `Δ_Z² Δ_S²`) or `n ≥ 5` (which are slightly larger than `tan²(π/n)` and `2 tan(π/n)/(1 + tan(π/n))`, converging asymptotically to `π²/n²` and `2π/n` respectively).
- `hn : 2 ≤ n` (together with `[NeZero n]`): nontrivial ring size (`n = 1` is treated in the counterexample clause).
- `hψ : norm Sq ψ = 1` (and `∑ x, ‖ψ x‖² = 1`): unit state vector.
**Rests on:** BornRule
-/

namespace Physics.SpaceTime.HeisenbergNumber

open Complex Real Finset
open Physics.SpaceTime.KinematicsOnTheWalk
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.SpaceTime.HeisenbergOnTheWalk

set_option linter.unusedSectionVars false

/-! ### 1. Massar–Spindel and additive constants across all `n ≥ 2` -/

section Constants

/-- Massar–Spindel lower bound constant for `(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²) ≥ msConst n * |⟨Z⟩|² |⟨S⟩|²`.
For `n = 2, 3` the constant is `1` (avoiding `Real.tan (π/2) = 0` and `tan²(π/3) = 3 > 1.3078`);
for `n ≥ 4` it is `Real.tan (π / n) ^ 2`. -/
noncomputable def msConst (n : ℕ) : ℝ :=
  if n ≤ 3 then 1 else Real.tan (Real.pi / n) ^ 2

/-- Additive circular-variance lower bound constant for `(1 - |⟨Z⟩|²) + (1 - |⟨S⟩|²) ≥ sumConst n`.
For `n = 2, 3, 4` it is `1` (sharp); for `n ≥ 4` it equals
`2 * Real.tan (π / n) / (1 + Real.tan (π / n))`. -/
noncomputable def sumConst (n : ℕ) : ℝ :=
  if n ≤ 4 then 1 else 2 * Real.tan (Real.pi / n) / (1 + Real.tan (Real.pi / n))

lemma wN_eq_half_sq (n : ℕ) [NeZero n] :
    wN n = ((Real.cos (Real.pi / n) : ℂ) + (Real.sin (Real.pi / n) : ℂ) * Complex.I) ^ 2 := by
  have hroot := (weyl_root n).1
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hexp : ((Real.cos (Real.pi / n) : ℂ) + (Real.sin (Real.pi / n) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hroot, hexp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma star_wN_eq_half_sq (n : ℕ) [NeZero n] :
    star (wN n) =
      ((Real.cos (Real.pi / n) : ℂ) - (Real.sin (Real.pi / n) : ℂ) * Complex.I) ^ 2 := by
  rw [wN_eq_half_sq n, star_def, map_pow, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring

lemma cos_pi_div_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ Real.cos (Real.pi / n) := by
  apply Real.cos_nonneg_of_mem_Icc
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < n)]
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'

lemma sin_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_pos Real.pi_pos hn0
  · have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_lt_self Real.pi_pos hn1

lemma cos_pi_div_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) := by
  apply Real.cos_pos_of_mem_Ioo
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  constructor
  · have hpos : 0 < Real.pi / n := div_pos hpi (by linarith)
    linarith
  · calc
      Real.pi / n ≤ Real.pi / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) hn'
      _ < Real.pi / 2 := by linarith

lemma sin_le_cos_pi_div {n : ℕ} (hn : 4 ≤ n) :
    Real.sin (Real.pi / n) ≤ Real.cos (Real.pi / n) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have h0 : 0 ≤ Real.pi / n := (div_pos hpi (by linarith)).le
  have hle4 : Real.pi / n ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) hn'
  have hle : Real.pi / n ≤ Real.pi / 2 - Real.pi / n := by linarith
  have hpi_le : Real.pi / 2 - Real.pi / n ≤ Real.pi := by linarith
  rw [← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h0 hpi_le hle

lemma cos_le_sin_pi_div_of_le_three {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    Real.cos (Real.pi / n) ≤ Real.sin (Real.pi / n) := by
  interval_cases n
  · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  · push_cast
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

lemma tan_pi_div_pos {n : ℕ} (hn : 4 ≤ n) : 0 < Real.tan (Real.pi / n) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pi_div_pos (by omega)) (cos_pi_div_pos_of_three_le (by omega))

lemma tan_pi_div_le_one {n : ℕ} (hn : 4 ≤ n) : Real.tan (Real.pi / n) ≤ 1 := by
  rw [Real.tan_eq_sin_div_cos]
  exact (div_le_one (cos_pi_div_pos_of_three_le (by omega))).mpr (sin_le_cos_pi_div hn)

lemma msConst_pos {n : ℕ} (_hn : 2 ≤ n) : 0 < msConst n := by
  unfold msConst
  split_ifs with h
  · norm_num
  · have h4 : 4 ≤ n := by omega
    exact sq_pos_of_pos (tan_pi_div_pos h4)

lemma msConst_le_one {n : ℕ} (_hn : 2 ≤ n) : msConst n ≤ 1 := by
  unfold msConst
  split_ifs with h
  · norm_num
  · have h4 : 4 ≤ n := by omega
    have ht0 := (tan_pi_div_pos h4).le
    have ht1 := tan_pi_div_le_one h4
    nlinarith

lemma sumConst_pos {n : ℕ} (_hn : 2 ≤ n) : 0 < sumConst n := by
  unfold sumConst
  split_ifs with h
  · norm_num
  · have ht := tan_pi_div_pos (by omega : 4 ≤ n)
    positivity

lemma sumConst_le_one {n : ℕ} (_hn : 2 ≤ n) : sumConst n ≤ 1 := by
  unfold sumConst
  split_ifs with h
  · norm_num
  · have h4 : 4 ≤ n := by omega
    have ht0 := (tan_pi_div_pos h4).le
    have ht1 := tan_pi_div_le_one h4
    rw [div_le_one (by linarith)]
    linarith

lemma sumConst_eq_msConst {n : ℕ} (hn : 2 ≤ n) :
    sumConst n = 2 * Real.sqrt (msConst n) / (1 + Real.sqrt (msConst n)) := by
  unfold sumConst msConst
  by_cases h3 : n ≤ 3
  · have h4 : n ≤ 4 := by omega
    simp only [h3, h4, ↓reduceIte, Real.sqrt_one]
    norm_num
  · by_cases h4 : n = 4
    · subst h4
      have htan : Real.tan (Real.pi / 4) = 1 := Real.tan_pi_div_four
      simp only [show ¬(4 ≤ 3) by omega, show (4 : ℕ) ≤ 4 by omega, ↓reduceIte]
      norm_num [htan]
    · have hnot3 : ¬(n ≤ 3) := by omega
      have hnot4 : ¬(n ≤ 4) := by omega
      simp only [hnot3, hnot4, ↓reduceIte]
      have ht := (tan_pi_div_pos (by omega : 4 ≤ n)).le
      rw [Real.sqrt_sq ht]

end Constants

/-! ### 2. General unitary Weyl Massar–Spindel inequality on `ι → ℂ` -/

section UnitaryWeyl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma unitary_normSq {U Ud : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hUd : ∀ u v : ι → ℂ, ip (U u) v = ip u (Ud v))
    (hUU : ∀ u : ι → ℂ, Ud (U u) = u) (u : ι → ℂ) :
    normSq (U u) = normSq u := by
  have h1 : (normSq (U u) : ℂ) = (normSq u : ℂ) := by
    rw [← ip_self_eq_normSq, hUd, hUU, ip_self_eq_normSq]
  exact_mod_cast h1

lemma unitary_exp_normSq_le_one {U Ud : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hUd : ∀ u v : ι → ℂ, ip (U u) v = ip u (Ud v))
    (hUU : ∀ u : ι → ℂ, Ud (U u) = u)
    {ψ : ι → ℂ} (hψ : normSq ψ = 1) :
    ‖ip ψ (U ψ)‖ ^ 2 ≤ 1 := by
  have hcs := cauchy_schwarz_ip ψ (U ψ)
  rw [unitary_normSq hUd hUU, hψ, mul_one] at hcs
  exact hcs

lemma unitary_exp_sub_normSq {U Ud : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hUd : ∀ u v : ι → ℂ, ip (U u) v = ip u (Ud v))
    (hUU : ∀ u : ι → ℂ, Ud (U u) = u)
    {ψ : ι → ℂ} (hψ : normSq ψ = 1) :
    normSq (U ψ - ip ψ (U ψ) • ψ) = 1 - ‖ip ψ (U ψ)‖ ^ 2 := by
  set z : ℂ := ip ψ (U ψ)
  have hUψ : ip (U ψ) (U ψ) = 1 := by
    rw [ip_self_eq_normSq, unitary_normSq hUd hUU, hψ]
    norm_num
  have hψU : ip (U ψ) ψ = star z := by
    rw [← ip_conj_symm]
  have h1 : ip (U ψ - z • ψ) (U ψ - z • ψ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_right,
      ip_smul_left, ip_smul_right, hUψ, hψU, ip_self_eq_normSq, hψ]
    have hz : star z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [star_def, Complex.conj_mul']
    rw [hz]
    push_cast
    ring
  have h2 := congrArg Complex.re h1
  rw [ip_self_eq_normSq, Complex.ofReal_re] at h2
  exact h2

private lemma unitary_cos_hermitian {U Ud : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hUd : ∀ u v : ι → ℂ, ip (U u) v = ip u (Ud v)) :
    IsHermitianOp ((1 / 2 : ℂ) • (U + Ud)) := by
  have hUd' : ∀ u v : ι → ℂ, ip (Ud u) v = ip u (U v) := fun u v => by
    rw [← ip_conj_symm, ← hUd, ip_conj_symm]
  intro u v
  simp only [LinearMap.smul_apply, LinearMap.add_apply]
  rw [ip_smul_left, ip_smul_right, ip_add_left, ip_add_right, hUd, hUd']
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  ring

private lemma unitary_sin_hermitian {U Ud : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hUd : ∀ u v : ι → ℂ, ip (U u) v = ip u (Ud v)) :
    IsHermitianOp ((-Complex.I / 2) • (U - Ud)) := by
  have hUd' : ∀ u v : ι → ℂ, ip (Ud u) v = ip u (U v) := fun u v => by
    rw [← ip_conj_symm, ← hUd, ip_conj_symm]
  intro u v
  simp only [LinearMap.smul_apply, LinearMap.sub_apply]
  rw [ip_smul_left, ip_smul_right, ip_sub_left, ip_sub_right, hUd, hUd']
  have hI : star (-Complex.I / 2) = Complex.I / 2 := by
    simp
  rw [hI]
  ring

lemma unitary_cos_sq_add_sin_sq {U Ud : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hU1 : ∀ u, U (Ud u) = u) (hU2 : ∀ u, Ud (U u) = u) (u : ι → ℂ) :
    ((1 / 2 : ℂ) • (U + Ud)) (((1 / 2 : ℂ) • (U + Ud)) u) +
      ((-Complex.I / 2) • (U - Ud)) (((-Complex.I / 2) • (U - Ud)) u) = u := by
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    map_smul, map_add, map_sub, hU1, hU2]
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For any unitary `U` on `ι → ℂ`, the sum of variances of its cosine part `(U + U†)/2` and
sine part `(U - U†)/(2i)` equals the circular variance `1 - |⟨ψ, U ψ⟩|²`. -/
theorem unitary_circular_variance_eq {U Ud : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hUd : ∀ u v : ι → ℂ, ip (U u) v = ip u (Ud v))
    (hU1 : ∀ u, U (Ud u) = u) (hU2 : ∀ u, Ud (U u) = u)
    {ψ : ι → ℂ} (hψ : normSq ψ = 1) :
    variance ((1 / 2 : ℂ) • (U + Ud)) ψ + variance ((-Complex.I / 2) • (U - Ud)) ψ =
      1 - ‖ip ψ (U ψ)‖ ^ 2 := by
  set C := ((1 / 2 : ℂ) • (U + Ud))
  set Y := ((-Complex.I / 2) • (U - Ud))
  have hUd' : ip ψ (Ud ψ) = star (ip ψ (U ψ)) := by
    rw [← hUd, ← ip_conj_symm]
  have hC_exp : expVal C ψ = (ip ψ (U ψ)).re := by
    unfold expVal
    simp only [C, LinearMap.smul_apply, LinearMap.add_apply, ip_smul_right, ip_add_right, hUd']
    rw [star_def, Complex.add_conj]
    simp
  have hY_exp : expVal Y ψ = (ip ψ (U ψ)).im := by
    unfold expVal
    simp only [Y, LinearMap.smul_apply, LinearMap.sub_apply, ip_smul_right, ip_sub_right, hUd']
    rw [star_def, Complex.sub_conj]
    have hcalc : (-Complex.I / 2) * (2 * ((ip ψ (U ψ)).im : ℂ) * Complex.I) =
        ((ip ψ (U ψ)).im : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    push_cast
    rw [show (-Complex.I / 2) * (2 * ((ip ψ (U ψ)).im : ℂ) * Complex.I) = ((ip ψ (U ψ)).im : ℂ) from hcalc]
    simp
  have hsum_sq : ip ψ (C (C ψ)) + ip ψ (Y (Y ψ)) = 1 := by
    rw [← ip_add_right, unitary_cos_sq_add_sin_sq hU1 hU2, ip_self_eq_normSq, hψ]
    simp
  have hre : (ip ψ (C (C ψ))).re + (ip ψ (Y (Y ψ))).re = 1 := by
    have := congrArg Complex.re hsum_sq
    simpa using this
  have hnorm : ‖ip ψ (U ψ)‖ ^ 2 = (ip ψ (U ψ)).re ^ 2 + (ip ψ (U ψ)).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  unfold variance
  rw [hC_exp, hY_exp, hnorm]
  linarith

private lemma weyl_adj_SZd (Z Zd S _Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hZ1 : ∀ u, Z (Zd u) = u) (hZ2 : ∀ u, Zd (Z u) = u)
    (w : ℂ) (hw : star w * w = 1)
    (hWeyl : S ∘ₗ Z = w • (Z ∘ₗ S)) :
    S ∘ₗ Zd = star w • (Zd ∘ₗ S) := by
  apply LinearMap.ext
  intro f
  funext x
  have h := congrFun (congrArg (fun M => Zd (M (Zd f))) hWeyl) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    hZ1, map_smul, hZ2] at h
  calc
    (S ∘ₗ Zd) f x = (star w * w) * S (Zd f) x := by rw [hw, one_mul]; rfl
    _ = star w * (w * S (Zd f) x) := by ring
    _ = (star w • (Zd ∘ₗ S)) f x := by rw [← h]; rfl

private lemma weyl_adj_SdZ (Z _Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (w : ℂ) (hw : star w * w = 1)
    (hWeyl : S ∘ₗ Z = w • (Z ∘ₗ S)) :
    Sd ∘ₗ Z = star w • (Z ∘ₗ Sd) := by
  apply LinearMap.ext
  intro f
  funext x
  have h := congrFun (congrArg (fun M => Sd (M (Sd f))) hWeyl) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    hS2, map_smul, hS1] at h
  calc
    (Sd ∘ₗ Z) f x = (star w * w) * Sd (Z f) x := by rw [hw, one_mul]; rfl
    _ = star w * (w * Sd (Z f) x) := by ring
    _ = (star w • (Z ∘ₗ Sd)) f x := by rw [← h]; rfl

private lemma weyl_adj_SdZd (_Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (w : ℂ) (hw : w * star w = 1)
    (hSZd : S ∘ₗ Zd = star w • (Zd ∘ₗ S)) :
    Sd ∘ₗ Zd = w • (Zd ∘ₗ Sd) := by
  apply LinearMap.ext
  intro f
  funext x
  have h := congrFun (congrArg (fun M => Sd (M (Sd f))) hSZd) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    hS2, map_smul, hS1] at h
  calc
    (Sd ∘ₗ Zd) f x = (w * star w) * Sd (Zd f) x := by rw [hw, one_mul]; rfl
    _ = w * (star w * Sd (Zd f) x) := by ring
    _ = (w • (Zd ∘ₗ Sd)) f x := by rw [← h]; rfl

/-- Key Weyl commutator–anticommutator identity: for unitaries `Z, S` with `S Z = w Z S`
(`w = wN n`), the Hermitian quadrature parts `C = (Z + Z†)/2`, `Y = (Z - Z†)/(2i)`,
`Σ = (S + S†)/2`, `P = (S - S†)/(2i)` satisfy
`cos(π/n) • [Y, P] = (i sin(π/n)) • (Σ ∘ C + C ∘ Σ)`. -/
lemma weyl_quadrature_comm_anticomm (n : ℕ) [NeZero n]
    (Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hZ1 : ∀ u, Z (Zd u) = u) (hZ2 : ∀ u, Zd (Z u) = u)
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (hWeyl : S ∘ₗ Z = wN n • (Z ∘ₗ S)) :
    let C : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (1 / 2 : ℂ) • (Z + Zd)
    let Y : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (-Complex.I / 2) • (Z - Zd)
    let Sig : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (1 / 2 : ℂ) • (S + Sd)
    let P : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (-Complex.I / 2) • (S - Sd)
    (Real.cos (Real.pi / n) : ℂ) • Physics.SpaceTime.HeisenbergOnTheWalk.commutator Y P =
      (Complex.I * (Real.sin (Real.pi / n) : ℂ)) • (Sig ∘ₗ C + C ∘ₗ Sig) := by
  intro C Y Sig P
  have hw1 : star (wN n) * wN n = 1 := stdAddChar_conj_mul n 1
  have hw2 : wN n * star (wN n) = 1 := stdAddChar_mul_conj n 1
  have hSZd := weyl_adj_SZd Z Zd S Sd hZ1 hZ2 (wN n) hw1 hWeyl
  have hSdZ := weyl_adj_SdZ Z Zd S Sd hS1 hS2 (wN n) hw1 hWeyl
  have hSdZd := weyl_adj_SdZd Z Zd S Sd hS1 hS2 (wN n) hw2 hSZd
  set c : ℂ := (Real.cos (Real.pi / n) : ℂ)
  set s : ℂ := (Real.sin (Real.pi / n) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s]
    norm_cast
    exact Real.cos_sq_add_sin_sq (Real.pi / n)
  have hw_eq : wN n = (c + s * Complex.I) ^ 2 := wN_eq_half_sq n
  have hsw_eq : star (wN n) = (c - s * Complex.I) ^ 2 := star_wN_eq_half_sq n
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1mw : 1 - wN n = 2 * s ^ 2 - 2 * c * s * Complex.I := by
    rw [hw_eq]
    linear_combination -hcs - s ^ 2 * hI2
  have h1pw : 1 + wN n = 2 * c ^ 2 + 2 * c * s * Complex.I := by
    rw [hw_eq]
    linear_combination -hcs + s ^ 2 * hI2
  have h1msw : 1 - star (wN n) = 2 * s ^ 2 + 2 * c * s * Complex.I := by
    rw [hsw_eq]
    linear_combination -hcs - s ^ 2 * hI2
  have h1psw : 1 + star (wN n) = 2 * c ^ 2 - 2 * c * s * Complex.I := by
    rw [hsw_eq]
    linear_combination -hcs + s ^ 2 * hI2
  have hcoeff1 : c * (-Complex.I / 2) * (-Complex.I / 2) * (1 - wN n) =
      Complex.I * s * (1 / 2) * (1 / 2) * (1 + wN n) := by
    rw [h1mw, h1pw]
    linear_combination -(1 / 2 * Complex.I * c ^ 2 * s) * hI2
  have hcoeff2 : -(c * (-Complex.I / 2) * (-Complex.I / 2) * (1 - star (wN n))) =
      Complex.I * s * (1 / 2) * (1 / 2) * (1 + star (wN n)) := by
    rw [h1msw, h1psw]
    linear_combination -(1 / 2 * Complex.I * c ^ 2 * s) * hI2
  apply LinearMap.ext
  intro f
  funext x
  have e1 := congrFun (congrArg (fun M => M f) hWeyl) x
  have e2 := congrFun (congrArg (fun M => M f) hSZd) x
  have e3 := congrFun (congrArg (fun M => M f) hSdZ) x
  have e4 := congrFun (congrArg (fun M => M f) hSdZd) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  simp only [Physics.SpaceTime.HeisenbergOnTheWalk.commutator, C, Y, Sig, P, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, map_smul, map_add, map_sub]
  rw [e1, e2, e3, e4]
  calc
    _ = (c * (-Complex.I / 2) * (-Complex.I / 2) * (1 - wN n)) * Z (S f) x
          + (-(c * (-Complex.I / 2) * (-Complex.I / 2) * (1 - star (wN n)))) * Zd (S f) x
          + (-(c * (-Complex.I / 2) * (-Complex.I / 2) * (1 - star (wN n)))) * Z (Sd f) x
          + (c * (-Complex.I / 2) * (-Complex.I / 2) * (1 - wN n)) * Zd (Sd f) x := by ring
    _ = (Complex.I * s * (1 / 2) * (1 / 2) * (1 + wN n)) * Z (S f) x
          + (Complex.I * s * (1 / 2) * (1 / 2) * (1 + star (wN n))) * Zd (S f) x
          + (Complex.I * s * (1 / 2) * (1 / 2) * (1 + star (wN n))) * Z (Sd f) x
          + (Complex.I * s * (1 / 2) * (1 / 2) * (1 + wN n)) * Zd (Sd f) x := by
      rw [hcoeff1, hcoeff2]
    _ = _ := by ring

private noncomputable def phaseAlign (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma phaseAlign_mul_conj (z : ℂ) : star (phaseAlign z) * phaseAlign z = 1 := by
  unfold phaseAlign
  split_ifs with hz
  · norm_num
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [star_div₀, star_star, star_def, Complex.conj_ofReal]
    have hmul : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.conj_mul']
    field_simp [hnz]
    rw [mul_comm z, hmul]

private lemma phaseAlign_conj_mul (z : ℂ) : phaseAlign z * star (phaseAlign z) = 1 := by
  rw [mul_comm, phaseAlign_mul_conj]

private lemma phaseAlign_mul_self (z : ℂ) : phaseAlign z * z = (‖z‖ : ℂ) := by
  unfold phaseAlign
  split_ifs with hz
  · simp [hz]
  · have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_def, Complex.conj_mul']
      push_cast
      rfl
    field_simp [hnz]
    rw [hmul]
    push_cast
    ring

private lemma massar_spindel_aligned (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hZd : ∀ u v : ι → ℂ, ip (Z u) v = ip u (Zd v))
    (hSd : ∀ u v : ι → ℂ, ip (S u) v = ip u (Sd v))
    (hZ1 : ∀ u, Z (Zd u) = u) (hZ2 : ∀ u, Zd (Z u) = u)
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (hWeyl : S ∘ₗ Z = wN n • (Z ∘ₗ S))
    (ψ : ι → ℂ) (hψ : normSq ψ = 1)
    {rZ rS : ℝ} (hrZ0 : 0 ≤ rZ) (hrS0 : 0 ≤ rS)
    (hEZ : ip ψ (Z ψ) = (rZ : ℂ)) (hES : ip ψ (S ψ) = (rS : ℂ)) :
    msConst n * rZ ^ 2 * rS ^ 2 ≤ (1 - rZ ^ 2) * (1 - rS ^ 2) := by
  set C : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (1 / 2 : ℂ) • (Z + Zd)
  set Y : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (-Complex.I / 2) • (Z - Zd)
  set Sig : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (1 / 2 : ℂ) • (S + Sd)
  set P : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (-Complex.I / 2) • (S - Sd)
  have hC : IsHermitianOp C := unitary_cos_hermitian hZd
  have hY : IsHermitianOp Y := unitary_sin_hermitian hZd
  have hSig : IsHermitianOp Sig := unitary_cos_hermitian hSd
  have hP : IsHermitianOp P := unitary_sin_hermitian hSd
  have hZd_exp : ip ψ (Zd ψ) = (rZ : ℂ) := by
    rw [← hZd, ← ip_conj_symm, hEZ, star_def, Complex.conj_ofReal]
  have hSd_exp : ip ψ (Sd ψ) = (rS : ℂ) := by
    rw [← hSd, ← ip_conj_symm, hES, star_def, Complex.conj_ofReal]
  have hC_exp_c : ip ψ (C ψ) = (rZ : ℂ) := by
    simp only [C, LinearMap.smul_apply, LinearMap.add_apply, ip_smul_right, ip_add_right,
      hEZ, hZd_exp]
    ring
  have hSig_exp_c : ip ψ (Sig ψ) = (rS : ℂ) := by
    simp only [Sig, LinearMap.smul_apply, LinearMap.add_apply, ip_smul_right, ip_add_right,
      hES, hSd_exp]
    ring
  have hvarZ : variance C ψ + variance Y ψ = 1 - rZ ^ 2 := by
    have h := unitary_circular_variance_eq hZd hZ1 hZ2 hψ
    rw [hEZ] at h
    simpa only [Complex.norm_real, Real.norm_of_nonneg hrZ0] using h
  have hvarS : variance Sig ψ + variance P ψ = 1 - rS ^ 2 := by
    have h := unitary_circular_variance_eq hSd hS1 hS2 hψ
    rw [hES] at h
    simpa only [Complex.norm_real, Real.norm_of_nonneg hrS0] using h
  have hvC0 : 0 ≤ variance C ψ := by
    rw [← centered_normSq_eq_variance hC hψ]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvY0 : 0 ≤ variance Y ψ := by
    rw [← centered_normSq_eq_variance hY hψ]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvSig0 : 0 ≤ variance Sig ψ := by
    rw [← centered_normSq_eq_variance hSig hψ]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvP0 : 0 ≤ variance P ψ := by
    rw [← centered_normSq_eq_variance hP hψ]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  set uC : ι → ℂ := C ψ - (rZ : ℂ) • ψ
  set vS : ι → ℂ := Sig ψ - (rS : ℂ) • ψ
  have huC_norm : normSq uC = variance C ψ := by
    have hmu : expVal C ψ = rZ := by simp [expVal, hC_exp_c]
    simpa [uC, hmu] using centered_normSq_eq_variance hC hψ
  have hvS_norm : normSq vS = variance Sig ψ := by
    have hmu : expVal Sig ψ = rS := by simp [expVal, hSig_exp_c]
    simpa [vS, hmu] using centered_normSq_eq_variance hSig hψ
  have huC_orth : ip ψ uC = 0 := by
    rw [ip_sub_right, hC_exp_c, ip_smul_right, ip_self_eq_normSq, hψ]
    simp
  have huC_orth' : ip uC ψ = 0 := by
    rw [← ip_conj_symm, huC_orth, star_zero]
  have hvS_orth : ip ψ vS = 0 := by
    rw [ip_sub_right, hSig_exp_c, ip_smul_right, ip_self_eq_normSq, hψ]
    simp
  have hvS_orth' : ip vS ψ = 0 := by
    rw [← ip_conj_symm, hvS_orth, star_zero]
  have hanticomm : ip ψ ((Sig ∘ₗ C + C ∘ₗ Sig) ψ) =
      ((2 * ((ip uC vS).re + rZ * rS) : ℝ) : ℂ) := by
    have hCψ : C ψ = uC + (rZ : ℂ) • ψ := by simp [uC]
    have hSigψ : Sig ψ = vS + (rS : ℂ) • ψ := by simp [vS]
    have h1 : ip ψ (Sig (C ψ)) = ip vS uC + ((rZ * rS : ℝ) : ℂ) := by
      rw [← hSig, hSigψ, hCψ, ip_add_left, ip_add_right, ip_add_right,
        ip_smul_left, ip_smul_right, ip_smul_left, ip_smul_right,
        hvS_orth', huC_orth, ip_self_eq_normSq, hψ]
      simp
      ring
    have h2 : ip ψ (C (Sig ψ)) = ip uC vS + ((rZ * rS : ℝ) : ℂ) := by
      rw [← hC, hCψ, hSigψ, ip_add_left, ip_add_right, ip_add_right,
        ip_smul_left, ip_smul_right, ip_smul_left, ip_smul_right,
        huC_orth', hvS_orth, ip_self_eq_normSq, hψ]
      simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ip_add_right, h1, h2]
    rw [← ip_conj_symm uC vS, star_def]
    have hadd : (ip uC vS) + (starRingEnd ℂ) (ip uC vS) = (2 * (ip uC vS).re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    push_cast
    linear_combination hadd
  have hrob := robertson_hermitian Y P hY hP ψ hψ
  set c : ℝ := Real.cos (Real.pi / n)
  set s : ℝ := Real.sin (Real.pi / n)
  have hc0 : 0 ≤ c := cos_pi_div_nonneg hn
  have hs0 : 0 < s := sin_pi_div_pos hn
  have hweyl_id := weyl_quadrature_comm_anticomm n Z Zd S Sd hZ1 hZ2 hS1 hS2 hWeyl
  have hcomm_eq : (c : ℂ) * ip ψ (Physics.SpaceTime.HeisenbergOnTheWalk.commutator Y P ψ) =
      (Complex.I * (s : ℂ)) * ip ψ ((Sig ∘ₗ C + C ∘ₗ Sig) ψ) := by
    have hfun := congrArg (fun M : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) => ip ψ (M ψ)) hweyl_id
    simp only [LinearMap.smul_apply, ip_smul_right] at hfun
    exact hfun
  have hsq_ineq : s ^ 2 * ((ip uC vS).re + rZ * rS) ^ 2 ≤
      c ^ 2 * (variance Y ψ * variance P ψ) := by
    have hmul := mul_le_mul_of_nonneg_left hrob (sq_nonneg c)
    have hL : c ^ 2 * ((1 / 4 : ℝ) * ‖ip ψ (commutator Y P ψ)‖ ^ 2) =
        s ^ 2 * ((ip uC vS).re + rZ * rS) ^ 2 := by
      have hnormL : ‖(c : ℂ) * ip ψ (commutator Y P ψ)‖ ^ 2 =
          c ^ 2 * ‖ip ψ (commutator Y P ψ)‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, mul_pow]
      have hnormR : ‖(Complex.I * (s : ℂ)) * ip ψ ((Sig ∘ₗ C + C ∘ₗ Sig) ψ)‖ ^ 2 =
          4 * s ^ 2 * ((ip uC vS).re + rZ * rS) ^ 2 := by
        rw [hanticomm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs]
        ring
      have hnorm_eq := congrArg (fun z : ℂ => ‖z‖ ^ 2) hcomm_eq
      rw [hnormL, hnormR] at hnorm_eq
      linarith
    linarith
  have hsqrt_ineq : s * (rZ * rS - |(ip uC vS).re|) ≤
      c * Real.sqrt (variance Y ψ * variance P ψ) := by
    have h1 := Real.sqrt_le_sqrt hsq_ineq
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hs0.le, Real.sqrt_sq_eq_abs, Real.sqrt_sq hc0] at h1
    have h2 : rZ * rS - |(ip uC vS).re| ≤ |(ip uC vS).re + rZ * rS| := by
      have hre1 : (ip uC vS).re ≤ |(ip uC vS).re| := le_abs_self _
      have hre2 : -(ip uC vS).re ≤ |(ip uC vS).re| := neg_le_abs _
      linarith [le_abs_self ((ip uC vS).re + rZ * rS), neg_le_abs ((ip uC vS).re + rZ * rS)]
    calc
      s * (rZ * rS - |(ip uC vS).re|) ≤ s * |(ip uC vS).re + rZ * rS| :=
        mul_le_mul_of_nonneg_left h2 hs0.le
      _ ≤ c * Real.sqrt (variance Y ψ * variance P ψ) := h1
  set A : ℝ := Real.sqrt (variance C ψ * variance Sig ψ)
  set B : ℝ := Real.sqrt (variance Y ψ * variance P ψ)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hre_le_A : |(ip uC vS).re| ≤ A := by
    have hcs := cauchy_schwarz_ip uC vS
    rw [huC_norm, hvS_norm] at hcs
    have hre_norm : |(ip uC vS).re| ≤ ‖ip uC vS‖ := Complex.abs_re_le_norm _
    have hnorm_le : ‖ip uC vS‖ ≤ A := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hcs
    exact hre_norm.trans hnorm_le
  have hkey : s * (rZ * rS - A) ≤ c * B := by
    have hstep : s * (rZ * rS - A) ≤ s * (rZ * rS - |(ip uC vS).re|) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0.le
    exact hstep.trans hsqrt_ineq
  have hAB_sq : (A + B) ^ 2 ≤ (1 - rZ ^ 2) * (1 - rS ^ 2) := by
    have hA_sq : A ^ 2 = variance C ψ * variance Sig ψ :=
      Real.sq_sqrt (mul_nonneg hvC0 hvSig0)
    have hB_sq : B ^ 2 = variance Y ψ * variance P ψ :=
      Real.sq_sqrt (mul_nonneg hvY0 hvP0)
    have hamgm : 2 * A * B ≤ variance C ψ * variance P ψ + variance Y ψ * variance Sig ψ := by
      have hsq : (2 * A * B) ^ 2 ≤
          (variance C ψ * variance P ψ + variance Y ψ * variance Sig ψ) ^ 2 := by
        have hmul : A ^ 2 * B ^ 2 =
            (variance C ψ * variance P ψ) * (variance Y ψ * variance Sig ψ) := by
          rw [hA_sq, hB_sq]; ring
        have hdiff : (variance C ψ * variance P ψ + variance Y ψ * variance Sig ψ) ^ 2 -
            (2 * A * B) ^ 2 =
            (variance C ψ * variance P ψ - variance Y ψ * variance Sig ψ) ^ 2 := by
          linear_combination -4 * hmul
        have hnonneg : 0 ≤ (variance C ψ * variance P ψ - variance Y ψ * variance Sig ψ) ^ 2 :=
          sq_nonneg _
        linarith
      have hpos1 : 0 ≤ 2 * A * B := by positivity
      have hpos2 : 0 ≤ variance C ψ * variance P ψ + variance Y ψ * variance Sig ψ := by
        positivity
      nlinarith
    calc
      (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B := by ring
      _ ≤ variance C ψ * variance Sig ψ + variance Y ψ * variance P ψ +
          (variance C ψ * variance P ψ + variance Y ψ * variance Sig ψ) := by
        rw [hA_sq, hB_sq]; linarith
      _ = (variance C ψ + variance Y ψ) * (variance Sig ψ + variance P ψ) := by ring
      _ = (1 - rZ ^ 2) * (1 - rS ^ 2) := by rw [hvarZ, hvarS]
  have hprod_bound : Real.sqrt (msConst n) * (rZ * rS) ≤ A + B := by
    by_cases h3 : n ≤ 3
    · have hms : msConst n = 1 := by simp [msConst, h3]
      rw [hms, Real.sqrt_one, one_mul]
      by_cases hA_ge : rZ * rS ≤ A
      · linarith
      · have hcs_le : c ≤ s := cos_le_sin_pi_div_of_le_three hn h3
        by_cases hc_zero : c = 0
        · rw [hc_zero, zero_mul] at hkey
          have hnonpos : rZ * rS - A ≤ 0 := by nlinarith
          linarith
        · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
          have h1 : c * (rZ * rS - A) ≤ s * (rZ * rS - A) :=
            mul_le_mul_of_nonneg_right hcs_le (by linarith)
          have h2 : c * (rZ * rS - A) ≤ c * B := h1.trans hkey
          have h3' : rZ * rS - A ≤ B := le_of_mul_le_mul_left h2 hc_pos
          linarith
    · have h4 : 4 ≤ n := by omega
      have hms : msConst n = Real.tan (Real.pi / n) ^ 2 := by simp [msConst, h3]
      have ht_pos : 0 < Real.tan (Real.pi / n) := tan_pi_div_pos h4
      have ht_le : Real.tan (Real.pi / n) ≤ 1 := tan_pi_div_le_one h4
      have hc_pos : 0 < c := cos_pi_div_pos_of_three_le (by omega)
      rw [hms, Real.sqrt_sq ht_pos.le]
      have ht_eq : Real.tan (Real.pi / n) = s / c := Real.tan_eq_sin_div_cos _
      have hB_ge : Real.tan (Real.pi / n) * (rZ * rS - A) ≤ B := by
        rw [ht_eq, div_mul_eq_mul_div, div_le_iff₀ hc_pos]
        linarith
      have h1 : Real.tan (Real.pi / n) * (rZ * rS) ≤ A + B := by
        have hnonneg : 0 ≤ (1 - Real.tan (Real.pi / n)) * A :=
          mul_nonneg (by linarith) hA0
        linarith
      exact h1
  have hms0 : 0 ≤ msConst n := (msConst_pos hn).le
  have hL0 : 0 ≤ Real.sqrt (msConst n) * (rZ * rS) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hrZ0 hrS0)
  have hsq : (Real.sqrt (msConst n) * (rZ * rS)) ^ 2 ≤ (A + B) ^ 2 :=
    pow_le_pow_left₀ hL0 hprod_bound 2
  rw [mul_pow, Real.sq_sqrt hms0, mul_pow] at hsq
  calc
    msConst n * rZ ^ 2 * rS ^ 2 = msConst n * (rZ ^ 2 * rS ^ 2) := by ring
    _ ≤ (A + B) ^ 2 := hsq
    _ ≤ (1 - rZ ^ 2) * (1 - rS ^ 2) := hAB_sq

/-- **Massar–Spindel multiplicative uncertainty bound for unitary Weyl pairs (`n ≥ 2`):**
for any unitaries `Z, S` on `ι → ℂ` with `S ∘ₗ Z = wN n • (Z ∘ₗ S)` and any unit vector `ψ`,
`(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²) ≥ msConst n * |⟨Z⟩|² * |⟨S⟩|²`. -/
theorem massar_spindel_unitary (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hZd : ∀ u v : ι → ℂ, ip (Z u) v = ip u (Zd v))
    (hSd : ∀ u v : ι → ℂ, ip (S u) v = ip u (Sd v))
    (hZ1 : ∀ u, Z (Zd u) = u) (hZ2 : ∀ u, Zd (Z u) = u)
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (hWeyl : S ∘ₗ Z = wN n • (Z ∘ₗ S))
    (ψ : ι → ℂ) (hψ : normSq ψ = 1) :
    msConst n * ‖ip ψ (Z ψ)‖ ^ 2 * ‖ip ψ (S ψ)‖ ^ 2 ≤
      (1 - ‖ip ψ (Z ψ)‖ ^ 2) * (1 - ‖ip ψ (S ψ)‖ ^ 2) := by
  set α : ℂ := phaseAlign (ip ψ (Z ψ))
  set β : ℂ := phaseAlign (ip ψ (S ψ))
  set Zp : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := α • Z
  set Zdp : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := star α • Zd
  set Sp : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := β • S
  set Sdp : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := star β • Sd
  have hZp_adj : ∀ u v : ι → ℂ, ip (Zp u) v = ip u (Zdp v) := fun u v => by
    simp only [Zp, Zdp, LinearMap.smul_apply, ip_smul_left, ip_smul_right, hZd]
  have hSp_adj : ∀ u v : ι → ℂ, ip (Sp u) v = ip u (Sdp v) := fun u v => by
    simp only [Sp, Sdp, LinearMap.smul_apply, ip_smul_left, ip_smul_right, hSd]
  have hα1 : star α * α = 1 := phaseAlign_mul_conj _
  have hα2 : α * star α = 1 := phaseAlign_conj_mul _
  have hβ1 : star β * β = 1 := phaseAlign_mul_conj _
  have hβ2 : β * star β = 1 := phaseAlign_conj_mul _
  have hZ1' : ∀ u, Zp (Zdp u) = u := fun u => by
    simp only [Zp, Zdp, LinearMap.smul_apply, map_smul, hZ1, smul_smul]
    rw [hα1, one_smul]
  have hZ2' : ∀ u, Zdp (Zp u) = u := fun u => by
    simp only [Zp, Zdp, LinearMap.smul_apply, map_smul, hZ2, smul_smul]
    rw [hα2, one_smul]
  have hS1' : ∀ u, Sp (Sdp u) = u := fun u => by
    simp only [Sp, Sdp, LinearMap.smul_apply, map_smul, hS1, smul_smul]
    rw [hβ1, one_smul]
  have hS2' : ∀ u, Sdp (Sp u) = u := fun u => by
    simp only [Sp, Sdp, LinearMap.smul_apply, map_smul, hS2, smul_smul]
    rw [hβ2, one_smul]
  have hWeyl' : Sp ∘ₗ Zp = wN n • (Zp ∘ₗ Sp) := by
    apply LinearMap.ext
    intro f
    funext x
    have h := congrFun (congrArg (fun M => M f) hWeyl) x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [Zp, Sp, LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      map_smul, h]
    ring
  have hEZ' : ip ψ (Zp ψ) = (‖ip ψ (Z ψ)‖ : ℂ) := by
    simp only [Zp, LinearMap.smul_apply, ip_smul_right]
    exact phaseAlign_mul_self (ip ψ (Z ψ))
  have hES' : ip ψ (Sp ψ) = (‖ip ψ (S ψ)‖ : ℂ) := by
    simp only [Sp, LinearMap.smul_apply, ip_smul_right]
    exact phaseAlign_mul_self (ip ψ (S ψ))
  exact massar_spindel_aligned n hn Zp Zdp Sp Sdp hZp_adj hSp_adj hZ1' hZ2' hS1' hS2'
    hWeyl' ψ hψ (norm_nonneg _) (norm_nonneg _) hEZ' hES'

/-- Massar–Spindel ratio form `(1/|⟨Z⟩|² - 1)(1/|⟨S⟩|² - 1) ≥ msConst n` whenever
`⟨Z⟩ ≠ 0` and `⟨S⟩ ≠ 0`. -/
theorem massar_spindel_ratio_unitary (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hZd : ∀ u v : ι → ℂ, ip (Z u) v = ip u (Zd v))
    (hSd : ∀ u v : ι → ℂ, ip (S u) v = ip u (Sd v))
    (hZ1 : ∀ u, Z (Zd u) = u) (hZ2 : ∀ u, Zd (Z u) = u)
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (hWeyl : S ∘ₗ Z = wN n • (Z ∘ₗ S))
    (ψ : ι → ℂ) (hψ : normSq ψ = 1)
    (hz : ip ψ (Z ψ) ≠ 0) (hs : ip ψ (S ψ) ≠ 0) :
    msConst n ≤ (1 / ‖ip ψ (Z ψ)‖ ^ 2 - 1) * (1 / ‖ip ψ (S ψ)‖ ^ 2 - 1) := by
  have hms := massar_spindel_unitary n hn Z Zd S Sd hZd hSd hZ1 hZ2 hS1 hS2 hWeyl ψ hψ
  have hz_pos : 0 < ‖ip ψ (Z ψ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hs_pos : 0 < ‖ip ψ (S ψ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hprod_pos : 0 < ‖ip ψ (Z ψ)‖ ^ 2 * ‖ip ψ (S ψ)‖ ^ 2 := mul_pos hz_pos hs_pos
  have heq : (1 / ‖ip ψ (Z ψ)‖ ^ 2 - 1) * (1 / ‖ip ψ (S ψ)‖ ^ 2 - 1) =
      ((1 - ‖ip ψ (Z ψ)‖ ^ 2) * (1 - ‖ip ψ (S ψ)‖ ^ 2)) /
        (‖ip ψ (Z ψ)‖ ^ 2 * ‖ip ψ (S ψ)‖ ^ 2) := by
    field_simp
  rw [heq, le_div_iff₀ hprod_pos]
  linarith

/-- **Additive circular-variance uncertainty bound (strictly positive for every unit state):**
from Massar–Spindel, `(1 - |⟨Z⟩|²) + (1 - |⟨S⟩|²) ≥ sumConst n > 0` for all `n ≥ 2` and
all unit vectors `ψ` (even eigenstates of `Z` or `S`). -/
theorem additive_uncertainty_unitary (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hZd : ∀ u v : ι → ℂ, ip (Z u) v = ip u (Zd v))
    (hSd : ∀ u v : ι → ℂ, ip (S u) v = ip u (Sd v))
    (hZ1 : ∀ u, Z (Zd u) = u) (hZ2 : ∀ u, Zd (Z u) = u)
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (hWeyl : S ∘ₗ Z = wN n • (Z ∘ₗ S))
    (ψ : ι → ℂ) (hψ : normSq ψ = 1) :
    sumConst n ≤ (1 - ‖ip ψ (Z ψ)‖ ^ 2) + (1 - ‖ip ψ (S ψ)‖ ^ 2) := by
  have hms := massar_spindel_unitary n hn Z Zd S Sd hZd hSd hZ1 hZ2 hS1 hS2 hWeyl ψ hψ
  set x : ℝ := 1 - ‖ip ψ (Z ψ)‖ ^ 2
  set y : ℝ := 1 - ‖ip ψ (S ψ)‖ ^ 2
  set s : ℝ := x + y
  set c : ℝ := msConst n
  set t : ℝ := Real.sqrt c
  have hx0 : 0 ≤ x := by linarith [unitary_exp_normSq_le_one hZd hZ2 hψ]
  have hy0 : 0 ≤ y := by linarith [unitary_exp_normSq_le_one hSd hS2 hψ]
  have hs0 : 0 ≤ s := add_nonneg hx0 hy0
  have hc_pos : 0 < c := msConst_pos hn
  have hc_le1 : c ≤ 1 := msConst_le_one hn
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hc_pos
  have ht_sq : t ^ 2 = c := Real.sq_sqrt hc_pos.le
  have ht_le1 : t ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hc_le1
  have hxy_le : x * y ≤ s ^ 2 / 4 := by
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    nlinarith
  have hquad : 0 ≤ ((1 + t) * s - 2 * t) * ((1 - t) * s + 2 * t) := by
    have h1 : c * (1 - x) * (1 - y) ≤ x * y := by
      simpa [x, y, c] using hms
    have h2 : c * (1 - s + x * y) ≤ x * y := by
      have : (1 - x) * (1 - y) = 1 - s + x * y := by simp only [s]; ring
      linarith
    have h3 : c ≤ (1 - c) * (x * y) + c * s := by linarith
    have h4 : c ≤ (1 - c) * (s ^ 2 / 4) + c * s := by
      have := mul_le_mul_of_nonneg_left hxy_le (by linarith : 0 ≤ 1 - c)
      linarith
    have h5 : ((1 + t) * s - 2 * t) * ((1 - t) * s + 2 * t) =
        4 * ((1 - c) * (s ^ 2 / 4) + c * s - c) := by
      rw [← ht_sq]
      ring
    rw [h5]
    linarith
  have hpos_fac : 0 < (1 - t) * s + 2 * t := by
    have hnonneg : 0 ≤ (1 - t) * s := mul_nonneg (by linarith) hs0
    linarith
  have hmain : 0 ≤ (1 + t) * s - 2 * t := by
    by_contra hneg
    push Not at hneg
    have hprod_neg : ((1 + t) * s - 2 * t) * ((1 - t) * s + 2 * t) < 0 :=
      mul_neg_of_neg_of_pos hneg hpos_fac
    linarith
  rw [sumConst_eq_msConst hn]
  show 2 * t / (1 + t) ≤ s
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Equivalent upper bound on expectation squares: `|⟨Z⟩|² + |⟨S⟩|² ≤ 2 - sumConst n < 2`. -/
theorem expectation_sq_sum_le_unitary (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hZd : ∀ u v : ι → ℂ, ip (Z u) v = ip u (Zd v))
    (hSd : ∀ u v : ι → ℂ, ip (S u) v = ip u (Sd v))
    (hZ1 : ∀ u, Z (Zd u) = u) (hZ2 : ∀ u, Zd (Z u) = u)
    (hS1 : ∀ u, S (Sd u) = u) (hS2 : ∀ u, Sd (S u) = u)
    (hWeyl : S ∘ₗ Z = wN n • (Z ∘ₗ S))
    (ψ : ι → ℂ) (hψ : normSq ψ = 1) :
    ‖ip ψ (Z ψ)‖ ^ 2 + ‖ip ψ (S ψ)‖ ^ 2 ≤ 2 - sumConst n := by
  have h := additive_uncertainty_unitary n hn Z Zd S Sd hZd hSd hZ1 hZ2 hS1 hS2 hWeyl ψ hψ
  linarith

end UnitaryWeyl

/-! ### 3. Tower circular-variance operators (`posSinOp`, `momSinOp`, `posSinAxis`, `momSinAxis`) -/

section CircularVarianceBridge

variable (n : ℕ) [NeZero n]

/-- Position sine observable `(Z - Z†)/(2i)` on `ZMod n → ℂ` (multiplication by
`sin(2π x / n)`), conjugate to `HeisenbergOnTheWalk.posObs n`. -/
noncomputable def posSinOp : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) :=
  (-Complex.I / 2) • (clockOp n - clockAdjOp n)

/-- Momentum sine observable `(S - S†)/(2i)` on `ZMod n → ℂ`, conjugate to
`HeisenbergOnTheWalk.momObs n`. -/
noncomputable def momSinOp : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) :=
  (-Complex.I / 2) • (shiftOp n - shiftAdjOp n)

/-- 4-axis position sine observable `(Z_i - Z_i†)/(2i)` on `RT.Place n → ℂ`. -/
noncomputable def posSinAxis (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) :=
  (-Complex.I / 2) • (clockAxisOp n i - clockAxisAdjOp n i)

/-- 4-axis momentum sine observable `(S_i - S_i†)/(2i)` on `RT.Place n → ℂ`. -/
noncomputable def momSinAxis (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) :=
  (-Complex.I / 2) • (shiftAxisOp n i - shiftAxisAdjOp n i)

lemma posObs_var_add_posSinOp_var {ψ : ZMod n → ℂ} (hψ : normSq ψ = 1) :
    variance (posObs n) ψ + variance (posSinOp n) ψ = 1 - ‖ip ψ (clockOp n ψ)‖ ^ 2 :=
  unitary_circular_variance_eq (clockOp_adjoint n) (clockOp_clockAdjOp n)
    (clockAdjOp_clockOp n) hψ

lemma momObs_var_add_momSinOp_var {ψ : ZMod n → ℂ} (hψ : normSq ψ = 1) :
    variance (momObs n) ψ + variance (momSinOp n) ψ = 1 - ‖ip ψ (shiftOp n ψ)‖ ^ 2 :=
  unitary_circular_variance_eq (shiftOp_adjoint n) (shiftOp_shiftAdjOp n)
    (shiftAdjOp_shiftOp n) hψ

lemma posAxis_var_add_posSinAxis_var (i : Fin 4) {ψ : Place n → ℂ} (hψ : normSq ψ = 1) :
    variance (posAxis n i) ψ + variance (posSinAxis n i) ψ =
      1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2 :=
  unitary_circular_variance_eq (clockAxisOp_adjoint n i) (clockAxisOp_clockAxisAdjOp n i)
    (clockAxisAdjOp_clockAxisOp n i) hψ

lemma momAxis_var_add_momSinAxis_var (i : Fin 4) {ψ : Place n → ℂ} (hψ : normSq ψ = 1) :
    variance (momAxis n i) ψ + variance (momSinAxis n i) ψ =
      1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2 :=
  unitary_circular_variance_eq (shiftAxisOp_adjoint n i) (shiftAxisOp_shiftAxisAdjOp n i)
    (shiftAxisAdjOp_shiftAxisOp n i) hψ

end CircularVarianceBridge

/-! ### 4. Direct tower instantiations (`KW.clockZ`, `KW.shiftS`, 4D `Place n`) and counterexample -/

section TowerInstantiations

variable (n : ℕ) [NeZero n]

/-- **1D Tower Ring Massar–Spindel bound:** instantiated directly on
`KinematicsOnTheWalk.clockZ n`, `KinematicsOnTheWalk.shiftS n`, `HeisenbergOnTheWalk.clockOp n`,
and `HeisenbergOnTheWalk.shiftOp n`. -/
theorem massar_spindel_1d (hn : 2 ≤ n) (ψ : ZMod n → ℂ) (hψ : normSq ψ = 1) :
    msConst n * ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2 *
        ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2 ≤
      (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) *
        (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) := by
  exact massar_spindel_unitary n hn (clockOp n) (clockAdjOp n) (shiftOp n) (shiftAdjOp n)
    (clockOp_adjoint n) (shiftOp_adjoint n) (clockOp_clockAdjOp n) (clockAdjOp_clockOp n)
    (shiftOp_shiftAdjOp n) (shiftAdjOp_shiftOp n) (weyl_SZ n) ψ hψ

/-- **1D Tower Ring strictly-positive additive circular-variance bound:** for `n ≥ 2` and every
unit state `ψ : ZMod n → ℂ`, the sum of circular variances of `clockZ n` and `shiftS n`
is at least `sumConst n > 0`. -/
theorem additive_uncertainty_1d (hn : 2 ≤ n) (ψ : ZMod n → ℂ) (hψ : normSq ψ = 1) :
    sumConst n ≤
      (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) +
        (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) := by
  exact additive_uncertainty_unitary n hn (clockOp n) (clockAdjOp n) (shiftOp n) (shiftAdjOp n)
    (clockOp_adjoint n) (shiftOp_adjoint n) (clockOp_clockAdjOp n) (clockAdjOp_clockOp n)
    (shiftOp_shiftAdjOp n) (shiftAdjOp_shiftOp n) (weyl_SZ n) ψ hψ

/-- **4D Tower Box Massar–Spindel bound:** instantiated on `clockAxisOp n i` and
`shiftAxisOp n i` on `RT.Place n → ℂ` for every axis `i : Fin 4`. -/
theorem massar_spindel_4d (hn : 2 ≤ n) (i : Fin 4) (ψ : Place n → ℂ) (hψ : normSq ψ = 1) :
    msConst n * ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2 * ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2 ≤
      (1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2) * (1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2) :=
  massar_spindel_unitary n hn (clockAxisOp n i) (clockAxisAdjOp n i)
    (shiftAxisOp n i) (shiftAxisAdjOp n i)
    (clockAxisOp_adjoint n i) (shiftAxisOp_adjoint n i)
    (clockAxisOp_clockAxisAdjOp n i) (clockAxisAdjOp_clockAxisOp n i)
    (shiftAxisOp_shiftAxisAdjOp n i) (shiftAxisAdjOp_shiftAxisOp n i)
    (weyl_axis_SZ n i) ψ hψ

/-- **4D Tower Box strictly-positive additive circular-variance bound:** for `n ≥ 2`, every
axis `i : Fin 4`, and every unit state `ψ : RT.Place n → ℂ`,
`(1 - |⟨Z_i⟩|²) + (1 - |⟨S_i⟩|²) ≥ sumConst n > 0`. -/
theorem additive_uncertainty_4d (hn : 2 ≤ n) (i : Fin 4) (ψ : Place n → ℂ) (hψ : normSq ψ = 1) :
    sumConst n ≤
      (1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2) + (1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2) :=
  additive_uncertainty_unitary n hn (clockAxisOp n i) (clockAxisAdjOp n i)
    (shiftAxisOp n i) (shiftAxisAdjOp n i)
    (clockAxisOp_adjoint n i) (shiftAxisOp_adjoint n i)
    (clockAxisOp_clockAxisAdjOp n i) (clockAxisAdjOp_clockAxisOp n i)
    (shiftAxisOp_shiftAxisAdjOp n i) (shiftAxisAdjOp_shiftAxisOp n i)
    (weyl_axis_SZ n i) ψ hψ

/-- **Counterexample to the un-normalized product `(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²) ≥ c(n) > 0` (1D):**
for every `n ≥ 1`, the unit eigenstate `δ₀ = Pi.single 0 1 : ZMod n → ℂ` of `clockZ n` gives
`|⟨clockZ n⟩|² = 1` and `(1 - |⟨clockZ n⟩|²)(1 - |⟨shiftS n⟩|²) = 0`. Moreover at `n = 1`
both expectations have norm `1` and even the sum vanishes. -/
theorem naive_product_zero_at_eigenstate_1d :
    ∃ ψ : ZMod n → ℂ, normSq ψ = 1 ∧
      ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2 = 1 ∧
      (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) *
        (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) = 0 ∧
      (n = 1 →
        (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) +
          (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) = 0) := by
  let δ : ZMod n → ℂ := Pi.single 0 1
  have hnorm : Physics.SpaceTime.HeisenbergOnTheWalk.normSq δ = 1 := by
    unfold Physics.SpaceTime.HeisenbergOnTheWalk.normSq δ
    rw [Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
    · simp
  have hz : ∑ x : ZMod n, star (δ x) * clockZ n δ x = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [δ, clockZ]
    · intro x _ hx; simp [δ, clockZ, Pi.single_eq_of_ne hx]
    · simp
  refine ⟨δ, hnorm, ?_, ?_, ?_⟩
  · rw [hz]
    norm_num
  · rw [hz]
    norm_num
  · intro hn1
    subst hn1
    have hz1 : ∑ x : ZMod 1, star (δ x) * clockZ 1 δ x = 1 := hz
    have hs1 : ∑ x : ZMod 1, star (δ x) * shiftS 1 δ x = 1 := by
      have huniv : (Finset.univ : Finset (ZMod 1)) = {0} := by
        ext x
        exact Iff.intro (fun _ => Finset.mem_singleton.mpr (Subsingleton.elim x 0))
          (fun _ => Finset.mem_univ x)
      rw [huniv]
      simp [δ, shiftS, Subsingleton.elim (0 + 1 : ZMod 1) 0]
    rw [hz1, hs1]
    norm_num

/-- **Counterexample to the un-normalized product `(1 - |⟨Z_i⟩|²)(1 - |⟨S_i⟩|²) ≥ c(n) > 0` (4D):**
for every `n ≥ 1` and `i : Fin 4`, `δ₀ = Pi.single 0 1 : RT.Place n → ℂ` satisfies
`‖ip δ₀ (clockAxisOp n i δ₀)‖² = 1` and `(1 - |⟨Z_i⟩|²)(1 - |⟨S_i⟩|²) = 0`. -/
theorem naive_product_zero_at_eigenstate_4d (i : Fin 4) :
    ∃ ψ : Place n → ℂ, normSq ψ = 1 ∧
      ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2 = 1 ∧
      (1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2) *
        (1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2) = 0 := by
  let δ : Place n → ℂ := Pi.single 0 1
  have hnorm : Physics.SpaceTime.HeisenbergOnTheWalk.normSq δ = 1 := by
    unfold Physics.SpaceTime.HeisenbergOnTheWalk.normSq δ
    rw [Finset.sum_eq_single 0]
    · simp
    · intro v _ hv; simp [Pi.single_eq_of_ne hv]
    · simp
  have hz : ip δ (clockAxisOp n i δ) = 1 := by
    unfold ip
    rw [Finset.sum_eq_single 0]
    · simp [δ, clockAxisOp]
    · intro v _ hv; simp [δ, clockAxisOp, Pi.single_eq_of_ne hv]
    · simp
  refine ⟨δ, hnorm, ?_, ?_⟩
  · rw [hz]
    norm_num
  · rw [hz]
    norm_num

end TowerInstantiations

/-! ### 5. Collecting theorem -/

/-- **State-independent Heisenberg number for the tower's clock and shift (CRY-091).**
For every ring size `n ≥ 2`:
1. Both explicit constants `msConst n` (`1` for `n = 2, 3`; `tan²(π/n)` for `n ≥ 4`) and
   `sumConst n` (`1` for `n = 2, 3, 4`; `2 tan(π/n)/(1 + tan(π/n))` for `n ≥ 4`) are strictly
   positive and at most `1`.
2. **General unitary Weyl Massar–Spindel & additive bounds:** on any finite `L²` space `ι → ℂ`
   and for any unitaries `Z, S` obeying `S ∘ₗ Z = wN n • (Z ∘ₗ S)` and any unit `ψ`,
   `(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²) ≥ msConst n * |⟨Z⟩|² |⟨S⟩|²` and
   `(1 - |⟨Z⟩|²) + (1 - |⟨S⟩|²) ≥ sumConst n > 0`.
3. **1D Tower Ring instantiation (`KW.clockZ`, `KW.shiftS`, `HW.clockOp`, `HW.shiftOp`):**
   both bounds hold for every unit `ψ : ZMod n → ℂ`, together with the exact circular-variance
   identities `Var(posObs n) + Var(posSinOp n) = 1 - |⟨clockZ n⟩|²` and
   `Var(momObs n) + Var(momSinOp n) = 1 - |⟨shiftS n⟩|²`.
4. **4D Tower Box instantiation (`HW.clockAxisOp`, `HW.shiftAxisOp` on `RT.Place n → ℂ`):**
   both bounds and the circular-variance identities hold along every link axis `i : Fin 4`.
5. **Why the un-normalized product `(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²) ≥ c(n) > 0` fails:**
   for every `n ≥ 1` (including `n ≥ 2`), the eigenstate `δ₀ = Pi.single 0 1` makes
   `(1 - |⟨Z⟩|²)(1 - |⟨S⟩|²) = 0` in both 1D and 4D, and at `n = 1` makes even the sum `0`. -/
theorem heisenberg_number (n : ℕ) [NeZero n] :
    (2 ≤ n →
      0 < msConst n ∧ msConst n ≤ 1 ∧ 0 < sumConst n ∧ sumConst n ≤ 1 ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (Z Zd S Sd : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)),
        (∀ u v, ip (Z u) v = ip u (Zd v)) →
        (∀ u v, ip (S u) v = ip u (Sd v)) →
        (∀ u, Z (Zd u) = u) → (∀ u, Zd (Z u) = u) →
        (∀ u, S (Sd u) = u) → (∀ u, Sd (S u) = u) →
        S ∘ₗ Z = wN n • (Z ∘ₗ S) →
        ∀ ψ : ι → ℂ, normSq ψ = 1 →
          msConst n * ‖ip ψ (Z ψ)‖ ^ 2 * ‖ip ψ (S ψ)‖ ^ 2 ≤
            (1 - ‖ip ψ (Z ψ)‖ ^ 2) * (1 - ‖ip ψ (S ψ)‖ ^ 2) ∧
          sumConst n ≤ (1 - ‖ip ψ (Z ψ)‖ ^ 2) + (1 - ‖ip ψ (S ψ)‖ ^ 2)) ∧
      (∀ ψ : ZMod n → ℂ, ∑ x : ZMod n, ‖ψ x‖ ^ 2 = 1 →
        msConst n * ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2 *
            ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2 ≤
          (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) *
            (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) ∧
        sumConst n ≤
          (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) +
            (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) ∧
        variance (posObs n) ψ + variance (posSinOp n) ψ = 1 - ‖ip ψ (clockOp n ψ)‖ ^ 2 ∧
        variance (momObs n) ψ + variance (momSinOp n) ψ = 1 - ‖ip ψ (shiftOp n ψ)‖ ^ 2) ∧
      (∀ (i : Fin 4) (ψ : Place n → ℂ), ∑ v : Place n, ‖ψ v‖ ^ 2 = 1 →
        msConst n * ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2 * ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2 ≤
          (1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2) * (1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2) ∧
        sumConst n ≤
          (1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2) + (1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2) ∧
        variance (posAxis n i) ψ + variance (posSinAxis n i) ψ =
          1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2 ∧
        variance (momAxis n i) ψ + variance (momSinAxis n i) ψ =
          1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2)) ∧
    (∃ ψ : ZMod n → ℂ, normSq ψ = 1 ∧
      ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2 = 1 ∧
      (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) *
        (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) = 0 ∧
      (n = 1 →
        (1 - ‖∑ x : ZMod n, star (ψ x) * clockZ n ψ x‖ ^ 2) +
          (1 - ‖∑ x : ZMod n, star (ψ x) * shiftS n ψ x‖ ^ 2) = 0)) ∧
    (∀ i : Fin 4, ∃ ψ : Place n → ℂ, normSq ψ = 1 ∧
      ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2 = 1 ∧
      (1 - ‖ip ψ (clockAxisOp n i ψ)‖ ^ 2) *
        (1 - ‖ip ψ (shiftAxisOp n i ψ)‖ ^ 2) = 0) := by
  refine ⟨?_, naive_product_zero_at_eigenstate_1d n, naive_product_zero_at_eigenstate_4d n⟩
  intro hn
  refine ⟨msConst_pos hn, msConst_le_one hn, sumConst_pos hn, sumConst_le_one hn,
    ?_, ?_, ?_⟩
  · intro ι _ _ Z Zd S Sd hZd hSd hZ1 hZ2 hS1 hS2 hWeyl ψ hψ
    exact ⟨massar_spindel_unitary n hn Z Zd S Sd hZd hSd hZ1 hZ2 hS1 hS2 hWeyl ψ hψ,
      additive_uncertainty_unitary n hn Z Zd S Sd hZd hSd hZ1 hZ2 hS1 hS2 hWeyl ψ hψ⟩
  · intro ψ hψ
    exact ⟨massar_spindel_1d n hn ψ hψ, additive_uncertainty_1d n hn ψ hψ,
      posObs_var_add_posSinOp_var n hψ, momObs_var_add_momSinOp_var n hψ⟩
  · intro i ψ hψ
    exact ⟨massar_spindel_4d n hn i ψ hψ, additive_uncertainty_4d n hn i ψ hψ,
      posAxis_var_add_posSinAxis_var n i hψ, momAxis_var_add_momSinAxis_var n i hψ⟩

#print axioms heisenberg_number

end Physics.SpaceTime.HeisenbergNumber
