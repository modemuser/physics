import Mathlib
import Physics.SpaceTime.KinematicsOnTheWalk
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.ChainOnTheBox

/-!
# Heisenberg uncertainty on the walk

**Records:** CRY-754
**Shows:**
- *Finite-dimensional Robertson inequality (`robertson_hermitian`).* On any finite `L²` space `ι → ℂ` with inner product `ip u v = ∑ x, star (u x) * v x`, Cauchy–Schwarz gives `Var_ψ(A) * Var_ψ(B) ≥ (1/4) * ‖⟪ψ, [A, B] ψ⟫‖²` for every Hermitian `A, B` and unit `ψ`.
- *1D ring observables from `KinematicsOnTheWalk` (`posObs`, `momObs`).* Using `clockZ` and `shiftS` on `ZMod n → ℂ`:
- `posObs n = (1/2) • (Z + Z†)` (multiplication by `cos (2π x / n)`),
- `momObs n = (1/2) • (S + S†)` (symmetric momentum `(f(x+1) + f(x-1))/2`). From `weyl_relation` (`S Z = w Z S`, `w = wN n`) and unitarity of `S, Z`, the four Weyl relations yield the explicit commutator `[posObs n, momObs n]` (`commutator_1d_weyl`, and entrywise real skew-symmetric formula `commutator_1d_apply`), and.
- *4-axis place space `RT.Place n → ℂ` (`posAxis`, `momAxis`).* Along each of the four link axes `RT.ei n i`, the same Weyl relation and commutator formula hold, and Robertson's inequality holds for every unit `ψ : RT.Place n → ℂ` and `i : Fin 4`.
**Does not show:**
- The continuum Heisenberg inequality `σ_x σ_p ≥ ħ / 2` on `ℝ` (which fails globally on a periodic ring and holds only in the long-wave limit `2π x / n ≪ 1`, `P_i ≪ 1`, where `C ≈ 1 - x²/2` and `Σ ≈ 1 - p²/2`, or via `x`, `p = sin(2π/n ·)`).
- Notice that `CB.boxWave` is a real standing cosine wave `cos(P·v + φ)`: its position density is `cos²(P·v + φ)`, which beats against `cos²(2π v_i / n)` when `2 m_i ≡ ±2 (mod n)` (e.g.
- Only that `ψ` is a unit vector (`∑ x, ‖ψ x‖² = 1`), and `3 ≤ n` for the uniform `Var(C) = 1/2` clause (for `n = 1`, `Var(C) = 0`; for `n = 2`, `Var(C) = 1`).
- New definitions (all explicit expressions in the model's objects): `ip`, `norm Sq`, `IsHermitianOp`, `expVal`, `variance`, `commutator`, `clockOp`, `clockAdjOp`, `shiftOp`, `shiftAdjOp`, `posObs`, `momObs`, `clockAxisOp`, `clockAxisAdjOp`, `shiftAxisOp`, `shiftAxisAdjOp`, `posAxis`, `momAxis`, `boxWaveℂ`,.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.HeisenbergOnTheWalk

open Complex Real Finset
open Physics.SpaceTime.KinematicsOnTheWalk
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.SpaceTime.ChainOnTheBox

set_option linter.unusedSectionVars false

/-! ### 1. Finite-dimensional L² inner product, variance, and Robertson's inequality -/

section Robertson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard `L²` inner product on `ι → ℂ`, conjugate-linear in the first argument. -/
def ip (u v : ι → ℂ) : ℂ := ∑ x : ι, star (u x) * v x

/-- Squared `L²` norm on `ι → ℂ`. -/
noncomputable def normSq (u : ι → ℂ) : ℝ := ∑ x : ι, ‖u x‖ ^ 2

/-- Hermiticity of a linear operator with respect to `ip`. -/
def IsHermitianOp (A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) : Prop :=
  ∀ u v : ι → ℂ, ip (A u) v = ip u (A v)

/-- Expectation value `⟨ψ, A ψ⟩.re`. -/
def expVal (A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (ψ : ι → ℂ) : ℝ :=
  (ip ψ (A ψ)).re

/-- Variance `⟨ψ, A² ψ⟩.re - ⟨ψ, A ψ⟩.re²`. -/
def variance (A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (ψ : ι → ℂ) : ℝ :=
  (ip ψ (A (A ψ))).re - (expVal A ψ) ^ 2

/-- Operator commutator `[A, B] = A ∘ B - B ∘ A`. -/
def commutator (A B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  A.comp B - B.comp A

lemma ip_self_eq_normSq (u : ι → ℂ) : ip u u = (normSq u : ℂ) := by
  unfold ip normSq
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_def, Complex.conj_mul']

lemma ip_conj_symm (u v : ι → ℂ) : star (ip u v) = ip v u := by
  unfold ip
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul, star_star, mul_comm]

lemma ip_add_left (u₁ u₂ v : ι → ℂ) : ip (u₁ + u₂) v = ip u₁ v + ip u₂ v := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_sub_left (u₁ u₂ v : ι → ℂ) : ip (u₁ - u₂) v = ip u₁ v - ip u₂ v := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

lemma ip_add_right (u v₁ v₂ : ι → ℂ) : ip u (v₁ + v₂) = ip u v₁ + ip u v₂ := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_sub_right (u v₁ v₂ : ι → ℂ) : ip u (v₁ - v₂) = ip u v₁ - ip u v₂ := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]

lemma ip_smul_left (c : ℂ) (u v : ι → ℂ) : ip (c • u) v = star c * ip u v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma ip_smul_right (c : ℂ) (u v : ι → ℂ) : ip u (c • v) = c * ip u v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma hermitian_exp_im_zero {A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hA : IsHermitianOp A) (ψ : ι → ℂ) :
    (ip ψ (A ψ)).im = 0 := by
  have h : star (ip ψ (A ψ)) = ip ψ (A ψ) := by
    rw [ip_conj_symm, hA]
  rw [star_def, Complex.conj_eq_iff_im] at h
  exact h

lemma hermitian_exp_eq_coe {A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hA : IsHermitianOp A) (ψ : ι → ℂ) :
    ip ψ (A ψ) = (expVal A ψ : ℂ) := by
  apply Complex.ext
  · simp [expVal]
  · simp [hermitian_exp_im_zero hA ψ]

/-- Cauchy–Schwarz for `ip` on `ι → ℂ`. -/
theorem cauchy_schwarz_ip (u v : ι → ℂ) : ‖ip u v‖ ^ 2 ≤ normSq u * normSq v := by
  have h1 : ‖ip u v‖ ≤ ∑ x : ι, ‖u x‖ * ‖v x‖ := by
    unfold ip
    calc
      ‖∑ x : ι, star (u x) * v x‖ ≤ ∑ x : ι, ‖star (u x) * v x‖ := norm_sum_le _ _
      _ = ∑ x : ι, ‖u x‖ * ‖v x‖ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, star_def, Complex.norm_conj]
  have h0 : 0 ≤ ‖ip u v‖ := norm_nonneg _
  have hsq : ‖ip u v‖ ^ 2 ≤ (∑ x : ι, ‖u x‖ * ‖v x‖) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  have hcs : (∑ x : ι, ‖u x‖ * ‖v x‖) ^ 2 ≤
      (∑ x : ι, ‖u x‖ ^ 2) * (∑ x : ι, ‖v x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖)
  exact hsq.trans hcs

/-- Centered norm squared equals variance for a Hermitian operator on a unit state. -/
lemma centered_normSq_eq_variance {A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hA : IsHermitianOp A)
    {ψ : ι → ℂ} (hψ : normSq ψ = 1) :
    normSq (A ψ - (expVal A ψ : ℂ) • ψ) = variance A ψ := by
  set μ : ℝ := expVal A ψ
  have hμ : ip ψ (A ψ) = (μ : ℂ) := hermitian_exp_eq_coe hA ψ
  have hμ' : ip (A ψ) ψ = (μ : ℂ) := by rw [hA, hμ]
  have hAA : ip (A ψ) (A ψ) = ip ψ (A (A ψ)) := hA ψ (A ψ)
  have h1 : ip (A ψ - (μ : ℂ) • ψ) (A ψ - (μ : ℂ) • ψ) =
      ip ψ (A (A ψ)) - ((μ ^ 2 : ℝ) : ℂ) := by
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_right,
      ip_smul_left, ip_smul_right]
    simp only [star_def, Complex.conj_ofReal]
    rw [hAA, hμ, hμ', ip_self_eq_normSq, hψ]
    push_cast
    ring
  have h2 := congrArg Complex.re h1
  rw [ip_self_eq_normSq] at h2
  simp only [Complex.ofReal_re, Complex.sub_re] at h2
  exact h2

/-- Robertson uncertainty inequality for any two Hermitian operators on `ι → ℂ`. -/
theorem robertson_hermitian (A B : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hA : IsHermitianOp A) (hB : IsHermitianOp B)
    (ψ : ι → ℂ) (hψ : normSq ψ = 1) :
    (1 / 4 : ℝ) * ‖ip ψ (commutator A B ψ)‖ ^ 2 ≤ variance A ψ * variance B ψ := by
  let μA : ℝ := expVal A ψ
  let μB : ℝ := expVal B ψ
  let u : ι → ℂ := A ψ - (μA : ℂ) • ψ
  let v : ι → ℂ := B ψ - (μB : ℂ) • ψ
  have hcomm : ip ψ (commutator A B ψ) = ip u v - ip v u := by
    have hAB : ip ψ (A (B ψ)) = ip (A ψ) (B ψ) := (hA ψ (B ψ)).symm
    have hBA : ip ψ (B (A ψ)) = ip (B ψ) (A ψ) := (hB ψ (A ψ)).symm
    have hμA : ip ψ (A ψ) = (μA : ℂ) := hermitian_exp_eq_coe hA ψ
    have hμB : ip ψ (B ψ) = (μB : ℂ) := hermitian_exp_eq_coe hB ψ
    have hμA' : ip (A ψ) ψ = (μA : ℂ) := by rw [hA, hμA]
    have hμB' : ip (B ψ) ψ = (μB : ℂ) := by rw [hB, hμB]
    have huv : ip u v = ip (A ψ) (B ψ) - (μA : ℂ) * (μB : ℂ) := by
      simp only [u, v]
      rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_right,
        ip_smul_left, ip_smul_right]
      simp only [star_def, Complex.conj_ofReal]
      rw [hμA', hμB, ip_self_eq_normSq, hψ]
      push_cast
      ring
    have hvu : ip v u = ip (B ψ) (A ψ) - (μA : ℂ) * (μB : ℂ) := by
      simp only [u, v]
      rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_right,
        ip_smul_left, ip_smul_right]
      simp only [star_def, Complex.conj_ofReal]
      rw [hμB', hμA, ip_self_eq_normSq, hψ]
      push_cast
      ring
    show ip ψ (A (B ψ) - B (A ψ)) = ip u v - ip v u
    rw [ip_sub_right, hAB, hBA, huv, hvu]
    ring
  have him : ip u v - ip v u = 2 * ((ip u v).im : ℂ) * Complex.I := by
    rw [← ip_conj_symm u v, star_def, Complex.sub_conj]
    push_cast
    ring
  have hnorm : ‖ip ψ (commutator A B ψ)‖ ^ 2 = 4 * ((ip u v).im) ^ 2 := by
    rw [hcomm, him, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have him_le : ((ip u v).im) ^ 2 ≤ ‖ip u v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : 0 ≤ (ip u v).re * (ip u v).re := mul_self_nonneg _
    nlinarith
  have hcs := cauchy_schwarz_ip u v
  have hu : normSq u = variance A ψ := centered_normSq_eq_variance hA hψ
  have hv : normSq v = variance B ψ := centered_normSq_eq_variance hB hψ
  rw [hnorm, ← hu, ← hv]
  have hle : ((ip u v).im) ^ 2 ≤ normSq u * normSq v := him_le.trans hcs
  linarith

end Robertson

/-! ### 2. 1D ring observables on `ZMod n → ℂ` from `clockZ` and `shiftS` -/

section Ring1D

variable (n : ℕ) [NeZero n]

/-- `clockZ n` as a `ℂ`-linear map on `ZMod n → ℂ`. -/
noncomputable def clockOp : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) where
  toFun := clockZ n
  map_add' f g := by ext x; simp [clockZ, mul_add]
  map_smul' c f := by ext x; simp only [clockZ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Adjoint of `clockZ n` (`Z†`): multiplication by `star (ZMod.stdAddChar x)`. -/
noncomputable def clockAdjOp : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) where
  toFun f x := star (ZMod.stdAddChar x) * f x
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- `shiftS n` as a `ℂ`-linear map on `ZMod n → ℂ`. -/
def shiftOp : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) where
  toFun := shiftS n
  map_add' f g := by ext x; simp [shiftS]
  map_smul' c f := by ext x; simp [shiftS]

/-- Adjoint of `shiftS n` (`S†`): backward shift `f (x - 1)`. -/
def shiftAdjOp : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) where
  toFun f x := f (x - 1)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

/-- Position cosine observable `C = (1/2)(Z + Z†)`. -/
noncomputable def posObs : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) :=
  (1 / 2 : ℂ) • (clockOp n + clockAdjOp n)

/-- Momentum cosine observable `Σ = (1/2)(S + S†)`. -/
noncomputable def momObs : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) :=
  (1 / 2 : ℂ) • (shiftOp n + shiftAdjOp n)

lemma stdAddChar_norm (x : ZMod n) : ‖ZMod.stdAddChar x‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle x)

lemma stdAddChar_mul_conj (x : ZMod n) :
    ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
  rw [star_def, Complex.mul_conj', stdAddChar_norm]
  norm_num

lemma stdAddChar_conj_mul (x : ZMod n) :
    star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1 := by
  rw [mul_comm, stdAddChar_mul_conj]

lemma stdAddChar_add_conj (x : ZMod n) :
    (ZMod.stdAddChar x + star (ZMod.stdAddChar x)) / 2 =
      (Real.cos (2 * Real.pi * (x.val : ℝ) / n) : ℂ) := by
  have hval : ZMod.stdAddChar x = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / n) := by
    have h := ZMod.stdAddChar_coe (N := n) (x.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    exact h
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / n) =
      Complex.exp (((2 * Real.pi * (x.val : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [hval, hexp, Complex.exp_mul_I]
  have hc : (Complex.cos ((2 * Real.pi * (x.val : ℝ) / n : ℝ) : ℂ)) =
      (Real.cos (2 * Real.pi * (x.val : ℝ) / n) : ℂ) := by
    rw [Complex.ofReal_cos]
  have hs : (Complex.sin ((2 * Real.pi * (x.val : ℝ) / n : ℝ) : ℂ)) =
      (Real.sin (2 * Real.pi * (x.val : ℝ) / n) : ℂ) := by
    rw [Complex.ofReal_sin]
  rw [hc, hs, star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma clockOp_adjoint (u v : ZMod n → ℂ) :
    ip (clockOp n u) v = ip u (clockAdjOp n v) := by
  simp only [ip, clockOp, clockAdjOp, LinearMap.coe_mk, AddHom.coe_mk, clockZ, star_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma clockOp_adjoint' (u v : ZMod n → ℂ) :
    ip (clockAdjOp n u) v = ip u (clockOp n v) := by
  calc
    ip (clockAdjOp n u) v = star (ip v (clockAdjOp n u)) := (ip_conj_symm _ _).symm
    _ = star (ip (clockOp n v) u) := by rw [clockOp_adjoint]
    _ = ip u (clockOp n v) := ip_conj_symm _ _

lemma shiftOp_adjoint (u v : ZMod n → ℂ) :
    ip (shiftOp n u) v = ip u (shiftAdjOp n v) := by
  simp only [ip, shiftOp, shiftAdjOp, LinearMap.coe_mk, AddHom.coe_mk, shiftS]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun x => ?_
  simp [add_sub_cancel_right]

lemma shiftOp_adjoint' (u v : ZMod n → ℂ) :
    ip (shiftAdjOp n u) v = ip u (shiftOp n v) := by
  calc
    ip (shiftAdjOp n u) v = star (ip v (shiftAdjOp n u)) := (ip_conj_symm _ _).symm
    _ = star (ip (shiftOp n v) u) := by rw [shiftOp_adjoint]
    _ = ip u (shiftOp n v) := ip_conj_symm _ _

lemma clockOp_clockAdjOp (f : ZMod n → ℂ) : clockOp n (clockAdjOp n f) = f := by
  ext x
  simp only [clockOp, clockAdjOp, LinearMap.coe_mk, AddHom.coe_mk, clockZ]
  rw [← mul_assoc, stdAddChar_mul_conj, one_mul]

lemma clockAdjOp_clockOp (f : ZMod n → ℂ) : clockAdjOp n (clockOp n f) = f := by
  ext x
  simp only [clockOp, clockAdjOp, LinearMap.coe_mk, AddHom.coe_mk, clockZ]
  rw [← mul_assoc, stdAddChar_conj_mul, one_mul]

lemma shiftOp_shiftAdjOp (f : ZMod n → ℂ) : shiftOp n (shiftAdjOp n f) = f := by
  ext x
  simp [shiftOp, shiftAdjOp, shiftS]

lemma shiftAdjOp_shiftOp (f : ZMod n → ℂ) : shiftAdjOp n (shiftOp n f) = f := by
  ext x
  simp [shiftOp, shiftAdjOp, shiftS]

lemma posObs_hermitian : IsHermitianOp (posObs n) := by
  intro u v
  simp only [posObs, LinearMap.smul_apply, LinearMap.add_apply]
  rw [ip_smul_left, ip_smul_right, ip_add_left, ip_add_right,
    clockOp_adjoint, clockOp_adjoint']
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  ring

lemma momObs_hermitian : IsHermitianOp (momObs n) := by
  intro u v
  simp only [momObs, LinearMap.smul_apply, LinearMap.add_apply]
  rw [ip_smul_left, ip_smul_right, ip_add_left, ip_add_right,
    shiftOp_adjoint, shiftOp_adjoint']
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  ring

lemma posObs_apply (f : ZMod n → ℂ) (x : ZMod n) :
    posObs n f x = (Real.cos (2 * Real.pi * (x.val : ℝ) / n) : ℂ) * f x := by
  simp only [posObs, LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, clockOp, clockAdjOp, LinearMap.coe_mk, AddHom.coe_mk, clockZ]
  have h := stdAddChar_add_conj n x
  calc
    (1 / 2 : ℂ) * (ZMod.stdAddChar x * f x + star (ZMod.stdAddChar x) * f x)
        = ((ZMod.stdAddChar x + star (ZMod.stdAddChar x)) / 2) * f x := by ring
    _ = (Real.cos (2 * Real.pi * (x.val : ℝ) / n) : ℂ) * f x := by rw [h]

lemma momObs_apply (f : ZMod n → ℂ) (x : ZMod n) :
    momObs n f x = (1 / 2 : ℂ) * (f (x + 1) + f (x - 1)) := by
  simp only [momObs, LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, shiftOp, shiftAdjOp, LinearMap.coe_mk, AddHom.coe_mk, shiftS]

/-- The Weyl relation `S Z = w Z S` from `KinematicsOnTheWalk.weyl_relation`. -/
lemma weyl_SZ :
    shiftOp n ∘ₗ clockOp n = wN n • (clockOp n ∘ₗ shiftOp n) := by
  apply LinearMap.ext
  intro f
  funext x
  exact congrFun (weyl_relation n f) x

/-- `S Z† = w̄ Z† S`, deduced from `weyl_SZ` and unitarity. -/
lemma weyl_SZd :
    shiftOp n ∘ₗ clockAdjOp n = star (wN n) • (clockAdjOp n ∘ₗ shiftOp n) := by
  apply LinearMap.ext
  intro f
  funext x
  have h := congrFun (congrArg (fun M => clockAdjOp n (M (clockAdjOp n f))) (weyl_SZ n)) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    clockOp_clockAdjOp, map_smul, clockAdjOp_clockOp] at h
  have hw : star (wN n) * wN n = 1 := stdAddChar_conj_mul n 1
  calc
    (shiftOp n ∘ₗ clockAdjOp n) f x
        = (star (wN n) * wN n) * shiftOp n (clockAdjOp n f) x := by rw [hw, one_mul]; rfl
    _ = star (wN n) * (wN n * shiftOp n (clockAdjOp n f) x) := by ring
    _ = (star (wN n) • (clockAdjOp n ∘ₗ shiftOp n)) f x := by rw [← h]; rfl

/-- `S† Z = w̄ Z S†`, deduced from `weyl_SZ` and unitarity. -/
lemma weyl_SdZ :
    shiftAdjOp n ∘ₗ clockOp n = star (wN n) • (clockOp n ∘ₗ shiftAdjOp n) := by
  apply LinearMap.ext
  intro f
  funext x
  have h := congrFun (congrArg (fun M => shiftAdjOp n (M (shiftAdjOp n f))) (weyl_SZ n)) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    shiftAdjOp_shiftOp, map_smul, shiftOp_shiftAdjOp] at h
  have hw : star (wN n) * wN n = 1 := stdAddChar_conj_mul n 1
  calc
    (shiftAdjOp n ∘ₗ clockOp n) f x
        = (star (wN n) * wN n) * shiftAdjOp n (clockOp n f) x := by rw [hw, one_mul]; rfl
    _ = star (wN n) * (wN n * shiftAdjOp n (clockOp n f) x) := by ring
    _ = (star (wN n) • (clockOp n ∘ₗ shiftAdjOp n)) f x := by rw [← h]; rfl

/-- `S† Z† = w Z† S†`, deduced from `weyl_SZd` and unitarity. -/
lemma weyl_SdZd :
    shiftAdjOp n ∘ₗ clockAdjOp n = wN n • (clockAdjOp n ∘ₗ shiftAdjOp n) := by
  apply LinearMap.ext
  intro f
  funext x
  have h := congrFun (congrArg (fun M => shiftAdjOp n (M (shiftAdjOp n f))) (weyl_SZd n)) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    shiftAdjOp_shiftOp, map_smul, shiftOp_shiftAdjOp] at h
  have hw : wN n * star (wN n) = 1 := stdAddChar_mul_conj n 1
  calc
    (shiftAdjOp n ∘ₗ clockAdjOp n) f x
        = (wN n * star (wN n)) * shiftAdjOp n (clockAdjOp n f) x := by rw [hw, one_mul]; rfl
    _ = wN n * (star (wN n) * shiftAdjOp n (clockAdjOp n f) x) := by ring
    _ = (wN n • (clockAdjOp n ∘ₗ shiftAdjOp n)) f x := by rw [← h]; rfl

/-- Explicit commutator `[posObs n, momObs n]` derived from `weyl_relation`. -/
theorem commutator_1d_weyl :
    commutator (posObs n) (momObs n) =
      (1 / 4 : ℂ) •
        ((1 - wN n) • (clockOp n ∘ₗ shiftOp n) +
         (1 - star (wN n)) • (clockAdjOp n ∘ₗ shiftOp n) +
         (1 - star (wN n)) • (clockOp n ∘ₗ shiftAdjOp n) +
         (1 - wN n) • (clockAdjOp n ∘ₗ shiftAdjOp n)) := by
  have h1 := weyl_SZ n
  have h2 := weyl_SZd n
  have h3 := weyl_SdZ n
  have h4 := weyl_SdZd n
  apply LinearMap.ext
  intro f
  funext x
  have e1 := congrFun (congrArg (fun M => M f) h1) x
  have e2 := congrFun (congrArg (fun M => M f) h2) x
  have e3 := congrFun (congrArg (fun M => M f) h3) x
  have e4 := congrFun (congrArg (fun M => M f) h4) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  simp only [commutator, posObs, momObs, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, map_smul, map_add]
  rw [e1, e2, e3, e4]
  ring

/-- Entrywise real skew-symmetric action of `[posObs n, momObs n]`. -/
theorem commutator_1d_apply (f : ZMod n → ℂ) (x : ZMod n) :
    commutator (posObs n) (momObs n) f x =
      (((Real.cos (2 * Real.pi * (x.val : ℝ) / n) -
          Real.cos (2 * Real.pi * ((x + 1).val : ℝ) / n)) / 2 : ℝ) : ℂ) * f (x + 1) +
      (((Real.cos (2 * Real.pi * (x.val : ℝ) / n) -
          Real.cos (2 * Real.pi * ((x - 1).val : ℝ) / n)) / 2 : ℝ) : ℂ) * f (x - 1) := by
  have h1 : ((posObs n).comp (momObs n) - (momObs n).comp (posObs n)) f x =
      posObs n (momObs n f) x - momObs n (posObs n f) x := rfl
  change ((posObs n).comp (momObs n) - (momObs n).comp (posObs n)) f x = _
  rw [h1, posObs_apply, momObs_apply, momObs_apply, posObs_apply, posObs_apply]
  push_cast
  ring

end Ring1D

/-! ### 3. 4-axis place space `RT.Place n → ℂ` and Weyl commutator -/

section Place4D

variable (n : ℕ) [NeZero n]

/-- Clock operator `Z_i` along axis `i : Fin 4` on `RT.Place n → ℂ`. -/
noncomputable def clockAxisOp (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) where
  toFun f v := ZMod.stdAddChar (v i) * f v
  map_add' f g := by ext v; simp [mul_add]
  map_smul' c f := by ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Adjoint `Z_i†` along axis `i : Fin 4` on `RT.Place n → ℂ`. -/
noncomputable def clockAxisAdjOp (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) where
  toFun f v := star (ZMod.stdAddChar (v i)) * f v
  map_add' f g := by ext v; simp [mul_add]
  map_smul' c f := by ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Shift operator `S_i` along `RT.ei n i` on `RT.Place n → ℂ`. -/
def shiftAxisOp (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) where
  toFun f v := f (v + ei n i)
  map_add' f g := by ext v; simp
  map_smul' c f := by ext v; simp

/-- Adjoint `S_i†` along `-RT.ei n i` on `RT.Place n → ℂ`. -/
def shiftAxisAdjOp (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) where
  toFun f v := f (v - ei n i)
  map_add' f g := by ext v; simp
  map_smul' c f := by ext v; simp

/-- Position cosine observable `C_i = (1/2)(Z_i + Z_i†)` along axis `i`. -/
noncomputable def posAxis (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) :=
  (1 / 2 : ℂ) • (clockAxisOp n i + clockAxisAdjOp n i)

/-- Momentum cosine observable `Σ_i = (1/2)(S_i + S_i†)` along axis `i`. -/
noncomputable def momAxis (i : Fin 4) : (Place n → ℂ) →ₗ[ℂ] (Place n → ℂ) :=
  (1 / 2 : ℂ) • (shiftAxisOp n i + shiftAxisAdjOp n i)

lemma clockAxisOp_adjoint (i : Fin 4) (u v : Place n → ℂ) :
    ip (clockAxisOp n i u) v = ip u (clockAxisAdjOp n i v) := by
  simp only [ip, clockAxisOp, clockAxisAdjOp, LinearMap.coe_mk, AddHom.coe_mk, star_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma clockAxisOp_adjoint' (i : Fin 4) (u v : Place n → ℂ) :
    ip (clockAxisAdjOp n i u) v = ip u (clockAxisOp n i v) := by
  calc
    ip (clockAxisAdjOp n i u) v = star (ip v (clockAxisAdjOp n i u)) := (ip_conj_symm _ _).symm
    _ = star (ip (clockAxisOp n i v) u) := by rw [clockAxisOp_adjoint]
    _ = ip u (clockAxisOp n i v) := ip_conj_symm _ _

lemma shiftAxisOp_adjoint (i : Fin 4) (u v : Place n → ℂ) :
    ip (shiftAxisOp n i u) v = ip u (shiftAxisAdjOp n i v) := by
  simp only [ip, shiftAxisOp, shiftAxisAdjOp, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fintype.sum_equiv (Equiv.addRight (ei n i)) _ _ fun v => ?_
  simp [add_sub_cancel_right]

lemma shiftAxisOp_adjoint' (i : Fin 4) (u v : Place n → ℂ) :
    ip (shiftAxisAdjOp n i u) v = ip u (shiftAxisOp n i v) := by
  calc
    ip (shiftAxisAdjOp n i u) v = star (ip v (shiftAxisAdjOp n i u)) := (ip_conj_symm _ _).symm
    _ = star (ip (shiftAxisOp n i v) u) := by rw [shiftAxisOp_adjoint]
    _ = ip u (shiftAxisOp n i v) := ip_conj_symm _ _

lemma clockAxisOp_clockAxisAdjOp (i : Fin 4) (f : Place n → ℂ) :
    clockAxisOp n i (clockAxisAdjOp n i f) = f := by
  ext v
  simp only [clockAxisOp, clockAxisAdjOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, stdAddChar_mul_conj, one_mul]

lemma clockAxisAdjOp_clockAxisOp (i : Fin 4) (f : Place n → ℂ) :
    clockAxisAdjOp n i (clockAxisOp n i f) = f := by
  ext v
  simp only [clockAxisOp, clockAxisAdjOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, stdAddChar_conj_mul, one_mul]

lemma shiftAxisOp_shiftAxisAdjOp (i : Fin 4) (f : Place n → ℂ) :
    shiftAxisOp n i (shiftAxisAdjOp n i f) = f := by
  ext v
  simp [shiftAxisOp, shiftAxisAdjOp]

lemma shiftAxisAdjOp_shiftAxisOp (i : Fin 4) (f : Place n → ℂ) :
    shiftAxisAdjOp n i (shiftAxisOp n i f) = f := by
  ext v
  simp [shiftAxisOp, shiftAxisAdjOp]

lemma posAxis_hermitian (i : Fin 4) : IsHermitianOp (posAxis n i) := by
  intro u v
  simp only [posAxis, LinearMap.smul_apply, LinearMap.add_apply]
  rw [ip_smul_left, ip_smul_right, ip_add_left, ip_add_right,
    clockAxisOp_adjoint, clockAxisOp_adjoint']
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  ring

lemma momAxis_hermitian (i : Fin 4) : IsHermitianOp (momAxis n i) := by
  intro u v
  simp only [momAxis, LinearMap.smul_apply, LinearMap.add_apply]
  rw [ip_smul_left, ip_smul_right, ip_add_left, ip_add_right,
    shiftAxisOp_adjoint, shiftAxisOp_adjoint']
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  ring

lemma posAxis_apply (i : Fin 4) (f : Place n → ℂ) (v : Place n) :
    posAxis n i f v = (Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) * f v := by
  simp only [posAxis, LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, clockAxisOp, clockAxisAdjOp, LinearMap.coe_mk, AddHom.coe_mk]
  have h := stdAddChar_add_conj n (v i)
  calc
    (1 / 2 : ℂ) * (ZMod.stdAddChar (v i) * f v + star (ZMod.stdAddChar (v i)) * f v)
        = ((ZMod.stdAddChar (v i) + star (ZMod.stdAddChar (v i))) / 2) * f v := by ring
    _ = (Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) * f v := by rw [h]

lemma weyl_axis_SZ (i : Fin 4) :
    shiftAxisOp n i ∘ₗ clockAxisOp n i = wN n • (clockAxisOp n i ∘ₗ shiftAxisOp n i) := by
  apply LinearMap.ext
  intro f
  funext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    shiftAxisOp, clockAxisOp, LinearMap.coe_mk, AddHom.coe_mk, ei, Pi.add_apply,
    Pi.single_eq_same, AddChar.map_add_eq_mul, wN]
  ring

lemma weyl_axis_SZd (i : Fin 4) :
    shiftAxisOp n i ∘ₗ clockAxisAdjOp n i =
      star (wN n) • (clockAxisAdjOp n i ∘ₗ shiftAxisOp n i) := by
  apply LinearMap.ext
  intro f
  funext v
  have h := congrFun
    (congrArg (fun M => clockAxisAdjOp n i (M (clockAxisAdjOp n i f))) (weyl_axis_SZ n i)) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    clockAxisOp_clockAxisAdjOp, map_smul, clockAxisAdjOp_clockAxisOp] at h
  have hw : star (wN n) * wN n = 1 := stdAddChar_conj_mul n 1
  calc
    (shiftAxisOp n i ∘ₗ clockAxisAdjOp n i) f v
        = (star (wN n) * wN n) * shiftAxisOp n i (clockAxisAdjOp n i f) v := by rw [hw, one_mul]; rfl
    _ = star (wN n) * (wN n * shiftAxisOp n i (clockAxisAdjOp n i f) v) := by ring
    _ = (star (wN n) • (clockAxisAdjOp n i ∘ₗ shiftAxisOp n i)) f v := by rw [← h]; rfl

lemma weyl_axis_SdZ (i : Fin 4) :
    shiftAxisAdjOp n i ∘ₗ clockAxisOp n i =
      star (wN n) • (clockAxisOp n i ∘ₗ shiftAxisAdjOp n i) := by
  apply LinearMap.ext
  intro f
  funext v
  have h := congrFun
    (congrArg (fun M => shiftAxisAdjOp n i (M (shiftAxisAdjOp n i f))) (weyl_axis_SZ n i)) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    shiftAxisAdjOp_shiftAxisOp, map_smul, shiftAxisOp_shiftAxisAdjOp] at h
  have hw : star (wN n) * wN n = 1 := stdAddChar_conj_mul n 1
  calc
    (shiftAxisAdjOp n i ∘ₗ clockAxisOp n i) f v
        = (star (wN n) * wN n) * shiftAxisAdjOp n i (clockAxisOp n i f) v := by rw [hw, one_mul]; rfl
    _ = star (wN n) * (wN n * shiftAxisAdjOp n i (clockAxisOp n i f) v) := by ring
    _ = (star (wN n) • (clockAxisOp n i ∘ₗ shiftAxisAdjOp n i)) f v := by rw [← h]; rfl

lemma weyl_axis_SdZd (i : Fin 4) :
    shiftAxisAdjOp n i ∘ₗ clockAxisAdjOp n i =
      wN n • (clockAxisAdjOp n i ∘ₗ shiftAxisAdjOp n i) := by
  apply LinearMap.ext
  intro f
  funext v
  have h := congrFun
    (congrArg (fun M => shiftAxisAdjOp n i (M (shiftAxisAdjOp n i f))) (weyl_axis_SZd n i)) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    shiftAxisAdjOp_shiftAxisOp, map_smul, shiftAxisOp_shiftAxisAdjOp] at h
  have hw : wN n * star (wN n) = 1 := stdAddChar_mul_conj n 1
  calc
    (shiftAxisAdjOp n i ∘ₗ clockAxisAdjOp n i) f v
        = (wN n * star (wN n)) * shiftAxisAdjOp n i (clockAxisAdjOp n i f) v := by rw [hw, one_mul]; rfl
    _ = wN n * (star (wN n) * shiftAxisAdjOp n i (clockAxisAdjOp n i f) v) := by ring
    _ = (wN n • (clockAxisAdjOp n i ∘ₗ shiftAxisAdjOp n i)) f v := by rw [← h]; rfl

/-- Explicit 4-axis commutator `[posAxis n i, momAxis n i]` from the Weyl relation. -/
theorem commutator_4d_weyl (i : Fin 4) :
    commutator (posAxis n i) (momAxis n i) =
      (1 / 4 : ℂ) •
        ((1 - wN n) • (clockAxisOp n i ∘ₗ shiftAxisOp n i) +
         (1 - star (wN n)) • (clockAxisAdjOp n i ∘ₗ shiftAxisOp n i) +
         (1 - star (wN n)) • (clockAxisOp n i ∘ₗ shiftAxisAdjOp n i) +
         (1 - wN n) • (clockAxisAdjOp n i ∘ₗ shiftAxisAdjOp n i)) := by
  have h1 := weyl_axis_SZ n i
  have h2 := weyl_axis_SZd n i
  have h3 := weyl_axis_SdZ n i
  have h4 := weyl_axis_SdZd n i
  apply LinearMap.ext
  intro f
  funext v
  have e1 := congrFun (congrArg (fun M => M f) h1) v
  have e2 := congrFun (congrArg (fun M => M f) h2) v
  have e3 := congrFun (congrArg (fun M => M f) h3) v
  have e4 := congrFun (congrArg (fun M => M f) h4) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  simp only [commutator, posAxis, momAxis, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, map_smul, map_add]
  rw [e1, e2, e3, e4]
  ring

end Place4D

/-! ### 4. Plane-wave eigenstates (`CB.boxWave` and complex `boxPlaneWave`) -/

section PlaneWaves

variable (n : ℕ) [NeZero n]

lemma variance_eq_zero_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (_hA : IsHermitianOp A)
    {ψ : ι → ℂ} (hψ : normSq ψ = 1) (lam : ℝ) (heig : A ψ = (lam : ℂ) • ψ) :
    variance A ψ = 0 := by
  have h1 : ip ψ (A ψ) = (lam : ℂ) := by
    rw [heig, ip_smul_right, ip_self_eq_normSq, hψ]
    simp
  have h2 : ip ψ (A (A ψ)) = ((lam ^ 2 : ℝ) : ℂ) := by
    rw [heig, LinearMap.map_smul, heig, ip_smul_right, ip_smul_right,
      ip_self_eq_normSq, hψ]
    push_cast
    ring
  unfold variance expVal
  rw [h1, h2]
  simp [-Complex.ofReal_pow]

/-- Real `CB.boxWave` cast to `ℂ` on `RT.Place n → ℂ`. -/
noncomputable def boxWaveℂ (m : Fin 4 → ℤ) (φ : ℝ) : Place n → ℂ :=
  fun v => (boxWave n m φ v : ℂ)

/-- Every real `CB.boxWave` is an exact eigenvector of `momAxis n i` with eigenvalue
`cos (CB.Pm n m i)`. -/
theorem boxWave_mom_eigen (m : Fin 4 → ℤ) (φ : ℝ) (i : Fin 4) :
    momAxis n i (boxWaveℂ n m φ) = (Real.cos (Pm n m i) : ℂ) • boxWaveℂ n m φ := by
  ext v
  simp only [momAxis, LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, shiftAxisOp, shiftAxisAdjOp, LinearMap.coe_mk, AddHom.coe_mk, boxWaveℂ]
  have hs := box_shift (n := n) m φ v i
  let z : Fin 4 → ℤ := fun j => ((v j).val : ℤ)
  have h1 : boxWave n m φ (v + ei n i) =
      Real.cos (Physics.SpaceTime.DispersionFromRule.arg (Pm n m) φ z + Pm n m i) := by
    rw [hs.1]
    unfold Physics.SpaceTime.DispersionFromRule.cw
    rw [Physics.SpaceTime.DispersionFromRule.arg_add]
  have h2 : boxWave n m φ (v - ei n i) =
      Real.cos (Physics.SpaceTime.DispersionFromRule.arg (Pm n m) φ z - Pm n m i) := by
    rw [hs.2]
    unfold Physics.SpaceTime.DispersionFromRule.cw
    rw [Physics.SpaceTime.DispersionFromRule.arg_sub]
  have h0 : boxWave n m φ v =
      Real.cos (Physics.SpaceTime.DispersionFromRule.arg (Pm n m) φ z) := rfl
  rw [h1, h2, h0]
  have hcos : (1 / 2 : ℝ) *
      (Real.cos (Physics.SpaceTime.DispersionFromRule.arg (Pm n m) φ z + Pm n m i) +
       Real.cos (Physics.SpaceTime.DispersionFromRule.arg (Pm n m) φ z - Pm n m i)) =
      Real.cos (Pm n m i) *
        Real.cos (Physics.SpaceTime.DispersionFromRule.arg (Pm n m) φ z) := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  have hcosC := congrArg (fun r : ℝ => (r : ℂ)) hcos
  simpa [Complex.ofReal_mul, Complex.ofReal_add] using hcosC

/-- Any normalized scalar multiple of `CB.boxWave` has `Var(momAxis n i) = 0`. -/
theorem boxWave_variance_zero (m : Fin 4 → ℤ) (φ : ℝ) (c : ℂ) (i : Fin 4)
    (hc : normSq (c • boxWaveℂ n m φ) = 1) :
    variance (momAxis n i) (c • boxWaveℂ n m φ) = 0 := by
  refine variance_eq_zero_of_eigen (momAxis_hermitian n i) hc (Real.cos (Pm n m i)) ?_
  rw [LinearMap.map_smul, boxWave_mom_eigen, smul_comm]

/-- A normalized real `CB.boxWave` exists for every momentum `m` (e.g. at `φ = 0`). -/
theorem boxWave_normalized_exists (m : Fin 4 → ℤ) :
    ∃ c : ℂ, normSq (c • boxWaveℂ n m 0) = 1 := by
  have hpos : 0 < normSq (boxWaveℂ n m 0) := by
    unfold normSq
    have h0 : ‖boxWaveℂ n m 0 (0 : Place n)‖ ^ 2 = 1 := by
      simp [boxWaveℂ, boxWave_nonzero]
    have hle : ‖boxWaveℂ n m 0 (0 : Place n)‖ ^ 2 ≤
        ∑ v : Place n, ‖boxWaveℂ n m 0 v‖ ^ 2 :=
      Finset.single_le_sum (f := fun v : Place n => ‖boxWaveℂ n m 0 v‖ ^ 2)
        (fun v _ => sq_nonneg _) (Finset.mem_univ (0 : Place n))
    linarith
  let r : ℝ := (Real.sqrt (normSq (boxWaveℂ n m 0)))⁻¹
  refine ⟨(r : ℂ), ?_⟩
  unfold normSq
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  have hsq : ‖(r : ℂ)‖ ^ 2 = (normSq (boxWaveℂ n m 0))⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt hpos.le]
  rw [hsq]
  change (normSq (boxWaveℂ n m 0))⁻¹ * normSq (boxWaveℂ n m 0) = 1
  exact inv_mul_cancel₀ hpos.ne'

/-- Complex momentum eigenstate on `RT.Place n` with box momentum `CB.Pm n m`. -/
noncomputable def boxPlaneWave (m : Fin 4 → ℤ) : Place n → ℂ :=
  fun v => ((n : ℂ) ^ 2)⁻¹ * ∏ j : Fin 4, ZMod.stdAddChar ((m j : ZMod n) * v j)

lemma boxPlaneWave_eq_exp (m : Fin 4 → ℤ) (v : Place n) :
    boxPlaneWave n m v =
      ((n : ℂ) ^ 2)⁻¹ *
        Complex.exp (Complex.I * ∑ j : Fin 4, (Pm n m j : ℂ) * ((v j).val : ℝ)) := by
  unfold boxPlaneWave
  congr 1
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcoe : ((m j : ZMod n) * v j) = (((m j * ((v j).val : ℤ)) : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcoe, ZMod.stdAddChar_coe]
  congr 1
  unfold Pm
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp

lemma boxPlaneWave_normSq_at (m : Fin 4 → ℤ) (v : Place n) :
    ‖boxPlaneWave n m v‖ ^ 2 = (1 : ℝ) / (n : ℝ) ^ 4 := by
  unfold boxPlaneWave
  rw [norm_mul, Complex.norm_prod]
  have hprod : ∏ j : Fin 4, ‖ZMod.stdAddChar ((m j : ZMod n) * v j)‖ = 1 := by
    refine Finset.prod_eq_one fun j _ => stdAddChar_norm n _
  have hinv : ‖(((n : ℂ) ^ 2)⁻¹)‖ = ((n : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  rw [hprod, mul_one, hinv, inv_pow, ← pow_mul]
  norm_num

lemma boxPlaneWave_normSq (m : Fin 4 → ℤ) :
    normSq (boxPlaneWave n m) = 1 := by
  unfold normSq
  simp only [boxPlaneWave_normSq_at, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Place n) : ℝ) = (n : ℝ) ^ 4 := by
    simp [Place, ZMod.card]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [hcard]
  field_simp

lemma boxPlaneWave_shift_eigen (m : Fin 4 → ℤ) (i : Fin 4) :
    shiftAxisOp n i (boxPlaneWave n m) =
      Complex.exp (Complex.I * (Pm n m i : ℂ)) • boxPlaneWave n m := by
  ext v
  simp only [shiftAxisOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    boxPlaneWave]
  have hprod : ∏ j : Fin 4, ZMod.stdAddChar ((m j : ZMod n) * (v + ei n i) j) =
      ZMod.stdAddChar (m i : ZMod n) *
        ∏ j : Fin 4, ZMod.stdAddChar ((m j : ZMod n) * v j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => ZMod.stdAddChar ((m j : ZMod n) * v j))
        (Finset.mem_univ i)]
    have hi : ZMod.stdAddChar ((m i : ZMod n) * (v + ei n i) i) =
        ZMod.stdAddChar (m i : ZMod n) * ZMod.stdAddChar ((m i : ZMod n) * v i) := by
      simp only [ei, Pi.add_apply, Pi.single_eq_same, mul_add, mul_one, AddChar.map_add_eq_mul]
      ring
    have hrest : ∏ j ∈ Finset.univ.erase i, ZMod.stdAddChar ((m j : ZMod n) * (v + ei n i) j) =
        ∏ j ∈ Finset.univ.erase i, ZMod.stdAddChar ((m j : ZMod n) * v j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [ei, Pi.add_apply, Pi.single_eq_of_ne hne]
    rw [hi, hrest]
    ring
  have hphase : ZMod.stdAddChar (m i : ZMod n) = Complex.exp (Complex.I * (Pm n m i : ℂ)) := by
    rw [ZMod.stdAddChar_coe]
    unfold Pm
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    push_cast
    congr 1
    field_simp
  rw [hprod, hphase]
  ring

lemma boxPlaneWave_shiftAdj_eigen (m : Fin 4 → ℤ) (i : Fin 4) :
    shiftAxisAdjOp n i (boxPlaneWave n m) =
      Complex.exp (-(Complex.I * (Pm n m i : ℂ))) • boxPlaneWave n m := by
  have h1 := congrArg (shiftAxisAdjOp n i) (boxPlaneWave_shift_eigen n m i)
  have hL : shiftAxisAdjOp n i (shiftAxisOp n i (boxPlaneWave n m)) = boxPlaneWave n m :=
    shiftAxisAdjOp_shiftAxisOp n i (boxPlaneWave n m)
  rw [hL, LinearMap.map_smul] at h1
  have h2 := congrArg (fun u => Complex.exp (-(Complex.I * (Pm n m i : ℂ))) • u) h1
  rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h2
  exact h2.symm

theorem boxPlaneWave_mom_eigen (m : Fin 4 → ℤ) (i : Fin 4) :
    momAxis n i (boxPlaneWave n m) =
      (Real.cos (Pm n m i) : ℂ) • boxPlaneWave n m := by
  simp only [momAxis, LinearMap.smul_apply, LinearMap.add_apply,
    boxPlaneWave_shift_eigen, boxPlaneWave_shiftAdj_eigen]
  ext v
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hcos : (1 / 2 : ℂ) *
      (Complex.exp (Complex.I * (Pm n m i : ℂ)) +
        Complex.exp (-(Complex.I * (Pm n m i : ℂ)))) =
      (Real.cos (Pm n m i) : ℂ) := by
    have hexp1 : Complex.exp (Complex.I * (Pm n m i : ℂ)) =
        Complex.exp ((Pm n m i : ℂ) * Complex.I) := by congr 1; ring
    have hexp2 : Complex.exp (-(Complex.I * (Pm n m i : ℂ))) =
        Complex.exp (((-(Pm n m i) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  calc
    (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (Pm n m i : ℂ)) * boxPlaneWave n m v +
         Complex.exp (-(Complex.I * (Pm n m i : ℂ))) * boxPlaneWave n m v)
        = ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (Pm n m i : ℂ)) +
            Complex.exp (-(Complex.I * (Pm n m i : ℂ))))) * boxPlaneWave n m v := by ring
    _ = (Real.cos (Pm n m i) : ℂ) * boxPlaneWave n m v := by rw [hcos]

theorem boxPlaneWave_mom_variance (m : Fin 4 → ℤ) (i : Fin 4) :
    variance (momAxis n i) (boxPlaneWave n m) = 0 :=
  variance_eq_zero_of_eigen (momAxis_hermitian n i) (boxPlaneWave_normSq n m)
    (Real.cos (Pm n m i)) (boxPlaneWave_mom_eigen n m i)

/-! #### Uniform position variance `Var(C_i) = 1/2` for `n ≥ 3` -/

lemma sum_stdAddChar_mul (k : ZMod n) (hk : k ≠ 0) :
    ∑ x : ZMod n, ZMod.stdAddChar (k * x) = 0 := by
  let S : ℂ := ∑ x : ZMod n, ZMod.stdAddChar (k * x)
  have hshift : ∑ x : ZMod n, ZMod.stdAddChar (k * (x + 1)) = S :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun _ => rfl
  have hmul : ∑ x : ZMod n, ZMod.stdAddChar (k * (x + 1)) = ZMod.stdAddChar k * S := by
    have : ∀ x : ZMod n, ZMod.stdAddChar (k * (x + 1)) =
        ZMod.stdAddChar k * ZMod.stdAddChar (k * x) := fun x => by
      rw [mul_add, mul_one, AddChar.map_add_eq_mul, mul_comm]
    calc
      ∑ x : ZMod n, ZMod.stdAddChar (k * (x + 1))
          = ∑ x : ZMod n, ZMod.stdAddChar k * ZMod.stdAddChar (k * x) :=
        Finset.sum_congr rfl fun x _ => this x
      _ = ZMod.stdAddChar k * S := (Finset.mul_sum _ _ _).symm
  have h0 : (1 - ZMod.stdAddChar k) * S = 0 := by
    have hEq : S = ZMod.stdAddChar k * S := hshift.symm.trans hmul
    linear_combination hEq
  have hne : 1 - ZMod.stdAddChar k ≠ 0 := by
    intro heq
    have h1 : ZMod.stdAddChar k = ZMod.stdAddChar (0 : ZMod n) := by
      rw [AddChar.map_zero_eq_one]
      exact (sub_eq_zero.mp heq).symm
    exact hk (ZMod.injective_stdAddChar h1)
  exact (mul_eq_zero.mp h0).resolve_left hne

lemma sum_cos_zmod (hn2 : 2 ≤ n) :
    ∑ x : ZMod n, Real.cos (2 * Real.pi * (x.val : ℝ) / n) = 0 := by
  have hk1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have hS := sum_stdAddChar_mul n 1 hk1
  simp only [one_mul] at hS
  have hre := congrArg Complex.re hS
  simp only [Complex.re_sum, Complex.zero_re] at hre
  refine (Finset.sum_congr rfl fun x _ => ?_).trans hre
  have hc := stdAddChar_add_conj n x
  have hre' := congrArg Complex.re hc
  simp only [Complex.ofReal_re, Complex.div_ofNat_re, Complex.add_re, star_def,
    Complex.conj_re] at hre'
  linarith

lemma sum_cos_sq_zmod (hn3 : 3 ≤ n) :
    ∑ x : ZMod n, Real.cos (2 * Real.pi * (x.val : ℝ) / n) ^ 2 = (n : ℝ) / 2 := by
  have hk2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h)
    have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hS2 := sum_stdAddChar_mul n 2 hk2
  have hre2 : ∑ x : ZMod n, Real.cos (2 * (2 * Real.pi * (x.val : ℝ) / n)) = 0 := by
    have hre := congrArg Complex.re hS2
    simp only [Complex.re_sum, Complex.zero_re] at hre
    refine (Finset.sum_congr rfl fun x _ => ?_).trans hre
    have hcoe : ((2 : ZMod n) * x) = (((2 * (x.val : ℤ)) : ℤ) : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hcoe, ZMod.stdAddChar_coe]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((2 * (x.val : ℤ) : ℤ) : ℂ) / n) =
        Complex.exp (((2 * (2 * Real.pi * (x.val : ℝ) / n) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
  have hsq : ∀ x : ZMod n,
      Real.cos (2 * Real.pi * (x.val : ℝ) / n) ^ 2 =
        1 / 2 + (1 / 2) * Real.cos (2 * (2 * Real.pi * (x.val : ℝ) / n)) := fun x => by
    rw [Real.cos_sq]
    ring
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hre2, mul_zero, add_zero, ZMod.card]
  ring

lemma sum_place_coord (i : Fin 4) (g : ZMod n → ℝ) :
    ∑ v : Place n, g (v i) = (n : ℝ) ^ 3 * ∑ x : ZMod n, g x := by
  let e : Place n ≃ ZMod n × (Fin 3 → ZMod n) :=
    (Fin.insertNthEquiv (fun _ : Fin 4 => ZMod n) i).symm
  rw [Fintype.sum_equiv e _ (fun p => g p.1) (fun v => by
    simp [e, Fin.insertNthEquiv])]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin 3 → ZMod n) : ℝ) = (n : ℝ) ^ 3 := by
    simp [ZMod.card]
  have hsum : ∑ x : ZMod n, (n : ℝ) ^ 3 * g x = (n : ℝ) ^ 3 * ∑ x : ZMod n, g x := by
    rw [Finset.mul_sum]
  rw [← hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hcard]

theorem boxPlaneWave_pos_variance (hn3 : 3 ≤ n) (m : Fin 4 → ℤ) (i : Fin 4) :
    variance (posAxis n i) (boxPlaneWave n m) = 1 / 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hexp : expVal (posAxis n i) (boxPlaneWave n m) = 0 := by
    unfold expVal ip
    simp only [posAxis_apply, Complex.re_sum]
    have hterm : ∀ v : Place n,
        (star (boxPlaneWave n m v) *
          ((Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) * boxPlaneWave n m v)).re =
          (1 / (n : ℝ) ^ 4) * Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) := by
      intro v
      have hmul : star (boxPlaneWave n m v) *
          ((Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) * boxPlaneWave n m v) =
          (Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) *
            (star (boxPlaneWave n m v) * boxPlaneWave n m v) := by ring
      have hc : star (boxPlaneWave n m v) * boxPlaneWave n m v =
          ((‖boxPlaneWave n m v‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hmul, hc, boxPlaneWave_normSq_at n m v, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_place_coord n i (fun x => Real.cos (2 * Real.pi * (x.val : ℝ) / n)),
      sum_cos_zmod n (by omega)]
    ring
  have hsq : (ip (boxPlaneWave n m) (posAxis n i (posAxis n i (boxPlaneWave n m)))).re = 1 / 2 := by
    unfold ip
    simp only [posAxis_apply, Complex.re_sum]
    have hterm : ∀ v : Place n,
        (star (boxPlaneWave n m v) *
          ((Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) *
            ((Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) * boxPlaneWave n m v))).re =
          (1 / (n : ℝ) ^ 4) * Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) ^ 2 := by
      intro v
      have hmul : star (boxPlaneWave n m v) *
          ((Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) *
            ((Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) : ℂ) * boxPlaneWave n m v)) =
          ((Real.cos (2 * Real.pi * ((v i).val : ℝ) / n) ^ 2 : ℝ) : ℂ) *
            (star (boxPlaneWave n m v) * boxPlaneWave n m v) := by
        push_cast; ring
      have hc : star (boxPlaneWave n m v) * boxPlaneWave n m v =
          ((‖boxPlaneWave n m v‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hmul, hc, boxPlaneWave_normSq_at n m v, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum,
      sum_place_coord n i (fun x => Real.cos (2 * Real.pi * (x.val : ℝ) / n) ^ 2),
      sum_cos_sq_zmod n hn3]
    field_simp
  unfold variance
  rw [hsq, hexp]
  norm_num

end PlaneWaves

/-! ### 5. Collecting theorem -/

/-- **Heisenberg uncertainty on the walk (CRY-091).**
1. On the 1D ring `ZMod n → ℂ` with `C = (Z + Z†)/2` (`clockZ`) and `Σ = (S + S†)/2`
   (`shiftS`): `[C, Σ]` is computed from `weyl_relation`, and every unit `ψ` obeys
   `Var_ψ(C) Var_ψ(Σ) ≥ (1/4) ‖⟨ψ, [C, Σ] ψ⟩‖²`.
2. On the 4-axis place space `RT.Place n → ℂ` along each link step `RT.ei n i`: the same Weyl
   commutator identity and Robertson inequality hold for every unit `ψ`.
3. On the momentum-eigenstate end: every normalized real `CB.boxWave n m φ` is an eigenvector of
   `momAxis n i` with `Var(momAxis n i) = 0`; every complex box plane wave `boxPlaneWave n m` has
   `Var(momAxis n i) = 0`, uniform position density `‖ψ v‖² = 1/n⁴`, and `Var(posAxis n i) = 1/2`
   for `n ≥ 3`. -/
theorem heisenberg_on_the_walk (n : ℕ) [NeZero n] :
    (commutator (posObs n) (momObs n) =
      (1 / 4 : ℂ) •
        ((1 - wN n) • (clockOp n ∘ₗ shiftOp n) +
         (1 - star (wN n)) • (clockAdjOp n ∘ₗ shiftOp n) +
         (1 - star (wN n)) • (clockOp n ∘ₗ shiftAdjOp n) +
         (1 - wN n) • (clockAdjOp n ∘ₗ shiftAdjOp n))) ∧
    (∀ ψ : ZMod n → ℂ, ∑ x : ZMod n, ‖ψ x‖ ^ 2 = 1 →
      (1 / 4 : ℝ) * ‖ip ψ (commutator (posObs n) (momObs n) ψ)‖ ^ 2 ≤
        variance (posObs n) ψ * variance (momObs n) ψ) ∧
    (∀ i : Fin 4, commutator (posAxis n i) (momAxis n i) =
      (1 / 4 : ℂ) •
        ((1 - wN n) • (clockAxisOp n i ∘ₗ shiftAxisOp n i) +
         (1 - star (wN n)) • (clockAxisAdjOp n i ∘ₗ shiftAxisOp n i) +
         (1 - star (wN n)) • (clockAxisOp n i ∘ₗ shiftAxisAdjOp n i) +
         (1 - wN n) • (clockAxisAdjOp n i ∘ₗ shiftAxisAdjOp n i))) ∧
    (∀ (i : Fin 4) (ψ : Place n → ℂ), ∑ v : Place n, ‖ψ v‖ ^ 2 = 1 →
      (1 / 4 : ℝ) * ‖ip ψ (commutator (posAxis n i) (momAxis n i) ψ)‖ ^ 2 ≤
        variance (posAxis n i) ψ * variance (momAxis n i) ψ) ∧
    (∀ (m : Fin 4 → ℤ) (φ : ℝ) (i : Fin 4),
      momAxis n i (boxWaveℂ n m φ) = (Real.cos (Pm n m i) : ℂ) • boxWaveℂ n m φ) ∧
    (∀ (m : Fin 4 → ℤ) (φ : ℝ) (c : ℂ) (i : Fin 4),
      ∑ v : Place n, ‖(c • boxWaveℂ n m φ) v‖ ^ 2 = 1 →
      variance (momAxis n i) (c • boxWaveℂ n m φ) = 0) ∧
    (∀ (m : Fin 4 → ℤ) (i : Fin 4),
      (∑ v : Place n, ‖boxPlaneWave n m v‖ ^ 2 = 1) ∧
      variance (momAxis n i) (boxPlaneWave n m) = 0 ∧
      (∀ v : Place n, ‖boxPlaneWave n m v‖ ^ 2 = (1 : ℝ) / (n : ℝ) ^ 4) ∧
      (3 ≤ n → variance (posAxis n i) (boxPlaneWave n m) = 1 / 2)) := by
  refine ⟨commutator_1d_weyl n, ?_, fun i => commutator_4d_weyl n i, ?_,
    fun m φ i => boxWave_mom_eigen n m φ i, fun m φ c i hc => boxWave_variance_zero n m φ c i hc,
    fun m i => ⟨boxPlaneWave_normSq n m, boxPlaneWave_mom_variance n m i,
      boxPlaneWave_normSq_at n m, fun hn3 => boxPlaneWave_pos_variance n hn3 m i⟩⟩
  · intro ψ hψ
    exact robertson_hermitian (posObs n) (momObs n) (posObs_hermitian n) (momObs_hermitian n) ψ hψ
  · intro i ψ hψ
    exact robertson_hermitian (posAxis n i) (momAxis n i)
      (posAxis_hermitian n i) (momAxis_hermitian n i) ψ hψ

#print axioms heisenberg_on_the_walk

end Physics.SpaceTime.HeisenbergOnTheWalk
