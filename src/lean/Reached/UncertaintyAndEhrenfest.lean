import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.SpinorAndDirac
import Physics.SpaceTime.WebBoostAndDwell
import Reached.QuantumFoundations
import Reached.LightConeAndLocality

/-!
# Clean-lattice Heisenberg-Robertson Uncertainty and `8D` / Spatial `Z_{12}` Ehrenfest Laws

**Records:** CRY-091, CRY-092, CRY-423, CRY-429
**Shows:**
- `Clean lattice Heisenberg Robertson And Ehrenfest 8 D` (`CRY-091`, `CRY-092`): General Robertson-Heisenberg uncertainty inequality on finite complex Hilbert spaces, explicit saturation on `E_{12}` spin-`1/2` `S_spin` and `DwellFlip_8D` `G0_8d`/`M_8d`, and discrete unitary Ehrenfest laws for `W_8d`.
- `Clean lattice Spatial Lattice Ehrenfest Force And Velocity On Z12` (`CRY-092` / `QUA-016`): Exact discrete tight-binding chain `H_chain`, position `X_chain`, momentum `P_chain`, velocity `i[H, X] = 2 P` and force `i[H, P] = -F(V)` commutators with interior boundary isolation on `Fin 12`, plus `DwellFlip_8D` `C8_u`.
**Does not show:**
- All physics labels (`Heisenberg-Robertson uncertainty`, `Ehrenfest law`, `velocity`, `force`, `potential`) denote shape, not a result. Zero comparisons with measured physical constants appear anywhere in this file.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/UncertaintyAndEhrenfest] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.UncertaintyAndEhrenfest

open Matrix BigOperators
open scoped Kronecker
open Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core Physics.Particles.SpinorAndDirac
  Physics.SpaceTime.WebBoostAndDwell Reached.QuantumFoundations
  Reached.LightConeAndLocality

/-! ## §3 Heisenberg-Robertson Uncertainty and Discrete `8D` Ehrenfest Law (`CRY-091`, `CRY-092`) -/

/-- Variance `‖(A - ⟨A⟩ I) ψ‖^2` for a Hermitian observable `A`. -/
noncomputable def varVal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (ψ : n → ℂ) : ℝ :=
  cNormSq ((A - (expVal A ψ : ℂ) • 1) *ᵥ ψ)

/-- Hermitian spin-`1/2` generators `S_a := i * J_a` on the `ℂ^4` factor of `E_{12}`. -/
noncomputable def S_spin (a : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Complex.I • J_su2 a

private lemma complex_cauchy_schwarz {n : Type*} [Fintype n] (u v : n → ℂ) :
    ‖cInner u v‖ ^ 2 ≤ cNormSq u * cNormSq v := by
  set a : ℝ := cNormSq u
  set b : ℝ := cNormSq v
  set z : ℂ := cInner u v
  have hb : 0 ≤ b := cNormSq_nonneg v
  rcases hb.eq_or_lt with hb0 | hbpos
  · have hv0 : v = 0 := by
      funext i
      by_contra hvi
      have hpos : 0 < cNormSq v := cNormSq_pos_of_ne_zero (fun h => hvi (congrFun h i))
      linarith
    have hz0 : z = 0 := by
      simp [z, hv0, cInner]
    rw [hz0, norm_zero, sq, zero_mul, ← hb0, mul_zero]
  · set w : n → ℂ := fun i => (b : ℂ) * u i - star z * v i
    have hcw : 0 ≤ cNormSq w := cNormSq_nonneg w
    have hcs_c : cInner w w = ((b * (a * b - ‖z‖ ^ 2) : ℝ) : ℂ) := by
      have hw_eq : w = (b : ℂ) • u - star z • v := by
        ext i; simp [w]
      have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      have hzz' : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, hzz]
      rw [hw_eq, cInner_sub_left, cInner_sub_right, cInner_sub_right,
        cInner_smul_left, cInner_smul_right, cInner_smul_left, cInner_smul_right,
        cInner_smul_left, cInner_smul_right, cInner_smul_left, cInner_smul_right,
        cInner_self_eq u, cInner_self_eq v,
        show cInner v u = star z from cInner_conj_symm u v,
        star_star, Complex.star_def, Complex.conj_ofReal]
      change (b : ℂ) * ((b : ℂ) * (a : ℂ)) - (b : ℂ) * (star z * z) -
          (z * ((b : ℂ) * star z) - z * (star z * (b : ℂ))) = _
      rw [hzz, show z * ((b : ℂ) * star z) = (b : ℂ) * (z * star z) by ring,
        show z * (star z * (b : ℂ)) = (b : ℂ) * (z * star z) by ring, hzz']
      push_cast; ring
    have hcw_re : cNormSq w = b * (a * b - ‖z‖ ^ 2) := by
      apply Complex.ofReal_injective
      rw [← cInner_self_eq, hcs_c]
    rw [hcw_re] at hcw
    have hdiff : 0 ≤ a * b - ‖z‖ ^ 2 := by
      nlinarith
    linarith

private lemma cInner_herm_real {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hAh : Aᴴ = A) (ψ : n → ℂ) :
    cInner ψ (A *ᵥ ψ) = ((expVal A ψ : ℝ) : ℂ) := by
  have hconj : star (cInner ψ (A *ᵥ ψ)) = cInner ψ (A *ᵥ ψ) := by
    rw [← cInner_conj_symm, cInner_adjoint A ψ ψ, hAh]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith

private lemma robertson_heisenberg {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hAh : Aᴴ = A) (hBh : Bᴴ = B) (ψ : n → ℂ) :
    (1 / 4 : ℝ) * ‖cInner ψ ((A * B - B * A) *ᵥ ψ)‖ ^ 2 ≤ varVal A ψ * varVal B ψ := by
  set μA : ℝ := expVal A ψ
  set μB : ℝ := expVal B ψ
  set A₀ : Matrix n n ℂ := A - (μA : ℂ) • 1
  set B₀ : Matrix n n ℂ := B - (μB : ℂ) • 1
  have hA₀h : A₀ᴴ = A₀ := by
    simp [A₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hAh, Complex.star_def, Complex.conj_ofReal]
  have hB₀h : B₀ᴴ = B₀ := by
    simp [B₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hBh, Complex.star_def, Complex.conj_ofReal]
  have hcomm : A₀ * B₀ - B₀ * A₀ = A * B - B * A := by
    simp only [A₀, B₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, smul_sub, smul_add, mul_comm (μA : ℂ) (μB : ℂ)]
    abel
  set u : n → ℂ := A₀ *ᵥ ψ
  set v : n → ℂ := B₀ *ᵥ ψ
  have hcs : ‖cInner u v‖ ^ 2 ≤ varVal A ψ * varVal B ψ := complex_cauchy_schwarz u v
  have huv : cInner u v = cInner ψ ((A₀ * B₀) *ᵥ ψ) := by
    dsimp only [u, v]
    rw [cInner_adjoint, hA₀h, Matrix.mulVec_mulVec]
  have hvu : star (cInner u v) = cInner ψ ((B₀ * A₀) *ᵥ ψ) := by
    rw [← cInner_conj_symm]
    dsimp only [u, v]
    rw [cInner_adjoint, hB₀h, Matrix.mulVec_mulVec]
  have hsub : cInner ψ ((A * B - B * A) *ᵥ ψ) = cInner u v - star (cInner u v) := by
    rw [← hcomm, Matrix.sub_mulVec, cInner_sub_right, ← huv, ← hvu]
  have hnorm_sub : ‖cInner u v - star (cInner u v)‖ ^ 2 ≤ 4 * ‖cInner u v‖ ^ 2 := by
    set w := cInner u v
    have hw : w - star w = ((2 * w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.star_def]; ring
    rw [hw, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg w.re]
  rw [hsub]
  linarith

private lemma kron_one_left_inj {A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ A) = (1 ⊗ₖ B)) : A = B := by
  ext i j
  have hij := congrArg (fun M => M ((0 : Fin 16), i) ((0 : Fin 16), j)) h
  simpa [Matrix.kronecker_apply] using hij

private lemma t11_t12_laws :
    t11_4 * t11_4 = -1 ∧ t12_4 * t12_4 = -1 ∧ t11_4 * t12_4 = -(t12_4 * t11_4) := by
  rcases E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac with
    ⟨hSkewSq, hAdj, ⟨_, _, _, h10, h11, _⟩, _⟩
  have hadj1011 : adjE13 10 11 = true := by decide
  have hT10_2 : T64 10 * T64 10 = -1 := (hSkewSq 10).2
  have hT11_2 : T64 11 * T64 11 = -1 := (hSkewSq 11).2
  have hT1011 : T64 10 * T64 11 = -(T64 11 * T64 10) := by
    have h := hAdj 10 11 (by decide)
    simpa [hadj1011] using h
  have hmul : ∀ X Y : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ,
      Matrix.reindex permB permB (X * Y) =
        Matrix.reindex permB permB X * Matrix.reindex permB permB Y :=
    fun X Y => (Matrix.reindexAlgEquiv ℂ ℂ permB).map_mul X Y
  have hneg : ∀ X : Matrix (Fin 2 × Fin 16 × Fin 2) (Fin 2 × Fin 16 × Fin 2) ℂ,
      Matrix.reindex permB permB (-X) = -(Matrix.reindex permB permB X) :=
    fun X => (Matrix.reindexAlgEquiv ℂ ℂ permB).map_neg X
  have hneg1 : Matrix.reindex permB permB (-1 : Matrix (Fin 2 × Fin 16 × Fin 2) _ ℂ) =
      (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ (-1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    have hone : Matrix.reindex permB permB (1 : Matrix (Fin 2 × Fin 16 × Fin 2) _ ℂ) = 1 :=
      (Matrix.reindexAlgEquiv ℂ ℂ permB).map_one
    rw [hneg, hone]
    change -(1 : Matrix (Fin 16 × (Fin 2 × Fin 2)) _ ℂ) = 1 ⊗ₖ (-1)
    rw [Matrix.one_kronecker_one.symm, ← neg_one_smul ℂ (1 : Matrix (Fin 2 × Fin 2) _ ℂ),
      Matrix.kronecker_smul, neg_one_smul]
  refine ⟨kron_one_left_inj ?_, kron_one_left_inj ?_, kron_one_left_inj ?_⟩
  · have h := congrArg (Matrix.reindex permB permB) hT10_2
    rw [hmul, h10, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hneg1] at h
    exact h
  · have h := congrArg (Matrix.reindex permB permB) hT11_2
    rw [hmul, h11, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hneg1] at h
    exact h
  · have h := congrArg (Matrix.reindex permB permB) hT1011
    rw [hmul, hneg, hmul, h10, h11, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h
    rw [← neg_one_smul ℂ ((1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ (t12_4 * t11_4)),
      ← Matrix.kronecker_smul, neg_one_smul] at h
    exact h

private lemma S_spin_laws :
    (∀ a : Fin 3, (S_spin a)ᴴ = S_spin a) ∧
    (S_spin 0 * S_spin 1 - S_spin 1 * S_spin 0 = Complex.I • S_spin 2 ∧
     S_spin 1 * S_spin 2 - S_spin 2 * S_spin 1 = Complex.I • S_spin 0 ∧
     S_spin 2 * S_spin 0 - S_spin 0 * S_spin 2 = Complex.I • S_spin 1) ∧
    (∀ a : Fin 3, S_spin a * S_spin a = (1 / 4 : ℂ) • 1) ∧
    (∀ a b : Fin 3, a ≠ b → S_spin a * S_spin b = -(S_spin b * S_spin a)) := by
  obtain ⟨hSL, _⟩ := E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.2.2.2.2.2
  have hJh : ∀ a : Fin 3, (J_su2 a)ᴴ = -J_su2 a := fun a => (hSL.1 a).1
  have hJ01 : J_su2 0 * J_su2 1 - J_su2 1 * J_su2 0 = J_su2 2 := (hSL.2.1 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩)).1
  have hJ12 : J_su2 1 * J_su2 2 - J_su2 2 * J_su2 1 = J_su2 0 :=
    (hSL.2.1 1 2 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).1
  have hJ20 : J_su2 2 * J_su2 0 - J_su2 0 * J_su2 2 = J_su2 1 :=
    (hSL.2.1 2 0 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))).1
  have hSh : ∀ a : Fin 3, (S_spin a)ᴴ = S_spin a := by
    intro a
    unfold S_spin
    rw [Matrix.conjTranspose_smul, hJh a, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have hScomm :
      S_spin 0 * S_spin 1 - S_spin 1 * S_spin 0 = Complex.I • S_spin 2 ∧
      S_spin 1 * S_spin 2 - S_spin 2 * S_spin 1 = Complex.I • S_spin 0 ∧
      S_spin 2 * S_spin 0 - S_spin 0 * S_spin 2 = Complex.I • S_spin 1 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [S_spin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul]
      calc -(J_su2 0 * J_su2 1) - -(J_su2 1 * J_su2 0)
          = -(J_su2 0 * J_su2 1 - J_su2 1 * J_su2 0) := by abel
        _ = -J_su2 2 := by rw [hJ01]
    · simp only [S_spin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul]
      calc -(J_su2 1 * J_su2 2) - -(J_su2 2 * J_su2 1)
          = -(J_su2 1 * J_su2 2 - J_su2 2 * J_su2 1) := by abel
        _ = -J_su2 0 := by rw [hJ12]
    · simp only [S_spin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul]
      calc -(J_su2 2 * J_su2 0) - -(J_su2 0 * J_su2 2)
          = -(J_su2 2 * J_su2 0 - J_su2 0 * J_su2 2) := by abel
        _ = -J_su2 1 := by rw [hJ20]
  obtain ⟨ht11, ht12, ht1112⟩ := t11_t12_laws
  have h1211 : t12_4 * t11_4 = -(t11_4 * t12_4) := by
    rw [ht1112, neg_neg]
  have hSsq : ∀ a : Fin 3, S_spin a * S_spin a = (1 / 4 : ℂ) • 1 := by
    intro a
    have hcoeff : (Complex.I * (1 / 2 : ℂ)) * (Complex.I * (1 / 2 : ℂ)) = -(1 / 4 : ℂ) := by
      calc _ = (Complex.I * Complex.I) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; norm_num
    fin_cases a
    · simp only [S_spin, J_su2, smul_smul, Matrix.smul_mul, Matrix.mul_smul, hcoeff, ht11,
        smul_neg, neg_smul, neg_neg]
    · simp only [S_spin, J_su2, smul_smul, Matrix.smul_mul, Matrix.mul_smul, hcoeff, ht12,
        smul_neg, neg_smul, neg_neg]
    · simp only [S_spin, J_su2, smul_smul, Matrix.smul_mul, Matrix.mul_smul, hcoeff]
      have hprod : (t11_4 * t12_4) * (t11_4 * t12_4) = -1 := by
        calc (t11_4 * t12_4) * (t11_4 * t12_4)
            = t11_4 * (t12_4 * t11_4) * t12_4 := by simp only [Matrix.mul_assoc]
          _ = t11_4 * (-(t11_4 * t12_4)) * t12_4 := by rw [h1211]
          _ = -((t11_4 * t11_4) * (t12_4 * t12_4)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -((-1) * (-1)) := by rw [ht11, ht12]
          _ = -1 := by norm_num
      rw [hprod, smul_neg, neg_smul, neg_neg]
  have hSanti : ∀ a b : Fin 3, a ≠ b → S_spin a * S_spin b = -(S_spin b * S_spin a) := by
    have h01 : S_spin 0 * S_spin 1 = -(S_spin 1 * S_spin 0) := by
      simp only [S_spin, J_su2, smul_smul, Matrix.smul_mul, Matrix.mul_smul, ht1112, smul_neg]
    have h10 : S_spin 1 * S_spin 0 = -(S_spin 0 * S_spin 1) := by rw [h01, neg_neg]
    have h02 : S_spin 0 * S_spin 2 = -(S_spin 2 * S_spin 0) := by
      simp only [S_spin, J_su2, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
      rw [← smul_neg]
      congr 1
      have hL : t11_4 * (t11_4 * t12_4) = -t12_4 := by
        rw [← Matrix.mul_assoc, ht11, Matrix.neg_mul, Matrix.one_mul]
      have hR : (t11_4 * t12_4) * t11_4 = t12_4 := by
        calc (t11_4 * t12_4) * t11_4 = t11_4 * (t12_4 * t11_4) := Matrix.mul_assoc _ _ _
          _ = t11_4 * (-(t11_4 * t12_4)) := by rw [h1211]
          _ = -((t11_4 * t11_4) * t12_4) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(-t12_4) := by rw [ht11, Matrix.neg_mul, Matrix.one_mul]
          _ = t12_4 := neg_neg _
      rw [hL, hR]
    have h20 : S_spin 2 * S_spin 0 = -(S_spin 0 * S_spin 2) := by rw [h02, neg_neg]
    have h12 : S_spin 1 * S_spin 2 = -(S_spin 2 * S_spin 1) := by
      simp only [S_spin, J_su2, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
      rw [← smul_neg]
      congr 1
      have hL : t12_4 * (t11_4 * t12_4) = t11_4 := by
        calc t12_4 * (t11_4 * t12_4) = (t12_4 * t11_4) * t12_4 := (Matrix.mul_assoc _ _ _).symm
          _ = (-(t11_4 * t12_4)) * t12_4 := by rw [h1211]
          _ = -(t11_4 * (t12_4 * t12_4)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(t11_4 * (-1)) := by rw [ht12]
          _ = t11_4 := by simp
      have hR : (t11_4 * t12_4) * t12_4 = -t11_4 := by
        rw [Matrix.mul_assoc, ht12, Matrix.mul_neg, Matrix.mul_one]
      rw [hL, hR, neg_neg]
    have h21 : S_spin 2 * S_spin 1 = -(S_spin 1 * S_spin 2) := by rw [h12, neg_neg]
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact h01
    · exact h02
    · exact h10
    · exact absurd rfl hab
    · exact h12
    · exact h20
    · exact h21
    · exact absurd rfl hab
  exact ⟨hSh, hScomm, hSsq, hSanti⟩

private lemma S_spin_2_eigenstate :
    ∃ ψ : Fin 2 × Fin 2 → ℂ,
      cNormSq ψ = 1 ∧
      S_spin 2 *ᵥ ψ = (1 / 2 : ℂ) • ψ ∧
      expVal (S_spin 0) ψ = 0 ∧
      expVal (S_spin 1) ψ = 0 ∧
      expVal (S_spin 2) ψ = (1 / 2 : ℝ) ∧
      varVal (S_spin 0) ψ = (1 / 4 : ℝ) ∧
      varVal (S_spin 1) ψ = (1 / 4 : ℝ) ∧
      varVal (S_spin 0) ψ * varVal (S_spin 1) ψ = (1 / 4 : ℝ) * (expVal (S_spin 2) ψ) ^ 2 := by
  obtain ⟨hSh, _, hSsq, hSanti⟩ := S_spin_laws
  have hS2_2 : S_spin 2 * S_spin 2 = (1 / 4 : ℂ) • 1 := hSsq 2
  have hS0_2 : S_spin 0 * S_spin 0 = (1 / 4 : ℂ) • 1 := hSsq 0
  let Pp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℂ) • (1 + (2 : ℂ) • S_spin 2)
  let Pm : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 / 2 : ℂ) • (1 - (2 : ℂ) • S_spin 2)
  have hS2_Pp : S_spin 2 * Pp = (1 / 2 : ℂ) • Pp := by
    calc S_spin 2 * Pp
        = (1 / 2 : ℂ) • (S_spin 2 + (2 : ℂ) • (S_spin 2 * S_spin 2)) := by
            dsimp only [Pp]; simp [Matrix.mul_add]
      _ = (1 / 2 : ℂ) • (S_spin 2 + (1 / 2 : ℂ) • 1) := by
            rw [hS2_2, smul_smul]; norm_num
      _ = (1 / 2 : ℂ) • Pp := by
            dsimp only [Pp]; simp only [smul_add, smul_smul]; norm_num; abel
  have hPp_add_Pm : Pp + Pm = 1 := by
    dsimp only [Pp, Pm]
    rw [← smul_add]
    have hsum : (1 + (2 : ℂ) • S_spin 2) + (1 - (2 : ℂ) • S_spin 2) = (2 : ℂ) • 1 := by
      calc _ = (1 : Matrix _ _ ℂ) + 1 := by abel
        _ = (2 : ℂ) • 1 := (two_smul ℂ 1).symm
    rw [hsum, smul_smul]
    norm_num
  have hS0_Pm : S_spin 0 * Pm = Pp * S_spin 0 := by
    dsimp only [Pp, Pm]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      hSanti 0 2 (by decide), smul_neg, sub_neg_eq_add]
  let u : Fin 2 × Fin 2 → ℂ := Pi.single (0, 0) 1
  have hu_norm : cNormSq u = 1 := by
    apply Complex.ofReal_injective
    rw [← cInner_self_eq, Complex.ofReal_one]
    simp [u, cInner, Fintype.sum_prod_type]
  let v₀ : Fin 2 × Fin 2 → ℂ := if Pp *ᵥ u = 0 then Pp *ᵥ (S_spin 0 *ᵥ u) else Pp *ᵥ u
  have hv₀_eig : S_spin 2 *ᵥ v₀ = (1 / 2 : ℂ) • v₀ := by
    by_cases h0 : Pp *ᵥ u = 0
    · dsimp only [v₀]; simp only [h0, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, hS2_Pp, Matrix.smul_mulVec]
    · dsimp only [v₀]; simp only [h0, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, hS2_Pp, Matrix.smul_mulVec]
  have hv₀_ne : v₀ ≠ 0 := by
    by_cases h0 : Pp *ᵥ u = 0
    · dsimp only [v₀]; simp only [h0, ↓reduceIte]
      have hPm_u : Pm *ᵥ u = u := by
        have h1 : Pp *ᵥ u + Pm *ᵥ u = u := by
          rw [← Matrix.add_mulVec, hPp_add_Pm, Matrix.one_mulVec]
        rw [h0, zero_add] at h1
        exact h1
      have hrew : Pp *ᵥ (S_spin 0 *ᵥ u) = S_spin 0 *ᵥ u := by
        calc Pp *ᵥ (S_spin 0 *ᵥ u) = (Pp * S_spin 0) *ᵥ u := Matrix.mulVec_mulVec _ _ _
          _ = (S_spin 0 * Pm) *ᵥ u := by rw [← hS0_Pm]
          _ = S_spin 0 *ᵥ (Pm *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = S_spin 0 *ᵥ u := by rw [hPm_u]
      rw [hrew]
      intro hS0u
      have hnorm : cNormSq (S_spin 0 *ᵥ u) = 1 / 4 := by
        apply Complex.ofReal_injective
        rw [← cInner_self_eq, cInner_adjoint, hSh 0, Matrix.mulVec_mulVec, hS0_2,
          Matrix.smul_mulVec, Matrix.one_mulVec, cInner_smul_right, cInner_self_eq, hu_norm]
        norm_num
      have hzero : cNormSq (S_spin 0 *ᵥ u) = 0 := by simp [cNormSq, hS0u]
      linarith
    · dsimp only [v₀]; simp only [h0, ↓reduceIte]; exact h0
  have hv₀_pos : 0 < cNormSq v₀ := cNormSq_pos_of_ne_zero hv₀_ne
  let s : ℝ := Real.sqrt (cNormSq v₀)
  let ψ : Fin 2 × Fin 2 → ℂ := ((1 / s : ℝ) : ℂ) • v₀
  have hψ_norm : cNormSq ψ = 1 := by
    dsimp only [ψ]
    rw [cNormSq_smul_real, div_pow, one_pow, Real.sq_sqrt hv₀_pos.le]
    field_simp [hv₀_pos.ne']
  have hψ_eig : S_spin 2 *ᵥ ψ = (1 / 2 : ℂ) • ψ := by
    dsimp only [ψ]
    rw [Matrix.mulVec_smul, hv₀_eig, smul_comm]
  have hexp_zero : ∀ a : Fin 3, a ≠ 2 → expVal (S_spin a) ψ = 0 := by
    intro a ha
    have hc_eq : cInner ψ (S_spin a *ᵥ ψ) = -cInner ψ (S_spin a *ᵥ ψ) := by
      calc cInner ψ (S_spin a *ᵥ ψ)
          = cInner ψ (S_spin a *ᵥ ((2 : ℂ) • (S_spin 2 *ᵥ ψ))) := by
              rw [hψ_eig, smul_smul]; norm_num
        _ = (2 : ℂ) * cInner ψ ((S_spin a * S_spin 2) *ᵥ ψ) := by
              rw [Matrix.mulVec_smul, cInner_smul_right, Matrix.mulVec_mulVec]
        _ = -(2 : ℂ) * cInner ψ ((S_spin 2 * S_spin a) *ᵥ ψ) := by
              rw [hSanti a 2 ha, Matrix.neg_mulVec, cInner_neg_right]; ring
        _ = -(2 : ℂ) * cInner (S_spin 2 *ᵥ ψ) (S_spin a *ᵥ ψ) := by
              rw [← Matrix.mulVec_mulVec, cInner_adjoint (S_spin 2) ψ _, hSh 2]
        _ = -(2 : ℂ) * ((1 / 2 : ℂ) * cInner ψ (S_spin a *ᵥ ψ)) := by
              rw [hψ_eig, cInner_smul_left, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
        _ = -cInner ψ (S_spin a *ᵥ ψ) := by ring
    have h0 : cInner ψ (S_spin a *ᵥ ψ) = 0 := by linear_combination hc_eq / 2
    simp [expVal, h0]
  have hexp0 : expVal (S_spin 0) ψ = 0 := hexp_zero 0 (by decide)
  have hexp1 : expVal (S_spin 1) ψ = 0 := hexp_zero 1 (by decide)
  have hexp2 : expVal (S_spin 2) ψ = (1 / 2 : ℝ) := by
    have hin : cInner ψ (S_spin 2 *ᵥ ψ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [hψ_eig, cInner_smul_right, cInner_self_eq, hψ_norm, Complex.ofReal_one, mul_one]
      norm_num
    simp [expVal, hin]
  have hvar : ∀ a : Fin 3, expVal (S_spin a) ψ = 0 → varVal (S_spin a) ψ = (1 / 4 : ℝ) := by
    intro a ha
    unfold varVal
    rw [ha, Complex.ofReal_zero, zero_smul, sub_zero]
    apply Complex.ofReal_injective
    rw [← cInner_self_eq, cInner_adjoint, hSh a, Matrix.mulVec_mulVec, hSsq a,
      Matrix.smul_mulVec, Matrix.one_mulVec, cInner_smul_right, cInner_self_eq, hψ_norm,
      Complex.ofReal_one, mul_one]
    norm_num
  have hvar0 : varVal (S_spin 0) ψ = (1 / 4 : ℝ) := hvar 0 hexp0
  have hvar1 : varVal (S_spin 1) ψ = (1 / 4 : ℝ) := hvar 1 hexp1
  refine ⟨ψ, hψ_norm, hψ_eig, hexp0, hexp1, hexp2, hvar0, hvar1, ?_⟩
  rw [hvar0, hvar1, hexp2]
  norm_num

private def spEqBool32 (a b : SP32) : Bool :=
  (List.finRange 32).all fun r => (a.perm r == b.perm r) && (a.sgn r == b.sgn r)

private def spAntiEqBool32 (a b : SP32) : Bool :=
  (List.finRange 32).all fun r => (a.perm r == b.perm r) && (a.sgn r == -b.sgn r)

private def spSymmBool32 (a : SP32) : Bool :=
  (List.finRange 32).all fun r => (a.perm (a.perm r) == r) && (a.sgn (a.perm r) == a.sgn r)

private lemma spToMat32_eq_of_bool {a b : SP32} (h : spEqBool32 a b = true) :
    spToMat32 a = spToMat32 b := by
  unfold spEqBool32 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  ext r c
  obtain ⟨hp, hs⟩ := h r
  simp [spToMat32, hp, hs]

private lemma spToMat32_anti_of_bool {a b : SP32} (h : spAntiEqBool32 a b = true) :
    spToMat32 a = -spToMat32 b := by
  unfold spAntiEqBool32 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  ext r c
  obtain ⟨hp, hs⟩ := h r
  simp only [spToMat32, Matrix.neg_apply, Matrix.of_apply, hp, hs]
  split_ifs <;> ring

private lemma spToMat32_symm_of_bool {a : SP32} (h : spSymmBool32 a = true) :
    (spToMat32 a)ᵀ = spToMat32 a := by
  unfold spSymmBool32 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, beq_iff_eq] at h
  ext i j
  simp only [Matrix.transpose_apply, spToMat32, Matrix.of_apply]
  by_cases hij : i = a.perm j
  · subst hij
    obtain ⟨hp, hs⟩ := h j
    simp [hp, hs]
  · have hji : j ≠ a.perm i := fun hji => hij (by rw [hji, (h i).1])
    simp [hij, hji]

private lemma word32_C_eq_spToMat32 (w : List (Fin 10)) :
    word32_C w = (spToMat32 (word32_sp w)).map (Int.cast : ℤ → ℂ) := by
  unfold word32_C
  rw [word32_sp_eq]

private lemma dwell8d_G0_M_laws :
    G0_8dᴴ = G0_8d ∧ M_8dᴴ = M_8d ∧
    G0_8d * G0_8d = 1 ∧ M_8d * M_8d = 1 ∧ G0_8d * M_8d = -(M_8d * G0_8d) := by
  rcases DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.1.1 with
    ⟨hV, hG0_eq, hM_eq, _⟩
  rcases DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.1.2.1 with
    ⟨hP_G0, hP_M, _⟩
  have hW0_symm : (word32_C [0, 3, 4, 5])ᴴ = word32_C [0, 3, 4, 5] := by
    rw [word32_C_eq_spToMat32]
    ext i j
    have hs := spToMat32_symm_of_bool (a := word32_sp [0, 3, 4, 5]) (by decide +kernel)
    have hij := congrArg (fun M => M j i) hs
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def,
      map_intCast] using congrArg (Int.cast : ℤ → ℂ) hij.symm
  have hWM_symm : (word32_C [0, 1, 1, 4, 6, 8])ᴴ = word32_C [0, 1, 1, 4, 6, 8] := by
    rw [word32_C_eq_spToMat32]
    ext i j
    have hs := spToMat32_symm_of_bool (a := word32_sp [0, 1, 1, 4, 6, 8]) (by decide +kernel)
    have hij := congrArg (fun M => M j i) hs
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def,
      map_intCast] using congrArg (Int.cast : ℤ → ℂ) hij.symm
  have hW0_sq : word32_C [0, 3, 4, 5] * word32_C [0, 3, 4, 5] = 1 := by
    rw [word32_C_eq_spToMat32, ← intCast_mat_mul, ← spToMat32_comp,
      spToMat32_eq_of_bool (a := spComp32 (word32_sp [0, 3, 4, 5]) (word32_sp [0, 3, 4, 5]))
        (b := spId32) (by decide +kernel), spToMat32_id, intCast_mat_one]
  have hWM_sq : word32_C [0, 1, 1, 4, 6, 8] * word32_C [0, 1, 1, 4, 6, 8] = 1 := by
    rw [word32_C_eq_spToMat32, ← intCast_mat_mul, ← spToMat32_comp,
      spToMat32_eq_of_bool (a := spComp32 (word32_sp [0, 1, 1, 4, 6, 8]) (word32_sp [0, 1, 1, 4, 6, 8]))
        (b := spId32) (by decide +kernel), spToMat32_id, intCast_mat_one]
  have hW0_WM : word32_C [0, 3, 4, 5] * word32_C [0, 1, 1, 4, 6, 8] =
      -(word32_C [0, 1, 1, 4, 6, 8] * word32_C [0, 3, 4, 5]) := by
    rw [word32_C_eq_spToMat32 [0, 3, 4, 5], word32_C_eq_spToMat32 [0, 1, 1, 4, 6, 8],
      ← intCast_mat_mul, ← intCast_mat_mul, ← spToMat32_comp, ← spToMat32_comp,
      spToMat32_anti_of_bool (a := spComp32 (word32_sp [0, 3, 4, 5]) (word32_sp [0, 1, 1, 4, 6, 8]))
        (b := spComp32 (word32_sp [0, 1, 1, 4, 6, 8]) (word32_sp [0, 3, 4, 5])) (by decide +kernel)]
    ext i j; simp
  have hproj_mul : ∀ W₁ W₂ : Matrix (Fin 32) (Fin 32) ℂ,
      W₁ * (V8_32 * V8_32ᴴ) = (V8_32 * V8_32ᴴ) * W₁ →
      (V8_32ᴴ * W₁ * V8_32) * (V8_32ᴴ * W₂ * V8_32) = V8_32ᴴ * (W₁ * W₂) * V8_32 := by
    intro W₁ W₂ hcomm
    calc (V8_32ᴴ * W₁ * V8_32) * (V8_32ᴴ * W₂ * V8_32)
        = V8_32ᴴ * (W₁ * (V8_32 * V8_32ᴴ)) * W₂ * V8_32 := by simp only [Matrix.mul_assoc]
      _ = V8_32ᴴ * ((V8_32 * V8_32ᴴ) * W₁) * W₂ * V8_32 := by rw [hcomm]
      _ = ((V8_32ᴴ * V8_32) * V8_32ᴴ) * (W₁ * W₂) * V8_32 := by simp only [Matrix.mul_assoc]
      _ = V8_32ᴴ * (W₁ * W₂) * V8_32 := by rw [hV, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hG0_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hW0_symm, Matrix.mul_assoc]
  · rw [← hM_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hWM_symm, Matrix.mul_assoc]
  · rw [← hG0_eq, hproj_mul _ _ hP_G0, hW0_sq, Matrix.mul_one, hV]
  · rw [← hM_eq, hproj_mul _ _ hP_M, hWM_sq, Matrix.mul_one, hV]
  · rw [← hG0_eq, ← hM_eq, hproj_mul _ _ hP_G0, hproj_mul _ _ hP_M, hW0_WM,
      Matrix.mul_neg, Matrix.neg_mul]

private lemma ehrenfest_step (k μ θs θm : ℝ) (A : Matrix (Fin 8) (Fin 8) ℂ) (ψ : Fin 8 → ℂ) :
    cInner (W_8d k μ θs θm *ᵥ ψ) (A *ᵥ (W_8d k μ θs θm *ᵥ ψ)) - cInner ψ (A *ᵥ ψ) =
      cInner ψ (((W_8d k μ θs θm)ᴴ * A * W_8d k μ θs θm - A) *ᵥ ψ) := by
  rw [cInner_adjoint, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, cInner_sub_right]

/-- **Headline Theorem 3 (`CleanCrystal_Heisenberg_Robertson_And_Ehrenfest_8D`, `CRY-091`, `CRY-092`, `shape, not a result`):**
1. **Complex Cauchy-Schwarz & Robertson-Heisenberg Inequality (`CRY-091`):** Proves finite-dimensional
   complex Cauchy-Schwarz `‖cInner u v‖^2 ≤ cNormSq u * cNormSq v` and Robertson-Heisenberg
   `varVal A ψ * varVal B ψ ≥ (1/4) * ‖cInner ψ ((A * B - B * A) *ᵥ ψ)‖^2` for all Hermitian `A, B`.
   Instantiated directly on:
   - `E_{12}` `ℂ^4` Hermitian spin-`1/2` generators `S_spin a = i * J_su2 a`, giving
     `varVal (S_spin 0) ψ * varVal (S_spin 1) ψ ≥ (1/4) * (expVal (S_spin 2) ψ)^2` for all unit `ψ`
     AND exhibiting an `S_spin 2` eigenstate saturating equality `1/16 = 1/16`;
   - `DwellFlip_8D` `{G0_8d, M_8d} = 0`, giving `varVal G0_8d ψ * varVal M_8d ψ ≥ ‖cInner ψ ((G0_8d * M_8d) *ᵥ ψ)‖^2`.
2. **Discrete `8D` Ehrenfest Law (`CRY-092`):** Proves the exact discrete Heisenberg/Ehrenfest increment
   identity for `W_8d`, vanishing identically on `Hsin_8d`, `Hsin_8d^2`, and `1`, and flipping sign on
   `Hsin_8d` under charge conjugation `C8_u` (`⟨C8_u ψ, Hsin_8d C8_u ψ⟩ = -⟨ψ, Hsin_8d ψ⟩`). -/
theorem CleanCrystal_Heisenberg_Robertson_And_Ehrenfest_8D :
    (∀ {n : Type} [Fintype n] (u v : n → ℂ),
      ‖cInner u v‖ ^ 2 ≤ cNormSq u * cNormSq v) ∧
    (∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ),
      Aᴴ = A → Bᴴ = B → ∀ ψ : n → ℂ,
        (1 / 4 : ℝ) * ‖cInner ψ ((A * B - B * A) *ᵥ ψ)‖ ^ 2 ≤ varVal A ψ * varVal B ψ) ∧
    ((∀ ψ : Fin 2 × Fin 2 → ℂ,
        (1 / 4 : ℝ) * (expVal (S_spin 2) ψ) ^ 2 ≤ varVal (S_spin 0) ψ * varVal (S_spin 1) ψ) ∧
      (∃ ψ : Fin 2 × Fin 2 → ℂ,
        cNormSq ψ = 1 ∧
        S_spin 2 *ᵥ ψ = (1 / 2 : ℂ) • ψ ∧
        varVal (S_spin 0) ψ = (1 / 4 : ℝ) ∧
        varVal (S_spin 1) ψ = (1 / 4 : ℝ) ∧
        expVal (S_spin 2) ψ = (1 / 2 : ℝ) ∧
        varVal (S_spin 0) ψ * varVal (S_spin 1) ψ = (1 / 4 : ℝ) * (expVal (S_spin 2) ψ) ^ 2)) ∧
    (∀ ψ : Fin 8 → ℂ,
      ‖cInner ψ ((G0_8d * M_8d) *ᵥ ψ)‖ ^ 2 ≤ varVal G0_8d ψ * varVal M_8d ψ) ∧
    ((∀ (k μ θs θm : ℝ) (A : Matrix (Fin 8) (Fin 8) ℂ) (ψ : Fin 8 → ℂ),
        cInner (W_8d k μ θs θm *ᵥ ψ) (A *ᵥ (W_8d k μ θs θm *ᵥ ψ)) - cInner ψ (A *ᵥ ψ) =
          cInner ψ (((W_8d k μ θs θm)ᴴ * A * W_8d k μ θs θm - A) *ᵥ ψ)) ∧
      (∀ (k μ θs θm : ℝ) (ψ : Fin 8 → ℂ),
        cInner (W_8d k μ θs θm *ᵥ ψ) (Hsin_8d k μ θs θm *ᵥ (W_8d k μ θs θm *ᵥ ψ)) -
          cInner ψ (Hsin_8d k μ θs θm *ᵥ ψ) = 0 ∧
        cInner (W_8d k μ θs θm *ᵥ ψ) ((Hsin_8d k μ θs θm ^ 2) *ᵥ (W_8d k μ θs θm *ᵥ ψ)) -
          cInner ψ ((Hsin_8d k μ θs θm ^ 2) *ᵥ ψ) = 0 ∧
        cInner (W_8d k μ θs θm *ᵥ ψ) ((1 : Matrix (Fin 8) (Fin 8) ℂ) *ᵥ (W_8d k μ θs θm *ᵥ ψ)) -
          cInner ψ ((1 : Matrix (Fin 8) (Fin 8) ℂ) *ᵥ ψ) = 0) ∧
      (∀ (k μ θs θm : ℝ) (ψ : Fin 8 → ℂ),
        cInner (C8_u *ᵥ ψ) (Hsin_8d k μ θs θm *ᵥ (C8_u *ᵥ ψ)) =
          -cInner ψ (Hsin_8d k μ θs θm *ᵥ ψ) ∧
        expVal (Hsin_8d k μ θs θm) (C8_u *ᵥ ψ) = -expVal (Hsin_8d k μ θs θm) ψ)) := by
  obtain ⟨hSh, hScomm, _, _⟩ := S_spin_laws
  obtain ⟨hG0h, hMh, _, _, hG0M⟩ := dwell8d_G0_M_laws
  refine ⟨fun u v => complex_cauchy_schwarz u v, fun A B hAh hBh ψ => robertson_heisenberg A B hAh hBh ψ,
    ⟨?_, ?_⟩, ?_, ⟨ehrenfest_step, ?_, ?_⟩⟩
  · intro ψ
    have hrob := robertson_heisenberg (S_spin 0) (S_spin 1) (hSh 0) (hSh 1) ψ
    rw [hScomm.1, Matrix.smul_mulVec, cInner_smul_right, cInner_herm_real (S_spin 2) (hSh 2) ψ,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hrob
    exact hrob
  · obtain ⟨ψ, hψn, hψe, _, _, hexp2, hvar0, hvar1, hsat⟩ := S_spin_2_eigenstate
    exact ⟨ψ, hψn, hψe, hvar0, hvar1, hexp2, hsat⟩
  · intro ψ
    have hrob := robertson_heisenberg G0_8d M_8d hG0h hMh ψ
    have hcomm : G0_8d * M_8d - M_8d * G0_8d = (2 : ℂ) • (G0_8d * M_8d) := by
      have hMG0 : M_8d * G0_8d = -(G0_8d * M_8d) := by rw [hG0M, neg_neg]
      rw [hMG0, sub_neg_eq_add, ← two_smul ℂ]
    rw [hcomm, Matrix.smul_mulVec, cInner_smul_right, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hrob
    linarith
  · intro k μ θs θm ψ
    rcases DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k μ θs θm with
      ⟨hWu, _⟩
    have hH : (W_8d k μ θs θm)ᴴ * Hsin_8d k μ θs θm * W_8d k μ θs θm - Hsin_8d k μ θs θm = 0 := by
      rw [Matrix.mul_assoc, ← W_8d_comm_Hsin_8d k μ θs θm, ← Matrix.mul_assoc, hWu,
        Matrix.one_mul, sub_self]
    have hH2 : (W_8d k μ θs θm)ᴴ * Hsin_8d k μ θs θm ^ 2 * W_8d k μ θs θm - Hsin_8d k μ θs θm ^ 2 = 0 := by
      rw [Matrix.mul_assoc, ← W_8d_comm_Hsin_8d_sq k μ θs θm, ← Matrix.mul_assoc, hWu,
        Matrix.one_mul, sub_self]
    have h1 : (W_8d k μ θs θm)ᴴ * (1 : Matrix (Fin 8) (Fin 8) ℂ) * W_8d k μ θs θm - 1 = 0 := by
      rw [Matrix.mul_one, hWu, sub_self]
    refine ⟨?_, ?_, ?_⟩
    · rw [ehrenfest_step, hH, Matrix.zero_mulVec]; simp [cInner]
    · rw [ehrenfest_step, hH2, Matrix.zero_mulVec]; simp [cInner]
    · rw [ehrenfest_step, h1, Matrix.zero_mulVec]; simp [cInner]
  · intro k μ θs θm ψ
    rcases DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 k μ θs θm with
      ⟨_, _, _, _, _, hCuh, _, hCuH, _⟩
    have hin : cInner (C8_u *ᵥ ψ) (Hsin_8d k μ θs θm *ᵥ (C8_u *ᵥ ψ)) =
        -cInner ψ (Hsin_8d k μ θs θm *ᵥ ψ) := by
      rw [cInner_adjoint, hCuh, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hCuH,
        Matrix.neg_mulVec, cInner_neg_right]
    refine ⟨hin, ?_⟩
    simp only [expVal, hin, Complex.neg_re]


/-! ## Local Inner-Product and Single-Basis Helpers for `Z_{12}` Chain Ehrenfest -/

private lemma cInner_self_eq4 {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private lemma cInner_add_left4 {n : Type*} [Fintype n] (u₁ u₂ v : n → ℂ) :
    cInner (u₁ + u₂) v = cInner u₁ v + cInner u₂ v := by
  simp only [cInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

private lemma cInner_add_right4 {n : Type*} [Fintype n] (u v₁ v₂ : n → ℂ) :
    cInner u (v₁ + v₂) = cInner u v₁ + cInner u v₂ := by
  simp only [cInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma cInner_smul_left4 {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner (a • u) v = star a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_smul_right4 {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner u (a • v) = a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma mulVec_single_one4 {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (j : n) (i : m) : (A *ᵥ Pi.single j (1 : ℂ)) i = A i j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma cInner_single_left4 {n : Type*} [Fintype n] [DecidableEq n]
    (j : n) (v : n → ℂ) : cInner (Pi.single j (1 : ℂ)) v = v j := by
  unfold cInner
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-! ## §6 Spatial `12`-Site Crystal Chain Ehrenfest Velocity & Potential Force Laws (`CRY-092` / `QUA-016`) -/

/-- Nearest-neighbor right-shift matrix `S` on the open chain `Fin (N + 2)` (`j + 1 = i`). -/
def S_chain (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  Matrix.of fun i j => if j.val + 1 = i.val then 1 else 0

/-- Tight-binding kinetic hopping Hamiltonian `T = -t_hop (S + Sᴴ)` on `Fin (N + 2)`. -/
def T_chain (N : ℕ) (t_hop : ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  (-(t_hop : ℂ)) • (S_chain N + (S_chain N)ᴴ)

/-- Diagonal spatially varying scalar potential `V_mat V = diag(V j)` on `Fin (N + 2)`. -/
def V_mat (N : ℕ) (V : Fin (N + 2) → ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  Matrix.diagonal fun i => (V i : ℂ)

/-- Full spatial lattice tight-binding Hamiltonian `H = T_chain + V_mat` on `Fin (N + 2)`. -/
def H_chain (N : ℕ) (t_hop : ℝ) (V : Fin (N + 2) → ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  T_chain N t_hop + V_mat N V

/-- Lattice site position operator `X_chain = diag(j)` on `Fin (N + 2)`. -/
def X_chain (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  Matrix.diagonal fun i : Fin (N + 2) => (i.val : ℂ)

/-- Discrete lattice momentum / velocity operator `P_chain = (i / 2) (S - Sᴴ)` on `Fin (N + 2)` (`sin k` on plane waves). -/
noncomputable def P_chain (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  (Complex.I / 2 : ℂ) • (S_chain N - (S_chain N)ᴴ)

/-- Discrete lattice cosine hopping operator `C_cos_chain = (1 / 2) (S + Sᴴ)` on `Fin (N + 2)` (`cos k` on plane waves). -/
noncomputable def C_cos_chain (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  (1 / 2 : ℂ) • (S_chain N + (S_chain N)ᴴ)

/-- Exact discrete potential force operator `F_chain V = i [V_mat V, P_chain]` with entries
`-(1/2)(V(j+1) - V(j))` on nearest-neighbor links `(j+1, j)` and `(j, j+1)`. -/
noncomputable def F_chain (N : ℕ) (V : Fin (N + 2) → ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  Matrix.of fun i j =>
    if j.val + 1 = i.val then ((-(1 / 2 : ℝ) * (V i - V j) : ℝ) : ℂ)
    else if i.val + 1 = j.val then ((-(1 / 2 : ℝ) * (V j - V i) : ℝ) : ℂ)
    else 0

/-- Open-chain boundary reflection force supported strictly at endpoints `0` (`+t_hop`) and `N + 1` (`-t_hop`). -/
def boundaryForce (N : ℕ) (t_hop : ℝ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ :=
  Matrix.diagonal fun i : Fin (N + 2) =>
    if i.val = 0 then (t_hop : ℂ) else if i.val = N + 1 then -(t_hop : ℂ) else 0

/-- Normalized `12`-site interior wavepacket `(1 / √2) (|5⟩ + |6⟩)` for force expectation (`expVal = F₀ / 2`). -/
noncomputable def psiForce12 : Fin 12 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Pi.single 5 1 + Pi.single 6 1)

/-- Normalized `12`-site interior wavepacket `(1 / √2) (|5⟩ + i |6⟩)` for velocity expectation (`expVal P = 1 / 2`). -/
noncomputable def psiVel12 : Fin 12 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Pi.single 5 1 + Complex.I • Pi.single 6 1)

private lemma diag_real_herm {n : Type*} (d : n → ℝ) [DecidableEq n] :
    (Matrix.diagonal fun i => (d i : ℂ))ᴴ = Matrix.diagonal fun i => (d i : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

private lemma chain_comm_S_X (N : ℕ) :
    S_chain N * X_chain N - X_chain N * S_chain N = -S_chain N := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, S_chain, X_chain, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · by_cases h : j.val + 1 = i.val
    · have hcast : (i.val : ℂ) = (j.val : ℂ) + 1 := by exact_mod_cast h.symm
      simp only [h, ↓reduceIte, hcast]
      ring
    · simp [h]
  · intro k _ hk; simp [hk.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hk; simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma chain_comm_S_Sdag (N : ℕ) :
    S_chain N * (S_chain N)ᴴ - (S_chain N)ᴴ * S_chain N =
      Matrix.diagonal fun i : Fin (N + 2) =>
        if i.val = 0 then (-1 : ℂ) else if i.val = N + 1 then 1 else 0 := by
  have h1 : S_chain N * (S_chain N)ᴴ =
      Matrix.diagonal fun i : Fin (N + 2) => if i.val = 0 then (0 : ℂ) else 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S_chain, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : k.val + 1 ≠ 0 := by omega
        simp [hi0, hne]
      · simp only [hi0, ↓reduceIte]
        let k₀ : Fin (N + 2) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single k₀]
        · have hk : k₀.val + 1 = i.val := by dsimp [k₀]; omega
          simp [hk]
        · intro k _ hk
          have hne : k.val + 1 ≠ i.val := fun heq => hk (Fin.ext (by dsimp [k₀]; omega))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val + 1 = i.val
      · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hk, hij']
      · simp [hk]
  have h2 : (S_chain N)ᴴ * S_chain N =
      Matrix.diagonal fun i : Fin (N + 2) => if i.val = N + 1 then (0 : ℂ) else 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S_chain, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hiN : i.val = N + 1
      · simp only [hiN, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hklt : k.val < N + 2 := k.isLt
        have hne : N + 1 + 1 ≠ k.val := by omega
        simp [hiN, hne]
      · simp only [hiN, ↓reduceIte]
        let k₀ : Fin (N + 2) := ⟨i.val + 1, by omega⟩
        rw [Finset.sum_eq_single k₀]
        · have hk : i.val + 1 = k₀.val := rfl
          simp [hk]
        · intro k _ hk
          have hne : i.val + 1 ≠ k.val := fun heq => hk (Fin.ext (by dsimp [k₀]; omega))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : i.val + 1 = k.val
      · have hk2 : j.val + 1 ≠ k.val := fun heq => hij (Fin.ext (by omega))
        simp [hk, hk2]
      · simp [hk]
  rw [h1, h2]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte]
    by_cases h0 : i.val = 0 <;> by_cases hN : i.val = N + 1 <;> simp [h0, hN] <;> omega
  · simp [hij]

private lemma chain_ehrenfest_identities (N : ℕ) (t_hop : ℝ) (V : Fin (N + 2) → ℝ) :
    (H_chain N t_hop V)ᴴ = H_chain N t_hop V ∧
    (X_chain N)ᴴ = X_chain N ∧
    (P_chain N)ᴴ = P_chain N ∧
    Complex.I • (H_chain N t_hop V * X_chain N - X_chain N * H_chain N t_hop V) =
      ((2 * t_hop : ℝ) : ℂ) • P_chain N ∧
    Complex.I • (H_chain N t_hop V * P_chain N - P_chain N * H_chain N t_hop V) =
      F_chain N V + boundaryForce N t_hop := by
  have hHh : (H_chain N t_hop V)ᴴ = H_chain N t_hop V := by
    unfold H_chain T_chain V_mat
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm ((S_chain N)ᴴ), diag_real_herm V]
    have hs : star (-(t_hop : ℂ)) = -(t_hop : ℂ) := by
      rw [star_neg, Complex.star_def, Complex.conj_ofReal]
    rw [hs]
  have hXh : (X_chain N)ᴴ = X_chain N := diag_real_herm (fun i : Fin (N + 2) => (i.val : ℝ))
  have hPh : (P_chain N)ᴴ = P_chain N := by
    unfold P_chain
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hs : star (Complex.I / 2 : ℂ) = -(Complex.I / 2 : ℂ) := by
      rw [Complex.star_def, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [hs, neg_smul, ← smul_neg, neg_sub]
  have hSdX : (S_chain N)ᴴ * X_chain N - X_chain N * (S_chain N)ᴴ = (S_chain N)ᴴ := by
    have h := congrArg Matrix.conjTranspose (chain_comm_S_X N)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_neg, hXh] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply] at hij ⊢
    linear_combination -hij
  have hVX : V_mat N V * X_chain N - X_chain N * V_mat N V = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [V_mat, X_chain, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    · simp [V_mat, X_chain, Matrix.mul_apply, Matrix.diagonal_apply, hij]
  have hvel : Complex.I • (H_chain N t_hop V * X_chain N - X_chain N * H_chain N t_hop V) =
      ((2 * t_hop : ℝ) : ℂ) • P_chain N := by
    have hHX : H_chain N t_hop V * X_chain N - X_chain N * H_chain N t_hop V =
        (-(t_hop : ℂ)) • (-(S_chain N) + (S_chain N)ᴴ) := by
      unfold H_chain T_chain
      have hcomm1 : (-(t_hop : ℂ)) • ((S_chain N + (S_chain N)ᴴ) * X_chain N) -
          (-(t_hop : ℂ)) • (X_chain N * (S_chain N + (S_chain N)ᴴ)) =
          (-(t_hop : ℂ)) • ((S_chain N * X_chain N - X_chain N * S_chain N) +
            ((S_chain N)ᴴ * X_chain N - X_chain N * (S_chain N)ᴴ)) := by
        rw [Matrix.add_mul, Matrix.mul_add]
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      calc (-(t_hop : ℂ) • (S_chain N + (S_chain N)ᴴ) + V_mat N V) * X_chain N -
            X_chain N * (-(t_hop : ℂ) • (S_chain N + (S_chain N)ᴴ) + V_mat N V)
          = ((-(t_hop : ℂ)) • ((S_chain N + (S_chain N)ᴴ) * X_chain N) -
              (-(t_hop : ℂ)) • (X_chain N * (S_chain N + (S_chain N)ᴴ))) +
              (V_mat N V * X_chain N - X_chain N * V_mat N V) := by
              rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]; abel
        _ = (-(t_hop : ℂ)) • (-(S_chain N) + (S_chain N)ᴴ) := by
              rw [hcomm1, chain_comm_S_X, hSdX, hVX, add_zero]
    rw [hHX, smul_smul]
    unfold P_chain
    rw [smul_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]
    ring
  have hVP : Complex.I • (V_mat N V * P_chain N - P_chain N * V_mat N V) = F_chain N V := by
    unfold P_chain V_mat F_chain S_chain
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      by_cases h1 : j.val + 1 = i.val
      · have h2 : ¬ (i.val + 1 = j.val) := by omega
        simp only [h1, h2, ↓reduceIte, star_zero, star_one, sub_zero]
        calc Complex.I * ((V i : ℂ) * (Complex.I / 2 * 1) - Complex.I / 2 * 1 * (V j : ℂ))
            = (Complex.I * Complex.I) / 2 * ((V i : ℂ) - (V j : ℂ)) := by ring
          _ = ((-(1 / 2 : ℝ) * (V i - V j) : ℝ) : ℂ) := by
              rw [Complex.I_mul_I]; push_cast; ring
      · by_cases h2 : i.val + 1 = j.val
        · simp only [h1, h2, ↓reduceIte, star_zero, star_one, zero_sub]
          calc Complex.I * ((V i : ℂ) * (Complex.I / 2 * -1) - Complex.I / 2 * -1 * (V j : ℂ))
              = -(Complex.I * Complex.I) / 2 * ((V i : ℂ) - (V j : ℂ)) := by ring
            _ = ((-(1 / 2 : ℝ) * (V j - V i) : ℝ) : ℂ) := by
                rw [Complex.I_mul_I]; push_cast; ring
        · simp [h1, h2]
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hTP : Complex.I • (T_chain N t_hop * P_chain N - P_chain N * T_chain N t_hop) =
      boundaryForce N t_hop := by
    unfold T_chain P_chain
    set S := S_chain N
    have hexp : (S + Sᴴ) * (S - Sᴴ) - (S - Sᴴ) * (S + Sᴴ) =
        (-2 : ℂ) • (S * Sᴴ - Sᴴ * S) := by
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (Complex.I / 2 : ℂ) (-(t_hop : ℂ)), ← smul_sub, hexp, smul_smul, smul_smul, chain_comm_S_Sdag]
    have hcoef' : Complex.I * (-(t_hop : ℂ) * (Complex.I / 2)) * (-2 : ℂ) = -(t_hop : ℂ) := by
      calc Complex.I * (-(t_hop : ℂ) * (Complex.I / 2)) * (-2 : ℂ)
          = (t_hop : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(t_hop : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hcoef']
    unfold boundaryForce
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul]
      by_cases h0 : i.val = 0 <;> by_cases hN : i.val = N + 1 <;> simp [h0, hN]
    · simp [hij]
  have hHP : Complex.I • (H_chain N t_hop V * P_chain N - P_chain N * H_chain N t_hop V) =
      F_chain N V + boundaryForce N t_hop := by
    unfold H_chain
    calc Complex.I • ((T_chain N t_hop + V_mat N V) * P_chain N - P_chain N * (T_chain N t_hop + V_mat N V))
        = Complex.I • ((V_mat N V * P_chain N - P_chain N * V_mat N V) +
            (T_chain N t_hop * P_chain N - P_chain N * T_chain N t_hop)) := by
            congr 1; rw [Matrix.add_mul, Matrix.mul_add]; abel
      _ = Complex.I • (V_mat N V * P_chain N - P_chain N * V_mat N V) +
            Complex.I • (T_chain N t_hop * P_chain N - P_chain N * T_chain N t_hop) := smul_add _ _ _
      _ = F_chain N V + boundaryForce N t_hop := by rw [hVP, hTP]
  exact ⟨hHh, hXh, hPh, hvel, hHP⟩

private lemma dwell8d_nontrivial_ehrenfest :
    let W := W_8d (Real.pi / 2) 0 0 0
    Wᴴ * C8_u * W = -C8_u ∧
    (∀ ψ : Fin 8 → ℂ,
      cInner (W *ᵥ ψ) (C8_u *ᵥ (W *ᵥ ψ)) - cInner ψ (C8_u *ᵥ ψ) = -2 * cInner ψ (C8_u *ᵥ ψ)) ∧
    (∃ ψ : Fin 8 → ℂ, ψ ≠ 0 ∧
      cInner (W *ᵥ ψ) (C8_u *ᵥ (W *ᵥ ψ)) - cInner ψ (C8_u *ᵥ ψ) ≠ 0) := by
  intro W
  set H := Hsin_8d (Real.pi / 2) 0 0 0
  have hD8 := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2 (Real.pi / 2) 0 0 0
  rcases hD8 with ⟨hWl, hWr, _, hH2, _, hCuh, hCu2, hCHC, _⟩
  have hH2_1 : H ^ 2 = 1 := by
    rw [hH2]
    simp [Real.cos_zero, Real.sin_pi_div_two]
  have hW_skew : Wᴴ = -W := by
    have hsub2 : (W - Wᴴ) * (W - Wᴴ) = (-4 : ℂ) • 1 := by
      have hsq := hH2_1
      change ((1 / (2 * Complex.I)) • (W - Wᴴ)) ^ 2 = 1 at hsq
      rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hsq
      have hcoeff : (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) := by
        calc (1 / (2 * Complex.I)) * (1 / (2 * Complex.I))
            = 1 / (4 * (Complex.I * Complex.I)) := by ring
          _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; norm_num
      rw [hcoeff] at hsq
      simpa [smul_smul] using congrArg (fun M => (-4 : ℂ) • M) hsq
    let A : Matrix (Fin 8) (Fin 8) ℂ := W + Wᴴ
    have hAh : Aᴴ = A := by simp [A, Matrix.conjTranspose_add, add_comm]
    have hA2 : A * A = 0 := by
      have hexp : A * A = W * W + W * Wᴴ + Wᴴ * W + Wᴴ * Wᴴ := by
        dsimp [A]; simp [Matrix.add_mul, Matrix.mul_add]; abel
      have hexp2 : (W - Wᴴ) * (W - Wᴴ) = W * W - W * Wᴴ - Wᴴ * W + Wᴴ * Wᴴ := by
        simp [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hWr, hWl] at hexp hexp2
      rw [hsub2] at hexp2
      rw [hexp]
      ext i j
      have h1 := congrFun (congrFun hexp2 i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at h1 ⊢
      by_cases hij : i = j
      · simp only [hij, Matrix.one_apply_eq] at h1 ⊢; linear_combination -h1
      · simp only [Matrix.one_apply_ne hij] at h1 ⊢; linear_combination -h1
    have hA0 : A = 0 := by
      ext i j
      have hdiag : (A * A) j j = 0 := by rw [hA2]; rfl
      have hsum : ∑ k : Fin 8, ‖A k j‖ ^ 2 = 0 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_zero, Complex.ofReal_sum]
        calc ∑ k : Fin 8, ((‖A k j‖ ^ 2 : ℝ) : ℂ)
            = ∑ k : Fin 8, star (A k j) * A k j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
          _ = ∑ k : Fin 8, A j k * A k j := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hk := congrFun (congrFun hAh j) k
                simp only [Matrix.conjTranspose_apply] at hk; rw [hk]
          _ = (A * A) j j := rfl
          _ = 0 := hdiag
      have hle : ‖A i j‖ ^ 2 ≤ ∑ k : Fin 8, ‖A k j‖ ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (‖A k j‖)) (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hle.trans hsum.le) (sq_nonneg _)))
    exact eq_neg_of_add_eq_zero_right hA0
  have hW_eq : W = Complex.I • H := by
    have hHdef : H = (1 / (2 * Complex.I)) • (W - Wᴴ) := rfl
    rw [hW_skew, sub_neg_eq_add, ← two_smul ℂ W, smul_smul] at hHdef
    have hc : (1 / (2 * Complex.I)) * 2 = -Complex.I := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hc] at hHdef
    rw [hHdef, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hconj : Wᴴ * C8_u * W = -C8_u := by
    have hHC : H * C8_u = -(C8_u * H) := by
      calc H * C8_u = (C8_u * C8_u) * H * C8_u := by rw [← sq, hCu2, Matrix.one_mul]
        _ = C8_u * (C8_u * H * C8_u) := by simp only [Matrix.mul_assoc]
        _ = C8_u * (-H) := by rw [hCHC]
        _ = -(C8_u * H) := by simp
    rw [hW_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm Complex.I (star Complex.I)]
    have hHh : Hᴴ = H := by
      have hh : H = (1 / (2 * Complex.I)) • (W - Wᴴ) := rfl
      rw [hh, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      have hsc : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
        rw [Complex.star_def, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_I]
        field_simp [Complex.I_ne_zero]
      rw [hsc, neg_smul, ← smul_neg, neg_sub]
    have hst : star Complex.I * Complex.I = 1 := by
      rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
    rw [hHh, hst, one_smul, hHC, Matrix.neg_mul, Matrix.mul_assoc, ← sq, hH2_1, Matrix.mul_one]
  have hstep : ∀ ψ : Fin 8 → ℂ,
      cInner (W *ᵥ ψ) (C8_u *ᵥ (W *ᵥ ψ)) - cInner ψ (C8_u *ᵥ ψ) = -2 * cInner ψ (C8_u *ᵥ ψ) := by
    intro ψ
    have hE := CleanCrystal_Heisenberg_Robertson_And_Ehrenfest_8D.2.2.2.2.1 (Real.pi / 2) 0 0 0 C8_u ψ
    rw [hE, hconj]
    rw [show (-C8_u - C8_u) = (-2 : ℂ) • C8_u by ext i j; simp; ring,
      Matrix.smul_mulVec, cInner_smul_right4]
  refine ⟨hconj, hstep, ?_⟩
  let e₀ : Fin 8 → ℂ := Pi.single 0 1
  have he0_nz : e₀ ≠ 0 := by intro h; have := congrFun h 0; simp [e₀] at this
  have hCu_sq_v : C8_u *ᵥ (C8_u *ᵥ e₀) = e₀ := by
    rw [Matrix.mulVec_mulVec, ← sq, hCu2, Matrix.one_mulVec]
  by_cases hw : C8_u *ᵥ e₀ + e₀ = 0
  · refine ⟨e₀, he0_nz, ?_⟩
    have hCe : C8_u *ᵥ e₀ = -e₀ := eq_neg_of_add_eq_zero_left hw
    rw [hstep, hCe]
    have h1 : cInner e₀ e₀ = 1 := by rw [cInner_single_left4]; simp [e₀]
    have hneg : cInner e₀ (-e₀) = -cInner e₀ e₀ := by
      simp [cInner, mul_neg, Finset.sum_neg_distrib]
    rw [hneg, h1]
    norm_num
  · let w := C8_u *ᵥ e₀ + e₀
    refine ⟨w, hw, ?_⟩
    have hCw : C8_u *ᵥ w = w := by
      dsimp only [w]
      rw [Matrix.mulVec_add, hCu_sq_v, add_comm]
    rw [hstep, hCw, cInner_self_eq4]
    intro hz
    have hc0 : cNormSq w = 0 := Complex.ofReal_eq_zero.mp (by linear_combination -hz / 2)
    apply hw; ext i
    have hle : ‖w i‖ ^ 2 ≤ cNormSq w :=
      Finset.single_le_sum (fun j _ => sq_nonneg (‖w j‖)) (Finset.mem_univ i)
    have hni : ‖w i‖ ^ 2 = 0 := le_antisymm (hle.trans hc0.le) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hni)

/-- **Headline Theorem 6 (`CleanCrystal_SpatialLattice_Ehrenfest_ForceAndVelocity_OnZ12`, `CRY-092` / `QUA-016`, `shape, not a result`):**
1. **Parametric Spatial Tight-Binding Chain Ehrenfest Laws (`Fin (N + 2)`, all `N : ℕ`):**
   - `H_chain N t_hop V`, `X_chain N`, and `P_chain N` are ALL Hermitian.
   - **Exact Velocity Ehrenfest Law:** For EVERY `t_hop : ℝ` and EVERY spatially varying potential `V`,
     `Complex.I • (H_chain N t_hop V * X_chain N - X_chain N * H_chain N t_hop V) = ((2 * t_hop : ℝ) : ℂ) • P_chain N`,
     yielding `(cInner ψ ((Complex.I • [H, X]) *ᵥ ψ)).re = (2 * t_hop) * expVal (P_chain N) ψ`.
   - **Exact Spatial Potential Force Ehrenfest Law:**
     `Complex.I • (H_chain N t_hop V * P_chain N - P_chain N * H_chain N t_hop V) = F_chain N V + boundaryForce N t_hop`,
     so for EVERY interior-supported state `ψ` (`ψ 0 = 0`, `ψ (Fin.last (N + 1)) = 0`), the boundary force
     vanishes identically and `(cInner ψ ((Complex.I • [H, P]) *ᵥ ψ)).re = expVal (F_chain N V) ψ`.
2. **Uniform-Force Specialization on Clean-Crystal `12`-Site Chain (`N = 10` -> `Fin 12`, matching `FCC12`'s `x`-axis):**
   - Under linear potential `V_lin j = -F₀ * j`, `F_chain 10 V_lin = (F₀ : ℂ) • C_cos_chain 10`, giving exact
     interior force expectation `F₀ * expVal (C_cos_chain 10) ψ`.
   - Explicit normalized interior wavepacket `psiForce12` (`(e_5 + e_6)/√2`) has `cNormSq = 1`, zero boundary
     values, `expVal C_cos_chain = 1/2`, and force expectation `F₀ / 2 ≠ 0` whenever `F₀ ≠ 0`.
   - Explicit normalized interior wavepacket `psiVel12` (`(e_5 + i e_6)/√2`) has `cNormSq = 1`, zero boundary
     values, `expVal P_chain = 1/2`, and velocity expectation `t_hop ≠ 0` whenever `t_hop ≠ 0`.
3. **Nontrivial `DwellFlip_8D` Unitary Step Ehrenfest Link (from Part 2):**
   At `(pi/2, 0, 0, 0)`, `W_8dᴴ * C8_u * W_8d = -C8_u`, yielding exact nonzero unitary step increment
   `-2 * ⟨ψ, C8_u ψ⟩` on an explicit `ψ ≠ 0`. -/
theorem CleanCrystal_SpatialLattice_Ehrenfest_ForceAndVelocity_OnZ12 :
    (∀ (N : ℕ) (t_hop : ℝ) (V : Fin (N + 2) → ℝ),
      (H_chain N t_hop V)ᴴ = H_chain N t_hop V ∧
      (X_chain N)ᴴ = X_chain N ∧
      (P_chain N)ᴴ = P_chain N ∧
      Complex.I • (H_chain N t_hop V * X_chain N - X_chain N * H_chain N t_hop V) =
        ((2 * t_hop : ℝ) : ℂ) • P_chain N ∧
      Complex.I • (H_chain N t_hop V * P_chain N - P_chain N * H_chain N t_hop V) =
        F_chain N V + boundaryForce N t_hop ∧
      (∀ ψ : Fin (N + 2) → ℂ,
        expVal (Complex.I • (H_chain N t_hop V * X_chain N - X_chain N * H_chain N t_hop V)) ψ =
          2 * t_hop * expVal (P_chain N) ψ) ∧
      (∀ ψ : Fin (N + 2) → ℂ, ψ 0 = 0 → ψ (Fin.last (N + 1)) = 0 →
        boundaryForce N t_hop *ᵥ ψ = 0 ∧
        expVal (Complex.I • (H_chain N t_hop V * P_chain N - P_chain N * H_chain N t_hop V)) ψ =
          expVal (F_chain N V) ψ)) ∧
    ((∀ F₀ : ℝ, F_chain 10 (fun j : Fin 12 => -F₀ * (j.val : ℝ)) = (F₀ : ℂ) • C_cos_chain 10) ∧
      (∀ (t_hop F₀ : ℝ) (ψ : Fin 12 → ℂ), ψ 0 = 0 → ψ 11 = 0 →
        expVal (Complex.I • (H_chain 10 t_hop (fun j => -F₀ * (j.val : ℝ)) * P_chain 10 -
            P_chain 10 * H_chain 10 t_hop (fun j => -F₀ * (j.val : ℝ)))) ψ =
          F₀ * expVal (C_cos_chain 10) ψ) ∧
      (psiForce12 0 = 0 ∧ psiForce12 11 = 0 ∧ cNormSq psiForce12 = 1 ∧
        expVal (C_cos_chain 10) psiForce12 = 1 / 2 ∧
        ∀ t_hop F₀ : ℝ,
          expVal (Complex.I • (H_chain 10 t_hop (fun j => -F₀ * (j.val : ℝ)) * P_chain 10 -
              P_chain 10 * H_chain 10 t_hop (fun j => -F₀ * (j.val : ℝ)))) psiForce12 = F₀ / 2) ∧
      (psiVel12 0 = 0 ∧ psiVel12 11 = 0 ∧ cNormSq psiVel12 = 1 ∧
        expVal (P_chain 10) psiVel12 = 1 / 2 ∧
        ∀ (t_hop : ℝ) (V : Fin 12 → ℝ),
          expVal (Complex.I • (H_chain 10 t_hop V * X_chain 10 -
              X_chain 10 * H_chain 10 t_hop V)) psiVel12 = t_hop)) ∧
    (let W := W_8d (Real.pi / 2) 0 0 0
     Wᴴ * C8_u * W = -C8_u ∧
     (∀ ψ : Fin 8 → ℂ,
       cInner (W *ᵥ ψ) (C8_u *ᵥ (W *ᵥ ψ)) - cInner ψ (C8_u *ᵥ ψ) = -2 * cInner ψ (C8_u *ᵥ ψ)) ∧
     (∃ ψ : Fin 8 → ℂ, ψ ≠ 0 ∧
       cInner (W *ᵥ ψ) (C8_u *ᵥ (W *ᵥ ψ)) - cInner ψ (C8_u *ᵥ ψ) ≠ 0)) := by
  have hssC : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hstar : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hFlin : ∀ F₀ : ℝ, F_chain 10 (fun j : Fin 12 => -F₀ * (j.val : ℝ)) = (F₀ : ℂ) • C_cos_chain 10 := by
    intro F₀
    unfold F_chain C_cos_chain S_chain
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    by_cases h1 : j.val + 1 = i.val
    · have h2 : ¬ (i.val + 1 = j.val) := by omega
      have hcast : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast h1.symm
      simp only [h1, h2, ↓reduceIte, hcast, star_zero]
      push_cast; ring
    · by_cases h2 : i.val + 1 = j.val
      · have hcast : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h2.symm
        simp only [h1, h2, ↓reduceIte, hcast, star_one]
        push_cast; ring
      · simp [h1, h2]
  have hF_bnd : ∀ (N : ℕ) (t_hop : ℝ) (ψ : Fin (N + 2) → ℂ),
      ψ 0 = 0 → ψ (Fin.last (N + 1)) = 0 → boundaryForce N t_hop *ᵥ ψ = 0 := by
    intro N t_hop ψ h0 hN
    ext i
    rw [boundaryForce, Matrix.mulVec_diagonal]
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi, h0, mul_zero]; rfl
    · by_cases hiN : i.val = N + 1
      · have hi : i = Fin.last (N + 1) := Fin.ext hiN
        rw [hi, hN, mul_zero]; rfl
      · simp [hi0, hiN]
  have hpF0 : psiForce12 0 = 0 := by simp [psiForce12, Pi.single_eq_of_ne]
  have hpF11 : psiForce12 11 = 0 := by simp [psiForce12, Pi.single_eq_of_ne]
  have hpFn : cNormSq psiForce12 = 1 := by
    apply Complex.ofReal_injective
    rw [← cInner_self_eq4, Complex.ofReal_one]
    unfold psiForce12
    rw [cInner_smul_left4, cInner_smul_right4, hstar, ← mul_assoc, hssC]
    have h56 : cInner (Pi.single (5 : Fin 12) (1 : ℂ) + Pi.single 6 1)
        (Pi.single (5 : Fin 12) (1 : ℂ) + Pi.single 6 1) = 2 := by
      rw [cInner_add_left4, cInner_add_right4, cInner_add_right4,
        cInner_single_left4, cInner_single_left4, cInner_single_left4, cInner_single_left4]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne]
      norm_num
    rw [h56]; norm_num
  have hpF_cos : expVal (C_cos_chain 10) psiForce12 = 1 / 2 := by
    unfold expVal psiForce12
    rw [Matrix.mulVec_smul, cInner_smul_left4, cInner_smul_right4, hstar, ← mul_assoc, hssC]
    have hC5 : C_cos_chain 10 *ᵥ Pi.single (5 : Fin 12) (1 : ℂ) =
        (1 / 2 : ℂ) • (Pi.single 4 1 + Pi.single 6 1) := by
      ext i
      rw [mulVec_single_one4]
      simp only [C_cos_chain, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
        S_chain, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      fin_cases i <;> simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    have hC6 : C_cos_chain 10 *ᵥ Pi.single (6 : Fin 12) (1 : ℂ) =
        (1 / 2 : ℂ) • (Pi.single 5 1 + Pi.single 7 1) := by
      ext i
      rw [mulVec_single_one4]
      simp only [C_cos_chain, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
        S_chain, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      fin_cases i <;> simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    rw [Matrix.mulVec_add, hC5, hC6, cInner_add_left4, cInner_add_right4, cInner_add_right4,
      cInner_smul_right4, cInner_smul_right4, cInner_single_left4, cInner_single_left4,
      cInner_single_left4, cInner_single_left4]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    norm_num
  have hpV0 : psiVel12 0 = 0 := by simp [psiVel12, Pi.single_eq_of_ne]
  have hpV11 : psiVel12 11 = 0 := by simp [psiVel12, Pi.single_eq_of_ne]
  have hpVn : cNormSq psiVel12 = 1 := by
    apply Complex.ofReal_injective
    rw [← cInner_self_eq4, Complex.ofReal_one]
    unfold psiVel12
    rw [cInner_smul_left4, cInner_smul_right4, hstar, ← mul_assoc, hssC]
    have h56 : cInner (Pi.single (5 : Fin 12) (1 : ℂ) + Complex.I • Pi.single 6 1)
        (Pi.single (5 : Fin 12) (1 : ℂ) + Complex.I • Pi.single 6 1) = 2 := by
      rw [cInner_add_left4, cInner_add_right4, cInner_add_right4,
        cInner_smul_left4, cInner_smul_right4, cInner_smul_right4, cInner_smul_left4,
        cInner_single_left4, cInner_single_left4, cInner_single_left4, cInner_single_left4]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne, Complex.conj_I]
      ring
    rw [h56]; norm_num
  have hpV_P : expVal (P_chain 10) psiVel12 = 1 / 2 := by
    unfold expVal psiVel12
    rw [Matrix.mulVec_smul, cInner_smul_left4, cInner_smul_right4, hstar, ← mul_assoc, hssC]
    have hP5 : P_chain 10 *ᵥ Pi.single (5 : Fin 12) (1 : ℂ) =
        (Complex.I / 2 : ℂ) • (Pi.single 6 1 - Pi.single 4 1) := by
      ext i
      rw [mulVec_single_one4]
      simp only [P_chain, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
        S_chain, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      fin_cases i <;> simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    have hP6 : P_chain 10 *ᵥ Pi.single (6 : Fin 12) (1 : ℂ) =
        (Complex.I / 2 : ℂ) • (Pi.single 7 1 - Pi.single 5 1) := by
      ext i
      rw [mulVec_single_one4]
      simp only [P_chain, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
        S_chain, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      fin_cases i <;> simp [Pi.single_eq_same, Pi.single_eq_of_ne]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hP5, hP6,
      cInner_add_left4, cInner_add_right4, cInner_add_right4,
      cInner_smul_left4, cInner_smul_right4, cInner_smul_right4, cInner_smul_right4,
      cInner_smul_left4, cInner_smul_right4, cInner_smul_right4,
      cInner_single_left4, cInner_single_left4, cInner_single_left4, cInner_single_left4]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (5 : Fin 12) ≠ 6),
      Pi.single_eq_of_ne (by decide : (6 : Fin 12) ≠ 5),
      Pi.single_eq_of_ne (by decide : (5 : Fin 12) ≠ 4),
      Pi.single_eq_of_ne (by decide : (6 : Fin 12) ≠ 4),
      Pi.single_eq_of_ne (by decide : (5 : Fin 12) ≠ 7),
      Pi.single_eq_of_ne (by decide : (6 : Fin 12) ≠ 7),
      Complex.star_def, Complex.conj_I]
    have hc : ((1 / 2 : ℂ) * ((Complex.I / 2 * (0 - 0) + Complex.I * (Complex.I / 2 * (0 - 1))) +
        ((-Complex.I) * (Complex.I / 2 * (1 - 0)) + (-Complex.I) * (Complex.I * (Complex.I / 2 * (0 - 0)))))) =
        (1 / 2 : ℂ) := by
      calc _ = (1 / 2 : ℂ) * (-(Complex.I * Complex.I)) := by ring
        _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hc]; norm_num
  refine ⟨fun N t_hop V => ?_, ⟨hFlin, ?_, ⟨hpF0, hpF11, hpFn, hpF_cos, ?_⟩,
      ⟨hpV0, hpV11, hpVn, hpV_P, ?_⟩⟩, dwell8d_nontrivial_ehrenfest⟩
  · obtain ⟨hHh, hXh, hPh, hvel, hHP⟩ := chain_ehrenfest_identities N t_hop V
    refine ⟨hHh, hXh, hPh, hvel, hHP, fun ψ => ?_, fun ψ h0 hN => ?_⟩
    · unfold expVal
      rw [hvel, Matrix.smul_mulVec, cInner_smul_right4]
      simp [Complex.mul_re]
    · have hbf := hF_bnd N t_hop ψ h0 hN
      refine ⟨hbf, ?_⟩
      unfold expVal
      rw [hHP, Matrix.add_mulVec, hbf, add_zero]
  · intro t_hop F₀ ψ h0 h11
    have h11' : ψ (Fin.last 11) = 0 := h11
    obtain ⟨_, _, _, _, hHP⟩ := chain_ehrenfest_identities 10 t_hop (fun j : Fin 12 => -F₀ * (j.val : ℝ))
    have hbf := hF_bnd 10 t_hop ψ h0 h11'
    unfold expVal
    rw [hHP, Matrix.add_mulVec, hbf, add_zero, hFlin F₀, Matrix.smul_mulVec, cInner_smul_right4]
    simp [Complex.mul_re]
  · intro t_hop F₀
    obtain ⟨_, _, _, _, hHP⟩ := chain_ehrenfest_identities 10 t_hop (fun j : Fin 12 => -F₀ * (j.val : ℝ))
    have hbf := hF_bnd 10 t_hop psiForce12 hpF0 hpF11
    have hex : expVal (Complex.I • (H_chain 10 t_hop (fun j => -F₀ * (j.val : ℝ)) * P_chain 10 -
          P_chain 10 * H_chain 10 t_hop (fun j => -F₀ * (j.val : ℝ)))) psiForce12 =
        F₀ * expVal (C_cos_chain 10) psiForce12 := by
      unfold expVal
      rw [hHP, Matrix.add_mulVec, hbf, add_zero, hFlin F₀, Matrix.smul_mulVec, cInner_smul_right4]
      simp [Complex.mul_re]
    rw [hex, hpF_cos]
    ring
  · intro t_hop V
    obtain ⟨_, _, _, hvel, _⟩ := chain_ehrenfest_identities 10 t_hop V
    have hex : expVal (Complex.I • (H_chain 10 t_hop V * X_chain 10 -
          X_chain 10 * H_chain 10 t_hop V)) psiVel12 = 2 * t_hop * expVal (P_chain 10) psiVel12 := by
      unfold expVal
      rw [hvel, Matrix.smul_mulVec, cInner_smul_right4]
      simp [Complex.mul_re]
    rw [hex, hpV_P]
    ring

/-! ## Axiom check on headline theorems -/

#print axioms CleanCrystal_Heisenberg_Robertson_And_Ehrenfest_8D
#print axioms CleanCrystal_SpatialLattice_Ehrenfest_ForceAndVelocity_OnZ12

end Reached.UncertaintyAndEhrenfest
