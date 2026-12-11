import Mathlib
import Physics.Counts.Chi
import TopDown.Chi.ChiFromQuaternion

/-!
# The quaternion χ is a vector of the doublet of the first storey's group

**Records:** CRY-844
**Shows:**
- (1) `rho`: `z₁ + z₂ j ↦ [[z₁, z₂], [-z̄₂, z̄₁]]` is multiplicative, `rho_mul`; its determinant is `|q|²` and `rho q · (rho q)^* = |q|²·1`, so unit quaternions land in `specialUnitaryGroup (Fin 2) ℂ`; `rho_injective`; `rho_surjective` (every special unitary `2 × 2` matrix is `rho q` for a unit `q`): `unitSphere ≃*.
- (2) `phase_on_components`: the phase sends `z₁ ↦ e^{iφ} z₁`, `z₂ ↦ e^{-iφ} z₂`: charges `+1`, `-1` for the doublet; `doublet_charges`: they are `charge (1/2)` and `charge (-1/2)` for the weights `±(1/2) α`.
- (3) `square_blind_to_phase`: `|q e^{iφ}| = |q|` and `q e^{iφ} · i · conj(q e^{iφ}) = q i q̄` (this file's terms), and the square is light-like, from `ChiFromQuaternion`.
- (4) `first_storey_is_A1`: storey 1 is exactly `{α, -α}`, two roots, `α ≠ -α`, `pair α α = 2`, `pair α (-α) = -2`, and of type `A1` (Cartan matrix `[2]`).
- `chi_is_the_first_storey` collects them.
**Does not show:**
- That the bits and ticks of chapter 1 are the two ends of the root pair (a reading, CRY-039).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.ChiIsTheFirstStorey

open Quaternion Matrix Physics.Counts.Chi TopDown.Chi.ChiFromQuaternion

noncomputable section

/-! ## The unit quaternions and SU(2) -/

/-- The unit quaternions, as a submonoid of `ℍ[ℝ]` (defined here: `|q|² = 1`). -/
def unitSphere : Submonoid ℍ[ℝ] where
  carrier := {q | Quaternion.normSq q = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, ha, hb]; norm_num

/-- First complex coordinate of `q = z₁ + z₂ j`. -/
def z1 (q : ℍ[ℝ]) : ℂ := ⟨q.re, q.imI⟩
/-- Second complex coordinate of `q = z₁ + z₂ j`. -/
def z2 (q : ℍ[ℝ]) : ℂ := ⟨q.imJ, q.imK⟩

/-- The `2 × 2` complex matrix of `z₁ + z₂ j`. -/
def rho (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z1 q, z2 q; -(starRingEnd ℂ (z2 q)), starRingEnd ℂ (z1 q)]

theorem rho_mul (p q : ℍ[ℝ]) : rho (p * q) = rho p * rho q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rho, z1, z2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> ring)

theorem rho_one : rho 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho, z1, z2, Complex.ext_iff]

theorem rho_det (q : ℍ[ℝ]) : (rho q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  simp [rho, z1, z2, Matrix.det_fin_two, Quaternion.normSq_def', Complex.ext_iff, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  constructor <;> ring

theorem rho_mul_star (q : ℍ[ℝ]) :
    rho q * star (rho q) = ((Quaternion.normSq q : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rho, z1, z2, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.normSq_def', Complex.ext_iff, ← Complex.ofReal_pow, ← Complex.ofReal_add]
     <;> (try constructor) <;> ring)

/-- **(1) The unit quaternions map into `SU(2)`**, multiplicatively. -/
def toSU2 : unitSphere →* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun q := ⟨rho q.1, by
    have h : Quaternion.normSq q.1 = 1 := q.2
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, rho_mul_star, rho_det, h]
    simp⟩
  map_one' := by
    apply Subtype.ext
    exact rho_one
  map_mul' a b := by
    apply Subtype.ext
    exact rho_mul a.1 b.1

theorem rho_injective : Function.Injective rho := by
  intro p q h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [rho, z1, z2, Complex.ext_iff] at h00 h01
  ext <;> simp [h00, h01]

theorem toSU2_injective : Function.Injective toSU2 := by
  intro a b h
  apply Subtype.ext
  apply rho_injective
  exact congrArg Subtype.val h

theorem toSU2_surjective : Function.Surjective toSU2 := by
  intro M
  have hM := M.2
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hM
  obtain ⟨hu, hd⟩ := hM
  have hinv : (M.1)⁻¹ = star M.1 := Matrix.inv_eq_right_inv hu
  have hadj : (M.1)⁻¹ = Matrix.adjugate M.1 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hd]; simp
  have e : Matrix.adjugate M.1 = star M.1 := hadj ▸ hinv
  rw [Matrix.adjugate_fin_two] at e
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  simp at e00 e01
  have h00 := congrFun (congrFun hu 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at h00
  have hn : Quaternion.normSq (⟨(M.1 0 0).re, (M.1 0 0).im, (M.1 0 1).re, (M.1 0 1).im⟩ : ℍ[ℝ]) = 1 := by
    simp [Quaternion.normSq_def']
    nlinarith [h00.1]
  refine ⟨⟨⟨(M.1 0 0).re, (M.1 0 0).im, (M.1 0 1).re, (M.1 0 1).im⟩, hn⟩, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toSU2, rho, z1, z2]
  · simpa using congrArg (starRingEnd ℂ) e01
  · exact e00.symm

/-- **(1) `unitSphere ≃* SU(2)`.** -/
def unitSphereEquiv : unitSphere ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  MulEquiv.ofBijective toSU2 ⟨toSU2_injective, toSU2_surjective⟩

/-- The phase `e^{iφ}` is a unit quaternion. -/
theorem cexp_mem (φ : ℝ) : TopDown.Dynamics.Body.DiracWalk.cexp φ ∈ unitSphere := by
  show Quaternion.normSq (TopDown.Dynamics.Body.DiracWalk.cexp φ) = 1
  simp [TopDown.Dynamics.Body.DiracWalk.cexp, Quaternion.normSq_def']

/-- **The phase is the torus**: `rho e^{iφ} = diag(e^{iφ}, e^{-iφ})`. -/
theorem rho_cexp (φ : ℝ) :
    rho (TopDown.Dynamics.Body.DiracWalk.cexp φ) = Matrix.diagonal ![Complex.exp (φ * Complex.I), Complex.exp (-(φ * Complex.I))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho, z1, z2, TopDown.Dynamics.Body.DiracWalk.cexp, Complex.ext_iff, Complex.exp_re, Complex.exp_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Matrix.diagonal_apply]

/-- `rho` of the phase, as a unit-quaternion element is in the diagonal torus of `SU(2)`. -/
theorem toSU2_cexp (φ : ℝ) :
    ((toSU2 ⟨TopDown.Dynamics.Body.DiracWalk.cexp φ, cexp_mem φ⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal ![Complex.exp (φ * Complex.I), Complex.exp (-(φ * Complex.I))] :=
  rho_cexp φ

/-! ## (2) The weights -/

/-- **The phase on the two complex components**: `z₁ ↦ e^{iφ} z₁`, `z₂ ↦ e^{-iφ} z₂`: charges
`+1` and `-1`. -/
theorem phase_on_components (q : ℍ[ℝ]) (φ : ℝ) :
    z1 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = Complex.exp (φ * Complex.I) * z1 q ∧
    z2 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = Complex.exp (-(φ * Complex.I)) * z2 q := by
  constructor <;>
  · apply Complex.ext <;>
      simp [z1, z2, TopDown.Dynamics.Body.DiracWalk.cexp, Complex.exp_re, Complex.exp_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-- The torus charge of a weight `c · α` (`c` rational), in units of `φ`: `⟨c α, α^∨⟩ = c · pair α α`.
A normalisation, stated here, not a theorem. -/
def charge (c : ℚ) : ℚ := c * (pair chiRoot chiRoot : ℚ)

theorem pair_chiRoot_chiRoot : pair chiRoot chiRoot = 2 := by
  simp [pair, chiRoot, cartanEnt, cartanRows]

theorem pair_chiRoot_neg : pair chiRoot (-chiRoot) = -2 := by
  simp [pair, chiRoot, cartanEnt, cartanRows]

/-- **The doublet's weights are `±(1/2) α`**: their charges are `+1` and `-1`, the exponents of
`phase_on_components`. -/
theorem doublet_charges : charge (1 / 2) = 1 ∧ charge (-1 / 2) = -1 := by
  simp [charge, pair_chiRoot_chiRoot]

/-- The adjoint triple `D x q = q x q̄`. -/
def D (x q : ℍ[ℝ]) : ℍ[ℝ] := q * x * star q

theorem D_phase (x q : ℍ[ℝ]) (φ : ℝ) :
    D x (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)
      = q * (TopDown.Dynamics.Body.DiracWalk.cexp φ * x * star (TopDown.Dynamics.Body.DiracWalk.cexp φ)) * star q := by
  simp [D, star_mul, mul_assoc]

/-- **The adjoint under the phase**: `D i` is fixed; `D j`, `D k` turn into each other by `2φ`. -/
theorem adjoint_phase (q : ℍ[ℝ]) (φ : ℝ) :
    D TopDown.Dynamics.Body.DiracWalk.Iq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = D TopDown.Dynamics.Body.DiracWalk.Iq q ∧
    D TopDown.Dynamics.Body.DiracWalk.Jq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)
      = Real.cos (2 * φ) • D TopDown.Dynamics.Body.DiracWalk.Jq q + Real.sin (2 * φ) • D TopDown.Dynamics.Body.DiracWalk.Kq q ∧
    D TopDown.Dynamics.Body.DiracWalk.Kq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)
      = Real.cos (2 * φ) • D TopDown.Dynamics.Body.DiracWalk.Kq q - Real.sin (2 * φ) • D TopDown.Dynamics.Body.DiracWalk.Jq q := by
  have hs := Real.sin_sq_add_cos_sq φ
  have eI : TopDown.Dynamics.Body.DiracWalk.cexp φ * TopDown.Dynamics.Body.DiracWalk.Iq * star (TopDown.Dynamics.Body.DiracWalk.cexp φ) = TopDown.Dynamics.Body.DiracWalk.Iq := by
    ext <;> simp [TopDown.Dynamics.Body.DiracWalk.cexp, TopDown.Dynamics.Body.DiracWalk.Iq] <;> nlinarith [hs]
  have eJ : TopDown.Dynamics.Body.DiracWalk.cexp φ * TopDown.Dynamics.Body.DiracWalk.Jq * star (TopDown.Dynamics.Body.DiracWalk.cexp φ)
      = Real.cos (2 * φ) • TopDown.Dynamics.Body.DiracWalk.Jq + Real.sin (2 * φ) • TopDown.Dynamics.Body.DiracWalk.Kq := by
    ext <;> simp [TopDown.Dynamics.Body.DiracWalk.cexp, TopDown.Dynamics.Body.DiracWalk.Jq, TopDown.Dynamics.Body.DiracWalk.Kq, Real.cos_two_mul, Real.sin_two_mul] <;>
      nlinarith [hs]
  have eK : TopDown.Dynamics.Body.DiracWalk.cexp φ * TopDown.Dynamics.Body.DiracWalk.Kq * star (TopDown.Dynamics.Body.DiracWalk.cexp φ)
      = Real.cos (2 * φ) • TopDown.Dynamics.Body.DiracWalk.Kq - Real.sin (2 * φ) • TopDown.Dynamics.Body.DiracWalk.Jq := by
    ext <;> simp [TopDown.Dynamics.Body.DiracWalk.cexp, TopDown.Dynamics.Body.DiracWalk.Jq, TopDown.Dynamics.Body.DiracWalk.Kq, Real.cos_two_mul, Real.sin_two_mul] <;>
      nlinarith [hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [D_phase, eI]; rfl
  · rw [D_phase, eJ]; simp [D, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · rw [D_phase, eK]; simp [D, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

/-- **The adjoint weights are `0, α, -α`.** The complex coefficient `a + i b` of
`a·D j + b·D k` is multiplied by `e^{2iφ}` (charge `+2`) and its conjugate by `e^{-2iφ}`
(charge `-2`), while `D i` is fixed (charge `0`). -/
theorem adjoint_weights (q : ℍ[ℝ]) (φ a b : ℝ) :
    ∃ a' b' : ℝ,
      (⟨a', b'⟩ : ℂ) = Complex.exp (2 * φ * Complex.I) * ⟨a, b⟩ ∧
      (⟨a', -b'⟩ : ℂ) = Complex.exp (-(2 * φ * Complex.I)) * ⟨a, -b⟩ ∧
      a • D TopDown.Dynamics.Body.DiracWalk.Jq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) + b • D TopDown.Dynamics.Body.DiracWalk.Kq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)
        = a' • D TopDown.Dynamics.Body.DiracWalk.Jq q + b' • D TopDown.Dynamics.Body.DiracWalk.Kq q := by
  obtain ⟨-, hJ, hK⟩ := adjoint_phase q φ
  refine ⟨a * Real.cos (2 * φ) - b * Real.sin (2 * φ), a * Real.sin (2 * φ) + b * Real.cos (2 * φ),
    ?_, ?_, ?_⟩
  · apply Complex.ext <;>
      simp [Complex.exp_re, Complex.exp_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] <;> ring
  · apply Complex.ext <;>
      simp [Complex.exp_re, Complex.exp_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg] <;> ring
  · rw [hJ, hK]
    ext <;> simp <;> ring

/-- The charges of the adjoint's three directions: `0, 2, -2` are `charge` of `0, α, -α`. -/
theorem adjoint_charges : charge 0 = 0 ∧ charge 1 = 2 ∧ charge (-1) = -2 := by
  simp [charge, pair_chiRoot_chiRoot]

/-! ## (3) The square does not see the phase -/

/-- **(3)** `|q e^{iφ}| = |q|`, `q e^{iφ} · i · conj(q e^{iφ}) = q i q̄`, and the square is
light-like (the repository's `one_hand_null`). -/
theorem square_blind_to_phase (q : ℍ[ℝ]) (φ : ℝ) :
    Quaternion.normSq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = Quaternion.normSq q ∧
    (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) * TopDown.Dynamics.Body.DiracWalk.Iq * star (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)
      = q * TopDown.Dynamics.Body.DiracWalk.Iq * star q ∧
    TopDown.Chi.ManyChi.det4 (Quaternion.normSq q) (dirOf q) = 0 :=
  ⟨(one_hand_phase_free q φ).1, (adjoint_phase q φ).1, one_hand_null q⟩

/-! ## (4) The first storey is A1 -/

open Physics.E8.Storeys Physics.E8.Ground in
/-- **(4)** Storey 1 is exactly the two roots `α`, `-α` (distinct), with Cartan integers
`pair α α = 2`, `pair α (-α) = -2`, and its Cartan matrix is that of `A1`, `[2]`. -/
theorem first_storey_is_A1 :
    Storey 1 = {chiRoot, -chiRoot} ∧ chiRoot ≠ -chiRoot ∧
    pair chiRoot chiRoot = 2 ∧ pair chiRoot (-chiRoot) = -2 ∧
    Iso (storey 1 (by norm_num)) (CartanMatrix.A 1) ∧ CartanMatrix.A 1 0 0 = 2 := by
  refine ⟨storey_one, ?_, pair_chiRoot_chiRoot, pair_chiRoot_neg, type_E1', ?_⟩
  · intro h
    have := congrFun h 0
    simp [chiRoot] at this
  · decide

open Physics.E8.Storeys Physics.E8.Ground in
/-- **The quaternion χ is a vector of the doublet of the group whose root system is the first
storey; its phase is that group's torus; its square lies in the adjoint, where the root and its
opposite appear as the two charged directions.** -/
theorem chi_is_the_first_storey :
    -- (4) the first storey: `{α, -α}`, `pair α α = 2`, type A1
    (Storey 1 = {chiRoot, -chiRoot} ∧ pair chiRoot chiRoot = 2 ∧
      Iso (storey 1 (by norm_num)) (CartanMatrix.A 1))
    -- (1) its group is the unit quaternions: `unitSphere ≃* SU(2)`, the phase is the diagonal torus
    ∧ (Function.Bijective toSU2 ∧
        ∀ φ : ℝ, rho (TopDown.Dynamics.Body.DiracWalk.cexp φ) =
          Matrix.diagonal ![Complex.exp (φ * Complex.I), Complex.exp (-(φ * Complex.I))])
    -- (2) the doublet: components of charge `+1`, `-1` = `charge (±1/2)`, weights `±α/2`
    ∧ ((∀ (q : ℍ[ℝ]) (φ : ℝ), z1 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = Complex.exp (φ * Complex.I) * z1 q ∧
          z2 (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = Complex.exp (-(φ * Complex.I)) * z2 q) ∧
        charge (1 / 2) = 1 ∧ charge (-1 / 2) = -1)
    -- (2) the adjoint: `D i` fixed (charge 0); `D j, D k` turn by `2φ` (charges `±2 = charge (±1)`)
    ∧ ((∀ (q : ℍ[ℝ]) (φ : ℝ), D TopDown.Dynamics.Body.DiracWalk.Iq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = D TopDown.Dynamics.Body.DiracWalk.Iq q) ∧
        (∀ (q : ℍ[ℝ]) (φ a b : ℝ), ∃ a' b' : ℝ,
          (⟨a', b'⟩ : ℂ) = Complex.exp (2 * φ * Complex.I) * ⟨a, b⟩ ∧
          a • D TopDown.Dynamics.Body.DiracWalk.Jq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) + b • D TopDown.Dynamics.Body.DiracWalk.Kq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)
            = a' • D TopDown.Dynamics.Body.DiracWalk.Jq q + b' • D TopDown.Dynamics.Body.DiracWalk.Kq q) ∧
        charge 0 = 0 ∧ charge 1 = 2 ∧ charge (-1) = -2)
    -- (3) the square is blind to the phase and light-like
    ∧ (∀ (q : ℍ[ℝ]) (φ : ℝ), Quaternion.normSq (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) = Quaternion.normSq q ∧
        (q * TopDown.Dynamics.Body.DiracWalk.cexp φ) * TopDown.Dynamics.Body.DiracWalk.Iq * star (q * TopDown.Dynamics.Body.DiracWalk.cexp φ)
          = q * TopDown.Dynamics.Body.DiracWalk.Iq * star q ∧
        TopDown.Chi.ManyChi.det4 (Quaternion.normSq q) (dirOf q) = 0) := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := first_storey_is_A1
  refine ⟨⟨h1, h3, h5⟩, ⟨⟨toSU2_injective, toSU2_surjective⟩, rho_cexp⟩,
    ⟨phase_on_components, doublet_charges.1, doublet_charges.2⟩,
    ⟨fun q φ => (adjoint_phase q φ).1, fun q φ a b => ?_, adjoint_charges⟩,
    square_blind_to_phase⟩
  obtain ⟨a', b', h, -, h'⟩ := adjoint_weights q φ a b
  exact ⟨a', b', h, h'⟩

end

end Mixed.Counts.ChiIsTheFirstStorey

#print axioms Mixed.Counts.ChiIsTheFirstStorey.chi_is_the_first_storey
