import Mathlib
import Physics.E8.Basic

/-!
# Section 6 Algebraic Core I: Anti-Hermitian Dirac Seesaw, `S_3` Block Invariance, and `SU(5)` Trace Identity

**Records:** CRY-1788
**Shows:**
- Proves the main results (skew_of_herm_antisym_sym, inv_conjTranspose_eq_neg_inv, seesaw_antiHermitian, gram_eq_neg_sq, gram_hermitian, gram_posSemidef, kineticBlock_conjTranspose, kineticBlock_mul) on the module's objects.
**Does not show:**
- The specific numerical `E_8` entries of `B_ν`, `M_ss`, and `H_ν`;
- Any dynamical derivation of `D(m)^7` or of the phase-weight ansatz `(w_d, w_l) * Φ`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.DiracSeesawAndTrace

open Matrix BigOperators

section AntiHermitianSeesaw

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Entrywise product of a Hermitian matrix `H` with a real antisymmetric sign `ε`,
a real symmetric sign `σ`, and real symmetric weights `w i * w j` is anti-Hermitian. -/
theorem skew_of_herm_antisym_sym
    (H : Matrix ι ι ℂ) (hH : Hᴴ = H)
    (ε : ι → ι → ℝ) (hε : ∀ i j, ε j i = -ε i j)
    (σ : ι → ι → ℝ) (hσ : ∀ i j, σ j i = σ i j)
    (w : ι → ℝ) :
    let M : Matrix ι ι ℂ := Matrix.of fun i j => ((ε i j * σ i j * w i * w j : ℝ) : ℂ) * H i j
    Mᴴ = -M := by
  intro M
  ext i j
  have hHij : star (H j i) = H i j := by
    have := congr_fun (congr_fun hH i) j
    simpa [Matrix.conjTranspose_apply] using this
  simp only [M, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal, hε j i, hσ j i, hHij]
  push_cast
  ring

/-- The two-sided inverse of an anti-Hermitian matrix is anti-Hermitian. -/
theorem inv_conjTranspose_eq_neg_inv
    (M M_inv : Matrix ι ι ℂ) (hM : Mᴴ = -M)
    (_hL : M_inv * M = 1) (hR : M * M_inv = 1) :
    M_invᴴ = -M_inv := by
  have h1 : M_invᴴ * Mᴴ = 1 := by
    calc M_invᴴ * Mᴴ = (M * M_inv)ᴴ := (Matrix.conjTranspose_mul M M_inv).symm
      _ = (1 : Matrix ι ι ℂ)ᴴ := by rw [hR]
      _ = 1 := Matrix.conjTranspose_one
  rw [hM, Matrix.mul_neg] at h1
  have h2 : -(M_invᴴ * M) * M_inv = 1 * M_inv := by rw [h1]
  calc M_invᴴ = M_invᴴ * 1 := (Matrix.mul_one _).symm
    _ = M_invᴴ * (M * M_inv) := by rw [hR]
    _ = (M_invᴴ * M) * M_inv := (Matrix.mul_assoc _ _ _).symm
    _ = -(-(M_invᴴ * M) * M_inv) := by simp
    _ = -(1 * M_inv) := by rw [h2]
    _ = -M_inv := by simp

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
/-- The seesaw matrix `M_eff = -(B * M_inv * Bᴴ)` is anti-Hermitian whenever `M_inv` is. -/
theorem seesaw_antiHermitian
    (B : Matrix α ι ℂ) (M_inv : Matrix ι ι ℂ) (hMinv : M_invᴴ = -M_inv) :
    let M_eff : Matrix α α ℂ := -(B * M_inv * Bᴴ)
    M_effᴴ = -M_eff := by
  intro M_eff
  dsimp [M_eff]
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hMinv]
  simp [Matrix.mul_assoc]

omit [DecidableEq α] in
/-- For an anti-Hermitian matrix `M`, `M * Mᴴ = -(M * M)`. -/
theorem gram_eq_neg_sq (M : Matrix α α ℂ) (hM : Mᴴ = -M) :
    M * Mᴴ = -(M * M) := by
  rw [hM, Matrix.mul_neg]

omit [DecidableEq α] in
/-- `M * Mᴴ` is Hermitian. -/
theorem gram_hermitian (M : Matrix α α ℂ) :
    (M * Mᴴ)ᴴ = M * Mᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Quadratic form `star x ⬝ᵥ ((M * Mᴴ) *ᵥ x)` has nonnegative real part (equals `∑ i, ‖(Mᴴ *ᵥ x) i‖^2`). -/
theorem gram_posSemidef (M : Matrix α α ℂ) (x : α → ℂ) :
    0 ≤ (star x ⬝ᵥ ((M * Mᴴ) *ᵥ x)).re := by
  have h : star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = ∑ i : α, star ((Mᴴ *ᵥ x) i) * (Mᴴ *ᵥ x) i := by
    calc star x ⬝ᵥ ((M * Mᴴ) *ᵥ x)
        = star x ⬝ᵥ (M *ᵥ (Mᴴ *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
      _ = (star x ᵥ* M) ⬝ᵥ (Mᴴ *ᵥ x) := Matrix.dotProduct_mulVec (star x) M (Mᴴ *ᵥ x)
      _ = star (Mᴴ *ᵥ x) ⬝ᵥ (Mᴴ *ᵥ x) := by
            congr 1
            ext i
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      _ = ∑ i : α, star ((Mᴴ *ᵥ x) i) * (Mᴴ *ᵥ x) i := by rfl
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hmul : (star ((Mᴴ *ᵥ x) i) * (Mᴴ *ᵥ x) i).re =
      ((Mᴴ *ᵥ x) i).re ^ 2 + ((Mᴴ *ᵥ x) i).im ^ 2 := by
    simp [Complex.mul_re]
    ring
  rw [hmul]
  positivity

end AntiHermitianSeesaw

section S3KineticInvariance

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Block-diagonal kinetic rescaling `diag(I_α, D)` on `α ⊕ β`. -/
def kineticBlock (D : Matrix β β ℂ) : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks 1 0 0 D

omit [Fintype α] [Fintype β] [DecidableEq β] in
lemma kineticBlock_conjTranspose (D : Matrix β β ℂ) :
    (kineticBlock (α := α) D)ᴴ = kineticBlock Dᴴ := by
  ext (i | i) (j | j) <;>
    simp [kineticBlock, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

omit [DecidableEq β] in
lemma kineticBlock_mul (D₁ D₂ : Matrix β β ℂ) :
    kineticBlock (α := α) D₁ * kineticBlock D₂ = kineticBlock (D₁ * D₂) := by
  rw [kineticBlock, kineticBlock, kineticBlock, Matrix.fromBlocks_multiply]
  simp

omit [Fintype α] [Fintype β] in
lemma kineticBlock_one :
    kineticBlock (α := α) (1 : Matrix β β ℂ) = 1 := by
  ext (i | i) (j | j) <;> simp [kineticBlock, Matrix.one_apply]

omit [DecidableEq β] in
/-- The `(α, α)` top-left block of `(K_inv)ᴴ * G_inv * K_inv` is identically `G_inv.toBlocks₁₁`,
independent of the heavy-sector matrix `D_inv`. -/
theorem block_inv_topLeft_invariant
    (D_inv : Matrix β β ℂ) (G_inv : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    ((kineticBlock (α := α) D_inv)ᴴ * G_inv * kineticBlock D_inv).toBlocks₁₁ =
      G_inv.toBlocks₁₁ := by
  ext i j
  simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    kineticBlock, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, star_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  simp [Matrix.one_apply]

/-- Complete `S_3`-protection / kinetic-decoupling invariance theorem:
replacing `M` by `M' = kineticBlock D * M` for ANY invertible heavy kinetic matrix `D`
gives an invertible `G' = M' * M'ᴴ` whose inverse `G'_inv` has the exact same `(α, α)` block
as `G_inv = (M * Mᴴ)⁻¹`, leaving `G_ν = (G_inv[P_ν, P_ν])⁻¹` identically invariant. -/
theorem kinetic_rescaling_preserves_G_inv_topLeft
    (M M_inv : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (hL : M_inv * M = 1) (hR : M * M_inv = 1)
    (D D_inv : Matrix β β ℂ)
    (hDL : D_inv * D = 1) (hDR : D * D_inv = 1) :
    let M' := kineticBlock (α := α) D * M
    let M'_inv := M_inv * kineticBlock (α := α) D_inv
    let G := M * Mᴴ
    let G_inv := M_invᴴ * M_inv
    let G' := M' * M'ᴴ
    let G'_inv := M'_invᴴ * M'_inv
    M'_inv * M' = 1 ∧ M' * M'_inv = 1 ∧
    G_inv * G = 1 ∧ G * G_inv = 1 ∧
    G'_inv * G' = 1 ∧ G' * G'_inv = 1 ∧
    G'_inv.toBlocks₁₁ = G_inv.toBlocks₁₁ := by
  intro M' M'_inv G G_inv G' G'_inv
  have hK_L : kineticBlock (α := α) D_inv * kineticBlock D = 1 := by
    rw [kineticBlock_mul, hDL, kineticBlock_one]
  have hK_R : kineticBlock (α := α) D * kineticBlock D_inv = 1 := by
    rw [kineticBlock_mul, hDR, kineticBlock_one]
  have hM'_L : M'_inv * M' = 1 := by
    calc M_inv * kineticBlock D_inv * (kineticBlock D * M)
        = M_inv * (kineticBlock D_inv * kineticBlock D) * M := by simp only [Matrix.mul_assoc]
      _ = M_inv * 1 * M := by rw [hK_L]
      _ = 1 := by simpa using hL
  have hM'_R : M' * M'_inv = 1 := by
    calc kineticBlock D * M * (M_inv * kineticBlock D_inv)
        = kineticBlock D * (M * M_inv) * kineticBlock D_inv := by simp only [Matrix.mul_assoc]
      _ = kineticBlock D * 1 * kineticBlock D_inv := by rw [hR]
      _ = 1 := by simpa using hK_R
  have hG_inv : ∀ (A B : Matrix (α ⊕ β) (α ⊕ β) ℂ), B * A = 1 → A * B = 1 →
      (Bᴴ * B) * (A * Aᴴ) = 1 ∧ (A * Aᴴ) * (Bᴴ * B) = 1 := by
    intro A B hBA hAB
    have hABh : Bᴴ * Aᴴ = 1 := by
      calc Bᴴ * Aᴴ = (A * B)ᴴ := (Matrix.conjTranspose_mul A B).symm
        _ = (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ)ᴴ := by rw [hAB]
        _ = 1 := Matrix.conjTranspose_one
    have hBAh : Aᴴ * Bᴴ = 1 := by
      calc Aᴴ * Bᴴ = (B * A)ᴴ := (Matrix.conjTranspose_mul B A).symm
        _ = (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ)ᴴ := by rw [hBA]
        _ = 1 := Matrix.conjTranspose_one
    constructor
    · calc Bᴴ * B * (A * Aᴴ) = Bᴴ * (B * A) * Aᴴ := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * 1 * Aᴴ := by rw [hBA]
        _ = 1 := by simpa using hABh
    · calc A * Aᴴ * (Bᴴ * B) = A * (Aᴴ * Bᴴ) * B := by simp only [Matrix.mul_assoc]
        _ = A * 1 * B := by rw [hBAh]
        _ = 1 := by simpa using hAB
  obtain ⟨hGL, hGR⟩ := hG_inv M M_inv hL hR
  obtain ⟨hG'L, hG'R⟩ := hG_inv M' M'_inv hM'_L hM'_R
  have htop : G'_inv.toBlocks₁₁ = G_inv.toBlocks₁₁ := by
    have hrewrite : G'_inv = (kineticBlock (α := α) D_inv)ᴴ * G_inv * kineticBlock D_inv := by
      dsimp [G'_inv, M'_inv, G_inv]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hrewrite]
    exact block_inv_topLeft_invariant D_inv G_inv
  exact ⟨hM'_L, hM'_R, hGL, hGR, hG'L, hG'R, htop⟩

omit [DecidableEq β] in
/-- Scaling `D ↦ κ • D₀` scales the heavy-sector rows (`Sum.inr`) of `kineticBlock D * M` by `κ`. -/
theorem kinetic_scaling_heavy_block
    (κ : ℂ) (D₀ : Matrix β β ℂ) (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    (kineticBlock (α := α) (κ • D₀) * M).toBlocks₂₁ =
      κ • (kineticBlock (α := α) D₀ * M).toBlocks₂₁ ∧
    (kineticBlock (α := α) (κ • D₀) * M).toBlocks₂₂ =
      κ • (kineticBlock (α := α) D₀ * M).toBlocks₂₂ := by
  constructor <;>
  · ext i j
    simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type,
      kineticBlock, Finset.mul_sum, mul_assoc]

end S3KineticInvariance

section SU5MultipletTrace

/-- State-by-state gauge contribution `(c3, c2, 3/5 * Y^2)` in `ℚ`. -/
private def stateStrength (c3 c2 y : ℚ) (α₁ α₂ α₃ : ℚ) : ℚ :=
  c3 * α₃ + c2 * α₂ + (3 / 5 : ℚ) * (y ^ 2) * α₁

/-- The 5 states of `5bar = d^c (3 states, Y = 1/3) ⊕ L (2 states, Y = -1/2)`:
`d^c` states contribute `(c3=1, c2=0, Y=1/3)` × 3, `L` states `(c3=0, c2=1, Y=-1/2)` × 2. -/
def F_dc (α₁ α₃ : ℚ) : ℚ := 3 * stateStrength 1 0 (1 / 3) α₁ 0 α₃
def F_L (α₁ α₂ : ℚ) : ℚ := 2 * stateStrength 0 1 (-1 / 2) α₁ α₂ 0
def F_5bar (α₁ α₂ α₃ : ℚ) : ℚ := F_dc α₁ α₃ + F_L α₁ α₂

/-- The 10 states of `10 = Q (6 states, Y = 1/6) ⊕ u^c (3 states, Y = -2/3) ⊕ e^c (1 state, Y = 1)`.
For `SU(3)_c` fundamental/antifundamental (`3`/`3bar`), `c3 = 1` per quark state; for `SU(2)_L`
doublet (`2`), `c2 = 1` per doublet state. -/
def F_Q (α₁ α₂ α₃ : ℚ) : ℚ := 6 * stateStrength 1 1 (1 / 6) α₁ α₂ α₃
def F_uc (α₁ α₃ : ℚ) : ℚ := 3 * stateStrength 1 0 (-2 / 3) α₁ 0 α₃
def F_ec (α₁ : ℚ) : ℚ := 1 * stateStrength 0 0 1 α₁ 0 0
def F_10 (α₁ α₂ α₃ : ℚ) : ℚ := F_Q α₁ α₂ α₃ + F_uc α₁ α₃ + F_ec α₁

lemma F_dc_eq (α₁ α₃ : ℚ) : F_dc α₁ α₃ = 3 * (α₃ + α₁ / 15) := by
  dsimp [F_dc, stateStrength]; ring

lemma F_L_eq (α₁ α₂ : ℚ) : F_L α₁ α₂ = 2 * (α₂ + 3 * α₁ / 20) := by
  dsimp [F_L, stateStrength]; ring

lemma F_Q_eq (α₁ α₂ α₃ : ℚ) : F_Q α₁ α₂ α₃ = 6 * α₃ + 6 * α₂ + α₁ / 10 := by
  dsimp [F_Q, stateStrength]; ring

lemma F_uc_eq (α₁ α₃ : ℚ) : F_uc α₁ α₃ = 3 * α₃ + 4 * α₁ / 5 := by
  dsimp [F_uc, stateStrength]; ring

lemma F_ec_eq (α₁ : ℚ) : F_ec α₁ = 3 * α₁ / 5 := by
  dsimp [F_ec, stateStrength]; ring

/-- Exact `SU(5)` multiplet-trace identity `F(10) = 3 * F(5bar)` for all gauge couplings `(α₁, α₂, α₃)`. -/
theorem su5_multiplet_trace_eq (α₁ α₂ α₃ : ℚ) :
    F_10 α₁ α₂ α₃ = 3 * F_5bar α₁ α₂ α₃ := by
  dsimp [F_10, F_5bar, F_Q, F_uc, F_ec, F_dc, F_L, stateStrength]
  ring

/-- Normalized Schur phase weights `w_d = F_dc / F_5bar`, `w_l = F_L / F_5bar` sum to `1`
and satisfy the exact `3 : 2` color-to-weak ratio. -/
theorem phase_weights_sum_one_and_ratio (α₁ α₂ α₃ : ℚ)
    (h5 : F_5bar α₁ α₂ α₃ ≠ 0) (_hL : F_L α₁ α₂ ≠ 0) :
    let w_d := F_dc α₁ α₃ / F_5bar α₁ α₂ α₃
    let w_l := F_L α₁ α₂ / F_5bar α₁ α₂ α₃
    w_d + w_l = 1 ∧
    w_d / w_l = (3 * (α₃ + α₁ / 15)) / (2 * (α₂ + 3 * α₁ / 20)) := by
  intro w_d w_l
  constructor
  · dsimp [w_d, w_l, F_5bar]
    rw [← add_div]
    exact div_self h5
  · dsimp [w_d, w_l]
    rw [div_div_div_cancel_right₀ h5, F_dc_eq, F_L_eq]

end SU5MultipletTrace

#print axioms skew_of_herm_antisym_sym
#print axioms inv_conjTranspose_eq_neg_inv
#print axioms seesaw_antiHermitian
#print axioms gram_eq_neg_sq
#print axioms gram_hermitian
#print axioms gram_posSemidef
#print axioms block_inv_topLeft_invariant
#print axioms kinetic_rescaling_preserves_G_inv_topLeft
#print axioms kinetic_scaling_heavy_block
#print axioms su5_multiplet_trace_eq
#print axioms phase_weights_sum_one_and_ratio

end Physics.Masses.DiracSeesawAndTrace
