import Mathlib
import Physics.Matter.LightFromSpinOne
import Physics.SpaceTime.PairingIdentities

/-!
# Photon as a Weyl pair vs. the `S₈ = -1` three-vector band (`H-066`, `C1`)

**Records:** CRY-876
**Shows:**
- **Option A — Two-Weyl-walker `3 ⊕ 1` algebra and the `q ≠ 0` obstruction:**
- With `kron2 A B` on `Fin 4` (`ℂ² ⊗ ℂ²`) and the orthogonal `3 ⊕ 1` basis matrix `P31` (`P31ᴴ * P31 = 2 • 1`, `P31 * P31ᴴ = 2 • 1`), the total spin `Jtot a = kron2 ((1/2) • σ_a) 1 + kron2 1 ((1/2) • σ_a)` conjugates to `block31Coupled (S_a) 0` (spin-1 `LightFromSpinOne.Sx/Sy/Sz` on the triplet `0..2`, `0` on the.
- The relative spin `Jdiff a = kron2 ((1/2) • σ_a) 1 - kron2 1 ((1/2) • σ_a)` conjugates to pure triplet–singlet coupling: `0` on `0..2 × 0..2` and `(3,3)`, and `1` at `(a, 3)` and `(3, a)`.
- Consequently, the leading-order two-body generator `H1pair K q = ∑_a (K_a / 2) • Jtot a + ∑_a q_a • Jdiff a` (for momenta `k₁ = K/2 + q`, `k₂ = K/2 - q`) conjugates in `3 ⊕ 1` to `block31Coupled ((1/2) • Sk K) q`.
- At `q = 0`, by `LightFromSpinOne.maxwell_iff` and `dot_Sk_mulVec`, a triplet mode `F = E + iB` of frequency `ω ≠ 0` satisfies `(1/2) Sk K *ᵥ F = ω • F` iff both vacuum curl equations `ω E = -(1/2) K × B` and `ω B = (1/2) K × E` hold, and is automatically divergence-free (`dot K F = 0`).
**Does not show:**
- Higher-order `O(K²)` / `O(K³)` expansions of the discrete walk steps `W_L(k₁) ⊗ W_R*(k₂)` and `V_L(k₁) ⊗ conj(V_R(-k₂))` (computed in `computation script`).
- Pryce's Fock-space Bose-vs-Maxwell trade-off (computed in `computation script`).
- Full 8×8 matrix embedding of `CombinedTick.Vs` (the `O(K^3)` Maxwell theorem for `Vs` is already proven in `Reached.MaxwellFromTheTick`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.PhotonAsWeylPair

open Matrix Complex
open Physics.Matter.LightFromSpinOne
open Physics.SpaceTime.PairingIdentities

/-! ### 1. Exact `3 ⊕ 1` algebra on `ℂ² ⊗ ℂ²` and the `q ≠ 0` obstruction -/

def hi2 : Fin 4 → Fin 2 := ![0, 0, 1, 1]
def lo2 : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Explicit Kronecker product of `2 × 2` complex matrices on `Fin 4`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => A (hi2 i) (hi2 j) * B (lo2 i) (lo2 j)

/-- Pauli matrices indexed by `Fin 3`. -/
def sig : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => sx
  | 1 => sy
  | 2 => sz

/-- Spin-one matrices indexed by `Fin 3`. -/
def spinOne : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => Sx
  | 1 => Sy
  | 2 => Sz

/-- Unnormalized `3 ⊕ 1` unitary change-of-basis matrix (`P31ᴴ * P31 = 2 • 1`):
columns `0, 1, 2` are the triplet basis `σ_a (i σ_y)` and column `3` is the singlet `i σ_y`. -/
def P31 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, I, 0,  0;
      0, 0, 1,  1;
      0, 0, 1, -1;
      1, I, 0,  0]

/-- Block `3 ⊕ 1` matrix with `3 × 3` spin-1 block `M` and triplet–singlet coupling vector `q`. -/
def block31Coupled (M : Matrix (Fin 3) (Fin 3) ℂ) (q : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 3 then
      if hj : j.val < 3 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else q ⟨i.val, hi⟩
    else
      if hj : j.val < 3 then q ⟨j.val, hj⟩
      else 0

/-- Single-axis triplet–singlet coupling basis vector `e_a` (1 at index `a`, 0 elsewhere). -/
def basisVec3 (a : Fin 3) : Fin 3 → ℂ := fun i => if i = a then 1 else 0

noncomputable def J1 (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := kron2 ((1 / 2 : ℂ) • sig a) 1
noncomputable def J2 (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := kron2 1 ((1 / 2 : ℂ) • sig a)
noncomputable def Jtot (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := J1 a + J2 a
noncomputable def Jdiff (a : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := J1 a - J2 a

/-- Leading-order two-body generator for momenta `k₁ = K/2 + q`, `k₂ = K/2 - q`. -/
noncomputable def H1pair (K q : Fin 3 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (∑ a : Fin 3, (K a / 2) • Jtot a) + ∑ a : Fin 3, q a • Jdiff a

theorem P31_orth_left : P31ᴴ * P31 = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P31, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    ring_nf

theorem P31_orth_right : P31 * P31ᴴ = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P31, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    ring_nf

private lemma Jtot2_eq : Jtot 2 = !![(1 : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jtot, J1, J2, kron2, hi2, lo2, sig, sz, Matrix.one_apply] <;> norm_num

private lemma Jdiff2_eq : Jdiff 2 = !![(0 : ℂ), 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jdiff, J1, J2, kron2, hi2, lo2, sig, sz, Matrix.one_apply] <;> norm_num

theorem Jtot_eq_spinOne (a : Fin 3) :
    P31ᴴ * Jtot a * P31 = (2 : ℂ) • block31Coupled (spinOne a) 0 := by
  rcases a with ⟨a, ha⟩
  interval_cases a
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P31, Jtot, J1, J2, kron2, hi2, lo2, sig, sx, spinOne, Sx, block31Coupled,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
      ring_nf
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P31, Jtot, J1, J2, kron2, hi2, lo2, sig, sy, spinOne, Sy, block31Coupled,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
      ring_nf
  · rw [show (⟨2, ha⟩ : Fin 3) = 2 from rfl, Jtot2_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P31, spinOne, Sz, block31Coupled, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four] <;>
      ring_nf

theorem Jdiff_eq_coupling (a : Fin 3) :
    P31ᴴ * Jdiff a * P31 = (2 : ℂ) • block31Coupled 0 (basisVec3 a) := by
  rcases a with ⟨a, ha⟩
  interval_cases a
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P31, Jdiff, J1, J2, kron2, hi2, lo2, sig, sx, basisVec3, block31Coupled,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
      ring_nf
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P31, Jdiff, J1, J2, kron2, hi2, lo2, sig, sy, basisVec3, block31Coupled,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
      ring_nf <;> simp [Complex.I_sq]
  · rw [show (⟨2, ha⟩ : Fin 3) = 2 from rfl, Jdiff2_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P31, basisVec3, block31Coupled, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four] <;>
      ring_nf

private lemma block31Coupled_add (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) (q₁ q₂ : Fin 3 → ℂ) :
    block31Coupled M₁ q₁ + block31Coupled M₂ q₂ = block31Coupled (M₁ + M₂) (q₁ + q₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block31Coupled]

private lemma block31Coupled_smul (c : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (q : Fin 3 → ℂ) :
    c • block31Coupled M q = block31Coupled (c • M) (c • q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block31Coupled]

/-- In the `3 ⊕ 1` basis, the first-order generator `H1pair K q` equals `(1/2) Sk K` on the
triplet `0..2`, with triplet–singlet off-diagonal coupling given identically by `q`. -/
theorem first_order_pair_generator (K q : Fin 3 → ℂ) :
    P31ᴴ * H1pair K q * P31 = (2 : ℂ) • block31Coupled ((1 / 2 : ℂ) • Sk K) q := by
  unfold H1pair
  rw [Matrix.mul_add, Matrix.add_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : (∑ a : Fin 3, (K a / 2) • (P31ᴴ * Jtot a * P31)) =
      (2 : ℂ) • block31Coupled ((1 / 2 : ℂ) • Sk K) 0 := by
    have hs : ∀ a : Fin 3,
        (K a / 2) • (P31ᴴ * Jtot a * P31) =
          (2 : ℂ) • block31Coupled ((K a / 2) • spinOne a) 0 := by
      intro a
      rw [Jtot_eq_spinOne a, smul_smul, mul_comm (K a / 2) 2, ← smul_smul, block31Coupled_smul]
      simp
    simp only [hs, Fin.sum_univ_three, ← smul_add, block31Coupled_add, add_zero]
    congr 2
    ext i j
    simp [Sk, spinOne]
    ring
  have h2 : (∑ a : Fin 3, q a • (P31ᴴ * Jdiff a * P31)) =
      (2 : ℂ) • block31Coupled 0 q := by
    have hs : ∀ a : Fin 3,
        q a • (P31ᴴ * Jdiff a * P31) =
          (2 : ℂ) • block31Coupled 0 (q a • basisVec3 a) := by
      intro a
      rw [Jdiff_eq_coupling a, smul_smul, mul_comm (q a) 2, ← smul_smul, block31Coupled_smul]
      simp
    simp only [hs, Fin.sum_univ_three, ← smul_add, block31Coupled_add, add_zero]
    congr 2
    ext i
    fin_cases i <;> simp [basisVec3]
  rw [h1, h2, ← smul_add, block31Coupled_add, add_zero, zero_add]

/-- The triplet subspace `3 ⊂ 2 ⊗ 2` closes under `H1pair K q` if and only if `q = 0`. -/
theorem pair_triplet_closed_iff_q_zero (K q : Fin 3 → ℂ) :
    (∀ a : Fin 3, (P31ᴴ * H1pair K q * P31) a.castSucc 3 = 0) ↔ q = 0 := by
  rw [first_order_pair_generator]
  constructor
  · intro h
    ext a
    have ha := h a
    fin_cases a <;>
      simp [block31Coupled] at ha ⊢ <;>
      exact ha
  · rintro rfl a
    fin_cases a <;> simp [block31Coupled]

/-- At `q = 0`, an eigenmode `F = E + iB` of the triplet block `(1/2) Sk K` with nonzero
frequency `ω` obeys both vacuum Maxwell curl equations and `K · F = 0`. -/
theorem maxwell_on_triplet_at_q_zero (K E B : Fin 3 → ℝ) (ω : ℝ) (hω : ω ≠ 0) :
    let Kc : Fin 3 → ℂ := fun i => (K i : ℂ)
    let Fc : Fin 3 → ℂ := fun i => (E i : ℂ) + I * (B i : ℂ)
    ((ω : ℂ) • Fc = (1 / 2 : ℂ) • (Sk Kc *ᵥ Fc)) →
      ((∀ i, ω * E i = -(1 / 2 : ℝ) * crossR K B i) ∧
       (∀ i, ω * B i = (1 / 2 : ℝ) * crossR K E i) ∧
       dot Kc Fc = 0) := by
  intro Kc Fc hEig
  have hmax := (maxwell_iff K E B ω (1 / 2)).mp (by simpa [Kc, Fc] using hEig)
  refine ⟨hmax.1, hmax.2, ?_⟩
  have hdot := dot_Sk_mulVec Kc Fc
  have hdot_smul : ∀ (c : ℂ) (v : Fin 3 → ℂ), dot Kc (c • v) = c * dot Kc v := by
    intro c v
    simp [dot, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : (ω : ℂ) * dot Kc Fc = (1 / 2 : ℂ) * dot Kc (Sk Kc *ᵥ Fc) := by
    have hcon := congrArg (fun v => dot Kc v) hEig
    rw [hdot_smul, hdot_smul] at hcon
    exact hcon
  rw [hdot, mul_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hω)

/-! ### 2. Option B: Exact dispersion separation from the `S₈ = -1` three-vector band -/

/-- On the face diagonal `K = (π/2, π/2, 0)`, the `S₈ = -1` band phase is `theta = π/4`,
whereas the `CRY-622` Weyl pair at `q = 0` (`k₁ = k₂ = K/2`) has phase `omS = 2 theta(K/2) = π/3`.
Neither the `-1`-staggered band `-e^{± i θ}` nor the stripped `e^{± i θ}` matches `e^{± i ω_s}`. -/
theorem s8_band_vs_weyl_pair_face_diagonal :
    theta (Real.pi / 2) (Real.pi / 2) 0 = Real.pi / 4 ∧
    omS (Real.pi / 2) (Real.pi / 2) 0 = Real.pi / 3 ∧
    2 * theta (Real.pi / 4) (Real.pi / 4) 0 = Real.pi / 3 ∧
    theta (Real.pi / 2) (Real.pi / 2) 0 ≠ omS (Real.pi / 2) (Real.pi / 2) 0 ∧
    -(Real.cos (theta (Real.pi / 2) (Real.pi / 2) 0)) ≠
      Real.cos (omS (Real.pi / 2) (Real.pi / 2) 0) ∧
    Real.cos (theta (Real.pi / 2) (Real.pi / 2) 0) ≠
      Real.cos (omS (Real.pi / 2) (Real.pi / 2) 0) := by
  have hCt : Ct (Real.pi / 2) (Real.pi / 2) 0 = 0 := by
    unfold Ct
    rw [Real.cos_pi_div_two]
    ring
  have htheta : theta (Real.pi / 2) (Real.pi / 2) 0 = Real.pi / 4 := by
    unfold theta
    rw [hCt, Real.arccos_zero]
    ring
  have hCs : Cs (Real.pi / 2) (Real.pi / 2) 0 = Real.cos (Real.pi / 3) := by
    unfold Cs
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four,
      show (0 : ℝ) / 2 = 0 by ring, Real.cos_zero, Real.cos_pi_div_three]
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * h2
  have homS : omS (Real.pi / 2) (Real.pi / 2) 0 = Real.pi / 3 := by
    unfold omS
    rw [hCs]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hpair : 2 * theta (Real.pi / 4) (Real.pi / 4) 0 = Real.pi / 3 := by
    rw [show Real.pi / 4 = Real.pi / 2 / 2 by ring,
      show (0 : ℝ) = 0 / 2 by ring, ← omS_eq_two_theta_half]
    exact homS
  have hne : theta (Real.pi / 2) (Real.pi / 2) 0 ≠ omS (Real.pi / 2) (Real.pi / 2) 0 := by
    rw [htheta, homS]
    linarith [Real.pi_pos]
  have hcos_neg_ne : -(Real.cos (theta (Real.pi / 2) (Real.pi / 2) 0)) ≠
      Real.cos (omS (Real.pi / 2) (Real.pi / 2) 0) := by
    rw [htheta, homS, Real.cos_pi_div_four, Real.cos_pi_div_three]
    have : 0 < √2 := by positivity
    linarith
  have hcos_ne : Real.cos (theta (Real.pi / 2) (Real.pi / 2) 0) ≠
      Real.cos (omS (Real.pi / 2) (Real.pi / 2) 0) := by
    rw [htheta, homS, Real.cos_pi_div_four, Real.cos_pi_div_three]
    intro h
    have hsq : (√2 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := congrArg (· ^ 2) h
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith
  exact ⟨htheta, homS, hpair, hne, hcos_neg_ne, hcos_ne⟩

/-- At `K = (π, π, 0)`, the `S₈ = -1` band has `theta = 0` whereas the `CRY-622` pair at
`q = 0` has `omS = 2 * theta(π/2, π/2, 0) = π/2`. -/
theorem s8_band_vs_weyl_pair_pi_pi_0 :
    theta Real.pi Real.pi 0 = 0 ∧
    omS Real.pi Real.pi 0 = Real.pi / 2 ∧
    2 * theta (Real.pi / 2) (Real.pi / 2) 0 = Real.pi / 2 ∧
    theta Real.pi Real.pi 0 ≠ omS Real.pi Real.pi 0 := by
  have hCt : Ct Real.pi Real.pi 0 = 1 := by
    unfold Ct
    rw [Real.cos_pi, Real.cos_zero]
    ring
  have htheta : theta Real.pi Real.pi 0 = 0 := by
    unfold theta
    rw [hCt, Real.arccos_one]
    ring
  have hCs : Cs Real.pi Real.pi 0 = 0 := by
    unfold Cs
    rw [Real.cos_pi_div_two]
    ring
  have homS : omS Real.pi Real.pi 0 = Real.pi / 2 := by
    unfold omS
    rw [hCs, Real.arccos_zero]
  have hpair : 2 * theta (Real.pi / 2) (Real.pi / 2) 0 = Real.pi / 2 := by
    rw [show (0 : ℝ) = 0 / 2 by ring, ← omS_eq_two_theta_half]
    exact homS
  have hne : theta Real.pi Real.pi 0 ≠ omS Real.pi Real.pi 0 := by
    rw [htheta, homS]
    linarith [Real.pi_pos]
  exact ⟨htheta, homS, hpair, hne⟩

end Physics.SpaceTime.PhotonAsWeylPair
