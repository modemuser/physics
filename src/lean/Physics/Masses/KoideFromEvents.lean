import Mathlib
import Physics.Masses.FamilyTriangle

/-!
# Koide's relation from three events of two

**Records:** CRY-731
**Shows:**
- `Msum_eq`: for ANY `a, b, u : ℂ`, `E01 + E12 + E20 = 1 + b (u P + conj u P⁻¹)`; the diagonal `±a` terms cancel round the cycle, so the diagonal is `1` for every angle. `Msum_s_s`: at `a = b = 1/√2` it is `FamilyTriangle.M u` (definitionally).
- `E_invol`: with `a² + b² = 1` and `u conj u = 1` each event is an involution (`E01 * E01 = 1`, etc.); `E_herm`: Hermitian for real `a, b` and `u = e^{iδ}`.
- `Msum_eigen`: with `a = cos θ`, `b = sin θ`, `u = e^{iδ}`, the Fourier vectors `v_j = (1, ω^{2j}, ω^{4j})` (`ω = e^{2πi/3}`) satisfy `M v_j = σ_j v_j`, `σ_j = 1 + 2 sin θ cos(δ + 2πj/3)`, for `j = 0, 1, 2`.
- `sum_cos`, `sum_cos_sq`: `Σ_j cos(δ+2πj/3) = 0`, `Σ_j cos²(δ+2πj/3) = 3/2`.
- `sum_sig`, `sum_sig_sq`: `Σσ_j = 3`, `Σσ_j² = 3 + (3/2) A²`; `Q_eq`: `Q := Σσ² / (Σσ)² = (1 + A²/2)/3`; `Q_theta`: with `A = 2 sin θ_B`, `Q = (1 + 2 sin² θ_B)/3`; `Q_eq_two_thirds_iff`: `Q = 2/3 ⟺ sin² θ_B = 1/2` (any real `θ_B`, no range needed); `sum_sig_sq_sqrt2`: at `A = √2`, `Σσ² = 6`.
**Does not show:**
- That the families' coupling IS the sum of three events of two in a fixed cyclic order is the hypothesis (a definition here), not derived. That the hop share is `1/2` (`A = √2`) is not derived: `Q = 2/3` holds exactly iff it is (run 1745 found `p = 1/2` in no orbit of E8 vectors).
**Rests on:** ThreeThirdsOrder
-/

namespace Physics.Masses.KoideFromEvents

open Matrix Complex
open Physics.Masses.FamilyTriangle (P Pinv P_eig Pinv_eig ω ω_cube ω_sq)

/-! ### The events and their sum -/

/-- The event of two on `(0,1)`, `a` the `σ_z` weight, `b` the hop weight, `u` the phase. -/
noncomputable def E01 (a b u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a, b * (starRingEnd ℂ) u, 0; b * u, -a, 0; 0, 0, 1]
/-- The event of two on `(1,2)`. -/
noncomputable def E12 (a b u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, a, b * (starRingEnd ℂ) u; 0, b * u, -a]
/-- The event of two on `(2,0)` (`i = 2`, `j = 0`). -/
noncomputable def E20 (a b u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-a, 0, b * u; 0, 1, 0; b * (starRingEnd ℂ) u, 0, a]
/-- The sum of the three events in the fixed cyclic order. -/
noncomputable def Msum (a b u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := E01 a b u + E12 a b u + E20 a b u

/-- `1/√2` as in `FamilyTriangle`. -/
noncomputable abbrev s : ℂ := Physics.Masses.FamilyTriangle.s

/-- At `a = b = 1/√2` this is `FamilyTriangle.M`. -/
theorem Msum_s_s (u : ℂ) : Msum s s u = Physics.Masses.FamilyTriangle.M u := rfl

/-- The sum of the three events: `1 + b (u P + conj u P⁻¹)`, for every `a` (the `±a` cancel). -/
theorem Msum_eq (a b u : ℂ) :
    Msum a b u = 1 + b • (u • P + (starRingEnd ℂ) u • Pinv) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Msum, E01, E12, E20, P, Pinv]

/-- The diagonal of the sum is `1`, whatever `a`. -/
theorem Msum_diag (a b u : ℂ) (k : Fin 3) : Msum a b u k k = 1 := by
  fin_cases k <;> simp [Msum, E01, E12, E20]

/-- Each event is an involution (done twice gives back what went in). -/
theorem E_invol {a b u : ℂ} (h1 : a * a + b * b = 1) (hu : u * (starRingEnd ℂ) u = 1) :
    E01 a b u * E01 a b u = 1 ∧ E12 a b u * E12 a b u = 1 ∧ E20 a b u * E20 a b u = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E01, E12, E20, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals first
      | ring1
      | linear_combination h1 + b * b * hu

/-! ### The phase and the angles -/

/-- `u = e^{iδ}` written out. -/
noncomputable def uφ (δ : ℝ) : ℂ := ⟨Real.cos δ, Real.sin δ⟩

lemma uφ_eq_exp (δ : ℝ) : uφ δ = Complex.exp ((δ : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [uφ, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma uφ_unit (δ : ℝ) : uφ δ * (starRingEnd ℂ) (uφ δ) = 1 := by
  apply Complex.ext
  · simp [uφ, Complex.mul_re]; nlinarith [Real.sin_sq_add_cos_sq δ]
  · simp [uφ, Complex.mul_im]; ring

/-- Each event is Hermitian for real weights and `u = e^{iδ}`. -/
theorem E_herm (θ δ : ℝ) :
    (E01 (Real.cos θ) (Real.sin θ) (uφ δ)).IsHermitian ∧
    (E12 (Real.cos θ) (Real.sin θ) (uφ δ)).IsHermitian ∧
    (E20 (Real.cos θ) (Real.sin θ) (uφ δ)).IsHermitian := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E01, E12, E20, Matrix.conjTranspose_apply, uφ, Complex.ext_iff]

lemma cos_two_pi_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

lemma sin_two_pi_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma cos_four_pi_three : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
  have : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
  rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; ring

lemma sin_four_pi_three : Real.sin (2 * Real.pi * 2 / 3) = -(Real.sqrt 3 / 2) := by
  have : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
  rw [this, Real.sin_add_pi, Real.sin_pi_div_three]

lemma cj0 (δ : ℝ) : Real.cos (δ + 2 * Real.pi * ((0 : Fin 3) : ℕ) / 3) = Real.cos δ := by simp
lemma cj1 (δ : ℝ) : Real.cos (δ + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3)
    = Real.cos δ * (-1 / 2) - Real.sin δ * (Real.sqrt 3 / 2) := by
  have : δ + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3 = δ + 2 * Real.pi / 3 := by simp
  rw [this, Real.cos_add, cos_two_pi_three, sin_two_pi_three]
lemma cj2 (δ : ℝ) : Real.cos (δ + 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3)
    = Real.cos δ * (-1 / 2) + Real.sin δ * (Real.sqrt 3 / 2) := by
  have : δ + 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3 = δ + 2 * Real.pi * 2 / 3 := by simp
  rw [this, Real.cos_add, cos_four_pi_three, sin_four_pi_three]; ring

/-- `σ_j = 1 + A cos(δ + 2πj/3)`. -/
noncomputable def sig (A δ : ℝ) (j : Fin 3) : ℝ := 1 + A * Real.cos (δ + 2 * Real.pi * (j : ℕ) / 3)

lemma sig_zero (A δ : ℝ) : sig A δ 0 = 1 + A * Real.cos δ := by simp [sig]
lemma sig_one (A δ : ℝ) :
    sig A δ 1 = 1 + A * (Real.cos δ * (-1 / 2) - Real.sin δ * (Real.sqrt 3 / 2)) := by
  simp only [sig]
  have : δ + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3 = δ + 2 * Real.pi / 3 := by simp
  rw [this, Real.cos_add, cos_two_pi_three, sin_two_pi_three]
lemma sig_two (A δ : ℝ) :
    sig A δ 2 = 1 + A * (Real.cos δ * (-1 / 2) + Real.sin δ * (Real.sqrt 3 / 2)) := by
  simp only [sig]
  have : δ + 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3 = δ + 2 * Real.pi * 2 / 3 := by simp
  rw [this, Real.cos_add, cos_four_pi_three, sin_four_pi_three]; ring

/-- `Σ_j cos(δ + 2πj/3) = 0`. -/
theorem sum_cos (δ : ℝ) :
    ∑ j : Fin 3, Real.cos (δ + 2 * Real.pi * (j : ℕ) / 3) = 0 := by
  rw [Fin.sum_univ_three, cj0, cj1, cj2]; ring

/-- `Σ_j cos²(δ + 2πj/3) = 3/2`. -/
theorem sum_cos_sq (δ : ℝ) :
    ∑ j : Fin 3, Real.cos (δ + 2 * Real.pi * (j : ℕ) / 3) ^ 2 = 3 / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_three, cj0, cj1, cj2]
  linear_combination (3 / 2) * Real.sin_sq_add_cos_sq δ + (Real.sin δ ^ 2 / 2) * h3

/-- `Σσ_j = 3` for every `A` and `δ`. -/
theorem sum_sig (A δ : ℝ) : ∑ j : Fin 3, sig A δ j = 3 := by
  have := sum_cos δ
  simp only [sig, Finset.sum_add_distrib, ← Finset.mul_sum, this]
  simp

/-- `Σσ_j² = 3 + (3/2) A²`. -/
theorem sum_sig_sq (A δ : ℝ) : ∑ j : Fin 3, sig A δ j ^ 2 = 3 + (3 / 2) * A ^ 2 := by
  have h1 := sum_cos δ
  have h2 := sum_cos_sq δ
  have : ∀ j : Fin 3, sig A δ j ^ 2
      = 1 + 2 * A * Real.cos (δ + 2 * Real.pi * (j : ℕ) / 3)
        + A ^ 2 * Real.cos (δ + 2 * Real.pi * (j : ℕ) / 3) ^ 2 := by
    intro j; simp only [sig]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  simp; ring

/-- Koide's ratio of the `σ_j²`... of the squares over the square of the sum. -/
noncomputable def Q (A δ : ℝ) : ℝ := (∑ j : Fin 3, sig A δ j ^ 2) / (∑ j : Fin 3, sig A δ j) ^ 2

theorem Q_eq (A δ : ℝ) : Q A δ = (1 + A ^ 2 / 2) / 3 := by
  unfold Q; rw [sum_sig, sum_sig_sq]; ring

/-- `A = 2 sin θ_B`: `Q = (1 + 2 sin² θ_B)/3`. -/
theorem Q_theta (θ δ : ℝ) : Q (2 * Real.sin θ) δ = (1 + 2 * Real.sin θ ^ 2) / 3 := by
  rw [Q_eq]; ring

/-- `Q = 2/3` iff the hop share `sin² θ_B` is `1/2` (any real angle). -/
theorem Q_eq_two_thirds_iff (θ δ : ℝ) : Q (2 * Real.sin θ) δ = 2 / 3 ↔ Real.sin θ ^ 2 = 1 / 2 := by
  rw [Q_theta]; constructor <;> intro h <;> linarith

/-- At `A = √2`: `Σσ² = 6`. -/
theorem sum_sig_sq_sqrt2 (δ : ℝ) : ∑ j : Fin 3, sig (Real.sqrt 2) δ j ^ 2 = 6 := by
  rw [sum_sig_sq, Real.sq_sqrt (by norm_num)]; norm_num

/-! ### Masses: `m_j = σ_j²` -/

/-- Koide for signed roots: `Σσ² = (2/3)(Σσ)²` at `A = √2`, for every `δ`. -/
theorem koide_signed (δ : ℝ) :
    ∑ j : Fin 3, sig (Real.sqrt 2) δ j ^ 2 = (2 / 3) * (∑ j : Fin 3, sig (Real.sqrt 2) δ j) ^ 2 := by
  rw [sum_sig_sq_sqrt2, sum_sig]; norm_num

lemma cos_three_pi_four : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]

/-- `√2 cos x ≥ -1` for `x ∈ [0, 3π/4]`. -/
lemma sqrt2_cos_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 3 * Real.pi / 4) :
    -1 ≤ Real.sqrt 2 * Real.cos x := by
  have hπ := Real.pi_pos
  have hc : Real.cos (3 * Real.pi / 4) ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  rw [cos_three_pi_four] at hc
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- For `A = √2` and `|δ| ≤ π/12` all three `σ_j` are `≥ 0`. -/
theorem sig_nonneg {δ : ℝ} (hδ : |δ| ≤ Real.pi / 12) (j : Fin 3) :
    0 ≤ sig (Real.sqrt 2) δ j := by
  have hπ := Real.pi_pos
  obtain ⟨hl, hr⟩ := abs_le.mp hδ
  fin_cases j
  · show 0 ≤ sig (Real.sqrt 2) δ 0
    rw [sig_zero]
    have : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [mul_nonneg this ‹0 ≤ Real.cos δ›]
  · show 0 ≤ sig (Real.sqrt 2) δ 1
    have h1 : δ + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3 = δ + 2 * Real.pi / 3 := by simp
    unfold sig; rw [h1]
    have := sqrt2_cos_ge (x := δ + 2 * Real.pi / 3) (by linarith) (by linarith)
    linarith
  · show 0 ≤ sig (Real.sqrt 2) δ 2
    have h1 : δ + 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3 = -(2 * Real.pi / 3 - δ) + 2 * Real.pi := by
      simp; ring
    unfold sig; rw [h1, Real.cos_add_two_pi, Real.cos_neg]
    have := sqrt2_cos_ge (x := 2 * Real.pi / 3 - δ) (by linarith) (by linarith)
    linarith

/-- `δ = 2/9` is inside the window. -/
theorem sig_nonneg_two_ninths (j : Fin 3) : 0 ≤ sig (Real.sqrt 2) (2 / 9) j := by
  apply sig_nonneg _ j
  have := Real.pi_gt_three
  rw [abs_of_pos (by norm_num)]; linarith

/-- The window is sharp: at `δ = π/12`, `σ_1 = 0`. -/
theorem sig_one_pi_div_twelve : sig (Real.sqrt 2) (Real.pi / 12) 1 = 0 := by
  have h1 : Real.pi / 12 + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3 = 3 * Real.pi / 4 := by
    simp; ring
  unfold sig; rw [h1, cos_three_pi_four]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Koide's relation for the masses `m_j = σ_j²` (all `σ_j ≥ 0`, so `√m_j = σ_j`). -/
theorem koide_for_masses (δ : ℝ) (hpos : ∀ j, 0 ≤ sig (Real.sqrt 2) δ j) :
    let m : Fin 3 → ℝ := fun j => sig (Real.sqrt 2) δ j ^ 2
    (m 0 + m 1 + m 2) / (Real.sqrt (m 0) + Real.sqrt (m 1) + Real.sqrt (m 2)) ^ 2 = 2 / 3 := by
  intro m
  have hr : ∀ j, Real.sqrt (m j) = sig (Real.sqrt 2) δ j := fun j => Real.sqrt_sq (hpos j)
  rw [hr, hr, hr]
  have h1 := sum_sig (Real.sqrt 2) δ
  have h2 := sum_sig_sq_sqrt2 δ
  simp only [Fin.sum_univ_three] at h1 h2
  simp only [m]
  rw [h1, h2]; norm_num

/-! ### The eigenvectors -/

/-- The Fourier vector `v_j = (1, ω^{2j}, ω^{4j})`. -/
noncomputable def fvec (j : Fin 3) : Fin 3 → ℂ :=
  ![1, ω ^ (2 * (j : ℕ)), (ω ^ (2 * (j : ℕ))) ^ 2]

/-- Eigenvalue of the sum on `(1, w, w²)` for `w³ = 1`. -/
theorem Msum_eig_gen (a b u : ℂ) {w : ℂ} (hw : w ^ 3 = 1) :
    (Msum a b u).mulVec ![1, w, w ^ 2]
      = (1 + b * (u * w ^ 2 + (starRingEnd ℂ) u * w)) • ![1, w, w ^ 2] := by
  rw [Msum_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, P_eig hw, Pinv_eig hw]
  funext k
  fin_cases k <;> simp <;> ring

lemma omega_pow_three (n : ℕ) : (ω ^ (2 * n)) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, ω_cube, one_pow]

/-- Re/Im of `ω`, `ω²`, `ω⁴ = ω`. -/
lemma omega_pow_four : ω ^ 4 = ω := by
  have : ω ^ 4 = ω ^ 3 * ω := by ring
  rw [this, ω_cube, one_mul]

lemma ω_re : ω.re = -1 / 2 := rfl
lemma ω_im : ω.im = Real.sqrt 3 / 2 := rfl
lemma ω2_re : (ω ^ 2).re = -1 / 2 := by rw [ω_sq]
lemma ω2_im : (ω ^ 2).im = -(Real.sqrt 3 / 2) := by rw [ω_sq]

/-- The eigenvalue `1 + b (u w² + conj u w)` on `v_j` is `σ_j` (`A = 2 b`, `u = e^{iδ}`). -/
theorem eigval_eq (b δ : ℝ) (j : Fin 3) :
    1 + (b : ℂ) * (uφ δ * (ω ^ (2 * (j : ℕ))) ^ 2
        + (starRingEnd ℂ) (uφ δ) * ω ^ (2 * (j : ℕ)))
      = ((sig (2 * b) δ j : ℝ) : ℂ) := by
  fin_cases j
  · show 1 + (b : ℂ) * (uφ δ * (ω ^ (2 * ((0 : Fin 3) : ℕ))) ^ 2
        + (starRingEnd ℂ) (uφ δ) * ω ^ (2 * ((0 : Fin 3) : ℕ)))
      = ((sig (2 * b) δ 0 : ℝ) : ℂ)
    rw [sig_zero]
    have e0 : ω ^ (2 * ((0 : Fin 3) : ℕ)) = 1 := by simp
    rw [e0]
    apply Complex.ext <;>
      simp only [uφ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, one_pow] <;>
      push_cast <;> ring
  · show 1 + (b : ℂ) * (uφ δ * (ω ^ (2 * ((1 : Fin 3) : ℕ))) ^ 2
        + (starRingEnd ℂ) (uφ δ) * ω ^ (2 * ((1 : Fin 3) : ℕ)))
      = ((sig (2 * b) δ 1 : ℝ) : ℂ)
    rw [sig_one]
    have e1 : ω ^ (2 * ((1 : Fin 3) : ℕ)) = ω ^ 2 := by simp
    have e2 : (ω ^ 2) ^ 2 = ω := by rw [← pow_mul]; exact omega_pow_four
    rw [e1, e2]
    apply Complex.ext <;>
      simp only [uφ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, ω_re, ω_im, ω2_re, ω2_im] <;> push_cast <;> ring
  · show 1 + (b : ℂ) * (uφ δ * (ω ^ (2 * ((2 : Fin 3) : ℕ))) ^ 2
        + (starRingEnd ℂ) (uφ δ) * ω ^ (2 * ((2 : Fin 3) : ℕ)))
      = ((sig (2 * b) δ 2 : ℝ) : ℂ)
    rw [sig_two]
    have e1 : ω ^ (2 * ((2 : Fin 3) : ℕ)) = ω := by simp [omega_pow_four]
    rw [e1]
    apply Complex.ext <;>
      simp only [uφ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, ω_re, ω_im, pow_two] <;> push_cast <;> ring_nf <;>
      simp only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)] <;> ring

/-- `M v_j = σ_j v_j`: the three `σ_j` are the eigenvalues of the sum of the three events. -/
theorem Msum_eigen (θ δ : ℝ) (j : Fin 3) :
    (Msum (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ)).mulVec (fvec j)
      = ((sig (2 * Real.sin θ) δ j : ℝ) : ℂ) • fvec j := by
  unfold fvec
  rw [Msum_eig_gen _ _ _ (omega_pow_three _), eigval_eq]

/-! ### The collecting theorem -/

/-- **Koide's relation from three events of two.**

Assumed (the definitions above, not derived): the three copies are coupled by three events of
two, one on each pair, taken in the fixed cyclic order `(0,1), (1,2), (2,0)`; each event has the
`σ_z` weight `cos θ_B`, the hop weight `sin θ_B` and the phase `e^{iδ}` (the same flux on every
pair), and is the identity on the third copy; the mass of a family is the square of the
corresponding eigenvalue of the sum. The hop share `sin² θ_B = 1/2` (with `sin θ_B > 0`) is a
hypothesis here: it is exactly the condition for `Q = 2/3` (`Q_eq_two_thirds_iff`). The angle
`δ` is free: Koide's relation `(Σ m)/(Σ √m)² = 2/3` has no angle in it; the only condition on `δ`
is `|δ| ≤ π/12`, which keeps all three `σ_j ≥ 0` so that `√(σ_j²) = σ_j` (`δ = 2/9` qualifies).

Conclusion: each event is an involution; the sum is `1 + sin θ_B (u P + conj u P⁻¹)`; its
eigenvectors are `v_j` with eigenvalues `σ_j = 1 + √2 cos(δ + 2πj/3)`; `Σσ = 3`, `Σσ² = 6`; and
for `m_j = σ_j²`: `(m_0+m_1+m_2)/(√m_0+√m_1+√m_2)² = 2/3`. -/
theorem koide_from_three_events (θ δ : ℝ) (hθ : Real.sin θ ^ 2 = 1 / 2) (hpos : 0 < Real.sin θ)
    (hδ : |δ| ≤ Real.pi / 12) :
    (E01 (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ) * E01 (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ) = 1
      ∧ E12 (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ) * E12 (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ) = 1
      ∧ E20 (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ) * E20 (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ) = 1)
    ∧ Msum (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ)
        = 1 + (Real.sin θ : ℂ) • (uφ δ • P + (starRingEnd ℂ) (uφ δ) • Pinv)
    ∧ (∀ j : Fin 3, (Msum (Real.cos θ : ℂ) (Real.sin θ : ℂ) (uφ δ)).mulVec (fvec j)
        = ((sig (Real.sqrt 2) δ j : ℝ) : ℂ) • fvec j)
    ∧ ∑ j : Fin 3, sig (Real.sqrt 2) δ j = 3
    ∧ ∑ j : Fin 3, sig (Real.sqrt 2) δ j ^ 2 = 6
    ∧ (∀ j, 0 ≤ sig (Real.sqrt 2) δ j)
    ∧ (let m : Fin 3 → ℝ := fun j => sig (Real.sqrt 2) δ j ^ 2
       (m 0 + m 1 + m 2) / (Real.sqrt (m 0) + Real.sqrt (m 1) + Real.sqrt (m 2)) ^ 2 = 2 / 3) := by
  have hA : 2 * Real.sin θ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * Real.sin θ)]
    congr 1; nlinarith
  have hc : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    have := Real.cos_sq_add_sin_sq θ
    exact_mod_cast (by nlinarith : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
  refine ⟨E_invol hc (uφ_unit δ), Msum_eq _ _ _, ?_, sum_sig _ _, sum_sig_sq_sqrt2 δ,
    sig_nonneg hδ, koide_for_masses δ (sig_nonneg hδ)⟩
  intro j
  have := Msum_eigen θ δ j
  rwa [hA] at this

end Physics.Masses.KoideFromEvents
