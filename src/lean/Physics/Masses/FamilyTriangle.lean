import Mathlib
import Physics.E8.Basic

/-!
# Three events of two round the triangle of families

**Records:** CRY-664
**Shows:**
- Convention. `u` is a unit complex number (`u * conj u = 1`, think `u = e^{iδ}`), `s = 1/√2`.
- `H_herm`, `H_invol`: each event is Hermitian and done twice gives back what went in.
- `diag_sum`: the diagonal of the sum is `(1, 1, 1)`: copy 0 gets `+1` (untouched by `H12`), `+s` (from `H01`), `-s` (from `H20`), and so on round the cycle.
- `triangle_identity`: `H01 + H12 + H20 = 1 + s • (u • P + conj u • P⁻¹)`.
- `P_eig`, `Pinv_eig`, `M_eig`: for `w^3 = 1` and `v = (1, w, w²)` (`w = ζⁿ`, `ζ` a cube root of unity): `P v = w² v`, `P⁻¹ v = w v`, `M v = (1 + s (u w² + conj u w)) v`; `M_eig_omega`: the same for `w = ω^n`; `eig_re`: with `conj w = w²`, that eigenvalue is `1 + √2 · Re (u w²)`.
**Does not show:**
- That the families' coupling IS this sum of events of two is not shown; the phase's value `δ` is not derived (it is a flux through the triangle in the notes); that mass is the square of the eigenvalue is not shown; Koide's relation with measured masses is a guide from measurement, not a result.
**Rests on:** ThreeThirdsOrder
-/

namespace Physics.Masses.FamilyTriangle

open Matrix Complex

/-- `s = 1/√2` as a complex number. -/
noncomputable def s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma s_sq : s * s = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0] at h; norm_num at h
  unfold s
  field_simp
  linear_combination (-1 : ℂ) * h

lemma conj_s : (starRingEnd ℂ) s = s := by
  unfold s; rw [map_inv₀, Complex.conj_ofReal]

variable (u : ℂ)

/-- The event of two on the pair `(0,1)`. -/
noncomputable def H01 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![s, s * (starRingEnd ℂ) u, 0; s * u, -s, 0; 0, 0, 1]
/-- The event of two on the pair `(1,2)`. -/
noncomputable def H12 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, s, s * (starRingEnd ℂ) u; 0, s * u, -s]
/-- The event of two on the pair `(2,0)`. -/
noncomputable def H20 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-s, 0, s * u; 0, 1, 0; s * (starRingEnd ℂ) u, 0, s]
/-- The cyclic permutation `P e_j = e_{j+1}`. -/
def P : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
/-- Its inverse. -/
def Pinv : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
/-- The sum of the three events. -/
noncomputable def M : Matrix (Fin 3) (Fin 3) ℂ := H01 u + H12 u + H20 u

lemma P_pow : P * P * P = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]

lemma Pinv_eq_transpose : Pinv = P.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv]

lemma Pinv_eq_sq : Pinv = P * P := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_three]

lemma P_mul_Pinv : P * Pinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_three]

variable {u}

/-- Each event is Hermitian. -/
lemma H_herm : (H01 u).IsHermitian ∧ (H12 u).IsHermitian ∧ (H20 u).IsHermitian := by
  have hu : (starRingEnd ℂ) ((starRingEnd ℂ) u) = u := Complex.conj_conj u
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H01, H12, H20, Matrix.conjTranspose_apply, conj_s, hu]

/-- Done twice, each event gives back what went in. -/
lemma H_invol (hu : u * (starRingEnd ℂ) u = 1) :
    H01 u * H01 u = 1 ∧ H12 u * H12 u = 1 ∧ H20 u * H20 u = 1 := by
  have hs := s_sq
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H01, H12, H20, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals first
      | ring1
      | linear_combination (1 + u * (starRingEnd ℂ) u) * hs + (1 / 2 : ℂ) * hu


/-- The diagonal of the sum: `(1, 1, 1)`; the `±s` terms cancel round the cycle. -/
lemma diag_sum (k : Fin 3) : M u k k = 1 := by
  fin_cases k <;> simp [M, H01, H12, H20]

/-- The triangle identity: the sum of the three events of two is `1 + s (u P + conj u P⁻¹)`. -/
lemma triangle_identity :
    M u = 1 + s • (u • P + (starRingEnd ℂ) u • Pinv) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, H01, H12, H20, P, Pinv]

/-- `P v = w² v` for `v = (1, w, w²)`, `w³ = 1`. -/
lemma P_eig {w : ℂ} (hw : w ^ 3 = 1) :
    P.mulVec ![1, w, w ^ 2] = w ^ 2 • ![1, w, w ^ 2] := by
  funext k
  fin_cases k <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination (-1 : ℂ) * hw
  · linear_combination (-(w : ℂ)) * hw

/-- `P⁻¹ v = w v`. -/
lemma Pinv_eig {w : ℂ} (hw : w ^ 3 = 1) :
    Pinv.mulVec ![1, w, w ^ 2] = w • ![1, w, w ^ 2] := by
  funext k
  fin_cases k <;> simp [Pinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination (-1 : ℂ) * hw

/-- The eigenvalue of the sum on `v = (1, w, w²)`: `1 + s (u w² + conj u w)`. -/
lemma M_eig {w : ℂ} (hw : w ^ 3 = 1) :
    (M u).mulVec ![1, w, w ^ 2] = (1 + s * (u * w ^ 2 + (starRingEnd ℂ) u * w)) • ![1, w, w ^ 2] := by
  rw [triangle_identity, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, P_eig hw, Pinv_eig hw]
  funext k
  fin_cases k <;> simp <;> ring

/-- With `w³ = 1` and `conj w = w²`, the eigenvalue is `1 + √2 Re (u w²)`. -/
lemma eig_re {w : ℂ} (hw : w ^ 3 = 1) (hc : (starRingEnd ℂ) w = w ^ 2) :
    1 + s * (u * w ^ 2 + (starRingEnd ℂ) u * w)
      = 1 + ((Real.sqrt 2 * (u * w ^ 2).re : ℝ) : ℂ) := by
  have h1 : (starRingEnd ℂ) (u * w ^ 2) = (starRingEnd ℂ) u * w := by
    rw [map_mul, map_pow, hc]
    linear_combination ((starRingEnd ℂ) u * w) * hw
  have h2 : u * w ^ 2 + (starRingEnd ℂ) u * w = 2 * ((u * w ^ 2).re : ℂ) := by
    rw [← h1, Complex.add_conj]; push_cast; ring
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    exact_mod_cast this
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  rw [h2]
  push_cast
  unfold s
  field_simp
  linear_combination (-(((u * w ^ 2).re : ℂ))) * h3

/-! ### Koide's ratio as an algebraic identity -/

/-- If `Σ c = 0` and `Σ c² = 3/2`, then `λ = 1 + √2 c` has `Σ λ² = (2/3) (Σ λ)²`. -/
lemma koide_identity (c : Fin 3 → ℝ) (h1 : c 0 + c 1 + c 2 = 0)
    (h2 : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 3 / 2) :
    let l : Fin 3 → ℝ := fun n => 1 + Real.sqrt 2 * c n
    l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 = (2 / 3) * (l 0 + l 1 + l 2) ^ 2 := by
  intro l
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hl : l 0 + l 1 + l 2 = 3 := by
    simp only [l]; linear_combination Real.sqrt 2 * h1
  have hq : l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2 = 6 := by
    simp only [l]
    linear_combination (2 * Real.sqrt 2) * h1 + 2 * h2 + (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * hs
  rw [hl, hq]; norm_num

/-- `ω = e^{2πi/3}` written out. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma ω_sq : ω ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith [h3]

lemma ω_cube : ω ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [pow_succ, ω_sq]
  apply Complex.ext <;> simp [ω] <;> nlinarith [h3]

lemma ω_conj : (starRingEnd ℂ) ω = ω ^ 2 := by
  rw [ω_sq]; apply Complex.ext <;> simp [ω]

lemma one_add_ω : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq]; apply Complex.ext <;> simp [ω] <;> norm_num

/-- The three real numbers `c_m = Re (u ω^m)`. -/
noncomputable def c (u : ℂ) (m : ℕ) : ℝ := (u * ω ^ m).re

/-- `Σ Re (u ω^m) = 0`. -/
lemma c_sum (u : ℂ) : c u 0 + c u 1 + c u 2 = 0 := by
  have h := congrArg Complex.re (show u * (1 + ω + ω ^ 2) = 0 by rw [one_add_ω]; simp)
  simp only [c]
  simpa [mul_add, add_assoc] using h

/-- `Σ Re (u ω^m)² = 3/2` for `u conj u = 1`. -/
lemma c_sq_sum {u : ℂ} (hu : u * (starRingEnd ℂ) u = 1) :
    c u 0 ^ 2 + c u 1 ^ 2 + c u 2 ^ 2 = 3 / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg Complex.re hu
    simp [Complex.mul_re] at this
    nlinarith [this]
  simp only [c]
  rw [ω_sq]
  simp [ω, pow_two, Complex.mul_re]
  nlinarith [h3, hn]

/-- Koide's ratio for the eigenvalues `1 + √2 Re (u ω^m)` of the triangle sum. -/
lemma koide_for_phase {u : ℂ} (hu : u * (starRingEnd ℂ) u = 1) :
    (1 + Real.sqrt 2 * c u 0) ^ 2 + (1 + Real.sqrt 2 * c u 1) ^ 2 + (1 + Real.sqrt 2 * c u 2) ^ 2
      = (2 / 3) * ((1 + Real.sqrt 2 * c u 0) + (1 + Real.sqrt 2 * c u 1)
          + (1 + Real.sqrt 2 * c u 2)) ^ 2 := by
  have := koide_identity (fun m => c u m.val) (c_sum u) (c_sq_sum hu)
  simpa using this

/-- Eigenvectors `v_n = (1, ω^n, ω^{2n})` of the sum, eigenvalue `1 + √2 Re (u ω^{2n})`
(`ω^{2n}` runs over the same three values as `ω^n`). -/
lemma M_eig_omega (n : ℕ) :
    (M u).mulVec ![1, ω ^ n, (ω ^ n) ^ 2]
      = (1 + ((Real.sqrt 2 * c u (2 * n) : ℝ) : ℂ)) • ![1, ω ^ n, (ω ^ n) ^ 2] := by
  have hw : (ω ^ n) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ω_cube, one_pow]
  have hc : (starRingEnd ℂ) (ω ^ n) = (ω ^ n) ^ 2 := by rw [map_pow, ω_conj, ← pow_mul, ← pow_mul, mul_comm]
  rw [M_eig hw, eig_re hw hc]
  simp only [c, ← pow_mul, mul_comm 2 n]

/-! ### The polygon count -/

/-- Round an `n`-gon, a copy is untouched by `n - 2` of the `n` events (identity each) and
gets `+r` and `-r` once each from the two events it belongs to: the identity coefficient is
`n - 2`. -/
lemma poly_diag (n : ℕ) (r : ℝ) : ((n : ℝ) - 2) * 1 + r - r = (n : ℝ) - 2 := by ring

/-- The coefficient is `1` exactly for the triangle. -/
lemma poly_coeff_one_iff (n : ℕ) : ((n : ℝ) - 2 = 1) ↔ n = 3 := by
  constructor
  · intro h; have : (n : ℝ) = 3 := by linarith
    exact_mod_cast this
  · rintro rfl; norm_num

end Physics.Masses.FamilyTriangle
