import Physics.E8.Basic
import Mathlib

/-!
# The turn is a phase on time and the opposite phase on space

**Records:** CRY-064, CRY-555
**Shows:**
- `J` the all-ones matrix, `Pt = (1/q) J` ("time", the all-ones vector), `Ps = 1 - Pt` ("space"), `S = (2/q) J - 1 = Pt - Ps`, and the turned scattering of the earlier formalisation `Sθ = (2 cos θ / q) J - e^{iθ} 1`.
- `Pt_idem`, `Ps_idem`, `Pt_Ps`, `Ps_Pt`, `Pt_add_Ps`, `Pt_herm`, `Ps_herm` (item 1).
- `Sθ_eq` : `Sθ θ = e^{-iθ} Pt - e^{iθ} Ps` (item 2).
- `Sθ_eq_cos_sin` : `Sθ θ = cos θ • S - i sin θ • 1` (item 3).
- `Sθ_unitary` (`Sθᴴ Sθ = 1`, also `Sθ Sθᴴ = 1`), `Sθ_conjTranspose = Sθ (-θ)`, `Sθ_mul_neg = 1`, `Sθ_zero : Sθ 0 = S` (item 4).
**Does not show:**
- The dispersion law `cos E = cos θ · cos E0(k)` and its two flat bands (run 1621, computed there only, not in Lean); where `θ` comes from (still put in; E8's phases `2π m/30` are candidates); anything about the walk. Time, space, mass, nothing scatters are readings.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.TurnIsTimeSpacePhase

open Matrix Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The all-ones matrix. -/
def J : Matrix ι ι ℂ := Matrix.of fun _ _ => 1

/-- Number of links, as a complex number. -/
noncomputable def c (ι : Type*) [Fintype ι] : ℂ := (Fintype.card ι : ℂ)

lemma c_ne [Nonempty ι] : c ι ≠ 0 := by
  unfold c; exact_mod_cast Fintype.card_ne_zero

lemma J_mul_J : (J : Matrix ι ι ℂ) * J = c ι • J := by
  ext i j
  simp [J, Matrix.mul_apply, c]

/-- Projector on the all-ones "time" vector. -/
noncomputable def Pt : Matrix ι ι ℂ := (1 / c ι) • J
/-- Projector on the sum-zero "space". -/
noncomputable def Ps : Matrix ι ι ℂ := 1 - Pt
/-- The reflection. -/
noncomputable def S : Matrix ι ι ℂ := (2 / c ι) • J - 1

/-- The phase `e^{iθ}`. -/
noncomputable def ph (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The turned scattering. -/
noncomputable def Sθ (θ : ℝ) : Matrix ι ι ℂ :=
  (2 * (Real.cos θ : ℂ) / c ι) • J - ph θ • (1 : Matrix ι ι ℂ)

/-! ### Item 1 -/

lemma Pt_idem [Nonempty ι] : (Pt : Matrix ι ι ℂ) * Pt = Pt := by
  have h := c_ne (ι := ι)
  unfold Pt
  rw [Matrix.smul_mul, Matrix.mul_smul, J_mul_J, smul_smul, smul_smul]
  congr 1
  field_simp

lemma Pt_Ps [Nonempty ι] : (Pt : Matrix ι ι ℂ) * Ps = 0 := by
  unfold Ps; rw [Matrix.mul_sub, Matrix.mul_one, Pt_idem, sub_self]

lemma Ps_Pt [Nonempty ι] : (Ps : Matrix ι ι ℂ) * Pt = 0 := by
  unfold Ps; rw [Matrix.sub_mul, Matrix.one_mul, Pt_idem, sub_self]

lemma Ps_idem [Nonempty ι] : (Ps : Matrix ι ι ℂ) * Ps = Ps := by
  show Ps * (1 - Pt) = Ps
  rw [Matrix.mul_sub, Matrix.mul_one, Ps_Pt, sub_zero]

lemma Pt_add_Ps : (Pt : Matrix ι ι ℂ) + Ps = 1 := by
  unfold Ps; abel

lemma Pt_herm : (Pt : Matrix ι ι ℂ)ᴴ = Pt := by
  ext i j
  simp [Pt, J, c, Matrix.conjTranspose_apply]

lemma Ps_herm : (Ps : Matrix ι ι ℂ)ᴴ = Ps := by
  unfold Ps
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Pt_herm]

/-! ### Phases -/

lemma ph_eq (θ : ℝ) : ph θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  unfold ph
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma ph_neg_eq (θ : ℝ) : ph (-θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [ph_eq, Real.cos_neg, Real.sin_neg]; push_cast; ring

lemma ph_add_ph_neg (θ : ℝ) : ph (-θ) + ph θ = 2 * (Real.cos θ : ℂ) := by
  rw [ph_neg_eq, ph_eq]; ring

lemma ph_mul_ph_neg (θ : ℝ) : ph θ * ph (-θ) = 1 := by
  unfold ph
  rw [← Complex.exp_add]
  push_cast
  simp

lemma star_ph (θ : ℝ) : star (ph θ) = ph (-θ) := by
  unfold ph
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

lemma ph_pow (θ : ℝ) (n : ℕ) : ph θ ^ n = ph (n * θ) := by
  unfold ph
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-! ### Item 2 -/

theorem Sθ_eq [Nonempty ι] (θ : ℝ) : (Sθ θ : Matrix ι ι ℂ) = ph (-θ) • Pt - ph θ • Ps := by
  have h := c_ne (ι := ι)
  unfold Sθ Ps Pt
  rw [show 2 * (Real.cos θ : ℂ) / c ι = (ph (-θ) + ph θ) * (1 / c ι) by
    rw [ph_add_ph_neg]; ring]
  module

/-! ### Item 3 -/

theorem Sθ_eq_cos_sin (θ : ℝ) :
    (Sθ θ : Matrix ι ι ℂ) = (Real.cos θ : ℂ) • (S : Matrix ι ι ℂ)
      - (Complex.I * (Real.sin θ : ℂ)) • (1 : Matrix ι ι ℂ) := by
  unfold Sθ S
  rw [ph_eq]
  module

/-! ### Products and powers of `a Pt + b Ps` -/

lemma comb_mul [Nonempty ι] (a b a' b' : ℂ) :
    (a • (Pt : Matrix ι ι ℂ) + b • Ps) * (a' • Pt + b' • Ps) = (a * a') • Pt + (b * b') • Ps := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Pt_idem, Ps_idem, Pt_Ps, Ps_Pt, smul_zero,
    smul_smul]
  rw [add_zero, zero_add, mul_comm a' a, mul_comm b' b]

lemma comb_pow [Nonempty ι] (a b : ℂ) (n : ℕ) :
    (a • (Pt : Matrix ι ι ℂ) + b • Ps) ^ n = a ^ n • Pt + b ^ n • Ps := by
  induction n with
  | zero => simp [← Pt_add_Ps]
  | succ n ih => rw [pow_succ, ih, comb_mul, pow_succ, pow_succ]

lemma comb_herm (a b : ℂ) :
    (a • (Pt : Matrix ι ι ℂ) + b • Ps)ᴴ = star a • Pt + star b • Ps := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Pt_herm, Ps_herm]

/-! ### Item 4 -/

lemma Sθ_comb [Nonempty ι] (θ : ℝ) :
    (Sθ θ : Matrix ι ι ℂ) = ph (-θ) • Pt + (-ph θ) • Ps := by
  rw [Sθ_eq, sub_eq_add_neg, neg_smul]

theorem Sθ_conjTranspose [Nonempty ι] (θ : ℝ) :
    (Sθ θ : Matrix ι ι ℂ)ᴴ = Sθ (-θ) := by
  rw [Sθ_comb, Sθ_comb, comb_herm]
  simp only [star_neg, star_ph, neg_neg]

theorem Sθ_mul_neg [Nonempty ι] (θ : ℝ) :
    (Sθ θ : Matrix ι ι ℂ) * Sθ (-θ) = 1 := by
  rw [Sθ_comb, Sθ_comb, comb_mul, neg_neg]
  have h1 : ph (-θ) * ph θ = 1 := by rw [mul_comm]; exact ph_mul_ph_neg θ
  have h2 : -ph θ * -ph (-θ) = 1 := by rw [neg_mul_neg]; exact ph_mul_ph_neg θ
  rw [h1, h2, one_smul, one_smul, Pt_add_Ps]

theorem Sθ_unitary [Nonempty ι] (θ : ℝ) :
    (Sθ θ : Matrix ι ι ℂ)ᴴ * Sθ θ = 1 := by
  have := Sθ_mul_neg (ι := ι) (-θ)
  rw [neg_neg] at this
  rw [Sθ_conjTranspose]; exact this

theorem Sθ_unitary' [Nonempty ι] (θ : ℝ) :
    (Sθ θ : Matrix ι ι ℂ) * (Sθ θ)ᴴ = 1 := by
  rw [Sθ_conjTranspose]; exact Sθ_mul_neg θ

theorem Sθ_zero [Nonempty ι] : (Sθ 0 : Matrix ι ι ℂ) = S := by
  rw [Sθ_eq_cos_sin]
  simp

/-! ### Item 5 -/

theorem Sθ_pow [Nonempty ι] (θ : ℝ) (n : ℕ) :
    (Sθ θ : Matrix ι ι ℂ) ^ n
      = ph (-(n * θ)) • Pt + ((-1) ^ n * ph (n * θ)) • Ps := by
  rw [Sθ_comb, comb_pow, neg_pow, ph_pow, ph_pow, show (n : ℝ) * (-θ) = -(n * θ) by ring]

/-- Two ticks. -/
theorem Sθ_sq [Nonempty ι] (θ : ℝ) :
    (Sθ θ : Matrix ι ι ℂ) ^ 2 = ph (-(2 * θ)) • Pt + ph (2 * θ) • Ps := by
  rw [Sθ_pow]
  norm_num

/-! ### Item 6 -/

theorem Sθ_quarter [Nonempty ι] :
    (Sθ (Real.pi / 2) : Matrix ι ι ℂ) = (-Complex.I) • (1 : Matrix ι ι ℂ) := by
  rw [Sθ_eq_cos_sin]
  simp

end Physics.Matter.TurnIsTimeSpacePhase
