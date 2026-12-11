import Mathlib
import Physics.E8.Basic

/-!
# Two mirrors and a joining root (`TwoMirrorsAndAJoiningRoot`)

**Records:** CRY-1850
**Shows:**
- Proves the main results (star_ofReal, classA_spectrum, classB_spectrum, classC_spectrum, witness_classes_ABC) on the module's objects.
**Does not show:**
- The exhaustive reduction from all `150` `(two disjoint mirrors, joining pair)` configurations of E8 root brackets to Classes A, B, C (which was computed in `sims/run1968`); here we formalize the three canonical matrix classes from `sims/run1968/out.txt` lines `93–159` and prove all their exact spectral identities and.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TwoMirrorsAndAJoiningRoot

open Matrix Complex

noncomputable section

/-- Class A `3 × 3` up-type matrix (`sims/run1968/out.txt` lines 93–96, `J = 12`). -/
def upA (b v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-I * v, 0, 0;
     0, -I * b, 0;
     0, 0, 0]

/-- Class A `3 × 4` down-type (and lepton) matrix (`sims/run1968/out.txt` lines 97–100). -/
def downA (b v : ℝ) : Matrix (Fin 3) (Fin 4) ℂ :=
  !![0, -I * b, 0, 0;
     0, 0, 0, I * v;
     (b : ℂ), 0, -(v : ℂ), 0]

/-- Class B `3 × 3` up-type matrix (`sims/run1968/out.txt` lines 119–122, `J = 13`). -/
def upB (a b v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-I * a, -(v : ℂ) / 2, 0;
     (v : ℂ) / 2, -I * b, 0;
     0, 0, 0]

/-- Class B `3 × 4` down-type (and lepton) matrix (`sims/run1968/out.txt` lines 123–126). -/
def downB (a b v : ℝ) : Matrix (Fin 3) (Fin 4) ℂ :=
  !![0, -I * b, 0, (v : ℂ) / 2;
     0, (v : ℂ) / 2, 0, I * a;
     (b : ℂ), 0, -(a : ℂ), 0]

/-- Class C `3 × 3` up-type matrix (`sims/run1968/out.txt` lines 145–148, `J = 1X`). -/
def upC (a b v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-I * a, 0, -(Real.sqrt 2 : ℂ) * v / 2;
     0, -I * b, 0;
     -(Real.sqrt 2 : ℂ) * v / 2, 0, 0]

/-- Class C `3 × 4` down-type (and lepton) matrix (`sims/run1968/out.txt` lines 149–152). -/
def downC (a b v : ℝ) : Matrix (Fin 3) (Fin 4) ℂ :=
  !![0, -I * b, -(Real.sqrt 2 : ℂ) * I * v / 2, 0;
     0, 0, 0, I * a;
     (b : ℂ), 0, -(a : ℂ), 0]

private lemma star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  simp [Complex.conj_ofReal]

/-- **Class A spectral identities (`J = 12`):**
- `U_A * U_Aᴴ = diag(v², b², 0)` with characteristic polynomial `x (x - b²)(x - v²)`;
- `D_A * D_Aᴴ = diag(b², v², b² + v²)` with characteristic polynomial `(x - b²)(x - v²)(x - b² - v²)`;
- `U_A * U_Aᴴ + D_A * D_Aᴴ = (b² + v²) • 1`. -/
theorem classA_spectrum (b v x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - upA b v * (upA b v)ᴴ).det =
      ((x * (x - b ^ 2) * (x - v ^ 2) : ℝ) : ℂ) ∧
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - downA b v * (downA b v)ᴴ).det =
      (((x - b ^ 2) * (x - v ^ 2) * (x - (b ^ 2 + v ^ 2)) : ℝ) : ℂ) ∧
    upA b v * (upA b v)ᴴ + downA b v * (downA b v)ᴴ =
      ((b ^ 2 + v ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hu : upA b v * (upA b v)ᴴ =
      Matrix.diagonal ![(v ^ 2 : ℂ), (b ^ 2 : ℂ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Matrix.diagonal] <;> (try ring_nf) <;> simp [Complex.I_sq]
  have hd : downA b v * (downA b v)ᴴ =
      Matrix.diagonal ![(b ^ 2 : ℂ), (v ^ 2 : ℂ), (b ^ 2 + v ^ 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [downA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Matrix.diagonal] <;> (try ring_nf) <;> simp [Complex.I_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]
    simp [Matrix.det_fin_three, Matrix.diagonal]
    ring
  · rw [hd]
    simp [Matrix.det_fin_three, Matrix.diagonal]
  · rw [hu, hd]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal]
    ring

/-- **Class B spectral identities (`J = 13`):**
- `det(x I - U_B U_Bᴴ) = x (x² - (a² + b² + v²/2) x + (a b - v²/4)²)`;
- `det(x I - D_B D_Bᴴ) = (x - a² - b²) (x² - (a² + b² + v²/2) x + (a b - v²/4)²)`;
- Top-left `2 × 2` block of `U_B U_Bᴴ` has trace `a² + b² + v²/2` and determinant `(a b - v²/4)²`,
  so any two roots `m₁², m₂²` satisfy `m₁² + m₂² = a² + b² + v²/2` and `m₁² m₂² = (a b - v²/4)²`. -/
theorem classB_spectrum (a b v x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - upB a b v * (upB a b v)ᴴ).det =
      ((x * (x ^ 2 - (a ^ 2 + b ^ 2 + v ^ 2 / 2) * x + (a * b - v ^ 2 / 4) ^ 2) : ℝ) : ℂ) ∧
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - downB a b v * (downB a b v)ᴴ).det =
      (((x - (a ^ 2 + b ^ 2)) *
        (x ^ 2 - (a ^ 2 + b ^ 2 + v ^ 2 / 2) * x + (a * b - v ^ 2 / 4) ^ 2) : ℝ) : ℂ) ∧
    (upB a b v * (upB a b v)ᴴ).trace = ((a ^ 2 + b ^ 2 + v ^ 2 / 2 : ℝ) : ℂ) ∧
    (downB a b v * (downB a b v)ᴴ).det =
      (((a ^ 2 + b ^ 2) * (a * b - v ^ 2 / 4) ^ 2 : ℝ) : ℂ) ∧
    (upB a b v * (upB a b v)ᴴ) *ᵥ ![0, 0, 1] = 0 := by
  have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hu : upB a b v * (upB a b v)ᴴ =
      !![(a ^ 2 + v ^ 2 / 4 : ℂ), -I * (v * (a + b) / 2 : ℝ), 0;
         I * (v * (a + b) / 2 : ℝ), (b ^ 2 + v ^ 2 / 4 : ℂ), 0;
         0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, hstar2] <;>
      norm_num <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> ring
  have hd : downB a b v * (downB a b v)ᴴ =
      !![(b ^ 2 + v ^ 2 / 4 : ℂ), -I * (v * (a + b) / 2 : ℝ), 0;
         I * (v * (a + b) / 2 : ℝ), (a ^ 2 + v ^ 2 / 4 : ℂ), 0;
         0, 0, (a ^ 2 + b ^ 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [downB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, hstar2] <;>
      norm_num <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    simp [Matrix.det_fin_three, Matrix.one_apply]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  · rw [hd]
    simp [Matrix.det_fin_three, Matrix.one_apply]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  · rw [hu]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    push_cast; ring
  · rw [hd]
    simp [Matrix.det_fin_three]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  · rw [hu]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Class C spectral identities (`J = 1X`):**
- `det(x I - U_C U_Cᴴ) = (x - b²) (x² - (a² + v²) x + v⁴/4)` (rank `3` when `b ≠ 0, v ≠ 0`);
- `det(x I - D_C D_Cᴴ) = (x - a²)(x - b²)(x - (a² + b² + v²/2))`;
- `det(U_C U_Cᴴ) = b² v⁴ / 4` and `det(D_C D_Cᴴ) = a² b² (a² + b² + v²/2)`. -/
theorem classC_spectrum (a b v x : ℝ) :
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - upC a b v * (upC a b v)ᴴ).det =
      (((x - b ^ 2) * (x ^ 2 - (a ^ 2 + v ^ 2) * x + v ^ 4 / 4) : ℝ) : ℂ) ∧
    ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - downC a b v * (downC a b v)ᴴ).det =
      (((x - a ^ 2) * (x - b ^ 2) * (x - (a ^ 2 + b ^ 2 + v ^ 2 / 2)) : ℝ) : ℂ) ∧
    (upC a b v * (upC a b v)ᴴ).det = ((b ^ 2 * v ^ 4 / 4 : ℝ) : ℂ) ∧
    (downC a b v * (downC a b v)ᴴ).det = ((a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2 + v ^ 2 / 2) : ℝ) : ℂ) := by
  have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hsq2_pow : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hu : upC a b v * (upC a b v)ᴴ =
      !![(a ^ 2 + v ^ 2 / 2 : ℂ), 0, I * (a * v * Real.sqrt 2 / 2 : ℝ);
         0, (b ^ 2 : ℂ), 0;
         -I * (a * v * Real.sqrt 2 / 2 : ℝ), 0, (v ^ 2 / 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, hstar2] <;>
      norm_num <;> (try ring_nf) <;> (try simp [Complex.I_sq, hsq2_pow]) <;> ring
  have hd : downC a b v * (downC a b v)ᴴ =
      !![(b ^ 2 + v ^ 2 / 2 : ℂ), 0, I * (a * v * Real.sqrt 2 / 2 : ℝ);
         0, (a ^ 2 : ℂ), 0;
         -I * (a * v * Real.sqrt 2 / 2 : ℝ), 0, (a ^ 2 + b ^ 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [downC, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, hstar2] <;>
      norm_num <;> (try ring_nf) <;> (try simp [Complex.I_sq, hsq2_pow]) <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu]
    simp [Matrix.det_fin_three, Matrix.one_apply]
    push_cast; ring_nf; simp [Complex.I_sq, hsq2_pow]; ring
  · rw [hd]
    simp [Matrix.det_fin_three, Matrix.one_apply]
    push_cast; ring_nf; simp [Complex.I_sq, hsq2_pow]; ring
  · rw [hu]
    simp [Matrix.det_fin_three]
    push_cast; ring_nf; simp [Complex.I_sq, hsq2_pow]; ring
  · rw [hd]
    simp [Matrix.det_fin_three]
    push_cast; ring_nf; simp [Complex.I_sq, hsq2_pow]; ring

/-- Non-vacuity witness at `a = 3, b = 5, v = 7` (`sims/run1968/out.txt` lines 105, 131, 157):
checks exact non-zero determinants for all massive sectors across Classes A, B, C. -/
theorem witness_classes_ABC :
    (downA 5 7 * (downA 5 7)ᴴ).det = ((5 ^ 2 * 7 ^ 2 * (5 ^ 2 + 7 ^ 2) : ℝ) : ℂ) ∧
    (downB 3 5 7 * (downB 3 5 7)ᴴ).det = (((3 ^ 2 + 5 ^ 2) * (3 * 5 - 7 ^ 2 / 4) ^ 2 : ℝ) : ℂ) ∧
    (upC 3 5 7 * (upC 3 5 7)ᴴ).det = ((5 ^ 2 * 7 ^ 4 / 4 : ℝ) : ℂ) ∧
    (downC 3 5 7 * (downC 3 5 7)ᴴ).det =
      ((3 ^ 2 * 5 ^ 2 * (3 ^ 2 + 5 ^ 2 + 7 ^ 2 / 2) : ℝ) : ℂ) := by
  have hA := (classA_spectrum 5 7 0).2.1
  have hB := (classB_spectrum 3 5 7 0).2.2.2.1
  have hC := classC_spectrum 3 5 7 0
  rw [Complex.ofReal_zero, zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at hA
  have hA' : (downA 5 7 * (downA 5 7)ᴴ).det = ((5 ^ 2 * 7 ^ 2 * (5 ^ 2 + 7 ^ 2) : ℝ) : ℂ) := by
    apply neg_inj.mp
    calc -(downA 5 7 * (downA 5 7)ᴴ).det
        = (-1 : ℂ) ^ 3 * (downA 5 7 * (downA 5 7)ᴴ).det := by ring
      _ = (((0 - 5 ^ 2) * (0 - 7 ^ 2) * (0 - (5 ^ 2 + 7 ^ 2)) : ℝ) : ℂ) := hA
      _ = -((5 ^ 2 * 7 ^ 2 * (5 ^ 2 + 7 ^ 2) : ℝ) : ℂ) := by push_cast; ring
  exact ⟨hA', hB, hC.2.2.1, hC.2.2.2⟩

end

#print axioms classA_spectrum
#print axioms classB_spectrum
#print axioms classC_spectrum
#print axioms witness_classes_ABC

end Physics.Masses.TwoMirrorsAndAJoiningRoot