import Mathlib
import TopDown.Chi.ChiFromQuaternion
import Mixed.Counts.ChiAsATable

/-!
# The pair of χ

**Records:** CRY-1355
**Shows:**
- Proves the main results (toSymMat4_isSymm, tetrahedral_null_and_gram, link_cartesian_bridge, bccMean_const, bccMean_add, bccMean_sub, bccMean_smul, bcc_n0_sq) on the module's objects.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.ThePairOfChiInLean

open Matrix Real
open TopDown.Chi.ManyChi (mink dot det4)

noncomputable section

/-! ## §1 Ten components of a symmetric `4 × 4` table (`Sym10`) -/

/-- The `10` independent real entries of a symmetric `4 × 4` tensor
`(p00, p01, p02, p03, p11, p12, p13, p22, p23, p33)`. -/
abbrev Sym10 := Fin 10 → ℝ

/-- Matrix built from `10` symmetric components `x : Sym10`. -/
def toSymMat4 (x : Sym10) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => x 0
  | 0, 1 => x 1 | 1, 0 => x 1
  | 0, 2 => x 2 | 2, 0 => x 2
  | 0, 3 => x 3 | 3, 0 => x 3
  | 1, 1 => x 4
  | 1, 2 => x 5 | 2, 1 => x 5
  | 1, 3 => x 6 | 3, 1 => x 6
  | 2, 2 => x 7
  | 2, 3 => x 8 | 3, 2 => x 8
  | 3, 3 => x 9

theorem toSymMat4_isSymm (x : Sym10) : (toSymMat4 x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `10`-component bijection `{ M : Matrix (Fin 4) (Fin 4) ℝ // M.IsSymm } ≃ Sym10`. -/
def symMat4EquivSym10 : { M : Matrix (Fin 4) (Fin 4) ℝ // M.IsSymm } ≃ Sym10 where
  toFun M := ![M.1 0 0, M.1 0 1, M.1 0 2, M.1 0 3, M.1 1 1, M.1 1 2, M.1 1 3, M.1 2 2, M.1 2 3, M.1 3 3]
  invFun x := ⟨toSymMat4 x, toSymMat4_isSymm x⟩
  left_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toSymMat4] <;> exact (M.2.apply _ _).symm
  right_inv x := by
    ext k
    fin_cases k <;> rfl

/-! ## §2 Four tetrahedral null links: `ManyChi.mink = 0` and `Vᵀ η V = J - I` -/

def eta4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

def tetSign : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1
  | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => 1  | 2, 2 => -1
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 1

/-- Tetrahedral null link matrix `V` whose columns are `v_j = (√3/2, (1/2) * tetSign j)`. -/
def tetV : Matrix (Fin 4) (Fin 4) ℝ
  | 0, _j => Real.sqrt 3 / 2
  | 1, j => tetSign j 0 / 2
  | 2, j => tetSign j 1 / 2
  | 3, j => tetSign j 2 / 2

def gramJMinusI : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1

def gramGInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = j then -2 / 3 else 1 / 3

/-- Each tetrahedral link vector `v_j` is null in `ManyChi.det4` (`t² - |x|² = 0`) and `Vᵀ η V = J - I`. -/
theorem tetrahedral_null_and_gram :
    (∀ j : Fin 4, det4 (tetV 0 j) (fun k => tetV k.succ j) = 0) ∧
    (tetV.transpose * eta4 * tetV = gramJMinusI) ∧
    (gramJMinusI * gramGInv = 1) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold det4 dot
    fin_cases j <;>
    · simp [tetV, tetSign]
      ring_nf
      rw [hs]
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Matrix.transpose_apply, eta4, tetV, tetSign, gramJMinusI,
        Fin.sum_univ_four]
      try (ring_nf; try rw [hs]; norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, gramJMinusI, gramGInv, Fin.sum_univ_four]
      try norm_num

/-- Link-basis bridge (`[known math]`): pulling back `Ψ = toSymMat4 x` via `h = Vᵀ Ψ V`
preserves both Lorentz trace `Tr(G⁻¹ h) = Tr(η Ψ)` and Lorentz Frobenius `Tr(G⁻¹ h G⁻¹ h) = Tr(η Ψ η Ψ)`. -/
theorem link_cartesian_bridge (x : Sym10) :
    let Ψ := toSymMat4 x
    let h := tetV.transpose * Ψ * tetV
    Matrix.trace (gramGInv * h) = Matrix.trace (eta4 * Ψ) ∧
    Matrix.trace (gramGInv * h * gramGInv * h) = Matrix.trace (eta4 * Ψ * eta4 * Ψ) := by
  intro Ψ h
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : Matrix.trace (gramGInv * h) = x 0 - x 4 - x 7 - x 9 := by
    dsimp [h, Ψ]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, gramGInv,
      tetV, tetSign, toSymMat4, Matrix.of_apply, Fin.sum_univ_four]
    norm_num
    ring_nf
    rw [hs]
    ring
  have h2 : Matrix.trace (eta4 * Ψ) = x 0 - x 4 - x 7 - x 9 := by
    dsimp [Ψ]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, eta4, toSymMat4, Matrix.diagonal_apply,
      Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    norm_num
    ring
  have h_inv_comm : tetV * gramGInv * tetV.transpose = eta4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Matrix.transpose_apply, tetV, tetSign, gramGInv, eta4,
        Fin.sum_univ_four]
      try (ring_nf; try rw [hs]; norm_num)
  refine ⟨h1.trans h2.symm, ?_⟩
  calc Matrix.trace (gramGInv * (tetV.transpose * Ψ * tetV) * gramGInv * (tetV.transpose * Ψ * tetV))
      = Matrix.trace ((gramGInv * (tetV.transpose * (Ψ * (tetV * (gramGInv * (tetV.transpose * Ψ)))))) * tetV) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (tetV * (gramGInv * (tetV.transpose * (Ψ * (tetV * (gramGInv * (tetV.transpose * Ψ))))))) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((tetV * gramGInv * tetV.transpose) * Ψ * (tetV * gramGInv * tetV.transpose) * Ψ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (eta4 * Ψ * eta4 * Ψ) := by rw [h_inv_comm]

/-! ## §3 BCC `O_h` degree-5 radiation average and `(1/5)(A:A - T²/3)` -/

/-- `3 × 3` symmetric source tensor `A = (a00, a01, a02, a11, a12, a22)`. -/
structure Source3 where
  a00 : ℝ
  a01 : ℝ
  a02 : ℝ
  a11 : ℝ
  a12 : ℝ
  a22 : ℝ

def Source3.tr (A : Source3) : ℝ := A.a00 + A.a11 + A.a22

def Source3.frobSq (A : Source3) : ℝ :=
  A.a00 ^ 2 + A.a11 ^ 2 + A.a22 ^ 2 + 2 * (A.a01 ^ 2 + A.a02 ^ 2 + A.a12 ^ 2)

/-- `6` cubic axis unit vectors `±e_i`. -/
def axisVec : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]

/-- `8` body-diagonal unit vectors `(±1/√3, ±1/√3, ±1/√3)`. -/
def diagVec : Fin 8 → Fin 3 → ℝ
  | 0 => ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 1 => ![1 / Real.sqrt 3, 1 / Real.sqrt 3, -1 / Real.sqrt 3]
  | 2 => ![1 / Real.sqrt 3, -1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 3 => ![1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3]
  | 4 => ![-1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 5 => ![-1 / Real.sqrt 3, 1 / Real.sqrt 3, -1 / Real.sqrt 3]
  | 6 => ![-1 / Real.sqrt 3, -1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 7 => ![-1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3]

/-- Exact BCC `O_h` degree-5 quadrature: weight `1/15` on `6` axes, `3/40` on `8` body diagonals. -/
def bccMean (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  (1 / 15 : ℝ) * (∑ i : Fin 6, f (axisVec i)) +
  (3 / 40 : ℝ) * (∑ j : Fin 8, f (diagVec j))

private lemma bccMean_const (c : ℝ) : bccMean (fun _ => c) = c := by
  simp only [bccMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma bccMean_add (f g : (Fin 3 → ℝ) → ℝ) :
    bccMean (fun n => f n + g n) = bccMean f + bccMean g := by
  simp only [bccMean, Finset.sum_add_distrib]
  ring

private lemma bccMean_sub (f g : (Fin 3 → ℝ) → ℝ) :
    bccMean (fun n => f n - g n) = bccMean f - bccMean g := by
  simp only [bccMean, Finset.sum_sub_distrib]
  ring

private lemma bccMean_smul (c : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    bccMean (fun n => c * f n) = c * bccMean f := by
  simp only [bccMean, ← Finset.mul_sum]
  ring

-- Elementary rational BCC sphere moments (purely numeric, no `Source3` variables)
private lemma bcc_n0_sq : bccMean (fun n => n 0 ^ 2) = 1 / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n1_sq : bccMean (fun n => n 1 ^ 2) = 1 / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n2_sq : bccMean (fun n => n 2 ^ 2) = 1 / 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n01 : bccMean (fun n => n 0 * n 1) = 0 := by
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight]; ring

private lemma bcc_n02 : bccMean (fun n => n 0 * n 2) = 0 := by
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight]; ring

private lemma bcc_n12 : bccMean (fun n => n 1 * n 2) = 0 := by
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight]; ring

private lemma bcc_n0_pow4 : bccMean (fun n => n 0 ^ 4) = 1 / 5 := by
  have hs : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n1_pow4 : bccMean (fun n => n 1 ^ 4) = 1 / 5 := by
  have hs : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n2_pow4 : bccMean (fun n => n 2 ^ 4) = 1 / 5 := by
  have hs : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n0_sq_n1_sq : bccMean (fun n => n 0 ^ 2 * n 1 ^ 2) = 1 / 15 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n0_sq_n2_sq : bccMean (fun n => n 0 ^ 2 * n 2 ^ 2) = 1 / 15 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_n1_sq_n2_sq : bccMean (fun n => n 1 ^ 2 * n 2 ^ 2) = 1 / 15 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight, div_pow, hs]; norm_num

private lemma bcc_zero_cube1 (f : (Fin 3 → ℝ) → ℝ)
    (h : f = (fun n => n 0 ^ 3 * n 1) ∨ f = (fun n => n 0 ^ 3 * n 2) ∨
         f = (fun n => n 1 ^ 3 * n 0) ∨ f = (fun n => n 1 ^ 3 * n 2) ∨
         f = (fun n => n 2 ^ 3 * n 0) ∨ f = (fun n => n 2 ^ 3 * n 1) ∨
         f = (fun n => n 0 ^ 2 * n 1 * n 2) ∨ f = (fun n => n 1 ^ 2 * n 0 * n 2) ∨
         f = (fun n => n 2 ^ 2 * n 0 * n 1)) : bccMean f = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [bccMean, axisVec, diagVec, Fin.sum_univ_six, Fin.sum_univ_eight]; ring

/-- Scalar contraction `nᵀ A n`. -/
def quadCont (A : Source3) (n : Fin 3 → ℝ) : ℝ :=
  A.a00 * n 0 ^ 2 + A.a11 * n 1 ^ 2 + A.a22 * n 2 ^ 2 +
  2 * (A.a01 * (n 0 * n 1) + A.a02 * (n 0 * n 2) + A.a12 * (n 1 * n 2))

/-- Vector contraction `|A n|²`. -/
def vecNormSq (A : Source3) (n : Fin 3 → ℝ) : ℝ :=
  (A.a00 * n 0 + A.a01 * n 1 + A.a02 * n 2) ^ 2 +
  (A.a01 * n 0 + A.a11 * n 1 + A.a12 * n 2) ^ 2 +
  (A.a02 * n 0 + A.a12 * n 1 + A.a22 * n 2) ^ 2

private lemma bcc_quadCont (A : Source3) : bccMean (quadCont A) = A.tr / 3 := by
  have h : quadCont A = fun n =>
      A.a00 * n 0 ^ 2 + (A.a11 * n 1 ^ 2 + (A.a22 * n 2 ^ 2 +
      ((2 * A.a01) * (n 0 * n 1) + ((2 * A.a02) * (n 0 * n 2) + (2 * A.a12) * (n 1 * n 2))))) := by
    funext n; simp only [quadCont]; ring
  rw [h]
  simp only [bccMean_add, bccMean_smul, bcc_n0_sq, bcc_n1_sq, bcc_n2_sq, bcc_n01, bcc_n02, bcc_n12]
  simp only [Source3.tr]; ring

private lemma bcc_vecNormSq (A : Source3) : bccMean (vecNormSq A) = A.frobSq / 3 := by
  have h : vecNormSq A = fun n =>
      (A.a00 ^ 2 + A.a01 ^ 2 + A.a02 ^ 2) * n 0 ^ 2 +
      ((A.a01 ^ 2 + A.a11 ^ 2 + A.a12 ^ 2) * n 1 ^ 2 +
      ((A.a02 ^ 2 + A.a12 ^ 2 + A.a22 ^ 2) * n 2 ^ 2 +
      ((2 * (A.a00 * A.a01 + A.a01 * A.a11 + A.a02 * A.a12)) * (n 0 * n 1) +
      ((2 * (A.a00 * A.a02 + A.a01 * A.a12 + A.a02 * A.a22)) * (n 0 * n 2) +
       (2 * (A.a01 * A.a02 + A.a11 * A.a12 + A.a12 * A.a22)) * (n 1 * n 2))))) := by
    funext n; simp only [vecNormSq]; ring
  rw [h]
  simp only [bccMean_add, bccMean_smul, bcc_n0_sq, bcc_n1_sq, bcc_n2_sq, bcc_n01, bcc_n02, bcc_n12]
  simp only [Source3.frobSq]; ring

private lemma bcc_quadCont_sq (A : Source3) :
    bccMean (fun n => quadCont A n ^ 2) = (2 / 15 : ℝ) * A.frobSq + (1 / 15 : ℝ) * A.tr ^ 2 := by
  have h0 : bccMean (fun n => n 0 ^ 3 * n 1) = 0 := bcc_zero_cube1 _ (Or.inl rfl)
  have h1 : bccMean (fun n => n 0 ^ 3 * n 2) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inl rfl))
  have h2 : bccMean (fun n => n 1 ^ 3 * n 0) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have h3 : bccMean (fun n => n 1 ^ 3 * n 2) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h4 : bccMean (fun n => n 2 ^ 3 * n 0) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h5 : bccMean (fun n => n 2 ^ 3 * n 1) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have h6 : bccMean (fun n => n 0 ^ 2 * n 1 * n 2) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have h7 : bccMean (fun n => n 1 ^ 2 * n 0 * n 2) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have h8 : bccMean (fun n => n 2 ^ 2 * n 0 * n 1) = 0 := bcc_zero_cube1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  have hexp : (fun n => quadCont A n ^ 2) = fun n =>
      A.a00 ^ 2 * n 0 ^ 4 + (A.a11 ^ 2 * n 1 ^ 4 + (A.a22 ^ 2 * n 2 ^ 4 +
      ((2 * A.a00 * A.a11 + 4 * A.a01 ^ 2) * (n 0 ^ 2 * n 1 ^ 2) +
      ((2 * A.a00 * A.a22 + 4 * A.a02 ^ 2) * (n 0 ^ 2 * n 2 ^ 2) +
      ((2 * A.a11 * A.a22 + 4 * A.a12 ^ 2) * (n 1 ^ 2 * n 2 ^ 2) +
      ((4 * A.a00 * A.a01) * (n 0 ^ 3 * n 1) + ((4 * A.a00 * A.a02) * (n 0 ^ 3 * n 2) +
      ((4 * A.a11 * A.a01) * (n 1 ^ 3 * n 0) + ((4 * A.a11 * A.a12) * (n 1 ^ 3 * n 2) +
      ((4 * A.a22 * A.a02) * (n 2 ^ 3 * n 0) + ((4 * A.a22 * A.a12) * (n 2 ^ 3 * n 1) +
      ((4 * A.a00 * A.a12 + 8 * A.a01 * A.a02) * (n 0 ^ 2 * n 1 * n 2) +
      ((4 * A.a11 * A.a02 + 8 * A.a01 * A.a12) * (n 1 ^ 2 * n 0 * n 2) +
       (4 * A.a22 * A.a01 + 8 * A.a02 * A.a12) * (n 2 ^ 2 * n 0 * n 1)))))))))))))) := by
    funext n; simp only [quadCont]; ring
  rw [hexp]
  simp only [bccMean_add, bccMean_smul, bcc_n0_pow4, bcc_n1_pow4, bcc_n2_pow4,
    bcc_n0_sq_n1_sq, bcc_n0_sq_n2_sq, bcc_n1_sq_n2_sq, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Source3.frobSq, Source3.tr]; ring

/-- Lorenz-gauge retarded wave `dΨ(n, A)` as `Sym10`:
`d00 = (nᵀ A n)/2`, `d0i = (A n)_i / 2`, `dij = A_{ij}/2`. -/
def dPsiOfSource (A : Source3) (n : Fin 3 → ℝ) : Sym10
  | 0 => (1 / 2 : ℝ) * quadCont A n
  | 1 => (1 / 2 : ℝ) * (A.a00 * n 0 + A.a01 * n 1 + A.a02 * n 2)
  | 2 => (1 / 2 : ℝ) * (A.a01 * n 0 + A.a11 * n 1 + A.a12 * n 2)
  | 3 => (1 / 2 : ℝ) * (A.a02 * n 0 + A.a12 * n 1 + A.a22 * n 2)
  | 4 => A.a00 / 2
  | 5 => A.a01 / 2
  | 6 => A.a02 / 2
  | 7 => A.a11 / 2
  | 8 => A.a12 / 2
  | 9 => A.a22 / 2

/-- Raw Minkowski Frobenius density `2 Tr(η dΨ η dΨ) = 2 d00² - 4 |d0|² + 2 d_sp:d_sp`. -/
def pairRawIntegrand (A : Source3) (n : Fin 3 → ℝ) : ℝ :=
  let x := dPsiOfSource A n
  2 * (x 0) ^ 2 - 4 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) +
  2 * ((x 4) ^ 2 + (x 7) ^ 2 + (x 9) ^ 2 + 2 * ((x 5) ^ 2 + (x 6) ^ 2 + (x 8) ^ 2))

/-- Trace-reversed Fierz–Pauli density `2 Tr(η dΨ η dΨ) - (Tr(η dΨ))²`. -/
def pairFierzPauliIntegrand (A : Source3) (n : Fin 3 → ℝ) : ℝ :=
  let x := dPsiOfSource A n
  let trEta := x 0 - (x 4 + x 7 + x 9)
  pairRawIntegrand A n - trEta ^ 2

/-- Raw `(0,0)` contribution `2 d00²`. -/
def pair00RawIntegrand (A : Source3) (n : Fin 3 → ℝ) : ℝ :=
  2 * (dPsiOfSource A n 0) ^ 2

/-- Surviving `(0,0)` share after `-(Tr(η dΨ))²` cancels one `d00²`: `d00²`. -/
def pair00NetIntegrand (A : Source3) (n : Fin 3 → ℝ) : ℝ :=
  (dPsiOfSource A n 0) ^ 2

/-- Single-`χ` Minkowski determinant `(nᵀ A n / 2)² - |A n / 2|²`. -/
def oneChiMinkIntegrand (A : Source3) (n : Fin 3 → ℝ) : ℝ :=
  let x := dPsiOfSource A n
  (x 0) ^ 2 - ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)

private lemma pair00Net_eq (A : Source3) :
    bccMean (pair00NetIntegrand A) = (1 / 30 : ℝ) * A.frobSq + (1 / 60 : ℝ) * A.tr ^ 2 := by
  have h : pair00NetIntegrand A = fun n => (1 / 4 : ℝ) * (quadCont A n ^ 2) := by
    funext n; simp [pair00NetIntegrand, dPsiOfSource]; ring
  rw [h, bccMean_smul, bcc_quadCont_sq]
  ring

private lemma pair00Raw_eq (A : Source3) :
    bccMean (pair00RawIntegrand A) = (1 / 15 : ℝ) * A.frobSq + (1 / 30 : ℝ) * A.tr ^ 2 := by
  have h : pair00RawIntegrand A = fun n => (2 : ℝ) * pair00NetIntegrand A n := by
    funext n; simp [pair00RawIntegrand, pair00NetIntegrand]
  rw [h, bccMean_smul, pair00Net_eq]; ring

theorem pair_raw_and_shares (A : Source3) :
    bccMean (pairRawIntegrand A) = (7 / 30 : ℝ) * A.frobSq + (1 / 30 : ℝ) * A.tr ^ 2 ∧
    bccMean (pair00RawIntegrand A) = (1 / 15 : ℝ) * A.frobSq + (1 / 30 : ℝ) * A.tr ^ 2 ∧
    bccMean (pair00NetIntegrand A) = (1 / 30 : ℝ) * A.frobSq + (1 / 60 : ℝ) * A.tr ^ 2 := by
  refine ⟨?_, pair00Raw_eq A, pair00Net_eq A⟩
  have h : pairRawIntegrand A = fun n =>
      (1 / 2 : ℝ) * (quadCont A n ^ 2) + ((-1 : ℝ) * vecNormSq A n + (A.frobSq / 2)) := by
    funext n
    simp only [pairRawIntegrand, dPsiOfSource, vecNormSq, Source3.frobSq]
    ring
  rw [h, bccMean_add, bccMean_add, bccMean_smul, bccMean_smul, bccMean_const,
    bcc_quadCont_sq, bcc_vecNormSq]
  ring

theorem pair_fierz_pauli_eq_GR (A : Source3) :
    bccMean (pairFierzPauliIntegrand A) = (1 / 5 : ℝ) * (A.frobSq - A.tr ^ 2 / 3) := by
  have h : pairFierzPauliIntegrand A = fun n =>
      (1 / 4 : ℝ) * (quadCont A n ^ 2) + ((-1 : ℝ) * vecNormSq A n +
      ((A.tr / 2) * quadCont A n + (A.frobSq / 2 - A.tr ^ 2 / 4))) := by
    funext n
    simp only [pairFierzPauliIntegrand, pairRawIntegrand, dPsiOfSource, vecNormSq, Source3.frobSq,
      Source3.tr]
    ring
  rw [h, bccMean_add, bccMean_add, bccMean_add, bccMean_smul, bccMean_smul, bccMean_smul,
    bccMean_const, bcc_quadCont_sq, bcc_vecNormSq, bcc_quadCont]
  ring

theorem one_chi_mink_formula (A : Source3) :
    bccMean (oneChiMinkIntegrand A) = -(1 / 20 : ℝ) * A.frobSq + (1 / 60 : ℝ) * A.tr ^ 2 := by
  have h : oneChiMinkIntegrand A = fun n =>
      (1 / 4 : ℝ) * (quadCont A n ^ 2) + (-1 / 4 : ℝ) * vecNormSq A n := by
    funext n
    simp only [oneChiMinkIntegrand, dPsiOfSource, vecNormSq]
    ring
  rw [h, bccMean_add, bccMean_smul, bccMean_smul, bcc_quadCont_sq, bcc_vecNormSq]
  ring

/-- At `T = 0`, the surviving `(0,0)` share `d00²` supplies `(1/30) A:A = 1/6` of the `(1/5) A:A`
GR quadrupole power, while unsubtracted `pairRaw` has `(7/6) * (1/5 A:A)` (`2 d00² = 1/3 * P_GR`). -/
theorem trace_00_share_one_sixth (A : Source3) (hT : A.tr = 0) :
    bccMean (pair00NetIntegrand A) = (1 / 6 : ℝ) * bccMean (pairFierzPauliIntegrand A) ∧
    bccMean (pairRawIntegrand A) = (7 / 6 : ℝ) * bccMean (pairFierzPauliIntegrand A) := by
  rw [pair_fierz_pauli_eq_GR, (pair_raw_and_shares A).1, (pair_raw_and_shares A).2.2, hT]
  constructor <;> ring

end

end Mixed.Gravity.ThePairOfChiInLean

#print axioms Mixed.Gravity.ThePairOfChiInLean.toSymMat4_isSymm
#print axioms Mixed.Gravity.ThePairOfChiInLean.symMat4EquivSym10
#print axioms Mixed.Gravity.ThePairOfChiInLean.tetrahedral_null_and_gram
#print axioms Mixed.Gravity.ThePairOfChiInLean.link_cartesian_bridge
#print axioms Mixed.Gravity.ThePairOfChiInLean.pair_raw_and_shares
#print axioms Mixed.Gravity.ThePairOfChiInLean.pair_fierz_pauli_eq_GR
#print axioms Mixed.Gravity.ThePairOfChiInLean.one_chi_mink_formula
#print axioms Mixed.Gravity.ThePairOfChiInLean.trace_00_share_one_sixth
