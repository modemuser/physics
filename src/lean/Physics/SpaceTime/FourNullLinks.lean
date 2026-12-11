import Mathlib
import Physics.E8.Basic

/-!
# Four null links in the E12 diagram, and the interval between them

**Records:** CRY-531
**Shows:**
- `G` is the Gram (Cartan) matrix of the diagram E12: a chain c1 to c11 (indices 0 to 10) with one extra node x (index 11) hung on c3 (index 2). It is stated here independently; no equality with `cartanE 12` of `E10126AndE11E12GravityLine` is proved. The E8 part is indices 0..6 and 11.
- `det_G`: `det G = -3` (by an explicit LU certificate over the rationals).
- `n1..n4`: four integer vectors, each G-orthogonal to the eight E8 simple roots (`n_orth_E8`), each of square zero, pairwise pairing `-1` (`links_gram`: the 4 x 4 Gram is `1 - J`, `J` all ones; `det (1 - J) = -3`).
- `sum_links`: `n1+n2+n3+n4 = w` with `w = [8,16,24,20,16,12,8,4,3,2,1,12]`, and `w.G.w = -12`.
- `interval_formula`: for integer `a_i`, `x = sum a_i n_i` has `x.G.x = -2 * (sum_{i<j} a_i a_j)`.
**Does not show:**
- That the `n_i` generate the whole E8-perp lattice (only the determinant match -3 is shown, not saturation); that they are the shortest null vectors (checked by enumeration in Python only); anything about why there are four or why the sum is `w` (n = 12 is not explained); anything about amounts or dynamics.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.FourNullLinks

open Matrix

/-- Gram matrix of E12: 2 on the diagonal, -1 on each edge of the diagram
(chain on indices 0..10, extra node 11 attached to index 2). -/
def G : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ i.val ≤ 10 ∧ j.val ≤ 10 then -1
    else if (i.val = 2 ∧ j.val = 11) ∨ (i.val = 11 ∧ j.val = 2) then -1
    else 0

/-- The time vector `w`, coefficients on the simple roots 0..11. -/
def w : Fin 12 → ℤ := ![8, 16, 24, 20, 16, 12, 8, 4, 3, 2, 1, 12]

/-- The four null links. They share the E8-perp part and differ in the A3 indices 8, 9, 10. -/
def n1 : Fin 12 → ℤ := ![2, 4, 6, 5, 4, 3, 2, 1, 0, 0, 0, 3]
def n2 : Fin 12 → ℤ := ![2, 4, 6, 5, 4, 3, 2, 1, 1, 0, 0, 3]
def n3 : Fin 12 → ℤ := ![2, 4, 6, 5, 4, 3, 2, 1, 1, 1, 0, 3]
def n4 : Fin 12 → ℤ := ![2, 4, 6, 5, 4, 3, 2, 1, 1, 1, 1, 3]

/-- The four links as a function of the label. -/
def n : Fin 4 → Fin 12 → ℤ := ![n1, n2, n3, n4]

/-- The indices of the E8 simple roots. -/
def E8idx : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 11]

/-- The pairing `u . G v`. -/
def pair (u v : Fin 12 → ℤ) : ℤ := u ⬝ᵥ (G *ᵥ v)

/-- `G` is symmetric. -/
theorem G_symm : Gᵀ = G := by decide +kernel

/-- Every link is orthogonal to each of the eight E8 simple roots. -/
theorem n_orth_E8 : ∀ (i : Fin 4) (k : Fin 8), (G *ᵥ n i) (E8idx k) = 0 := by
  decide +kernel

/-- The Gram of the links: `0` on the diagonal, `-1` off it. -/
theorem links_gram : ∀ i j : Fin 4, pair (n i) (n j) = if i = j then 0 else -1 := by
  decide +kernel

/-- The 4 x 4 Gram matrix of the links is `1 - J`. -/
def linkGram : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => pair (n i) (n j)

theorem linkGram_eq : linkGram = 1 - Matrix.of fun _ _ => (1 : ℤ) := by
  ext i j
  simp only [linkGram, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply]
  rw [links_gram]
  by_cases h : i = j <;> simp [h]

/-- Unit lower-triangular factor of `G` over the rationals (certificate). -/
def Lq : Matrix (Fin 12) (Fin 12) ℚ := !![
  (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (-1/2 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (-2/3 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (-3/4 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (-4/5 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-5/6 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-6/7 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-7/8 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-8/9 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-9/10 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-10/11 : ℚ), (1 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (-3/4 : ℚ), (-3/5 : ℚ), (-1/2 : ℚ), (-3/7 : ℚ), (-3/8 : ℚ), (-1/3 : ℚ), (-3/10 : ℚ), (-3/11 : ℚ), (-1/4 : ℚ), (1 : ℚ)]

/-- Upper-triangular factor of `G`; its diagonal is 2, 3/2, ..., 12/11, -1/4. -/
def Uq : Matrix (Fin 12) (Fin 12) ℚ := !![
  (2 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (3/2 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ);
  (0 : ℚ), (0 : ℚ), (4/3 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/4 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/4 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (6/5 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/5 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (7/6 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (8/7 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3/7 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (9/8 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (-3/8 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (10/9 : ℚ), (-1 : ℚ), (0 : ℚ), (-1/3 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (11/10 : ℚ), (-1 : ℚ), (-3/10 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (12/11 : ℚ), (-3/11 : ℚ);
  (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ)]

theorem G_eq_LU : G.map (Int.castRingHom ℚ) = Lq * Uq := by decide +kernel

theorem Lq_lower : Lq.IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  revert hij'
  fin_cases i <;> fin_cases j <;> simp [Lq]

theorem Uq_upper : Uq.IsUpperTriangular := by
  intro i j hij
  have hij' : j < i := hij
  revert hij'
  fin_cases i <;> fin_cases j <;> simp [Uq]

/-- `det G = -3`, from the certificate `G = L * U` over the rationals
(diagonal of `L` is 1, diagonal of `U` multiplies to `-3`). -/
theorem det_G : G.det = -3 := by
  have h1 := RingHom.map_det (Int.castRingHom ℚ) G
  have h2 : (Int.castRingHom ℚ).mapMatrix G = Lq * Uq := G_eq_LU
  rw [h2, Matrix.det_mul, Matrix.det_of_isLowerTriangular Lq Lq_lower,
    Matrix.det_of_isUpperTriangular Uq_upper] at h1
  have h3 : (∏ i, Lq i i) * ∏ i, Uq i i = (-3 : ℚ) := by
    decide +kernel
  rw [h3] at h1
  have h4 : ((G.det : ℤ) : ℚ) = ((-3 : ℤ) : ℚ) := by
    rw [← eq_intCast (Int.castRingHom ℚ)]
    simpa using h1.symm.symm
  exact Int.cast_injective h4

/-- `det (1 - J) = -3` on four links. -/
theorem det_linkGram : linkGram.det = -3 := by
  rw [linkGram_eq]; decide +kernel

/-- The links add up to `w`. -/
theorem sum_links : ∀ k : Fin 12, n1 k + n2 k + n3 k + n4 k = w k := by decide +kernel

/-- The square of `w` is `-12`. -/
theorem w_square : pair w w = -12 := by decide +kernel

/-- `w` is orthogonal to the E8 simple roots. -/
theorem w_orth_E8 : ∀ k : Fin 8, (G *ᵥ w) (E8idx k) = 0 := by decide +kernel

private theorem p11 : n1 ⬝ᵥ (G *ᵥ n1) = 0 := by decide +kernel
private theorem p12 : n1 ⬝ᵥ (G *ᵥ n2) = -1 := by decide +kernel
private theorem p13 : n1 ⬝ᵥ (G *ᵥ n3) = -1 := by decide +kernel
private theorem p14 : n1 ⬝ᵥ (G *ᵥ n4) = -1 := by decide +kernel
private theorem p21 : n2 ⬝ᵥ (G *ᵥ n1) = -1 := by decide +kernel
private theorem p22 : n2 ⬝ᵥ (G *ᵥ n2) = 0 := by decide +kernel
private theorem p23 : n2 ⬝ᵥ (G *ᵥ n3) = -1 := by decide +kernel
private theorem p24 : n2 ⬝ᵥ (G *ᵥ n4) = -1 := by decide +kernel
private theorem p31 : n3 ⬝ᵥ (G *ᵥ n1) = -1 := by decide +kernel
private theorem p32 : n3 ⬝ᵥ (G *ᵥ n2) = -1 := by decide +kernel
private theorem p33 : n3 ⬝ᵥ (G *ᵥ n3) = 0 := by decide +kernel
private theorem p34 : n3 ⬝ᵥ (G *ᵥ n4) = -1 := by decide +kernel
private theorem p41 : n4 ⬝ᵥ (G *ᵥ n1) = -1 := by decide +kernel
private theorem p42 : n4 ⬝ᵥ (G *ᵥ n2) = -1 := by decide +kernel
private theorem p43 : n4 ⬝ᵥ (G *ᵥ n3) = -1 := by decide +kernel
private theorem p44 : n4 ⬝ᵥ (G *ᵥ n4) = 0 := by decide +kernel

/-- The interval formula: for integer coefficients `a_i`, `x = sum a_i n_i` has
`x . G x = -2 * (sum over pairs a_i a_j)`. -/
theorem interval_formula (a : Fin 4 → ℤ) :
    pair (∑ i, a i • n i) (∑ i, a i • n i)
      = -2 * (a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3) := by
  simp only [pair, Fin.sum_univ_four, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have h0 : n 0 = n1 := rfl
  have h1 : n 1 = n2 := rfl
  have h2 : n 2 = n3 := rfl
  have h3 : n 3 = n4 := rfl
  simp only [h0, h1, h2, h3, p11, p12, p13, p14, p21, p22, p23, p24, p31, p32, p33, p34, p41,
    p42, p43, p44]
  ring

/-- Scattering on the links: `S = J/2 - 1` over the rationals. -/
def N : Matrix (Fin 4) (Fin 4) ℚ := 1 - Matrix.of fun _ _ => (1 : ℚ)
def S : Matrix (Fin 4) (Fin 4) ℚ := (1 / 2 : ℚ) • (Matrix.of fun _ _ => (1 : ℚ)) - 1
/-- `w` in the link basis: all ones. -/
def wv : Fin 4 → ℚ := fun _ => 1
/-- The reflection in `w`: `1 - (2 / (wv . N wv)) * wv (wv^T N)`. -/
def sw : Matrix (Fin 4) (Fin 4) ℚ :=
  1 - (2 / (wv ⬝ᵥ (N *ᵥ wv))) • Matrix.vecMulVec wv (wv ᵥ* N)

theorem wv_square : wv ⬝ᵥ (N *ᵥ wv) = -12 := by
  simp [wv, N, Matrix.mulVec, dotProduct, Matrix.one_apply]
  norm_num

/-- Scattering is minus the reflection in `w`. -/
theorem S_eq_neg_sw : S = -sw := by
  simp only [sw, wv_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, wv, N, Matrix.vecMulVec, Matrix.vecMul, dotProduct,
      Matrix.one_apply] <;> norm_num

theorem S_sq : S * S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

/-- Scattering preserves the interval form. -/
theorem S_isometry : Sᵀ * N * S = N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, N, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

/-- The A3 simple roots (unit vectors at indices 8, 9, 10) are differences of consecutive
links. -/
theorem A3_as_differences :
    n2 - n1 = Pi.single 8 1 ∧ n3 - n2 = Pi.single 9 1 ∧ n4 - n3 = Pi.single 10 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> decide

/-- Permutation from Bourbaki E8 node order (`0..7`) to `FourNullLinks.E8idx` order (`[0,1,2,3,4,5,6,11]`). -/
def bourbakiToE8idx : Fin 8 ≃ Fin 8 where
  toFun := ![0, 7, 1, 2, 3, 4, 5, 6]
  invFun := ![0, 2, 3, 4, 5, 6, 7, 1]
  left_inv := by decide
  right_inv := by decide

/-- The `E8idx` submatrix of `G` matches `Physics.E8.Basic.E8` under `bourbakiToE8idx`. -/
theorem G_E8_submatrix_eq_basic :
    (Matrix.of fun i j : Fin 8 => G (E8idx i) (E8idx j)).submatrix
      bourbakiToE8idx bourbakiToE8idx = Physics.E8.Basic.E8 := by
  decide

/-- `G` restricted to `E8idx` is isomorphic as a Cartan matrix to `Physics.E8.Basic.E8`. -/
theorem G_E8_iso_basic :
    Physics.E8.Basic.Iso (Matrix.of fun i j : Fin 8 => G (E8idx i) (E8idx j))
      Physics.E8.Basic.E8 :=
  ⟨bourbakiToE8idx, G_E8_submatrix_eq_basic⟩

end Physics.SpaceTime.FourNullLinks
