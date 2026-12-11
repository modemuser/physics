import Physics.E8.Ground
import Physics.E8.Roof
import Physics.E8.Storeys
import Mathlib

/-!
# The tenth storey: E10, the diagram of ten nodes

**Records:** CRY-035, CRY-266, CRY-268
**Shows:**
- `C10_block`, `C10_closing_row`, `C10_tenth_row`: the first eight nodes are exactly E8's Cartan matrix; the closing node pairs with the first eight as `Roof.closing` does (to -1 with node 8, to nought with 1 to 7); the tenth node pairs to -1 with the closing node and to nought with the rest.
- `det_C10`: the determinant of the ten-node form is -1 (a triangular certificate: a lower triangular integer matrix with positive diagonal brings the form, with its nodes written in reverse, to upper triangular; so the sign is exact, not only the size).
- `nrm_delta`, `nrm_negVec`: `deltaV` = (2,3,4,6,5,4,3,2,1,0), the marks of the highest root and one for the closing node, has length nought and pairs to nought with the nine first nodes (E9's null direction, extended by 0); `negVec` = 2 deltaV + tenth node has length -2: negative.
- `basis_change`, `form_eq`: the whole-number change of basis (determinant -1, inverse given) with columns the eight first nodes, `deltaV` and `-(deltaV + tenth node)` brings the form to E8's block plus the block [[0,1],[1,0]].
- `level_zero_nrm`, `level_zero_null`, `det_C9`: restricting to level nought (the nine-node form of E9) the length is E8's `q8` of the E8 part: never negative, and nought only for the multiples of `deltaV`; `det C9 = 0`. A line of copies of E8, one for each whole number (the frames).
**Does not show:**
- `C10`: the diagram of ten nodes. The first eight are E8's in the model's order, node 9 is the closing (affine) node hanging on node 8 alone, node 10 hangs on the closing node. model status: textbook for the diagram (T(2,3,7)); the model's runs 692 and 693 name "rank 10 (E10, hyperbolic)" and are data, not redone.
**Rests on:** none (mathematics only)
-/

namespace Physics.Billiard.Ten

open Physics.E8.Storeys Matrix

/-! ## Put in: the diagram of ten nodes and its form -/

/-- **Put in.** The ten-node diagram's Cartan matrix. Nodes 1 to 8 (indices 0 to 7) are E8's in the
tower's (Bourbaki) order; node 9 (index 8) is the closing node, hanging on node 8; node 10 (index 9)
hangs on the closing node. Tower status: textbook (the diagram T(2,3,7)); tower runs 692, 693 (data). -/
def C10 : Cm 10 :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 2]

/-- E8's Cartan matrix written out (the first eight rows and columns of `C10`). -/
def E8lit : Cm 8 :=
  !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0;
    0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]

/-- The diagram's form on ten coefficients: `form v w = v ⬝ w` with the ten-node Cartan matrix. -/
def form (v w : Fin 10 → ℤ) : ℤ := v ⬝ᵥ (C10 *ᵥ w)

/-- The length (squared) of a vector: `form v v`. A root has length 2. -/
def nrm (v : Fin 10 → ℤ) : ℤ := form v v

/-- The level of a vector: its coefficient on the tenth node. -/
def level (v : Fin 10 → ℤ) : ℤ := v 9

/-- The frame of a vector: its coefficient on the closing node minus its level. (At level nought
it is the closing coefficient: the number of the E8 copy in E9's line.) -/
def frame (v : Fin 10 → ℤ) : ℤ := v 8 - v 9

/-- The E8 part of a vector: its first eight coefficients minus the closing coefficient times the
highest root `θ` (`xpart_apply`). -/
def xpart (v : Fin 10 → ℤ) : Fin 8 → ℤ :=
  ![v 0 - v 8 * 2, v 1 - v 8 * 3, v 2 - v 8 * 4, v 3 - v 8 * 6, v 4 - v 8 * 5, v 5 - v 8 * 4,
    v 6 - v 8 * 3, v 7 - v 8 * 2]

/-- E8's own form on eight coefficients. -/
def q8 (x : Fin 8 → ℤ) : ℤ := x ⬝ᵥ (E8lit *ᵥ x)

/-- E9's null vector extended by nought: the marks of the highest root (2, 3, 4, 6, 5, 4, 3, 2) and
one for the closing node, nought on the tenth node. -/
def deltaV : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]

/-- The tenth node's simple root. -/
def tenth : Fin 10 → ℤ := Pi.single 9 1

/-- A vector of negative length: twice `deltaV` plus the tenth node. -/
def negVec : Fin 10 → ℤ := ![4, 6, 8, 12, 10, 8, 6, 4, 2, 1]

/-- The mirror of node `i`: `E8Storeys.refl` for the ten-node form. -/
abbrev mirror (i : Fin 10) (v : Fin 10 → ℤ) : Fin 10 → ℤ := Physics.E8.Storeys.refl C10 i v

/-! ## The diagram -/

theorem C10_symm : C10ᵀ = C10 := by decide +kernel

theorem C10_diag : ∀ i, C10 i i = 2 := by decide +kernel

theorem E8lit_eq : E8 = E8lit := by decide +kernel

/-- The first eight nodes of `C10` are E8's Cartan matrix. -/
theorem C10_block : ∀ i j : Fin 8, C10 (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) j) =
    E8 i j := by
  intro i j
  rw [E8lit_eq]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The closing node pairs with the first eight as `Roof.closing` does: to -1 with node 8, nought
with nodes 1 to 7 (restated from `Storeys/Roof.closing_pairs`). -/
theorem C10_closing_row (j : Fin 8) : C10 8 (Fin.castLE (by norm_num) j) =
    Physics.E8.Roof.pair (Physics.E8.Roof.node j) Physics.E8.Roof.closing := by
  rw [Physics.E8.Roof.closing_pairs]
  fin_cases j <;> decide +kernel

/-- The tenth node hangs on the closing node alone. -/
theorem C10_tenth_row : ∀ j : Fin 10, C10 9 j = if j = 8 then -1 else if j = 9 then 2 else 0 := by
  decide +kernel

/-! ## The determinant: minus one -/

def Gr : Cm 10 :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, -1, -1, 0; 0, 0, 0, 0, 0, 0, -1, 2, 0, -1; 0, 0, 0, 0, 0, 0, -1, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 2]

def Pr : Cm 10 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0, 0, 0, 0; 1, 2, 3, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 3, 4, 0, 0, 0, 0, 0, 0; 1, 2, 3, 4, 5, 0, 0, 0, 0, 0; 1, 2, 3, 4, 5, 6, 0, 0, 0, 0;
    1, 2, 3, 4, 5, 6, 7, 0, 0, 0; 1, 2, 3, 4, 5, 6, 7, 8, 0, 0; 2, 4, 6, 8, 10, 12, 14, 7, 9, 0;
    2, 4, 6, 8, 10, 12, 14, 9, 7, 4]

def Tr : Cm 10 :=
  !![2, -1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 3, -2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 4, -3, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 5, -4, 0, 0, 0, 0, 0; 0, 0, 0, 0, 6, -5, 0, 0, 0, 0; 0, 0, 0, 0, 0, 7, -6, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 8, -7, -7, 0; 0, 0, 0, 0, 0, 0, 0, 9, -7, -8; 0, 0, 0, 0, 0, 0, 0, 0, 4, -7;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

/-- **The determinant of the ten-node form is -1.** The form with its nodes written in reverse
(same determinant) is brought to the upper triangular `Tr` by the lower triangular `Pr`, whose
diagonal is 1, 2, 3, 4, 5, 6, 7, 8, 9, 4 (product 1451520, positive); the diagonal of `Tr` has
product -1451520. -/
theorem det_C10 : C10.det = -1 := by
  have h1 : (C10.submatrix Fin.revPerm Fin.revPerm).det = C10.det :=
    Matrix.det_submatrix_equiv_self Fin.revPerm C10
  have hG : C10.submatrix Fin.revPerm Fin.revPerm = Gr := by decide +kernel
  have hPT : Pr * Gr = Tr := by decide +kernel
  have hT : ∀ i j : Fin 10, j < i → Tr i j = 0 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | decide
  have hP : ∀ i j : Fin 10, i < j → Pr i j = 0 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | decide
  have hPd : Pr.det = ∏ i, Pr i i := Matrix.det_of_lowerTriangular Pr (fun i j h => hP i j h)
  have h2 : Pr.det * Gr.det = ∏ i, Tr i i := by
    rw [← Matrix.det_mul, hPT]
    exact Matrix.det_of_upperTriangular (fun i j h => hT i j h)
  have hpc : ∏ i, Pr i i = 1451520 := by decide +kernel
  have htc : ∏ i, Tr i i = -1451520 := by decide +kernel
  rw [hPd, hpc, htc] at h2
  rw [← h1, hG]
  omega

/-! ## Lengths -/

theorem nrm_eq (v : Fin 10 → ℤ) :
    nrm v = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 +
      v 8 ^ 2 + v 9 ^ 2 - v 0 * v 2 - v 2 * v 3 - v 3 * v 1 - v 3 * v 4 - v 4 * v 5 - v 5 * v 6 -
      v 6 * v 7 - v 7 * v 8 - v 8 * v 9) := by
  simp [nrm, form, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Every length is even: 2 is the smallest positive length and -2 the smallest negative. -/
theorem nrm_even (v : Fin 10 → ℤ) : ∃ m, nrm v = 2 * m := ⟨_, nrm_eq v⟩

theorem C10_delta : C10 *ᵥ deltaV = -Pi.single 9 1 := by decide +kernel

/-- `deltaV` has length nought and pairs to nought with the first nine nodes (E9's null direction). -/
theorem nrm_delta : nrm deltaV = 0 ∧ ∀ i : Fin 10, (i : ℕ) < 9 → (C10 *ᵥ deltaV) i = 0 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [C10_delta]; decide +kernel

/-- `negVec = 2 deltaV + tenth`, of length -2: the first vector of negative length. -/
theorem nrm_negVec : negVec = (2 : ℤ) • deltaV + tenth ∧ nrm negVec = -2 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-! ## The basis change: E8 plus a plane -/

def Bm : Cm 10 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 2, -2; 0, 1, 0, 0, 0, 0, 0, 0, 3, -3; 0, 0, 1, 0, 0, 0, 0, 0, 4, -4;
    0, 0, 0, 1, 0, 0, 0, 0, 6, -6; 0, 0, 0, 0, 1, 0, 0, 0, 5, -5; 0, 0, 0, 0, 0, 1, 0, 0, 4, -4;
    0, 0, 0, 0, 0, 0, 1, 0, 3, -3; 0, 0, 0, 0, 0, 0, 0, 1, 2, -2; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

def Bi : Cm 10 :=
  !![1, 0, 0, 0, 0, 0, 0, 0, -2, 0; 0, 1, 0, 0, 0, 0, 0, 0, -3, 0; 0, 0, 1, 0, 0, 0, 0, 0, -4, 0;
    0, 0, 0, 1, 0, 0, 0, 0, -6, 0; 0, 0, 0, 0, 1, 0, 0, 0, -5, 0; 0, 0, 0, 0, 0, 1, 0, 0, -4, 0;
    0, 0, 0, 0, 0, 0, 1, 0, -3, 0; 0, 0, 0, 0, 0, 0, 0, 1, -2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

/-- E8's block plus the plane `[[0,1],[1,0]]`. -/
def Gblock : Cm 10 :=
  !![2, 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0;
    0, -1, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- **The change of basis.** The columns of `Bm` are the eight first nodes, `deltaV` and
`-(deltaV + tenth)` (two vectors of length nought that pair to one). `Bm * Bi = 1`, so the
determinant is plus or minus one (it is -1), and `Bmᵀ C10 Bm` is E8's block plus [[0,1],[1,0]]. -/
theorem basis_change : Bm * Bi = 1 ∧ Bi * Bm = 1 ∧ Bmᵀ * C10 * Bm = Gblock := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem Gblock_block : ∀ i j : Fin 8, Gblock (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) j) =
    E8 i j ∧ Gblock 8 9 = 1 ∧ Gblock 9 8 = 1 ∧ Gblock 8 8 = 0 ∧ Gblock 9 9 = 0 := by
  intro i j
  rw [E8lit_eq]
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- **The length in the new coordinates.** E8's form on the E8 part, minus twice level times frame. -/
theorem form_eq (v : Fin 10 → ℤ) : nrm v = q8 (xpart v) - 2 * level v * frame v := by
  simp [nrm, form, level, frame, q8, xpart, C10, E8lit, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  ring

theorem xpart_apply (v : Fin 10 → ℤ) (i : Fin 8) :
    xpart v i = v (Fin.castLE (by norm_num) i) - v 8 * θ i := by
  fin_cases i <;> rfl

/-- **E8's form is positive.** `60 q8 x` is a sum of eight squares with positive weights. -/
theorem q8_sos (x : Fin 8 → ℤ) :
    60 * q8 x = 30 * (2 * x 0 - x 2) ^ 2 + 30 * (2 * x 1 - x 3) ^ 2 + 10 * (3 * x 2 - 2 * x 3) ^ 2 +
      2 * (5 * x 3 - 6 * x 4) ^ 2 + 3 * (4 * x 4 - 5 * x 5) ^ 2 + 5 * (3 * x 5 - 4 * x 6) ^ 2 +
      10 * (2 * x 6 - 3 * x 7) ^ 2 + 30 * x 7 ^ 2 := by
  simp [q8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem q8_nonneg (x : Fin 8 → ℤ) : 0 ≤ q8 x := by
  have h := q8_sos x
  nlinarith [sq_nonneg (2 * x 0 - x 2), sq_nonneg (2 * x 1 - x 3), sq_nonneg (3 * x 2 - 2 * x 3),
    sq_nonneg (5 * x 3 - 6 * x 4), sq_nonneg (4 * x 4 - 5 * x 5), sq_nonneg (3 * x 5 - 4 * x 6),
    sq_nonneg (2 * x 6 - 3 * x 7), sq_nonneg (x 7)]

theorem q8_eq_zero {x : Fin 8 → ℤ} (h0 : q8 x = 0) : x = 0 := by
  have h := q8_sos x
  rw [h0] at h
  have a1 := sq_nonneg (2 * x 0 - x 2)
  have a2 := sq_nonneg (2 * x 1 - x 3)
  have a3 := sq_nonneg (3 * x 2 - 2 * x 3)
  have a4 := sq_nonneg (5 * x 3 - 6 * x 4)
  have a5 := sq_nonneg (4 * x 4 - 5 * x 5)
  have a6 := sq_nonneg (3 * x 5 - 4 * x 6)
  have a7 := sq_nonneg (2 * x 6 - 3 * x 7)
  have a8 := sq_nonneg (x 7)
  have b8 : x 7 ^ 2 = 0 := by nlinarith
  have b7 : (2 * x 6 - 3 * x 7) ^ 2 = 0 := by nlinarith
  have b6 : (3 * x 5 - 4 * x 6) ^ 2 = 0 := by nlinarith
  have b5 : (4 * x 4 - 5 * x 5) ^ 2 = 0 := by nlinarith
  have b4 : (5 * x 3 - 6 * x 4) ^ 2 = 0 := by nlinarith
  have b3 : (3 * x 2 - 2 * x 3) ^ 2 = 0 := by nlinarith
  have b2 : (2 * x 1 - x 3) ^ 2 = 0 := by nlinarith
  have b1 : (2 * x 0 - x 2) ^ 2 = 0 := by nlinarith
  have c8 := pow_eq_zero_iff (two_ne_zero) |>.1 b8
  have c7 := pow_eq_zero_iff (two_ne_zero) |>.1 b7
  have c6 := pow_eq_zero_iff (two_ne_zero) |>.1 b6
  have c5 := pow_eq_zero_iff (two_ne_zero) |>.1 b5
  have c4 := pow_eq_zero_iff (two_ne_zero) |>.1 b4
  have c3 := pow_eq_zero_iff (two_ne_zero) |>.1 b3
  have c2 := pow_eq_zero_iff (two_ne_zero) |>.1 b2
  have c1 := pow_eq_zero_iff (two_ne_zero) |>.1 b1
  funext i
  fin_cases i <;> simp <;> omega

/-- E8's form agrees with Mathlib's Cartan matrix. -/
theorem q8_eq_E8 (x : Fin 8 → ℤ) : q8 x = x ⬝ᵥ (E8 *ᵥ x) := by rw [E8lit_eq]; rfl

/-! ## E9 inside: level nought -/

/-- At level nought the length is E8's form of the E8 part: never negative. -/
theorem level_zero_nrm {v : Fin 10 → ℤ} (h : level v = 0) : nrm v = q8 (xpart v) := by
  rw [form_eq, h]; ring

theorem level_zero_nonneg {v : Fin 10 → ℤ} (h : level v = 0) : 0 ≤ nrm v := by
  rw [level_zero_nrm h]; exact q8_nonneg _

/-- At level nought the only vectors of length nought are the multiples of `deltaV`. -/
theorem level_zero_null {v : Fin 10 → ℤ} (h : level v = 0) :
    nrm v = 0 ↔ v = v 8 • deltaV := by
  constructor
  · intro h0
    have hx : xpart v = 0 := q8_eq_zero (by rw [← level_zero_nrm h]; exact h0)
    have h9 : v 9 = 0 := h
    have e0 := congrFun hx 0
    have e1 := congrFun hx 1
    have e2 := congrFun hx 2
    have e3 := congrFun hx 3
    have e4 := congrFun hx 4
    have e5 := congrFun hx 5
    have e6 := congrFun hx 6
    have e7 := congrFun hx 7
    simp [xpart] at e0 e1 e2 e3 e4 e5 e6 e7
    funext i
    fin_cases i <;> simp [deltaV] <;> omega
  · intro hv
    have h9 : v 9 = 0 := h
    rw [hv]
    simp only [nrm, form]
    simp [deltaV, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring

/-- The nine-node form: the first nine rows and columns of `C10`. -/
def C9 : Matrix (Fin 9) (Fin 9) ℤ := C10.submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num))

def delta9 : Fin 9 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1]

/-- **The nine-node form has a null direction**: `C9 *ᵥ delta9 = 0`, so `det C9 = 0` (E9: the form is
not even invertible, and `level_zero_null` says it has exactly one null direction). -/
theorem det_C9 : C9 *ᵥ delta9 = 0 ∧ C9.det = 0 := by
  have h : C9 *ᵥ delta9 = 0 := by decide +kernel
  refine ⟨h, ?_⟩
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨delta9, by decide +kernel, h⟩

/-- **Moving by `k` times `deltaV`.** The length changes by -2 k level: nothing at level nought
(E9 repeats), something at every other level. -/
theorem nrm_shift (v : Fin 10 → ℤ) (k : ℤ) : nrm (v + k • deltaV) = nrm v - 2 * k * level v := by
  simp [nrm, form, level, deltaV, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- At level nought a shift by `deltaV` keeps the length exactly. -/
theorem nrm_shift_level_zero {v : Fin 10 → ℤ} (h : level v = 0) (k : ℤ) :
    nrm (v + k • deltaV) = nrm v := by
  rw [nrm_shift, h]; ring

/-! ## Mirrors -/

/-- A mirror keeps the form. -/
theorem refl_form {k : ℕ} (M : Cm k) (hs : Mᵀ = M) (hd : ∀ i, M i i = 2) (i : Fin k)
    (v w : Fin k → ℤ) : Physics.E8.Storeys.refl M i v ⬝ᵥ (M *ᵥ Physics.E8.Storeys.refl M i w) = v ⬝ᵥ (M *ᵥ w) := by
  have hsym : ∀ x y : Fin k → ℤ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  have e1 : ∀ y : Fin k → ℤ, Pi.single i (1 : ℤ) ⬝ᵥ y = y i := by
    intro y; simp [dotProduct, Pi.single_apply]
  have e3 : (M *ᵥ Pi.single i (1 : ℤ)) i = 2 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hd]
  have e2 : ∀ x : Fin k → ℤ, x ⬝ᵥ (M *ᵥ Pi.single i (1 : ℤ)) = (M *ᵥ x) i := by
    intro x; rw [hsym, e1]
  have A : ∀ y : Fin k → ℤ, M *ᵥ Physics.E8.Storeys.refl M i y =
      M *ᵥ y - (M *ᵥ y) i • (M *ᵥ Pi.single i (1 : ℤ)) := by
    intro y
    unfold Physics.E8.Storeys.refl
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  have B : Physics.E8.Storeys.refl M i v = v - (M *ᵥ v) i • Pi.single i 1 := rfl
  rw [A, B]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, e1, e2, e3]
  ring

/-- Each of the ten mirrors keeps the form: its own length and the pairing of any two vectors. -/
theorem mirror_form (i : Fin 10) (v w : Fin 10 → ℤ) :
    form (mirror i v) (mirror i w) = form v w :=
  refl_form C10 C10_symm C10_diag i v w

/-- A mirror is its own inverse. -/
theorem refl_refl {k : ℕ} (M : Cm k) (hd : ∀ i, M i i = 2) (i : Fin k) (v : Fin k → ℤ) :
    Physics.E8.Storeys.refl M i (Physics.E8.Storeys.refl M i v) = v := by
  have e3 : (M *ᵥ Pi.single i (1 : ℤ)) i = 2 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hd]
  have h1 : (M *ᵥ Physics.E8.Storeys.refl M i v) i = -(M *ᵥ v) i := by
    simp only [Physics.E8.Storeys.refl, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, e3]
    ring
  have h2 : Physics.E8.Storeys.refl M i (Physics.E8.Storeys.refl M i v) =
      Physics.E8.Storeys.refl M i v - (M *ᵥ Physics.E8.Storeys.refl M i v) i • Pi.single i 1 := rfl
  rw [h2, h1]
  simp only [Physics.E8.Storeys.refl]
  ext j
  simp

theorem mirror_mirror (i : Fin 10) (v : Fin 10 → ℤ) : mirror i (mirror i v) = v :=
  refl_refl C10 C10_diag i v

/-- **Every root has length 2.** (The roots are the orbit of the ten simple roots under the ten
mirrors: `E8Storeys.IsRoot`.) -/
theorem root_norm {v : Fin 10 → ℤ} (h : IsRoot C10 v) : nrm v = 2 := by
  induction h with
  | simple i =>
    have : nrm (Pi.single i 1) = C10 i i := by
      simp [nrm, form, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [this]; exact C10_diag i
  | refl i _ ih =>
    unfold nrm at ih ⊢
    rw [mirror_form i _ _]
    exact ih

/-- Minus a root is a root: each real root has a mirror image. -/
theorem root_neg {v : Fin 10 → ℤ} (h : IsRoot C10 v) : IsRoot C10 (-v) :=
  IsRoot.neg C10_diag h

/-- The eight mirrors of E8 leave level and frame as they are (they move only the E8 part). -/
theorem mirror_low (i : Fin 10) (hi : (i : ℕ) < 8) (v : Fin 10 → ℤ) :
    level (mirror i v) = level v ∧ frame (mirror i v) = frame v := by
  have h8 : i ≠ 8 := by intro h; subst h; simp at hi
  have h9 : i ≠ 9 := by intro h; subst h; simp at hi
  simp [level, frame, Physics.E8.Storeys.refl, Pi.single_apply, Ne.symm h8, Ne.symm h9]

/-- Mirrors other than the tenth leave the level alone. -/
theorem mirror_eight_level (i : Fin 10) (hi : i ≠ 9) (v : Fin 10 → ℤ) :
    level (mirror i v) = level v := by
  simp [level, Physics.E8.Storeys.refl, Pi.single_apply, Ne.symm hi]

theorem row_eight (v : Fin 10 → ℤ) : (C10 *ᵥ v) 8 = 2 * v 8 - v 7 - v 9 := by
  simp [C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem row_nine (v : Fin 10 → ℤ) : (C10 *ᵥ v) 9 = 2 * v 9 - v 8 := by
  simp [C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- **The closing mirror moves the frame**: the new frame is `x 7 + level + frame` (x the E8 part);
the level stays. -/
theorem mirror_eight_frame (v : Fin 10 → ℤ) :
    frame (mirror 8 v) = xpart v 7 + level v + frame v := by
  simp [frame, level, xpart, Physics.E8.Storeys.refl, Pi.single_apply, row_eight]
  ring

/-- **The tenth mirror exchanges level and frame and leaves the E8 part.** -/
theorem mirror_nine (v : Fin 10 → ℤ) :
    level (mirror 9 v) = frame v ∧ frame (mirror 9 v) = level v ∧ xpart (mirror 9 v) = xpart v := by
  refine ⟨?_, ?_, ?_⟩
  · simp [level, frame, Physics.E8.Storeys.refl, Pi.single_apply, row_nine]
    ring
  · simp [level, frame, Physics.E8.Storeys.refl, Pi.single_apply, row_nine]
    ring
  · simp [xpart, Physics.E8.Storeys.refl, Pi.single_apply]

/-- **One mirror leaves the line.** The closing root (level nought) is taken by the tenth mirror to
a root of level 1. -/
theorem branch_witness :
    IsRoot C10 (Pi.single 8 1 + Pi.single 9 1) ∧ level (Pi.single 8 1 + Pi.single 9 1) = 1 ∧
      level (Pi.single 8 1 : Fin 10 → ℤ) = 0 ∧
      mirror 9 (Pi.single 8 1) = Pi.single 8 1 + Pi.single 9 1 := by
  have hm : mirror 9 (Pi.single 8 1) = Pi.single 8 1 + Pi.single 9 1 := by decide +kernel
  refine ⟨?_, by decide +kernel, by decide +kernel, hm⟩
  rw [← hm]
  exact IsRoot.refl 9 (IsRoot.simple 8)

end Physics.Billiard.Ten
