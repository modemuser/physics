import Mathlib
import Physics.PutIns
import Physics.Matter.RealMeeting

/-!
# Dirac's equation on the model's own pair: the Clifford algebra of `K` and `Γ_a`, the exact mass

**Records:** CRY-088, CRY-734
**Shows:**
- Notation: `U = diag(V*, V_R)`, `K = [[0, -T1ᵀ],[T1, 0]]`, `W_R = (cos m - sin m K) U` as in `RealMeeting` (`chain real meeting`); `c_a = cos(k_a/2)`, `s_a = sin(k_a/2)`.
- **Generators** (`Gh`, `Gam`): `Γ_a = diag(-S8 stage(L_a, L_a) S8, -S8 stage(R_a, R_a) S8)`, `a = x, y, z`. Real antisymmetric (`Gam_t`); `Γ_a² = -1`, `Γ_aΓ_b + Γ_bΓ_a = 0` EXACTLY on all 16 dimensions (`Gam_all`, from the quaternion relations of `L_a`, `R_a` and `S8² = 1`); `K² = -1` (`Kp_sq`).
- **The first-order generator of `U(k)`** (`tick_expand`, exact polynomial identity): `U(c, s) = U0 (c_xc_yc_z + s_x c_yc_z Γ_x + c_x s_y c_z Γ_y + c_xc_y s_z Γ_z) + Rem(c, s)`, `U0 = U(k = 0) = diag(Rev S8, Rev S8)`, `Rem` the explicit part of every term carrying at least two `s_a` (`A2gen`, `B2gen`).
- **The octet** (`Qp = diag(q, q)`, `q = (1 - Rev)/2`, the vectors `(v, -v)` on each hand, rank 8): `Q` commutes with `K` and every `Γ_a`, `U0 Q = Q`, and `K Γ_a + Γ_a K = 0` ON THE OCTET (`Qp_K_all`), NOT on the whole space (numerics: `K Γ_a + Γ_a K ≠ 0` on the other 8 dimensions, which `U0` turns by `-1`; run 1749).
- `W_on_octet`: `W_R Q = (cos m - sin m K)(Lin Q) + (cos m - sin m K)(Rem Q)`.
**Does not show:**
- The pair of hands, the swap `T1`, the angle `m` (Dirac's own free mass) are PUT IN as in `MeetingGivesMass`/`RealMeeting`.
**Rests on:** WalkDispersion1D
-/

namespace Physics.SpaceTime.DiracOnThePair

open Matrix Physics.PutIns Physics.SpaceTime.CombinedTick Physics.Matter.RightHandIsBackward
  Physics.Matter.RealMeeting

noncomputable section

/-! ### 1. The generators on one hand: `Gh X = -S8 D2(X, X) S8` -/

section Hand

macro "m4d" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Lx, Ly, Lz, Rx, Ry, Rz]))

theorem L_anti : Lx * Ly + Ly * Lx = 0 ∧ Lx * Lz + Lz * Lx = 0 ∧ Ly * Lz + Lz * Ly = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> m4d

theorem R_anti : Rx * Ry + Ry * Rx = 0 ∧ Rx * Rz + Rz * Rx = 0 ∧ Ry * Rz + Rz * Ry = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> m4d

/-- The first-order generator of the hand's tick along the axis of `X`: `-S8 D2(X, X) S8`. -/
def Gh (X : M4) : Matrix W8 W8 ℝ := -(S8 * D2 X X * S8)

theorem Gh_mul (X Y : M4) : Gh X * Gh Y = S8 * D2 (X * Y) (X * Y) * S8 := by
  unfold Gh
  rw [neg_mul_neg, ← D2_mul]
  calc S8 * D2 X X * S8 * (S8 * D2 Y Y * S8) = S8 * D2 X X * (S8 * S8) * D2 Y Y * S8 := by
        simp only [Matrix.mul_assoc]
    _ = S8 * (D2 X X * D2 Y Y) * S8 := by rw [S8_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem D2_add (X Y : M4) : D2 (X + Y) (X + Y) = D2 X X + D2 Y Y := by
  simp [D2, Matrix.fromBlocks_add]

theorem D2_zero : D2 (0 : M4) (0 : M4) = 0 := by
  simp [D2]

theorem Gh_anti (X Y : M4) (h : X * Y + Y * X = 0) : Gh X * Gh Y + Gh Y * Gh X = 0 := by
  rw [Gh_mul, Gh_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← D2_add, h, D2_zero]
  simp

theorem D2_neg_one : D2 (-1 : M4) (-1 : M4) = -1 := by
  unfold D2; rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]; simp

theorem Gh_sq (X : M4) (hX : X * X = -1) : Gh X * Gh X = -1 := by
  rw [Gh_mul, hX, D2_neg_one]
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, S8_sq]


/-! ### 2. The spin-1/2 octet: `q` projects each hand on `{(v, -v)}` -/

theorem J8_blocks : J8 = Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 4) => (1 : ℝ))
    (Matrix.of fun (_ _ : Fin 4) => (1 : ℝ)) (Matrix.of fun (_ _ : Fin 4) => (1 : ℝ))
    (Matrix.of fun (_ _ : Fin 4) => (1 : ℝ)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J8]

theorem J8_Rev : J8 * Rev = J8 := by
  rw [J8_blocks]; simp [Rev, Matrix.fromBlocks_multiply]

theorem Rev_J8 : Rev * J8 = J8 := by
  rw [J8_blocks]; simp [Rev, Matrix.fromBlocks_multiply]

/-- The projector on the octet: on each hand, `(1 - Rev)/2` (the vectors `(v, -v)`). -/
def q : Matrix W8 W8 ℝ := (1 / 2 : ℝ) • (1 - Rev)

theorem S8_q : S8 * q = -q := by
  have h : S8 * (1 - Rev) = -(1 - Rev) := by
    unfold S8
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, J8_Rev, Matrix.one_mul]
    simp
  unfold q
  rw [Matrix.mul_smul, h, smul_neg]

theorem q_S8 : q * S8 = -q := by
  have h : (1 - Rev) * S8 = -(1 - Rev) := by
    unfold S8
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Rev_J8]
    simp
  unfold q
  rw [Matrix.smul_mul, h, smul_neg]

theorem Rev_D2 (X : M4) : Rev * D2 X X = D2 X X * Rev := by
  simp [Rev, D2, Matrix.fromBlocks_multiply]

theorem D2_q (X : M4) : D2 X X * q = q * D2 X X := by
  unfold q
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Rev_D2]

theorem Gh_q (X : M4) : Gh X * q = -(D2 X X * q) := by
  unfold Gh
  calc -(S8 * D2 X X * S8) * q = -(S8 * D2 X X * (S8 * q)) := by
        rw [Matrix.neg_mul, Matrix.mul_assoc _ S8 q]
    _ = S8 * (D2 X X * q) := by rw [S8_q]; simp [Matrix.mul_assoc]
    _ = S8 * (q * D2 X X) := by rw [D2_q]
    _ = -(D2 X X * q) := by rw [← Matrix.mul_assoc, S8_q, D2_q]; simp

theorem q_Gh (X : M4) : q * Gh X = -(D2 X X * q) := by
  unfold Gh
  calc q * -(S8 * D2 X X * S8) = -(q * S8 * D2 X X * S8) := by
        rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
    _ = q * D2 X X * S8 := by rw [q_S8]; simp
    _ = D2 X X * q * S8 := by rw [D2_q]
    _ = -(D2 X X * q) := by rw [Matrix.mul_assoc, q_S8]; simp

theorem Gh_q_comm (X : M4) : Gh X * q = q * Gh X := by rw [Gh_q, q_Gh]

theorem T2_q : T2 * q = q * T2 := by
  unfold q T2
  exact D2_q Mm

theorem T2t_q : T2ᵀ * q = q * T2ᵀ := by
  rw [T2_T]; exact D2_q Mmᵀ

theorem T1_t : T1ᵀ = -(T2ᵀ * S8) := by
  rw [T1, Matrix.transpose_neg, Matrix.transpose_mul, S8_symm]

theorem q_T1 : q * T1 = q * T2 := by
  rw [T1, Matrix.mul_neg, ← Matrix.mul_assoc, q_S8]; simp

theorem T1_q : T1 * q = q * T2 := by
  rw [T1, Matrix.neg_mul, Matrix.mul_assoc, T2_q, ← Matrix.mul_assoc, S8_q]; simp

theorem q_T1t : q * T1ᵀ = T2ᵀ * q := by
  calc q * T1ᵀ = -((q * T2ᵀ) * S8) := by rw [T1_t, Matrix.mul_neg, Matrix.mul_assoc]
    _ = -((T2ᵀ * q) * S8) := by rw [T2t_q]
    _ = T2ᵀ * q := by rw [Matrix.mul_assoc, q_S8]; simp

theorem T1t_q : T1ᵀ * q = T2ᵀ * q := by
  calc T1ᵀ * q = -(T2ᵀ * (S8 * q)) := by rw [T1_t, Matrix.neg_mul, Matrix.mul_assoc]
    _ = T2ᵀ * q := by rw [S8_q]; simp

theorem T1_comm_q : q * T1 = T1 * q := by rw [q_T1, T1_q]
theorem T1t_comm_q : q * T1ᵀ = T1ᵀ * q := by rw [q_T1t, T1t_q]

/-- Opposite turning: `Mm X = -(Y Mm)` gives `Mmᵀ Y = -(X Mmᵀ)`. -/
theorem Mm_swap (X Y : M4) (h : Mm * X = -(Y * Mm)) : Mmᵀ * Y = -(X * Mmᵀ) := by
  obtain ⟨o1, o2⟩ := Mm_orth
  calc Mmᵀ * Y = Mmᵀ * Y * (Mm * Mmᵀ) := by rw [o1, Matrix.mul_one]
    _ = Mmᵀ * (Y * Mm) * Mmᵀ := by simp only [Matrix.mul_assoc]
    _ = -(Mmᵀ * (Mm * X) * Mmᵀ) := by rw [show Y * Mm = -(Mm * X) by rw [h]; simp]; simp
    _ = -(X * Mmᵀ) := by rw [← Matrix.mul_assoc, o2, Matrix.one_mul]

theorem Mm_of_conj (X Y : M4) (hL : Mm * X * Mmᵀ = -Y) : Mm * X = -(Y * Mm) := by
  obtain ⟨o1, o2⟩ := Mm_orth
  calc Mm * X = Mm * X * (Mmᵀ * Mm) := by rw [o2, Matrix.mul_one]
    _ = (Mm * X * Mmᵀ) * Mm := by simp only [Matrix.mul_assoc]
    _ = -(Y * Mm) := by rw [hL]; simp

/-- `q (T1 X' + Y' T1) = 0` when `Mm X = -(Y Mm)` (`X'`, `Y'` the generators of the two hands). -/
theorem K_anti_lower (X Y : M4) (h : Mm * X = -(Y * Mm)) :
    q * (T1 * Gh X + Gh Y * T1) = 0 := by
  have a1 : q * (T1 * Gh X) = -(D2 (Mm * X) (Mm * X) * q) := by
    calc q * (T1 * Gh X) = (q * T1) * Gh X := (Matrix.mul_assoc _ _ _).symm
      _ = (T2 * q) * Gh X := by rw [q_T1, T2_q]
      _ = T2 * (q * Gh X) := Matrix.mul_assoc _ _ _
      _ = -(T2 * D2 X X * q) := by rw [q_Gh, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -(D2 (Mm * X) (Mm * X) * q) := by rw [T2, D2_mul]
  have a2 : q * (Gh Y * T1) = -(D2 (Y * Mm) (Y * Mm) * q) := by
    calc q * (Gh Y * T1) = (q * Gh Y) * T1 := (Matrix.mul_assoc _ _ _).symm
      _ = -(D2 Y Y * (q * T1)) := by rw [q_Gh, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(D2 Y Y * (T2 * q)) := by rw [q_T1, T2_q]
      _ = -(D2 (Y * Mm) (Y * Mm) * q) := by rw [← Matrix.mul_assoc, T2, D2_mul]
  rw [Matrix.mul_add, a1, a2, h, ← neg_add, ← Matrix.add_mul, ← D2_add]
  simp [D2_zero]

/-- `q (T1ᵀ Y' + X' T1ᵀ) = 0` when `Mmᵀ Y = -(X Mmᵀ)`. -/
theorem K_anti_upper (X Y : M4) (h : Mmᵀ * Y = -(X * Mmᵀ)) :
    q * (T1ᵀ * Gh Y + Gh X * T1ᵀ) = 0 := by
  have a1 : q * (T1ᵀ * Gh Y) = -(D2 (Mmᵀ * Y) (Mmᵀ * Y) * q) := by
    calc q * (T1ᵀ * Gh Y) = (q * T1ᵀ) * Gh Y := (Matrix.mul_assoc _ _ _).symm
      _ = T2ᵀ * (q * Gh Y) := by rw [q_T1t, Matrix.mul_assoc]
      _ = -(T2ᵀ * D2 Y Y * q) := by rw [q_Gh, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = -(D2 (Mmᵀ * Y) (Mmᵀ * Y) * q) := by rw [T2_T, D2_mul]
  have a2 : q * (Gh X * T1ᵀ) = -(D2 (X * Mmᵀ) (X * Mmᵀ) * q) := by
    calc q * (Gh X * T1ᵀ) = (q * Gh X) * T1ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = -(D2 X X * (q * T1ᵀ)) := by rw [q_Gh, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(D2 X X * (T2ᵀ * q)) := by rw [q_T1t]
      _ = -(D2 (X * Mmᵀ) (X * Mmᵀ) * q) := by rw [← Matrix.mul_assoc, T2_T, D2_mul]
  rw [Matrix.mul_add, a1, a2, h, ← neg_add, ← Matrix.add_mul, ← D2_add]
  simp [D2_zero]

end Hand

/-! ### 3. The pair: `K`, `Γ_a`, `Q`, `U0` on the sixteen places -/

section Pair

abbrev P16 := W8 ⊕ W8

/-- The pair generator along the axis of `(X, Y)` (left hand `X`, right hand `Y`). -/
def Gam (X Y : M4) : Matrix P16 P16 ℝ := pairU (Gh X) (Gh Y)
/-- The meeting generator `K = [[0, -T1ᵀ],[T1, 0]]`. -/
def Kp : Matrix P16 P16 ℝ := pairK T1
/-- The projector on the octet (spin-1/2 states): `diag(q, q)`. -/
def Qp : Matrix P16 P16 ℝ := pairU q q
/-- `U0 = U(k = 0) = diag(Rev S8, Rev S8)`. -/
def U0 : Matrix P16 P16 ℝ := pairU (Rev * S8) (Rev * S8)

theorem pairU_mul (A B A' B' : Matrix W8 W8 ℝ) :
    pairU A B * pairU A' B' = pairU (A * A') (B * B') := by
  simp [pairU, Matrix.fromBlocks_multiply]

theorem pairU_add (A B A' B' : Matrix W8 W8 ℝ) :
    pairU A B + pairU A' B' = pairU (A + A') (B + B') := by
  simp [pairU, Matrix.fromBlocks_add]

theorem pairU_zero : pairU (0 : Matrix W8 W8 ℝ) 0 = 0 := by simp [pairU]
theorem pairU_one : pairU (1 : Matrix W8 W8 ℝ) 1 = 1 := by simp [pairU]
theorem pairU_neg (A B : Matrix W8 W8 ℝ) : -pairU A B = pairU (-A) (-B) := by
  simp [pairU, Matrix.fromBlocks_neg]
theorem pairU_smul (c : ℝ) (A B : Matrix W8 W8 ℝ) : c • pairU A B = pairU (c • A) (c • B) := by
  simp [pairU, Matrix.fromBlocks_smul]

/-- `K² = -1` (exact, whole space). -/
theorem Kp_sq : Kp * Kp = -1 := by
  obtain ⟨t1, t2⟩ := T1_orth
  exact pairK_sq T1 t2 t1

/-- Clifford relations of the pair generators, exact on the whole 16-dimensional space:
`Γ_a Γ_b + Γ_b Γ_a = -2 δ_ab`. -/
theorem Gam_clifford (X Y X' Y' : M4) (c : ℝ)
    (h1 : Gh X * Gh X' + Gh X' * Gh X = c • 1) (h2 : Gh Y * Gh Y' + Gh Y' * Gh Y = c • 1) :
    Gam X Y * Gam X' Y' + Gam X' Y' * Gam X Y = c • 1 := by
  unfold Gam
  rw [pairU_mul, pairU_mul, pairU_add, h1, h2, ← pairU_smul, pairU_one]

/-- The three axes, as a function of `Fin 3`. -/
def Gx : Matrix P16 P16 ℝ := Gam Lx Rx
def Gy : Matrix P16 P16 ℝ := Gam Ly Ry
def Gz : Matrix P16 P16 ℝ := Gam Lz Rz

theorem Gh_L_clifford :
    Gh Lx * Gh Lx = -1 ∧ Gh Ly * Gh Ly = -1 ∧ Gh Lz * Gh Lz = -1 ∧
    Gh Lx * Gh Ly + Gh Ly * Gh Lx = 0 ∧ Gh Lx * Gh Lz + Gh Lz * Gh Lx = 0 ∧
    Gh Ly * Gh Lz + Gh Lz * Gh Ly = 0 :=
  ⟨Gh_sq _ L_sq.1, Gh_sq _ L_sq.2.1, Gh_sq _ L_sq.2.2, Gh_anti _ _ L_anti.1,
    Gh_anti _ _ L_anti.2.1, Gh_anti _ _ L_anti.2.2⟩

theorem Gh_R_clifford :
    Gh Rx * Gh Rx = -1 ∧ Gh Ry * Gh Ry = -1 ∧ Gh Rz * Gh Rz = -1 ∧
    Gh Rx * Gh Ry + Gh Ry * Gh Rx = 0 ∧ Gh Rx * Gh Rz + Gh Rz * Gh Rx = 0 ∧
    Gh Ry * Gh Rz + Gh Rz * Gh Ry = 0 :=
  ⟨Gh_sq _ R_sq.1, Gh_sq _ R_sq.2.1, Gh_sq _ R_sq.2.2, Gh_anti _ _ R_anti.1,
    Gh_anti _ _ R_anti.2.1, Gh_anti _ _ R_anti.2.2⟩

/-- **Whole-space Clifford relations of the three generators**: `Γ_a² = -1`, `Γ_a Γ_b = -Γ_b Γ_a`. -/
theorem Gam_all :
    Gx * Gx = -1 ∧ Gy * Gy = -1 ∧ Gz * Gz = -1 ∧
    Gx * Gy + Gy * Gx = 0 ∧ Gx * Gz + Gz * Gx = 0 ∧ Gy * Gz + Gz * Gy = 0 := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := Gh_L_clifford
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := Gh_R_clifford
  have sq : ∀ X Y : M4, Gh X * Gh X = -1 → Gh Y * Gh Y = -1 → Gam X Y * Gam X Y = -1 := by
    intro X Y hx hy
    unfold Gam
    rw [pairU_mul, hx, hy, ← pairU_neg, pairU_one]
  have ac : ∀ X Y X' Y' : M4, Gh X * Gh X' + Gh X' * Gh X = 0 → Gh Y * Gh Y' + Gh Y' * Gh Y = 0 →
      Gam X Y * Gam X' Y' + Gam X' Y' * Gam X Y = 0 := by
    intro X Y X' Y' h1 h2
    have := Gam_clifford X Y X' Y' 0 (by rw [h1]; simp) (by rw [h2]; simp)
    simpa using this
  exact ⟨sq _ _ l1 r1, sq _ _ l2 r2, sq _ _ l3 r3, ac _ _ _ _ l4 r4, ac _ _ _ _ l5 r5,
    ac _ _ _ _ l6 r6⟩

theorem Qp_comm_K : Qp * Kp = Kp * Qp := by
  simp [Qp, Kp, pairU, pairK, Matrix.fromBlocks_multiply, T1_comm_q, T1t_comm_q]

theorem Qp_comm_Gam (X Y : M4) : Qp * Gam X Y = Gam X Y * Qp := by
  unfold Qp Gam
  rw [pairU_mul, pairU_mul, ← Gh_q_comm, ← Gh_q_comm]

theorem Qp_K_Gam (X Y : M4) (h : Mm * X = -(Y * Mm)) :
    Qp * (Kp * Gam X Y + Gam X Y * Kp) = 0 := by
  have hl := K_anti_lower X Y h
  have hu := K_anti_upper X Y (Mm_swap X Y h)
  have e : Kp * Gam X Y + Gam X Y * Kp =
      Matrix.fromBlocks 0 (-(T1ᵀ * Gh Y + Gh X * T1ᵀ)) (T1 * Gh X + Gh Y * T1) 0 := by
    simp [Kp, Gam, pairK, pairU, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    abel
  have hu' : q * (-(Gh X * T1ᵀ) + -(T1ᵀ * Gh Y)) = 0 := by
    rw [← neg_add, add_comm, Matrix.mul_neg, hu, neg_zero]
  rw [e]
  simp [Qp, pairU, Matrix.fromBlocks_multiply, hl, hu']

theorem U0_Qp : U0 * Qp = Qp := by
  have h : Rev * S8 * q = q := by
    rw [Matrix.mul_assoc, S8_q, Matrix.mul_neg]
    have : Rev * q = -q := by
      unfold q
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Rev_sq, ← smul_neg, neg_sub]
    rw [this, neg_neg]
  unfold U0 Qp
  rw [pairU_mul, h]

end Pair

/-! ### 4. The tick to first order: `U(k) = U0 (c + Σ s_a Γ_a) + O(s²)` exactly -/

section Expand

/-- `A = F_z F_y F_x` for a triple of turns `(X, Y, Z)` (`Lx Ly Lz` or `Rx Ry Rz`). -/
def Agen (X Y Z : M4) (cx sx cy sy cz sz : ℝ) : M4 :=
  (cz • (1 : M4) - sz • Z) * (cy • (1 : M4) - sy • Y) * (cx • (1 : M4) - sx • X)
/-- `B = F_x F_y F_z`. -/
def Bgen (X Y Z : M4) (cx sx cy sy cz sz : ℝ) : M4 :=
  (cx • (1 : M4) - sx • X) * (cy • (1 : M4) - sy • Y) * (cz • (1 : M4) - sz • Z)

/-- The part of `A`, `B` linear in the `s_a` (the common first-order part). -/
def lin3 (X Y Z : M4) (cx sx cy sy cz sz : ℝ) : M4 :=
  (cx * cy * cz) • (1 : M4) - (sx * cy * cz) • X - (cx * sy * cz) • Y - (cx * cy * sz) • Z

/-- The parts of `A` and `B` with at least two factors `s_a`. -/
def A2gen (X Y Z : M4) (cx sx cy sy cz sz : ℝ) : M4 :=
  (sz * sy * cx) • (Z * Y) + (sz * sx * cy) • (Z * X) + (sy * sx * cz) • (Y * X) -
    (sz * sy * sx) • (Z * Y * X)
def B2gen (X Y Z : M4) (cx sx cy sy cz sz : ℝ) : M4 :=
  (sx * sy * cz) • (X * Y) + (sx * sz * cy) • (X * Z) + (sy * sz * cx) • (Y * Z) -
    (sx * sy * sz) • (X * Y * Z)

theorem Agen_expand (X Y Z : M4) (cx sx cy sy cz sz : ℝ) :
    Agen X Y Z cx sx cy sy cz sz = lin3 X Y Z cx sx cy sy cz sz + A2gen X Y Z cx sx cy sy cz sz := by
  unfold Agen lin3 A2gen
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    smul_smul]
  module

theorem Bgen_expand (X Y Z : M4) (cx sx cy sy cz sz : ℝ) :
    Bgen X Y Z cx sx cy sy cz sz = lin3 X Y Z cx sx cy sy cz sz + B2gen X Y Z cx sx cy sy cz sz := by
  unfold Bgen lin3 B2gen
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    smul_smul]
  module

theorem D2_smul (c : ℝ) (X : M4) : D2 (c • X) (c • X) = c • D2 X X := by
  simp [D2, Matrix.fromBlocks_smul]
theorem D2_sub (X Y : M4) : D2 (X - Y) (X - Y) = D2 X X - D2 Y Y := by
  unfold D2; ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
theorem D2_one : D2 (1 : M4) (1 : M4) = 1 := by
  simp [D2]

/-- Conjugating the linear part by `S8` gives the generators:
`S8 D2(lin) S8 = ccc + s_x c_y c_z Γ_x + c_x s_y c_z Γ_y + c_x c_y s_z Γ_z`. -/
theorem S8_lin (X Y Z : M4) (cx sx cy sy cz sz : ℝ) :
    S8 * D2 (lin3 X Y Z cx sx cy sy cz sz) (lin3 X Y Z cx sx cy sy cz sz) * S8 =
      (cx * cy * cz) • (1 : Matrix W8 W8 ℝ) + (sx * cy * cz) • Gh X + (cx * sy * cz) • Gh Y +
        (cx * cy * sz) • Gh Z := by
  have h : ∀ X : M4, S8 * D2 X X * S8 = -Gh X := fun X => by unfold Gh; rw [neg_neg]
  unfold lin3
  simp only [D2_sub, D2_smul, D2_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, h, S8_sq]
  module

/-- The two-hand tick `U(c, s) = diag(V*, V_R)`. -/
def Utick (cx sx cy sy cz sz : ℝ) : Matrix P16 P16 ℝ :=
  pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz)

/-- The part of the tick with at least two factors `s_a` (explicit, `Rev D2(A2, B2) S8` per hand). -/
def Rem (cx sx cy sy cz sz : ℝ) : Matrix P16 P16 ℝ :=
  pairU (Rev * D2 (A2gen Lx Ly Lz cx sx cy sy cz sz) (B2gen Lx Ly Lz cx sx cy sy cz sz) * S8)
    (Rev * D2 (A2gen Rx Ry Rz cx sx cy sy cz sz) (B2gen Rx Ry Rz cx sx cy sy cz sz) * S8)

/-- The linear part: `ccc + s_x c_y c_z Γ_x + c_x s_y c_z Γ_y + c_x c_y s_z Γ_z`. -/
def Lin (cx sx cy sy cz sz : ℝ) : Matrix P16 P16 ℝ :=
  (cx * cy * cz) • (1 : Matrix P16 P16 ℝ) + (sx * cy * cz) • Gx + (cx * sy * cz) • Gy +
    (cx * cy * sz) • Gz

private theorem hand_expand (X Y Z : M4) (cx sx cy sy cz sz : ℝ) :
    Rev * D2 (Agen X Y Z cx sx cy sy cz sz) (Bgen X Y Z cx sx cy sy cz sz) * S8 =
      (Rev * S8) * ((cx * cy * cz) • (1 : Matrix W8 W8 ℝ) + (sx * cy * cz) • Gh X +
        (cx * sy * cz) • Gh Y + (cx * cy * sz) • Gh Z) +
      Rev * D2 (A2gen X Y Z cx sx cy sy cz sz) (B2gen X Y Z cx sx cy sy cz sz) * S8 := by
  have hh : ∀ M : Matrix W8 W8 ℝ, Rev * M * S8 = (Rev * S8) * (S8 * M * S8) := by
    intro M
    calc Rev * M * S8 = Rev * (S8 * S8) * M * S8 := by rw [S8_sq, Matrix.mul_one]
      _ = (Rev * S8) * (S8 * M * S8) := by simp only [Matrix.mul_assoc]
  have hD : D2 (Agen X Y Z cx sx cy sy cz sz) (Bgen X Y Z cx sx cy sy cz sz) =
      D2 (lin3 X Y Z cx sx cy sy cz sz) (lin3 X Y Z cx sx cy sy cz sz) +
      D2 (A2gen X Y Z cx sx cy sy cz sz) (B2gen X Y Z cx sx cy sy cz sz) := by
    rw [Agen_expand, Bgen_expand]
    simp [D2, Matrix.fromBlocks_add]
  rw [hD, Matrix.mul_add, Matrix.add_mul, hh, S8_lin]

/-- **The tick to first order, exactly.** `U(c, s) = U0 (ccc + Σ s_a c c Γ_a) + Rem(c, s)` where
`Rem` is an explicit sum of terms each carrying at least two of the `s_a`. -/
theorem tick_expand (cx sx cy sy cz sz : ℝ) :
    Utick cx sx cy sy cz sz = U0 * Lin cx sx cy sy cz sz + Rem cx sx cy sy cz sz := by
  have hL : Vs cx sx cy sy cz sz = Rev * D2 (Agen Lx Ly Lz cx sx cy sy cz sz)
      (Bgen Lx Ly Lz cx sx cy sy cz sz) * S8 := rfl
  have hR : VsR cx sx cy sy cz sz = Rev * D2 (Agen Rx Ry Rz cx sx cy sy cz sz)
      (Bgen Rx Ry Rz cx sx cy sy cz sz) * S8 := rfl
  have hLin : Lin cx sx cy sy cz sz =
      pairU ((cx * cy * cz) • (1 : Matrix W8 W8 ℝ) + (sx * cy * cz) • Gh Lx +
        (cx * sy * cz) • Gh Ly + (cx * cy * sz) • Gh Lz)
      ((cx * cy * cz) • (1 : Matrix W8 W8 ℝ) + (sx * cy * cz) • Gh Rx +
        (cx * sy * cz) • Gh Ry + (cx * cy * sz) • Gh Rz) := by
    unfold Lin Gx Gy Gz Gam
    rw [← pairU_one]
    simp only [pairU_smul, pairU_add]
  unfold Utick
  rw [hL, hR, hand_expand, hand_expand, hLin, U0, pairU_mul, Rem, ← pairU_add]

theorem Rem_axis_x (cx sx : ℝ) : Rem cx sx 1 0 1 0 = 0 := by
  simp [Rem, A2gen, B2gen, D2_zero, pairU_zero]
theorem Rem_axis_y (cy sy : ℝ) : Rem 1 0 cy sy 1 0 = 0 := by
  simp [Rem, A2gen, B2gen, D2_zero, pairU_zero]
theorem Rem_axis_z (cz sz : ℝ) : Rem 1 0 1 0 cz sz = 0 := by
  simp [Rem, A2gen, B2gen, D2_zero, pairU_zero]

/-- **Exact along a cube axis**: `U(c, s)` along `x` is `U0 (c + s Γ_x)` with no remainder (likewise
`y`, `z`). With `c = cos(k/2)`, `s = sin(k/2)` this is `U0` times the rotation by `k/2` in the
`Γ_x` plane (`Γ_x² = -1`). -/
theorem axis_exact (c s : ℝ) :
    Utick c s 1 0 1 0 = U0 * (c • (1 : Matrix P16 P16 ℝ) + s • Gx) ∧
    Utick 1 0 c s 1 0 = U0 * (c • (1 : Matrix P16 P16 ℝ) + s • Gy) ∧
    Utick 1 0 1 0 c s = U0 * (c • (1 : Matrix P16 P16 ℝ) + s • Gz) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tick_expand, Rem_axis_x]; simp [Lin]
  · rw [tick_expand, Rem_axis_y]; simp [Lin]
  · rw [tick_expand, Rem_axis_z]; simp [Lin]

theorem Gx_Qp : Gx * Qp = Qp * Gx := (Qp_comm_Gam _ _).symm
theorem Gy_Qp : Gy * Qp = Qp * Gy := (Qp_comm_Gam _ _).symm
theorem Gz_Qp : Gz * Qp = Qp * Gz := (Qp_comm_Gam _ _).symm

theorem Lin_Qp (cx sx cy sy cz sz : ℝ) :
    Lin cx sx cy sy cz sz * Qp = Qp * Lin cx sx cy sy cz sz := by
  unfold Lin
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Gx_Qp, Gy_Qp, Gz_Qp]

/-- **The real tick on the octet.** With `W_R = (cos m - sin m K) U`:
`W_R Q = (cos m - sin m K)(Lin Q) + (cos m - sin m K)(Rem Q)`: on the spin-1/2 octet the tick is
the `K`-rotation times `ccc + Σ s_a c c Γ_a`, up to the explicit part with two or more `s_a`. -/
theorem W_on_octet (m cx sx cy sy cz sz : ℝ) :
    Wt (Real.cos m) (Real.sin m) Kp (Utick cx sx cy sy cz sz) * Qp =
      (Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • Kp) * (Lin cx sx cy sy cz sz * Qp) +
      (Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • Kp) * (Rem cx sx cy sy cz sz * Qp) := by
  have h : Utick cx sx cy sy cz sz * Qp = Lin cx sx cy sy cz sz * Qp + Rem cx sx cy sy cz sz * Qp := by
    rw [tick_expand, Matrix.add_mul, Matrix.mul_assoc, Lin_Qp, ← Matrix.mul_assoc, U0_Qp]
  unfold Wt
  rw [Matrix.mul_assoc, h, Matrix.mul_add]

/-! ### 5. The generator and its square: `H² = m² + |k|²/4` on the octet -/

/-- The generator `G = -m K + Σ (k_a/2) Γ_a` of the first-order tick. -/
def Gen (m g1 g2 g3 : ℝ) : Matrix P16 P16 ℝ :=
  (-m) • Kp + g1 • Gx + g2 • Gy + g3 • Gz

theorem Qp_K_all :
    Qp * (Kp * Gx + Gx * Kp) = 0 ∧ Qp * (Kp * Gy + Gy * Kp) = 0 ∧
    Qp * (Kp * Gz + Gz * Kp) = 0 :=
  ⟨Qp_K_Gam _ _ (Mm_of_conj _ _ Mm_L.1), Qp_K_Gam _ _ (Mm_of_conj _ _ Mm_L.2.1),
    Qp_K_Gam _ _ (Mm_of_conj _ _ Mm_L.2.2)⟩

/-- **The Dirac mass shell of the generator, exact on the octet**:
`Q (-mK + Σ g_a Γ_a)² = -(m² + Σ g_a²) Q`. -/
theorem Gen_sq (m g1 g2 g3 : ℝ) :
    Qp * (Gen m g1 g2 g3 * Gen m g1 g2 g3) = (-(m * m + g1 * g1 + g2 * g2 + g3 * g3)) • Qp := by
  obtain ⟨x, y, z, xy, xz, yz⟩ := Gam_all
  obtain ⟨kx, ky, kz⟩ := Qp_K_all
  have e : Gen m g1 g2 g3 * Gen m g1 g2 g3 =
      (m * m) • (Kp * Kp) + (g1 * g1) • (Gx * Gx) + (g2 * g2) • (Gy * Gy) + (g3 * g3) • (Gz * Gz) +
      (g1 * g2) • (Gx * Gy + Gy * Gx) + (g1 * g3) • (Gx * Gz + Gz * Gx) +
      (g2 * g3) • (Gy * Gz + Gz * Gy) + (-(m * g1)) • (Kp * Gx + Gx * Kp) +
      (-(m * g2)) • (Kp * Gy + Gy * Kp) + (-(m * g3)) • (Kp * Gz + Gz * Kp) := by
    unfold Gen
    simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add]
    module
  rw [e, Kp_sq, x, y, z, xy, xz, yz]
  simp only [Matrix.mul_add, Matrix.mul_smul, smul_zero, add_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, kx, ky, kz]
  module

end Expand

/-! ### 6. Dirac's algebra `Cl(1,3)` over `ℂ` from the real `Cl(0,4)` of `K, Γ_a` on the octet -/

section Cl13

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `γ⁰ = i K`, `γ^a = -K Γ_a`. -/
def gam4 (K : R) (G : Fin 3 → R) : Fin 4 → R :=
  Fin.cons (Complex.I • K) (fun i => -(K * G i))

/-- The metric `η = diag(1, -1, -1, -1)`. -/
def eta (μ ν : Fin 4) : ℂ := if μ = ν then (if μ = 0 then 1 else -1) else 0

theorem cl13 (K : R) (G : Fin 3 → R) (Q : R) (hK : K * K = -1) (hGsq : ∀ i, G i * G i = -1)
    (hGac : ∀ i j, i ≠ j → G i * G j + G j * G i = 0) (hQ : ∀ i, Q * (K * G i + G i * K) = 0) :
    ∀ μ ν : Fin 4, Q * (gam4 K G μ * gam4 K G ν + gam4 K G ν * gam4 K G μ) = (2 * eta μ ν) • Q := by
  have hI : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  have hQKGK : ∀ i, Q * (K * G i * K) = Q * G i := by
    intro i
    have h1 : Q * (K * G i) = -(Q * (G i * K)) := by
      have := hQ i
      rw [mul_add] at this
      exact eq_neg_of_add_eq_zero_left this
    calc Q * (K * G i * K) = (Q * (K * G i)) * K := by simp only [mul_assoc]
      _ = -(Q * (G i * (K * K))) := by rw [h1]; simp only [neg_mul, mul_assoc]
      _ = Q * G i := by rw [hK]; simp
  have h00 : Q * (gam4 K G 0 * gam4 K G 0 + gam4 K G 0 * gam4 K G 0) = (2 * eta 0 0) • Q := by
    have g : gam4 K G 0 * gam4 K G 0 = 1 := by
      simp only [gam4, Fin.cons_zero, smul_mul_assoc, mul_smul_comm, hK, smul_smul, hI]
      simp
    rw [g, mul_add, mul_one]
    simp [eta, two_smul]
  have h0i : ∀ i : Fin 3, Q * (gam4 K G 0 * gam4 K G i.succ + gam4 K G i.succ * gam4 K G 0) = 0 := by
    intro i
    simp only [gam4, Fin.cons_zero, Fin.cons_succ]
    have : Complex.I • K * -(K * G i) + -(K * G i) * Complex.I • K =
        Complex.I • G i - Complex.I • (K * G i * K) := by
      simp only [smul_mul_assoc, mul_neg, neg_mul, mul_smul_comm]
      rw [← mul_assoc K K, hK]
      simp only [neg_mul, one_mul, smul_neg, neg_neg, mul_assoc]
      abel
    rw [this, mul_sub, mul_smul_comm, mul_smul_comm, hQKGK, sub_self]
  have hij : ∀ i j : Fin 3, Q * (gam4 K G i.succ * gam4 K G j.succ + gam4 K G j.succ * gam4 K G i.succ) =
      (2 * eta i.succ j.succ) • Q := by
    intro i j
    have e : ∀ a b : Fin 3, Q * (K * G a * (K * G b)) = Q * (G a * G b) := by
      intro a b
      calc Q * (K * G a * (K * G b)) = (Q * (K * G a * K)) * G b := by simp only [mul_assoc]
        _ = Q * (G a * G b) := by rw [hQKGK, mul_assoc]
    simp only [gam4, Fin.cons_succ, neg_mul_neg, mul_add, e]
    rw [← mul_add]
    by_cases h : i = j
    · subst h
      simp only [hGsq, eta, Fin.succ_inj, ite_true, Fin.succ_ne_zero, ite_false]
      rw [show (-1 : R) + -1 = (-2 : ℂ) • (1 : R) by rw [neg_smul, two_smul]; simp]
      rw [mul_smul_comm]; simp
    · rw [hGac i j h]
      simp [eta, h]
  intro μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact h00
  · rw [h0i j]
    have := (Fin.succ_ne_zero j).symm
    simp [eta, this]
  · rw [add_comm, h0i i]
    have := Fin.succ_ne_zero i
    simp [eta, this]
  · exact hij i j

end Cl13

/-! ### 7. The tower's own `K`, `Γ_a`, `Q` give Dirac's algebra -/

section Instance

theorem Gh_t (X : M4) (hX : Xᵀ = -X) : (Gh X)ᵀ = -Gh X := by
  unfold Gh
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, S8_symm, D2_transpose, hX]
  have : D2 (-X) (-X) = -D2 X X := by unfold D2; rw [Matrix.fromBlocks_neg]; simp
  rw [this]; simp [Matrix.mul_assoc]

/-- The generators are real antisymmetric (so `exp(G)` is orthogonal). -/
theorem Gam_t : Gxᵀ = -Gx ∧ Gyᵀ = -Gy ∧ Gzᵀ = -Gz := by
  have t : ∀ X Y : M4, Xᵀ = -X → Yᵀ = -Y → (Gam X Y)ᵀ = -Gam X Y := by
    intro X Y hx hy
    unfold Gam
    rw [pairU_transpose, Gh_t X hx, Gh_t Y hy, pairU_neg]
  exact ⟨t _ _ Lt.1 Rt.1, t _ _ Lt.2.1 Rt.2.1, t _ _ Lt.2.2 Rt.2.2⟩

def Gvec : Fin 3 → Matrix P16 P16 ℝ := ![Gx, Gy, Gz]

def cmap : Matrix P16 P16 ℝ →+* Matrix P16 P16 ℂ := (Complex.ofRealHom).mapMatrix

theorem Gvec_sq : ∀ i, Gvec i * Gvec i = -1 := by
  obtain ⟨x, y, z, -, -, -⟩ := Gam_all
  intro i; fin_cases i
  · exact x
  · exact y
  · exact z

theorem Gvec_ac : ∀ i j, i ≠ j → Gvec i * Gvec j + Gvec j * Gvec i = 0 := by
  obtain ⟨-, -, -, xy, xz, yz⟩ := Gam_all
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢
  · exact xy
  · exact xz
  · rw [add_comm]; exact xy
  · exact yz
  · rw [add_comm]; exact xz
  · rw [add_comm]; exact yz

theorem Gvec_Q : ∀ i, Qp * (Kp * Gvec i + Gvec i * Kp) = 0 := by
  obtain ⟨x, y, z⟩ := Qp_K_all
  intro i; fin_cases i
  · exact x
  · exact y
  · exact z

/-- **Dirac's algebra `Cl(1,3)` on the tower's octet.** Over `ℂ`, with `γ⁰ = i K`, `γ^a = -K Γ_a`
(the real `K`, `Γ_a` of the pair; `K² = -1`, `Γ_a² = -1`, `Γ_aΓ_b = -Γ_bΓ_a`, `K Γ_a = -Γ_a K` on the
octet): `Q (γ^μ γ^ν + γ^ν γ^μ) = 2 η^{μν} Q`, `η = diag(1, -1, -1, -1)`. -/
theorem dirac_cl13 : ∀ μ ν : Fin 4,
    cmap Qp * (gam4 (cmap Kp) (fun i => cmap (Gvec i)) μ * gam4 (cmap Kp) (fun i => cmap (Gvec i)) ν +
      gam4 (cmap Kp) (fun i => cmap (Gvec i)) ν * gam4 (cmap Kp) (fun i => cmap (Gvec i)) μ) =
      (2 * eta μ ν) • cmap Qp := by
  apply cl13
  · rw [← map_mul, Kp_sq, map_neg, map_one]
  · intro i; rw [← map_mul, Gvec_sq, map_neg, map_one]
  · intro i j h; rw [← map_mul, ← map_mul, ← map_add, Gvec_ac i j h, map_zero]
  · intro i; rw [← map_mul, ← map_mul, ← map_add, ← map_mul, Gvec_Q i, map_zero]

end Instance

/-! ### 8. The mass shell, exactly, and its small-momentum sandwich -/

section Shell

/-- `Π = cos k_x cos k_y cos k_z` (`= Π (c_a² - s_a²)` for `c_a = cos(k_a/2)`, `s_a = sin(k_a/2)`). -/
def Pik (kx ky kz : ℝ) : ℝ := Real.cos kx * Real.cos ky * Real.cos kz

theorem pp_cos (kx ky kz : ℝ) :
    pp (Real.cos (kx / 2)) (Real.sin (kx / 2)) (Real.cos (ky / 2)) (Real.sin (ky / 2))
      (Real.cos (kz / 2)) (Real.sin (kz / 2)) = Pik kx ky kz := by
  have h : ∀ k : ℝ, Real.cos (k / 2) * Real.cos (k / 2) - Real.sin (k / 2) * Real.sin (k / 2) =
      Real.cos k := by
    intro k
    have := Real.cos_two_mul (k / 2)
    rw [show 2 * (k / 2) = k by ring] at this
    nlinarith [Real.cos_sq_add_sin_sq (k / 2)]
  simp only [pp, Pik, h]

/-- **The exact mass shell.** From `cos ω = cos m cos φ`: `sin² ω = sin² m + cos² m sin² φ`. -/
theorem sin_sq_shell (m φ ω : ℝ) (h : WalkDispersion1D m φ ω) :
    Real.sin ω ^ 2 = Real.sin m ^ 2 + Real.cos m ^ 2 * Real.sin φ ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq ω
  have h2 := Real.sin_sq_add_cos_sq m
  have h3 := Real.sin_sq_add_cos_sq φ
  rw [h] at h1
  nlinarith [h1, h2, h3]

/-- **The exact lattice dispersion on a band with `cos 2φ = Π`** (the spin-1/2 quartet,
`CombinedTick.annihilator_one`): `sin² ω = sin² m + cos² m (1 - Π)/2`. -/
theorem sin_sq_dispersion (m φ ω kx ky kz : ℝ) (h : WalkDispersion1D m φ ω)
    (hφ : Real.cos (2 * φ) = Pik kx ky kz) :
    Real.sin ω ^ 2 = Real.sin m ^ 2 + Real.cos m ^ 2 * ((1 - Pik kx ky kz) / 2) := by
  rw [sin_sq_shell m φ ω h]
  have : Real.sin φ ^ 2 = (1 - Pik kx ky kz) / 2 := by
    rw [← hφ, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [this]

/-- **Quadratic sandwich for `1 - Π`**: for `|k_a| ≤ 1`,
`|k|²/2 - |k|⁴/4 ≤ 1 - Π ≤ |k|²/2` (the upper bound holds for all `k`). -/
theorem one_sub_Pik_bounds (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    (x ^ 2 + y ^ 2 + z ^ 2) / 2 - (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 / 4 ≤ 1 - Pik x y z ∧
    1 - Pik x y z ≤ (x ^ 2 + y ^ 2 + z ^ 2) / 2 := by
  have lo : ∀ t : ℝ, 1 - t ^ 2 / 2 ≤ Real.cos t := fun t => Real.one_sub_sq_div_two_le_cos
  have hi : ∀ t : ℝ, Real.cos t ≤ 1 := Real.cos_le_one
  have lo' : ∀ t : ℝ, |t| ≤ 1 → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 * (5 / 96) := by
    intro t ht
    have := Real.cos_bound ht
    rw [abs_le] at this
    have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [h4] at this
    linarith [this.2]
  set a := 1 - Real.cos x with ha
  set b := 1 - Real.cos y with hb
  set c := 1 - Real.cos z with hc
  have ha0 : 0 ≤ a := by linarith [hi x]
  have hb0 : 0 ≤ b := by linarith [hi y]
  have hc0 : 0 ≤ c := by linarith [hi z]
  have ha1 : a ≤ x ^ 2 / 2 := by linarith [lo x]
  have hb1 : b ≤ y ^ 2 / 2 := by linarith [lo y]
  have hc1 : c ≤ z ^ 2 / 2 := by linarith [lo z]
  have ha2 : x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ a := by linarith [lo' x hx]
  have hb2 : y ^ 2 / 2 - y ^ 4 * (5 / 96) ≤ b := by linarith [lo' y hy]
  have hc2 : z ^ 2 / 2 - z ^ 4 * (5 / 96) ≤ c := by linarith [lo' z hz]
  have hx2 : x ^ 2 ≤ 1 := by
    have := sq_abs x; nlinarith [abs_nonneg x]
  have hy2 : y ^ 2 ≤ 1 := by
    have := sq_abs y; nlinarith [abs_nonneg y]
  have hz2 : z ^ 2 ≤ 1 := by
    have := sq_abs z; nlinarith [abs_nonneg z]
  have key : 1 - Pik x y z = a + b + c - (a * b + b * c + c * a) + a * b * c := by
    unfold Pik; rw [ha, hb, hc]; ring
  have cx : Real.cos x = 1 - a := by rw [ha]; ring
  have cy : Real.cos y = 1 - b := by rw [hb]; ring
  have cz : Real.cos z = 1 - c := by rw [hc]; ring
  constructor
  · have hab : a * b ≤ x ^ 2 / 2 * (y ^ 2 / 2) := mul_le_mul ha1 hb1 hb0 (by positivity)
    have hbc : b * c ≤ y ^ 2 / 2 * (z ^ 2 / 2) := mul_le_mul hb1 hc1 hc0 (by positivity)
    have hca : c * a ≤ z ^ 2 / 2 * (x ^ 2 / 2) := mul_le_mul hc1 ha1 ha0 (by positivity)
    have habc : 0 ≤ a * b * c := by positivity
    rw [key]
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg (y ^ 2), sq_nonneg (z ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y),
      mul_nonneg (sq_nonneg y) (sq_nonneg z), mul_nonneg (sq_nonneg z) (sq_nonneg x)]
  · -- 1 - Π = a + cx b + cx cy c ≤ a + b + c
    have e : 1 - Pik x y z = a + Real.cos x * b + Real.cos x * Real.cos y * c := by
      unfold Pik; rw [ha, hb, hc]; ring
    have h1 : Real.cos x * b ≤ b := by nlinarith [hi x, Real.neg_one_le_cos x]
    have hcc : Real.cos x * Real.cos y ≤ 1 := by
      have := Real.abs_cos_le_one x; have := Real.abs_cos_le_one y
      calc Real.cos x * Real.cos y ≤ |Real.cos x * Real.cos y| := le_abs_self _
        _ = |Real.cos x| * |Real.cos y| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (by assumption) (by assumption) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have h2 : Real.cos x * Real.cos y * c ≤ c := by nlinarith
    rw [e]; linarith

/-- **The small-momentum dispersion, as a sandwich.** On the quartet band (`cos ω = cos m cos φ`,
`cos 2φ = Π`), for `|k_a| ≤ 1`, with `K2 = k_x² + k_y² + k_z²`:
`sin² m + cos² m (K2/4 - K2²/8) ≤ sin² ω ≤ sin² m + cos² m K2/4`.
So `sin² ω = sin² m + cos² m |k|²/4 + O(|k|⁴)`: at small `m, k`, `ω² = m² + |k|²/4 + O(4)`. -/
theorem dispersion_sandwich (m φ ω kx ky kz : ℝ) (h : WalkDispersion1D m φ ω)
    (hφ : Real.cos (2 * φ) = Pik kx ky kz) (hx : |kx| ≤ 1) (hy : |ky| ≤ 1) (hz : |kz| ≤ 1) :
    Real.sin m ^ 2 + Real.cos m ^ 2 * ((kx ^ 2 + ky ^ 2 + kz ^ 2) / 4 -
      (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 2 / 8) ≤ Real.sin ω ^ 2 ∧
    Real.sin ω ^ 2 ≤ Real.sin m ^ 2 + Real.cos m ^ 2 * ((kx ^ 2 + ky ^ 2 + kz ^ 2) / 4) := by
  rw [sin_sq_dispersion m φ ω kx ky kz h hφ]
  obtain ⟨l, u⟩ := one_sub_Pik_bounds kx ky kz hx hy hz
  have hc : 0 ≤ Real.cos m ^ 2 := sq_nonneg _
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show (kx ^ 2 + ky ^ 2 + kz ^ 2) / 4 -
      (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 2 / 8 ≤ (1 - Pik kx ky kz) / 2 by linarith) hc]
  · nlinarith [mul_le_mul_of_nonneg_left (show (1 - Pik kx ky kz) / 2 ≤
      (kx ^ 2 + ky ^ 2 + kz ^ 2) / 4 by linarith) hc]

/-- **Light speed `1/2` a tick** (`m = 0`): on a massless quartet band, `sin² ω ≤ |k|²/4` for every
`k` (so `|sin ω| ≤ |k|/2`: no band outruns `1/2` per tick in this form), and for `|k_a| ≤ 1` the
bound is sharp to `O(|k|⁴)`: `|k|²/4 - |k|⁴/8 ≤ sin² ω`. -/
theorem light_speed_half (φ ω kx ky kz : ℝ) (h : Real.cos ω = Real.cos φ)
    (hφ : Real.cos (2 * φ) = Pik kx ky kz) :
    Real.sin ω ^ 2 ≤ (kx ^ 2 + ky ^ 2 + kz ^ 2) / 4 := by
  have h' : Real.cos ω = Real.cos 0 * Real.cos φ := by rw [Real.cos_zero, one_mul]; exact h
  rw [sin_sq_dispersion 0 φ ω kx ky kz h' hφ]
  have : Real.cos ω = Real.cos φ := h
  have hu : 1 - Pik kx ky kz ≤ (kx ^ 2 + ky ^ 2 + kz ^ 2) / 2 := by
    unfold Pik
    have lo : ∀ t : ℝ, 1 - t ^ 2 / 2 ≤ Real.cos t := fun t => Real.one_sub_sq_div_two_le_cos
    have hi : ∀ t : ℝ, Real.cos t ≤ 1 := Real.cos_le_one
    have hcx := Real.abs_cos_le_one kx
    have hcy := Real.abs_cos_le_one ky
    have hx1 : Real.cos kx ≤ 1 := hi kx
    have hxy : Real.cos kx * Real.cos ky ≤ 1 := by
      calc Real.cos kx * Real.cos ky ≤ |Real.cos kx * Real.cos ky| := le_abs_self _
        _ = |Real.cos kx| * |Real.cos ky| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hcx hcy (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have h1 : Real.cos kx * (1 - Real.cos ky) ≤ 1 - Real.cos ky := by
      nlinarith [hi ky, Real.neg_one_le_cos kx]
    have h2 : Real.cos kx * Real.cos ky * (1 - Real.cos kz) ≤ 1 - Real.cos kz := by
      nlinarith [hi kz]
    nlinarith [lo kx, lo ky, lo kz]
  simp only [Real.sin_zero, Real.cos_zero]
  nlinarith

end Shell

/-! ### 9. The band law of `V*`, derived from the annihilating polynomial -/

section Band

/-- The real `8 × 8` matrices read over `ℂ`. -/
def cRh : Matrix W8 W8 ℝ →+* Matrix W8 W8 ℂ := (Complex.ofRealHom).mapMatrix

/-- `M` acts on `v` as the scalar `l`. -/
def Eig (M : Matrix W8 W8 ℝ) (l : ℂ) (v : W8 → ℂ) : Prop := cRh M *ᵥ v = l • v

theorem Eig_mul {M N : Matrix W8 W8 ℝ} {a b : ℂ} {v : W8 → ℂ} (hM : Eig M a v) (hN : Eig N b v) :
    Eig (M * N) (a * b) v := by
  unfold Eig at *
  rw [map_mul, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul, hM, smul_smul, mul_comm]

theorem Eig_add {M N : Matrix W8 W8 ℝ} {a b : ℂ} {v : W8 → ℂ} (hM : Eig M a v) (hN : Eig N b v) :
    Eig (M + N) (a + b) v := by
  unfold Eig at *
  rw [map_add, Matrix.add_mulVec, hM, hN, add_smul]

theorem Eig_sub {M N : Matrix W8 W8 ℝ} {a b : ℂ} {v : W8 → ℂ} (hM : Eig M a v) (hN : Eig N b v) :
    Eig (M - N) (a - b) v := by
  unfold Eig at *
  rw [map_sub, Matrix.sub_mulVec, hM, hN, sub_smul]

theorem Eig_one (c : ℝ) (v : W8 → ℂ) : Eig (c • (1 : Matrix W8 W8 ℝ)) (c : ℂ) v := by
  unfold Eig cRh
  have : (Complex.ofRealHom).mapMatrix (c • (1 : Matrix W8 W8 ℝ)) = (c : ℂ) • (1 : Matrix W8 W8 ℂ) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [this, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem Eig_one' (v : W8 → ℂ) : Eig (1 : Matrix W8 W8 ℝ) 1 v := by
  unfold Eig; rw [map_one, Matrix.one_mulVec, one_smul]

/-- **Every eigenphase of `V*` is static, `ω_s`, or a quartet phase.** For `c_a² + s_a² = 1`, an
eigenvector `v ≠ 0` of `V*` with eigenvalue `e^{iφ}` has `e^{2iφ} = 1` (static: `φ = 0, π`), or
`cos φ = c_x c_y c_z` (the band `ω_s`), or `cos 2φ = Π (c_a² - s_a²)`, i.e. `= cos k_x cos k_y cos k_z`
for `c_a = cos(k_a/2)`: the quartet band law used in `sin_sq_dispersion`. Exact consequence of
`CombinedTick.annihilator_one`; not shown: that each of the three occurs, or with which multiplicity. -/
theorem band_law {cx sx cy sy cz sz : ℝ} (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1)
    (hz : cz ^ 2 + sz ^ 2 = 1) (φ : ℝ) (v : W8 → ℂ) (hv : v ≠ 0)
    (hV : cR (Vs cx sx cy sy cz sz) *ᵥ v = Complex.exp (φ * Complex.I) • v) :
    Complex.exp (2 * φ * Complex.I) = 1 ∨ Real.cos φ = cc cx cy cz ∨
      Real.cos (2 * φ) = pp cx sx cy sy cz sz := by
  set V := Vs cx sx cy sy cz sz with hVdef
  have hV' : Eig V (Complex.exp (φ * Complex.I)) v := hV
  have hVt : Eig Vᵀ (Complex.exp (-(φ * Complex.I))) v := by
    obtain ⟨o1, o2⟩ := Vs_orthogonal hx hy hz
    have h1 : cRh Vᵀ *ᵥ (cRh V *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← map_mul, o2, map_one, Matrix.one_mulVec]
    have h1' : cRh Vᵀ *ᵥ (Complex.exp (φ * Complex.I) • v) = v := by
      rw [← hV']; exact h1
    rw [Matrix.mulVec_smul] at h1'
    have he : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    unfold Eig
    calc cRh Vᵀ *ᵥ v
        = (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I)) • (cRh Vᵀ *ᵥ v) := by
          rw [he, one_smul]
      _ = Complex.exp (-(φ * Complex.I)) • (Complex.exp (φ * Complex.I) • (cRh Vᵀ *ᵥ v)) := by
          rw [smul_smul]
      _ = Complex.exp (-(φ * Complex.I)) • v := by rw [h1']
  have hW : Eig (V + Vᵀ) (2 * (Real.cos φ : ℂ)) v := by
    have := Eig_add hV' hVt
    rw [show Complex.exp (φ * Complex.I) + Complex.exp (-(φ * Complex.I)) = 2 * (Real.cos φ : ℂ) by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf] at this
    exact this
  have hP := annihilator_one hx hy hz
  have e1 : Eig (V * V - 1) (Complex.exp (2 * φ * Complex.I) - 1) v := by
    have := Eig_sub (Eig_mul hV' hV') (Eig_one' v)
    rwa [← Complex.exp_add, show φ * Complex.I + φ * Complex.I = 2 * φ * Complex.I by ring] at this
  have e2 : Eig (V + Vᵀ - (2 * cc cx cy cz) • (1 : Matrix W8 W8 ℝ))
      (2 * (Real.cos φ : ℂ) - ((2 * cc cx cy cz : ℝ) : ℂ)) v := Eig_sub hW (Eig_one _ v)
  have e3 : Eig ((V + Vᵀ) * (V + Vᵀ) - (2 * (1 + pp cx sx cy sy cz sz)) • (1 : Matrix W8 W8 ℝ))
      (2 * (Real.cos φ : ℂ) * (2 * (Real.cos φ : ℂ)) - ((2 * (1 + pp cx sx cy sy cz sz) : ℝ) : ℂ)) v :=
    Eig_sub (Eig_mul hW hW) (Eig_one _ v)
  have e := Eig_mul (Eig_mul e1 e2) e3
  unfold Eig at e
  rw [hP, map_zero, Matrix.zero_mulVec] at e
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv (funext hcon)
  have h0 := congrFun e i
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
  have h1 := (mul_eq_zero.mp h0.symm).resolve_right hi
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · right; left
      have : (Real.cos φ : ℂ) = (cc cx cy cz : ℂ) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h3
        linear_combination (1 / 2 : ℂ) * h3
      exact_mod_cast this
  · right; right
    have : ((Real.cos (2 * φ) : ℝ) : ℂ) = ((pp cx sx cy sy cz sz : ℝ) : ℂ) := by
      rw [Real.cos_two_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat] at h2
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      linear_combination (1 / 2 : ℂ) * h2
    exact_mod_cast this

end Band

/-! ### 10. `dirac_on_the_pair` -/

section Main

/-- The real tick of the pair, `W_R = (cos m - sin m K) U(c, s)`. -/
def Wtick (m cx sx cy sy cz sz : ℝ) : Matrix P16 P16 ℝ :=
  Wt (Real.cos m) (Real.sin m) Kp (Utick cx sx cy sy cz sz)

/-- **The tower's own pair has an orthogonal tick with Dirac's mass shell, exactly** (momentum
`k_a`, `c_a = cos(k_a/2)`, `s_a = sin(k_a/2)`): on an eigenvector `v ≠ 0` of `W_R` (eigenphase `ω`)
that is an eigenvector of `U + Uᵀ` (`2 cos φ`) on a quartet band (`cos 2φ = Π`):
`sin² ω = sin² m + cos² m (1 - cos k_x cos k_y cos k_z)/2`. -/
theorem tower_dispersion (kx ky kz m ω φ : ℝ) (v : P16 → ℂ) (hv0 : v ≠ 0)
    (hW : cM (Wtick m (Real.cos (kx / 2)) (Real.sin (kx / 2)) (Real.cos (ky / 2))
      (Real.sin (ky / 2)) (Real.cos (kz / 2)) (Real.sin (kz / 2))) *ᵥ v =
      Complex.exp (ω * Complex.I) • v)
    (hU : cM (Utick (Real.cos (kx / 2)) (Real.sin (kx / 2)) (Real.cos (ky / 2)) (Real.sin (ky / 2))
        (Real.cos (kz / 2)) (Real.sin (kz / 2)) +
      (Utick (Real.cos (kx / 2)) (Real.sin (kx / 2)) (Real.cos (ky / 2)) (Real.sin (ky / 2))
        (Real.cos (kz / 2)) (Real.sin (kz / 2)))ᵀ) *ᵥ v = (2 * (Real.cos φ : ℂ)) • v)
    (hφ : Real.cos (2 * φ) = Pik kx ky kz) :
    Real.sin ω ^ 2 = Real.sin m ^ 2 + Real.cos m ^ 2 * ((1 - Pik kx ky kz) / 2) := by
  have hc : ∀ k : ℝ, Real.cos (k / 2) ^ 2 + Real.sin (k / 2) ^ 2 = 1 := fun k =>
    Real.cos_sq_add_sin_sq _
  have h := tower_real_shell (Real.cos (kx / 2)) (Real.sin (kx / 2)) (Real.cos (ky / 2))
    (Real.sin (ky / 2)) (Real.cos (kz / 2)) (Real.sin (kz / 2)) m ω φ (hc kx) (hc ky) (hc kz) v hv0
    hW hU
  exact sin_sq_dispersion m φ ω kx ky kz h hφ

/-- **Dirac's equation on the tower's pair** (`dirac_on_the_pair`).

The tick `W_R = (cos m - sin m K) U` of the pair of a left and a right hand (`U = diag(V*, V_R)`,
`K = [[0, -T1ᵀ],[T1, 0]]`) is, with `c_a = cos(k_a/2)`, `s_a = sin(k_a/2)`:
1. **orthogonal**, `W W^T = W^T W = 1`, and `W + W^T = cos m (U + U^T)` (so `cos ω = cos m cos φ`
   on every eigenvector of `U + Uᵀ`; `tower_dispersion`: `sin² ω = sin² m + cos² m (1 - cos k_x cos k_y cos k_z)/2`);
2. a linearised generator `G = -m K + Σ_a (k_a/2) Γ_a`, exactly: `U(c, s) = U0 (ccc + Σ s_a c c Γ_a) + Rem`
   with `Rem` an explicit sum of terms of degree ≥ 2 in the `s_a` (`tick_expand`), `W Q = (cos m - sin m K)(Lin Q) + …`
   (`W_on_octet`), and along a cube axis with no remainder (`axis_exact`);
3. with `K^2 = -1`, `K^T = -K`, `Γ_a^T = -Γ_a`, `Γ_a^2 = -1`, `Γ_aΓ_b + Γ_bΓ_a = 0` exactly on all 16
   dimensions, and `K Γ_a + Γ_a K = 0` on the spin-1/2 octet `Q` (the projector `Q = diag(q, q)`,
   `q = (1 - Rev)/2`, rank 8; `Q` commutes with `K`, `Γ_a` and `U0 Q = Q`): the real algebra `Cl(0,4)`, i.e.
   over `ℂ` Dirac's `Cl(1,3)`: `γ^0 = i K`, `γ^a = -K Γ_a`, `Q{γ^μ, γ^ν} = 2 η^{μν} Q` (`dirac_cl13`);
4. hence `Q G² = -(m² + |k|²/4) Q` (`Gen_sq`: `H = iG` has `H² = m² + |k|²/4`), and the exact lattice
   dispersion with its small-`k` sandwich and the speed bound `|sin ω| ≤ |k|/2` at `m = 0`.

ASSUMED (put in, not derived here): the pair of hands (`V_R`), the swap `T1` and the free angle `m`
(Dirac's own free mass); that the pair is `K`-coupled; the reading of the first-order `G` as the
generator of a continuous-time Dirac Hamiltonian (this is a statement about one tick, not a
limit theorem in `t`); and the band law `cos 2φ = Π` for the eigenphases of the quartet
(derived for `V*` in `band_law`, not shown here for the pair). NOT shown: that the octet is the
physical spin-1/2 space of a body, the full lattice Dirac equation in position space
(translation `e^{ik·x}`), 3+1 Lorentz covariance beyond the algebra, the second-order terms of the
tick. -/
theorem dirac_on_the_pair :
    -- (1) orthogonality and the mass law
    (∀ m cx sx cy sy cz sz : ℝ, cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      Wtick m cx sx cy sy cz sz * (Wtick m cx sx cy sy cz sz)ᵀ = 1 ∧
      (Wtick m cx sx cy sy cz sz)ᵀ * Wtick m cx sx cy sy cz sz = 1 ∧
      Wtick m cx sx cy sy cz sz + (Wtick m cx sx cy sy cz sz)ᵀ =
        Real.cos m • (Utick cx sx cy sy cz sz + (Utick cx sx cy sy cz sz)ᵀ)) ∧
    -- (2) the generators: the Clifford relations, exact on the whole space and on the octet
    (Kp * Kp = -1 ∧ Kpᵀ = -Kp ∧ Gxᵀ = -Gx ∧ Gyᵀ = -Gy ∧ Gzᵀ = -Gz ∧
      Gx * Gx = -1 ∧ Gy * Gy = -1 ∧ Gz * Gz = -1 ∧
      Gx * Gy + Gy * Gx = 0 ∧ Gx * Gz + Gz * Gx = 0 ∧ Gy * Gz + Gz * Gy = 0) ∧
    (Qp * Kp = Kp * Qp ∧ Qp * Gx = Gx * Qp ∧ Qp * Gy = Gy * Qp ∧ Qp * Gz = Gz * Qp ∧
      U0 * Qp = Qp ∧
      Qp * (Kp * Gx + Gx * Kp) = 0 ∧ Qp * (Kp * Gy + Gy * Kp) = 0 ∧ Qp * (Kp * Gz + Gz * Kp) = 0) ∧
    -- (3) the linearised tick
    (∀ cx sx cy sy cz sz : ℝ, Utick cx sx cy sy cz sz = U0 * Lin cx sx cy sy cz sz + Rem cx sx cy sy cz sz) ∧
    (∀ m cx sx cy sy cz sz : ℝ, Wtick m cx sx cy sy cz sz * Qp =
      (Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • Kp) * (Lin cx sx cy sy cz sz * Qp) +
      (Real.cos m • (1 : Matrix P16 P16 ℝ) - Real.sin m • Kp) * (Rem cx sx cy sy cz sz * Qp)) ∧
    -- (4) the generator squares to the Dirac mass shell on the octet
    (∀ m g1 g2 g3 : ℝ, Qp * (Gen m g1 g2 g3 * Gen m g1 g2 g3) =
      (-(m * m + g1 * g1 + g2 * g2 + g3 * g3)) • Qp) ∧
    -- (5) Dirac's Cl(1,3) over ℂ
    (∀ μ ν : Fin 4,
      cmap Qp * (gam4 (cmap Kp) (fun i => cmap (Gvec i)) μ * gam4 (cmap Kp) (fun i => cmap (Gvec i)) ν +
        gam4 (cmap Kp) (fun i => cmap (Gvec i)) ν * gam4 (cmap Kp) (fun i => cmap (Gvec i)) μ) =
        (2 * eta μ ν) • cmap Qp) ∧
    -- (6) the sandwich of the dispersion for small k
    (∀ m φ ω kx ky kz : ℝ, Real.cos ω = Real.cos m * Real.cos φ → Real.cos (2 * φ) = Pik kx ky kz →
      |kx| ≤ 1 → |ky| ≤ 1 → |kz| ≤ 1 →
      Real.sin m ^ 2 + Real.cos m ^ 2 * ((kx ^ 2 + ky ^ 2 + kz ^ 2) / 4 -
        (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 2 / 8) ≤ Real.sin ω ^ 2 ∧
      Real.sin ω ^ 2 ≤ Real.sin m ^ 2 + Real.cos m ^ 2 * ((kx ^ 2 + ky ^ 2 + kz ^ 2) / 4)) := by
  obtain ⟨x, y, z, xy, xz, yz⟩ := Gam_all
  obtain ⟨gx, gy, gz⟩ := Gam_t
  obtain ⟨kx, ky, kz⟩ := Qp_K_all
  refine ⟨?_, ⟨Kp_sq, pairK_transpose T1, gx, gy, gz, x, y, z, xy, xz, yz⟩,
    ⟨Qp_comm_K, (Qp_comm_Gam _ _), (Qp_comm_Gam _ _), (Qp_comm_Gam _ _), U0_Qp, kx, ky, kz⟩,
    tick_expand, W_on_octet, Gen_sq, dirac_cl13, ?_⟩
  · intro m cx sx cy sy cz sz hx hy hz
    exact tower_real_meeting cx sx cy sy cz sz m hx hy hz
  · intro m φ ω kx ky kz h hφ hx hy hz
    exact dispersion_sandwich m φ ω kx ky kz h hφ hx hy hz

end Main

end

end Physics.SpaceTime.DiracOnThePair