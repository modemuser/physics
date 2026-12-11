import Mathlib
import Physics.SpaceTime.CombinedTick
import Physics.Matter.MeetingGivesMass

/-!
# The right-turning tick is the left-turning tick run backward: the model's own pair has a mass shell

**Records:** CRY-623
**Shows:**
- Notation as in `CombinedTick`: `L_a` the left turns, `F_a = c_a - s_a L_a`, `S8 = J/4 - 1`, `Rev`, `V*(c, s) = Rev diag(A, B) S8` (`Vs`), `n = Π (c_a² + s_a²)`.
- The right turns `R_a` (right multiplication by `i, j, k`), `FR_a = c_a - s_a R_a`, `AR = FR_z FR_y FR_x`, `BR = FR_x FR_y FR_z`, and the right-turn tick `V_R(c, s) = Rev diag(AR, BR) S8` (`VsR`). `R_a² = -1`, `R_aᵀ = -R_a`, `L_a R_b = R_b L_a`.
- `Mm = L_wbar C` (`Mm_eq`, `wbar = (1 - e_x - e_y - e_z)/2`, `C = diag(1, -1, -1, -1)`), explicitly `Mm = (1/2) [[1,-1,-1,-1],[-1,-1,-1,1],[-1,1,-1,-1],[-1,-1,1,-1]]` (`Mm` entries).
- `T2 = diag(Mm, Mm)` (`T2`): orthogonal (`T2_orth`), commutes with `S8` and `Rev` (`T2_S8`, `T2_Rev`).
- **Parity** (`parity_Vs`): `T2 V*(c, s) T2ᵀ = V_R(c, -s)`, for all real `c_a, s_a`; no relation used. Hence `V_R(c, s) = T2 V*(c, -s) T2ᵀ` (`VsR_eq`) and `V_R V_Rᵀ = V_Rᵀ V_R = n` (`VsR_orth`), and its own reversal law `S8 V_R(c, -s) S8 V_R(c, s) = n` (`reversal_VsR`).
**Does not show:**
- That a right-turning tick exists next to the left-turning one, the pair of a left and a right χ, the swap `X` and the angle `m` are PUT IN (the numerics of run 1657 found `T1` as the unique `k`-independent intertwiner; its uniqueness is not proven here).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.RightHandIsBackward

open Matrix Physics.SpaceTime.CombinedTick

noncomputable section

/-! ### 1. The right turns and the right-turn tick -/

def Rx : M4 := !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]
def Ry : M4 := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]
def Rz : M4 := !![0,0,0,-1; 0,0,1,0; 0,-1,0,0; 1,0,0,0]

theorem Rt : Rxᵀ = -Rx ∧ Ryᵀ = -Ry ∧ Rzᵀ = -Rz := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Ry, Rz, Matrix.transpose_apply])

theorem R_sq : Rx * Rx = -1 ∧ Ry * Ry = -1 ∧ Rz * Rz = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Ry, Rz, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply])

theorem L_R_comm : (Lx * Rx = Rx * Lx ∧ Lx * Ry = Ry * Lx ∧ Lx * Rz = Rz * Lx) ∧
    (Ly * Rx = Rx * Ly ∧ Ly * Ry = Ry * Ly ∧ Ly * Rz = Rz * Ly) ∧
    (Lz * Rx = Rx * Lz ∧ Lz * Ry = Ry * Lz ∧ Lz * Rz = Rz * Lz) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Ry, Rz, Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four])

def FRx (c s : ℝ) : M4 := c • 1 - s • Rx
def FRy (c s : ℝ) : M4 := c • 1 - s • Ry
def FRz (c s : ℝ) : M4 := c • 1 - s • Rz

def AR (cx sx cy sy cz sz : ℝ) : M4 := FRz cz sz * FRy cy sy * FRx cx sx
def BR (cx sx cy sy cz sz : ℝ) : M4 := FRx cx sx * FRy cy sy * FRz cz sz

/-- The right-turn tick `V_R = Rev diag(AR, BR) S8`. -/
def VsR (cx sx cy sy cz sz : ℝ) : Matrix W8 W8 ℝ :=
  Rev * D2 (AR cx sx cy sy cz sz) (BR cx sx cy sy cz sz) * S8

/-! ### 2. The 4x4 intertwiner `Mm = L_wbar C` -/

def Cm : M4 := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,-1]
def Lwbar : M4 := (1/2 : ℝ) • (1 - Lx - Ly - Lz)
def Mm : M4 := !![1/2,-1/2,-1/2,-1/2; -1/2,-1/2,-1/2,1/2; -1/2,1/2,-1/2,-1/2; -1/2,-1/2,1/2,-1/2]

theorem Mm_eq : Mm = Lwbar * Cm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mm, Lwbar, Cm, Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    norm_num

theorem Mm_orth : Mm * Mmᵀ = 1 ∧ Mmᵀ * Mm = 1 := by
  refine ⟨?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.one_apply] <;>
    norm_num)

/-- `Mm L_a Mmᵀ = -R_a`. -/
theorem Mm_L : Mm * Lx * Mmᵀ = -Rx ∧ Mm * Ly * Mmᵀ = -Ry ∧ Mm * Lz * Mmᵀ = -Rz := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mm, Lx, Ly, Lz, Rx, Ry, Rz, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply] <;> norm_num)

theorem Mm_F (c s : ℝ) : Mm * Fx c s * Mmᵀ = FRx c (-s) ∧ Mm * Fy c s * Mmᵀ = FRy c (-s) ∧
    Mm * Fz c s * Mmᵀ = FRz c (-s) := by
  obtain ⟨o1, o2⟩ := Mm_orth
  obtain ⟨lx, ly, lz⟩ := Mm_L
  have e : ∀ L' R' : M4, Mm * L' * Mmᵀ = -R' → Mm * (c • (1 : M4) - s • L') * Mmᵀ =
      c • (1 : M4) - (-s) • R' := by
    intro L' R' h
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, o1, Matrix.mul_assoc, ← Matrix.mul_assoc Mm L', h]
    simp [neg_smul]
  refine ⟨e _ _ lx, e _ _ ly, e _ _ lz⟩

theorem conj_prod (X Y Z : M4) :
    Mm * (X * Y * Z) * Mmᵀ = (Mm * X * Mmᵀ) * (Mm * Y * Mmᵀ) * (Mm * Z * Mmᵀ) := by
  have h := Mm_orth.2
  calc Mm * (X * Y * Z) * Mmᵀ = Mm * (X * (Mmᵀ * Mm) * Y * (Mmᵀ * Mm) * Z) * Mmᵀ := by
        rw [h]; simp
    _ = _ := by simp only [Matrix.mul_assoc]

theorem Mm_A (cx sx cy sy cz sz : ℝ) :
    Mm * A cx sx cy sy cz sz * Mmᵀ = AR cx (-sx) cy (-sy) cz (-sz) := by
  obtain ⟨fx, fy, fz⟩ := Mm_F cx sx
  obtain ⟨gx, gy, gz⟩ := Mm_F cy sy
  obtain ⟨hx, hy, hz⟩ := Mm_F cz sz
  rw [A, AR, conj_prod, hz, gy, fx]

theorem Mm_B (cx sx cy sy cz sz : ℝ) :
    Mm * B cx sx cy sy cz sz * Mmᵀ = BR cx (-sx) cy (-sy) cz (-sz) := by
  obtain ⟨fx, fy, fz⟩ := Mm_F cx sx
  obtain ⟨gx, gy, gz⟩ := Mm_F cy sy
  obtain ⟨hx, hy, hz⟩ := Mm_F cz sz
  rw [B, BR, conj_prod, fx, gy, hz]

/-! ### 3. `T2 = diag(Mm, Mm)` and `T1 = -S8 T2` -/

def T2 : Matrix W8 W8 ℝ := D2 Mm Mm
def T1 : Matrix W8 W8 ℝ := -(S8 * T2)

theorem T2_T : T2ᵀ = D2 Mmᵀ Mmᵀ := by rw [T2, D2_transpose]

theorem T2_orth : T2 * T2ᵀ = 1 ∧ T2ᵀ * T2 = 1 := by
  obtain ⟨o1, o2⟩ := Mm_orth
  have h1 : D2 (1 : M4) 1 = (1 : Matrix W8 W8 ℝ) := by
    simp [D2, Matrix.fromBlocks_one]
  rw [T2_T, T2, D2_mul, D2_mul, o1, o2, h1]
  exact ⟨rfl, rfl⟩

theorem T2_Rev : T2 * Rev = Rev * T2 := by
  simp [T2, Rev, D2, Matrix.fromBlocks_multiply]

/-- Row and column sums of `Mm` are `-1`, so `Mm` commutes with the all-ones matrix. -/
theorem T2_S8 : T2 * S8 = S8 * T2 := by
  have hJ : T2 * J8 = J8 * T2 := by
    have a : T2 * J8 = (-1 : ℝ) • J8 := by
      ext i j
      rcases i with i | i <;>
      (fin_cases i <;>
        simp [T2, J8, D2, Mm, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
        norm_num)
    have b : J8 * T2 = (-1 : ℝ) • J8 := by
      ext i j
      rcases j with j | j <;>
      (fin_cases j <;>
        simp [T2, J8, D2, Mm, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
        norm_num)
    rw [a, b]
  simp only [S8, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hJ,
    Matrix.mul_one, Matrix.one_mul]

theorem T2_S8_conj : T2 * S8 * T2ᵀ = S8 := by
  rw [T2_S8, Matrix.mul_assoc, T2_orth.1, Matrix.mul_one]

theorem T1_orth : T1 * T1ᵀ = 1 ∧ T1ᵀ * T1 = 1 := by
  obtain ⟨o1, o2⟩ := T2_orth
  have hS : S8 * S8 = 1 := S8_sq
  have hT : T1ᵀ = -(T2ᵀ * S8) := by
    rw [T1, Matrix.transpose_neg, Matrix.transpose_mul, S8_symm]
  constructor
  · rw [hT, T1, neg_mul_neg]
    calc S8 * T2 * (T2ᵀ * S8) = S8 * (T2 * T2ᵀ) * S8 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [o1, Matrix.mul_one, hS]
  · rw [hT, T1, neg_mul_neg]
    calc T2ᵀ * S8 * (S8 * T2) = T2ᵀ * (S8 * S8) * T2 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS, Matrix.mul_one, o2]

theorem T1_comm_T2 : T1 * T2 = T2 * T1 := by
  rw [T1, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc T2 S8 T2, T2_S8]

/-- `T1` written out: every entry is `3/4` or `±1/4`. -/
def P4 : M4 := !![3/4,-1/4,-1/4,-1/4; -1/4,-1/4,-1/4,3/4; -1/4,3/4,-1/4,-1/4; -1/4,-1/4,3/4,-1/4]
def Q4 : M4 := Matrix.of fun _ _ => 1/4

theorem T1_explicit : T1 = Matrix.fromBlocks P4 Q4 Q4 P4 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
  (fin_cases i <;> fin_cases j <;>
    simp [T1, S8, T2, J8, D2, Mm, P4, Q4, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four, Matrix.one_apply] <;> norm_num)

/-! ### 4. Parity and the backward statement -/

/-- **Parity.** `T2 V*(c, s) T2ᵀ = V_R(c, -s)`. -/
theorem parity_Vs (cx sx cy sy cz sz : ℝ) :
    T2 * Vs cx sx cy sy cz sz * T2ᵀ = VsR cx (-sx) cy (-sy) cz (-sz) := by
  obtain ⟨o1, o2⟩ := T2_orth
  have hD : T2 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * T2ᵀ =
      D2 (AR cx (-sx) cy (-sy) cz (-sz)) (BR cx (-sx) cy (-sy) cz (-sz)) := by
    rw [T2_T, T2, D2_mul, D2_mul, Mm_A, Mm_B]
  calc T2 * Vs cx sx cy sy cz sz * T2ᵀ
      = T2 * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8) * T2ᵀ := rfl
    _ = (T2 * Rev * T2ᵀ) * (T2 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * T2ᵀ) *
          (T2 * S8 * T2ᵀ) := by
        have : T2 * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8) * T2ᵀ =
            T2 * (Rev * (T2ᵀ * T2) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) *
              (T2ᵀ * T2) * S8) * T2ᵀ := by rw [o2]; simp
        rw [this]; simp only [Matrix.mul_assoc]
    _ = VsR cx (-sx) cy (-sy) cz (-sz) := by
        rw [T2_Rev, Matrix.mul_assoc Rev, o1, Matrix.mul_one, hD, T2_S8_conj]
        rfl

theorem VsR_eq (cx sx cy sy cz sz : ℝ) :
    VsR cx sx cy sy cz sz = T2 * Vs cx (-sx) cy (-sy) cz (-sz) * T2ᵀ := by
  rw [parity_Vs]; simp [VsR]

theorem T2_conj_orth (X : Matrix W8 W8 ℝ) (a : ℝ) (h1 : X * Xᵀ = a • 1)
    (h2 : Xᵀ * X = a • 1) :
    T2 * X * T2ᵀ * (T2 * X * T2ᵀ)ᵀ = a • 1 ∧ (T2 * X * T2ᵀ)ᵀ * (T2 * X * T2ᵀ) = a • 1 := by
  obtain ⟨o1, o2⟩ := T2_orth
  constructor
  · have : T2 * X * T2ᵀ * (T2 * X * T2ᵀ)ᵀ = T2 * (X * (T2ᵀ * T2) * Xᵀ) * T2ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [this, o2, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, o1]
  · have : (T2 * X * T2ᵀ)ᵀ * (T2 * X * T2ᵀ) = T2 * (Xᵀ * (T2ᵀ * T2) * X) * T2ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [this, o2, Matrix.mul_one, h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, o1]

theorem VsR_orth (cx sx cy sy cz sz : ℝ) :
    VsR cx sx cy sy cz sz * (VsR cx sx cy sy cz sz)ᵀ =
      ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 ∧
    (VsR cx sx cy sy cz sz)ᵀ * VsR cx sx cy sy cz sz =
      ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
  obtain ⟨v1, v2⟩ := Vs_orth cx (-sx) cy (-sy) cz (-sz)
  simp only [neg_sq] at v1 v2
  rw [VsR_eq]
  exact T2_conj_orth _ _ v1 v2

/-- The right-turn tick's own reversal law. -/
theorem reversal_VsR (cx sx cy sy cz sz : ℝ) :
    S8 * VsR cx (-sx) cy (-sy) cz (-sz) * S8 * VsR cx sx cy sy cz sz =
      ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
  obtain ⟨o1, o2⟩ := T2_orth
  have h := reversal_Vs cx (-sx) cy (-sy) cz (-sz)
  simp only [neg_neg, neg_sq] at h
  have e1 : VsR cx (-sx) cy (-sy) cz (-sz) = T2 * Vs cx sx cy sy cz sz * T2ᵀ := by
    rw [parity_Vs]
  have e2 : VsR cx sx cy sy cz sz = T2 * Vs cx (-sx) cy (-sy) cz (-sz) * T2ᵀ := VsR_eq _ _ _ _ _ _
  have hc : S8 * T2 = T2 * S8 := T2_S8.symm
  have hS : T2ᵀ * S8 * T2 = S8 := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, o2, Matrix.one_mul]
  rw [e1, e2]
  calc S8 * (T2 * Vs cx sx cy sy cz sz * T2ᵀ) * S8 * (T2 * Vs cx (-sx) cy (-sy) cz (-sz) * T2ᵀ)
      = (S8 * T2) * Vs cx sx cy sy cz sz * (T2ᵀ * S8 * T2) *
          Vs cx (-sx) cy (-sy) cz (-sz) * T2ᵀ := by simp only [Matrix.mul_assoc]
    _ = T2 * (S8 * Vs cx sx cy sy cz sz * S8 * Vs cx (-sx) cy (-sy) cz (-sz)) * T2ᵀ := by
        rw [hS, hc]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, o1]

/-- **The backward statement.** `T1 V*(c, s) T1ᵀ V_R(c, s) = n 1`. -/
theorem backward_Vs (cx sx cy sy cz sz : ℝ) :
    T1 * Vs cx sx cy sy cz sz * T1ᵀ * VsR cx sx cy sy cz sz =
      ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
  have hT : T1ᵀ = -(T2ᵀ * S8) := by
    rw [T1, Matrix.transpose_neg, Matrix.transpose_mul, S8_symm]
  have key : T1 * Vs cx sx cy sy cz sz * T1ᵀ = S8 * VsR cx (-sx) cy (-sy) cz (-sz) * S8 := by
    calc T1 * Vs cx sx cy sy cz sz * T1ᵀ = S8 * (T2 * Vs cx sx cy sy cz sz * T2ᵀ) * S8 := by
          rw [hT, T1]
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = _ := by rw [parity_Vs]
  rw [key]
  exact reversal_VsR cx sx cy sy cz sz

/-- At `n = 1`: `T1 V* T1ᵀ = V_Rᵀ`, i.e. `T1 V* T1⁻¹ = V_R⁻¹`. -/
theorem backward_Vs_one (cx sx cy sy cz sz : ℝ)
    (hn : (cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2) = 1) :
    T1 * Vs cx sx cy sy cz sz * T1ᵀ = (VsR cx sx cy sy cz sz)ᵀ := by
  have h := backward_Vs cx sx cy sy cz sz
  obtain ⟨v1, v2⟩ := VsR_orth cx sx cy sy cz sz
  rw [hn, one_smul] at h v1 v2
  calc T1 * Vs cx sx cy sy cz sz * T1ᵀ
      = T1 * Vs cx sx cy sy cz sz * T1ᵀ * (VsR cx sx cy sy cz sz * (VsR cx sx cy sy cz sz)ᵀ) := by
        rw [v1, Matrix.mul_one]
    _ = (T1 * Vs cx sx cy sy cz sz * T1ᵀ * VsR cx sx cy sy cz sz) * (VsR cx sx cy sy cz sz)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul]

/-! ### 5. The pair over `ℂ` -/

open Physics.Matter.MeetingGivesMass

def cR (X : Matrix W8 W8 ℝ) : Matrix W8 W8 ℂ := X.map Complex.ofRealHom

theorem cR_mul (X Y : Matrix W8 W8 ℝ) : cR (X * Y) = cR X * cR Y := Matrix.map_mul
theorem cR_one : cR (1 : Matrix W8 W8 ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [cR, Matrix.one_apply, h]
theorem cR_transpose (X : Matrix W8 W8 ℝ) : cR Xᵀ = (cR X)ᵀ := by
  ext i j; simp [cR, Matrix.transpose_apply]

/-- **The tower's own pair has a mass shell.** `X = swap(T1)` on `8 + 8` over `ℂ`;
`U = diag(V*, V_R)` and `U' = diag(V*ᵀ, V_Rᵀ)` (its inverse at `n = 1`);
`W = (cos m - i sin m X) U`, `W' = U' (cos m + i sin m X)`: `W W' = 1` and
`W + W' = cos m (U + U')`. -/
theorem tower_pair_mass (cx sx cy sy cz sz m : ℝ)
    (hn : (cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2) = 1) :
    (Mt (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX (cR T1) (cR T1ᵀ)) *
        dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz))) *
      (dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ) *
        Mi (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX (cR T1) (cR T1ᵀ))) = 1 ∧
    Mt (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX (cR T1) (cR T1ᵀ)) *
        dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)) +
      dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ) *
        Mi (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX (cR T1) (cR T1ᵀ)) =
    (Real.cos m : ℂ) • (dblk (cR (Vs cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)) +
      dblk (cR (Vs cx sx cy sy cz sz)ᵀ) (cR (VsR cx sx cy sy cz sz)ᵀ)) := by
  obtain ⟨t1, t2⟩ := T1_orth
  obtain ⟨a1, a2⟩ := Vs_orth cx sx cy sy cz sz
  obtain ⟨b1, b2⟩ := VsR_orth cx sx cy sy cz sz
  rw [hn, one_smul] at a1 a2 b1 b2
  have hc := backward_Vs_one cx sx cy sy cz sz hn
  apply pair_mass (cR T1) (cR T1ᵀ) (cR (Vs cx sx cy sy cz sz)) (cR (Vs cx sx cy sy cz sz)ᵀ)
    (cR (VsR cx sx cy sy cz sz)) (cR (VsR cx sx cy sy cz sz)ᵀ) m
  · rw [← cR_mul, t2, cR_one]
  · rw [← cR_mul, t1, cR_one]
  · rw [← cR_mul, a1, cR_one]
  · rw [← cR_mul, a2, cR_one]
  · rw [← cR_mul, b1, cR_one]
  · rw [← cR_mul, b2, cR_one]
  · rw [← cR_mul, ← cR_mul, hc]

end

end Physics.Matter.RightHandIsBackward
