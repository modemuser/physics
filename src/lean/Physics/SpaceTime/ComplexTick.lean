import Mathlib
import Physics.SpaceTime.CombinedTick

/-!
# The complex tick: the obstruction, the right turns, and a two-dimensional coin

**Records:** CRY-705
**Shows:**
- *The obstruction* (`obstruction`, `no_complex_structure`, `no_complex_structure_unit`, `no_orthogonal_complex_structure`).
- *The right turns* (`Rx, Ry, Rz`, `Rn a b c = a Rx + b Ry + c Rz`, `R8 = diag(Rn, Rn)`).
- *The complex tick.* With `v = (1/2, …, 1/2)` (so `v·v = 2` and `S8 = v vᵀ - 1`, `S8_eq`), `u = R8 v`, the coin `S' = v vᵀ + u uᵀ - 1 = 2P - 1`, `P` the projector on `span{w, R8 w}`, `w = v/√2` (`coin_sq`, `coin_symm`), and `V'_n = Rev diag(A, B) S'` (`Vc`): `R8 V'_n = V'_n R8` (`Vc_comm`, a polynomial identity in the.
- *The rank dial.* With `Q = (1 + Rev) - (coin sum of rank-one lines)`: `Rev S' = 1 - Q` (`Rev_mul_coin`), `Q Q = 2 Q` (`Qm_sq`, `dial_real`, `dial_complex`: `Q/2` is a projector), `tr Q = 6` for the real coin `S8` (`trQ_real`: rank 3, `V*`) and `tr Q = 4` for the complex coin (`trQ_complex`: rank 2).
**Does not show:**
- The characteristic polynomial of the 4x4 complex form (run 1714, A1: `λ⁴ - (a+c)λ³ + 2i Im(ac) λ² + conj(a+c) λ - 1 = 0`) and the band law `(cos ω - C)(sin ω + n·g) = S n·h`; the frame equivalence `V_{uh, n'} = T_h V_{u,n} T_h⁻¹`; the cube symmetries (16, 8, 4, 2 by the direction `n`) and that `n = x` keeps the most;.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ComplexTick

open Matrix Physics.SpaceTime.CombinedTick

set_option linter.unusedSectionVars false

/-! ### 1. The obstruction -/

section Obstruction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coin_mulVec (a : ℝ) (v x : ι → ℝ) :
    (a • vecMulVec v v - 1 : Matrix ι ι ℝ) *ᵥ x = (a * (v ⬝ᵥ x)) • v - x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.one_mulVec]
  simp [smul_smul]

/-- If `J` commutes with `S = a v vᵀ - 1` (`a (v·v) = 2`), then `2 J v = a (v·Jv) v`. -/
theorem obstruction (a : ℝ) (v : ι → ℝ) (hv : a * (v ⬝ᵥ v) = 2) (J : Matrix ι ι ℝ)
    (hJ : J * (a • vecMulVec v v - 1) = (a • vecMulVec v v - 1) * J) :
    (2 : ℝ) • (J *ᵥ v) = (a * (v ⬝ᵥ J *ᵥ v)) • v := by
  have h := congrArg (fun M => M *ᵥ v) hJ
  simp only [← Matrix.mulVec_mulVec] at h
  rw [coin_mulVec, coin_mulVec, hv] at h
  have e : ((2 : ℝ) • v - v) = v := by module
  rw [e] at h
  have h' := congrArg (fun y => y + J *ᵥ v) h
  simp only [sub_add_cancel] at h'
  rw [two_smul]; exact h'

/-- `J² = -1` cannot commute with such a coin: `J v = μ v` forces `μ² = -1`. -/
theorem no_complex_structure (a : ℝ) (v : ι → ℝ) (hv : a * (v ⬝ᵥ v) = 2) (J : Matrix ι ι ℝ)
    (hJ2 : J * J = -1)
    (hJ : J * (a • vecMulVec v v - 1) = (a • vecMulVec v v - 1) * J) : False := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have h := obstruction a v hv J hJ
  set μ : ℝ := a * (v ⬝ᵥ J *ᵥ v) / 2 with hμ
  have hJv : J *ᵥ v = μ • v := by
    have : J *ᵥ v = (1/2 : ℝ) • ((2 : ℝ) • (J *ᵥ v)) := by module
    rw [this, h, smul_smul, hμ]; congr 1; ring
  have h2 : J *ᵥ (J *ᵥ v) = -v := by
    rw [Matrix.mulVec_mulVec, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hJv, Matrix.mulVec_smul, hJv, smul_smul] at h2
  have h3 : (μ * μ + 1) • v = 0 := by
    rw [add_smul, h2, one_smul, neg_add_cancel]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · nlinarith [mul_self_nonneg μ]
  · exact hv0 h4

/-- The coin `2 w wᵀ - 1` (`w` a unit vector) commutes with no `J` with `J² = -1`. -/
theorem no_complex_structure_unit (w : ι → ℝ) (hw : w ⬝ᵥ w = 1) (J : Matrix ι ι ℝ)
    (hJ2 : J * J = -1)
    (hJ : J * ((2 : ℝ) • vecMulVec w w - 1) = ((2 : ℝ) • vecMulVec w w - 1) * J) : False :=
  no_complex_structure 2 w (by rw [hw]; norm_num) J hJ2 hJ

/-- For `J` orthogonal and skew the same. -/
theorem no_orthogonal_complex_structure (w : ι → ℝ) (hw : w ⬝ᵥ w = 1) (J : Matrix ι ι ℝ)
    (hT : Jᵀ = -J) (hO : J * Jᵀ = 1)
    (hJ : J * ((2 : ℝ) • vecMulVec w w - 1) = ((2 : ℝ) • vecMulVec w w - 1) * J) : False := by
  have : J * J = -1 := by
    have e : J * J = -(J * Jᵀ) := by rw [hT]; simp
    rw [e, hO]
  exact no_complex_structure_unit w hw J this hJ

/-- Consequence for `Jw`: `J w = (wᵀ J w) w` (the statement before the contradiction). -/
theorem obstruction_unit (w : ι → ℝ) (hw : w ⬝ᵥ w = 1) (J : Matrix ι ι ℝ)
    (hJ : J * ((2 : ℝ) • vecMulVec w w - 1) = ((2 : ℝ) • vecMulVec w w - 1) * J) :
    J *ᵥ w = (w ⬝ᵥ J *ᵥ w) • w := by
  have h := obstruction 2 w (by rw [hw]; norm_num) J hJ
  have e : J *ᵥ w = (1/2 : ℝ) • ((2 : ℝ) • (J *ᵥ w)) := by module
  calc J *ᵥ w = (1/2 : ℝ) • ((2 : ℝ) • (J *ᵥ w)) := e
    _ = (w ⬝ᵥ J *ᵥ w) • w := by rw [h, smul_smul]; congr 1; ring

end Obstruction

/-! ### 2. The right turns -/

/-- Right products by `i, j, k` on `ℝ⁴ = ℍ` (basis `1, i, j, k`; the left turns `Lx, Ly, Lz` are left products). -/
def Rx : M4 := !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]
def Ry : M4 := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]
def Rz : M4 := !![0,0,0,-1; 0,0,1,0; 0,-1,0,0; 1,0,0,0]
/-- The right turn about the direction `(a, b, c)`. -/
def Rn (a b c : ℝ) : M4 := a • Rx + b • Ry + c • Rz

macro "r4" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Rx, Ry, Rz, Rn, Lx, Ly, Lz, Matrix.transpose_apply,
      Matrix.one_apply] <;> ring))

theorem R_sq : Rx * Rx = -1 ∧ Ry * Ry = -1 ∧ Rz * Rz = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> r4

theorem R_T : Rxᵀ = -Rx ∧ Ryᵀ = -Ry ∧ Rzᵀ = -Rz := by
  refine ⟨?_, ?_, ?_⟩ <;> r4

/-- The right turns anticommute in pairs (as `i, j, k` do from the right). -/
theorem R_anticomm : Rx * Ry + Ry * Rx = 0 ∧ Ry * Rz + Rz * Ry = 0 ∧ Rz * Rx + Rx * Rz = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> r4

theorem Rn_sq (a b c : ℝ) : Rn a b c * Rn a b c = (-(a^2 + b^2 + c^2)) • 1 := by r4

theorem Rn_T (a b c : ℝ) : (Rn a b c)ᵀ = -Rn a b c := by r4

/-- Left and right products commute: the three right turns with the three left turns (all nine). -/
theorem R_comm_L (a b c : ℝ) : Commute (Rn a b c) Lx ∧ Commute (Rn a b c) Ly ∧ Commute (Rn a b c) Lz := by
  refine ⟨?_, ?_, ?_⟩ <;> (show _ * _ = _ * _; r4)

theorem Rn_comm_F (a b c cc s : ℝ) :
    Commute (Rn a b c) (Fx cc s) ∧ Commute (Rn a b c) (Fy cc s) ∧ Commute (Rn a b c) (Fz cc s) := by
  obtain ⟨h1, h2, h3⟩ := R_comm_L a b c
  have key : ∀ L : M4, Commute (Rn a b c) L → Commute (Rn a b c) (cc • (1 : M4) - s • L) := by
    intro L hL
    exact (((Commute.one_right _).smul_right cc)).sub_right ((hL.smul_right s))
  exact ⟨key _ h1, key _ h2, key _ h3⟩

theorem Rn_comm_A (a b c cx sx cy sy cz sz : ℝ) : Commute (Rn a b c) (A cx sx cy sy cz sz) :=
  (((Rn_comm_F a b c cz sz).2.2).mul_right ((Rn_comm_F a b c cy sy).2.1)).mul_right
    ((Rn_comm_F a b c cx sx).1)

theorem Rn_comm_B (a b c cx sx cy sy cz sz : ℝ) : Commute (Rn a b c) (B cx sx cy sy cz sz) :=
  (((Rn_comm_F a b c cx sx).1).mul_right ((Rn_comm_F a b c cy sy).2.1)).mul_right
    ((Rn_comm_F a b c cz sz).2.2)

noncomputable section

/-- The right turn on both blocks of the eight links. -/
def R8 (a b c : ℝ) : Matrix W8 W8 ℝ := D2 (Rn a b c) (Rn a b c)

theorem R8_comm_Rev (a b c : ℝ) : Commute (R8 a b c) Rev := by
  show _ * _ = _ * _
  simp [R8, Rev, D2, Matrix.fromBlocks_multiply]

theorem R8_comm_D2 (a b c : ℝ) (X Y : M4) (hX : Commute (Rn a b c) X) (hY : Commute (Rn a b c) Y) :
    Commute (R8 a b c) (D2 X Y) := by
  show _ * _ = _ * _
  rw [R8, D2_mul, D2_mul, hX.eq, hY.eq]

theorem R8_comm_hops (a b c cx sx cy sy cz sz : ℝ) :
    Commute (R8 a b c) (D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) :=
  R8_comm_D2 a b c _ _ (Rn_comm_A a b c cx sx cy sy cz sz) (Rn_comm_B a b c cx sx cy sy cz sz)

theorem D2_neg (X Y : M4) : D2 (-X) (-Y) = -D2 X Y := by
  simp [D2, Matrix.fromBlocks_neg]

theorem D2_one : D2 (1 : M4) (1 : M4) = 1 := by
  simpa using D2_smul_one 1

theorem R8_sq (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) : R8 a b c * R8 a b c = -1 := by
  have : Rn a b c * Rn a b c = -1 := by rw [Rn_sq, h]; simp
  rw [R8, D2_mul, this, D2_neg, D2_one]

theorem R8_T (a b c : ℝ) : (R8 a b c)ᵀ = -R8 a b c := by
  rw [R8, D2_transpose, Rn_T, D2_neg]

end

/-! ### 3. The two-dimensional coin and the complex tick -/

section Coin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Cn R v = v vᵀ + (R v)(R v)ᵀ`, twice the projector on `span{v, R v}` when `v·v = 2`. -/
def Cn (R : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  vecMulVec v v + vecMulVec (R *ᵥ v) (R *ᵥ v)

section
variable (R : Matrix ι ι ℝ) (v : ι → ℝ) (hR2 : R * R = -1) (hRT : Rᵀ = -R)
  (hv : v ⬝ᵥ v = 2) (hRv : v ⬝ᵥ R *ᵥ v = 0)
include hR2 hRT hv hRv

theorem Ru_dot : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = 2 := by
  have h := dotProduct_transpose_mulVec R v (R *ᵥ v)
  rw [hRT, Matrix.neg_mulVec, Matrix.mulVec_mulVec, hR2, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, dotProduct_neg, neg_neg] at h
  rw [← h, hv]

theorem R_Ru : R *ᵥ (R *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, hR2, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem vecMul_R : v ᵥ* R = -(R *ᵥ v) := by
  rw [← Matrix.mulVec_transpose, hRT, Matrix.neg_mulVec]

theorem vecMul_R' : (R *ᵥ v) ᵥ* R = v := by
  rw [← Matrix.mulVec_transpose, hRT, Matrix.neg_mulVec, R_Ru R v hR2 hRT hv hRv, neg_neg]

theorem Cn_sq : Cn R v * Cn R v = (2 : ℝ) • Cn R v := by
  have h1 : (R *ᵥ v) ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hRv
  simp only [Cn, add_mul, mul_add, vecMulVec_mul_vecMulVec, hv, Ru_dot R v hR2 hRT hv hRv, hRv, h1,
    zero_smul, vecMulVec_zero, add_zero, zero_add, smul_add, vecMulVec_smul]

theorem Cn_symm : (Cn R v)ᵀ = Cn R v := by
  simp [Cn, Matrix.transpose_add, Matrix.transpose_vecMulVec]

theorem Cn_comm : Commute R (Cn R v) := by
  show _ * _ = _ * _
  simp only [Cn, mul_add, add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, R_Ru R v hR2 hRT hv hRv,
    vecMul_R R v hR2 hRT hv hRv, vecMul_R' R v hR2 hRT hv hRv, vecMulVec_neg, neg_vecMulVec]
  abel

end

/-- The coin `S' = 2P - 1 = Cn - 1`. -/
def Sc (R : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ := Cn R v - 1

theorem coin_sq (R : Matrix ι ι ℝ) (v : ι → ℝ) (hR2 : R * R = -1) (hRT : Rᵀ = -R)
    (hv : v ⬝ᵥ v = 2) (hRv : v ⬝ᵥ R *ᵥ v = 0) : Sc R v * Sc R v = 1 := by
  have := Cn_sq R v hR2 hRT hv hRv
  simp only [Sc, sub_mul, mul_sub, one_mul, mul_one, this]
  module

theorem coin_symm (R : Matrix ι ι ℝ) (v : ι → ℝ) (hR2 : R * R = -1) (hRT : Rᵀ = -R)
    (hv : v ⬝ᵥ v = 2) (hRv : v ⬝ᵥ R *ᵥ v = 0) : (Sc R v)ᵀ = Sc R v := by
  rw [Sc, Matrix.transpose_sub, Cn_symm R v hR2 hRT hv hRv, Matrix.transpose_one]

theorem coin_comm (R : Matrix ι ι ℝ) (v : ι → ℝ) (hR2 : R * R = -1) (hRT : Rᵀ = -R)
    (hv : v ⬝ᵥ v = 2) (hRv : v ⬝ᵥ R *ᵥ v = 0) : Commute R (Sc R v) :=
  (Cn_comm R v hR2 hRT hv hRv).sub_right (Commute.one_right R)

end Coin


/-! ### 4. The coin of the repo's tick on the eight links, and `V'_n` -/

noncomputable section

/-- `v = (1/2, …, 1/2)` on the eight links: `v·v = 2`, `v vᵀ = J8/4`; `w = v/√2` is the unit coin vector. -/
def v8 : W8 → ℝ := Sum.elim (fun _ => 1/2) (fun _ => 1/2)

theorem v8_dot : v8 ⬝ᵥ v8 = 2 := by
  simp [v8, dotProduct]; norm_num

/-- `S8 = v vᵀ - 1 = 2 w wᵀ - 1`. -/
theorem S8_eq : S8 = (1 : ℝ) • vecMulVec v8 v8 - 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [S8, J8, v8, Matrix.one_apply, vecMulVec_apply] <;> norm_num

theorem S8_eq' : S8 = (2 : ℝ) • vecMulVec (fun i => v8 i / Real.sqrt 2) (fun i => v8 i / Real.sqrt 2) - 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  rw [S8_eq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  field_simp
  rw [h2]
  ring

theorem v8_Rdot (a b c : ℝ) : v8 ⬝ᵥ R8 a b c *ᵥ v8 = 0 := by
  simp [v8, R8, D2, Rn, Rx, Ry, Rz, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fin.sum_univ_four]
  ring

/-- The right turn does not commute with the real coin: obstruction (1) on the eight links. -/
theorem R8_not_comm_S8 (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) :
    ¬ Commute (R8 a b c) S8 := by
  intro hc
  apply no_complex_structure 1 v8 (by rw [v8_dot]; norm_num) (R8 a b c) (R8_sq a b c h)
  rw [← S8_eq]
  exact hc.eq

/-- The complex coin `S' = 2P - 1`, `P` the projector on `span{w, R8 w}`. -/
def Sn (a b c : ℝ) : Matrix W8 W8 ℝ := Sc (R8 a b c) v8

/-- The complex tick `V'_n = Rev diag(A, B) S'`. -/
def Vc (a b c cx sx cy sy cz sz : ℝ) : Matrix W8 W8 ℝ :=
  Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * Sn a b c

theorem Sn_sq (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) : Sn a b c * Sn a b c = 1 :=
  coin_sq _ _ (R8_sq a b c h) (R8_T a b c) v8_dot (v8_Rdot a b c)

theorem Sn_symm (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) : (Sn a b c)ᵀ = Sn a b c :=
  coin_symm _ _ (R8_sq a b c h) (R8_T a b c) v8_dot (v8_Rdot a b c)

theorem Sn_comm (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) : Commute (R8 a b c) (Sn a b c) :=
  coin_comm _ _ (R8_sq a b c h) (R8_T a b c) v8_dot (v8_Rdot a b c)

/-- **The complex tick commutes with the right turn**, for every momentum: `[R8, V'_n] = 0` as a polynomial
identity in `c_a, s_a` (no relation among them; the unit direction `a² + b² + c² = 1`). -/
theorem Vc_comm (a b c cx sx cy sy cz sz : ℝ) (h : a^2 + b^2 + c^2 = 1) :
    R8 a b c * Vc a b c cx sx cy sy cz sz = Vc a b c cx sx cy sy cz sz * R8 a b c :=
  (((R8_comm_Rev a b c).mul_right (R8_comm_hops a b c cx sx cy sy cz sz)).mul_right
    (Sn_comm a b c h)).eq

/-- `M M^T = M^T M = n 1` for `M = Rev diag(A, B)`, `n = Π (c_a² + s_a²)`. -/
theorem M_orth (cx sx cy sy cz sz : ℝ) :
    (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) *
      (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz))ᵀ =
        ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 ∧
    (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz))ᵀ *
      (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) =
        ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
  obtain ⟨a1, a2, b1, b2⟩ := AB_orth cx sx cy sy cz sz
  have d1 : D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) *
      (D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz))ᵀ =
        ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
    rw [D2_transpose, D2_mul, a1, b1, D2_smul_one]
  have d2 : (D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz))ᵀ *
      D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) =
        ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
    rw [D2_transpose, D2_mul, a2, b2, D2_smul_one]
  constructor
  · rw [Matrix.transpose_mul, Rev_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (D2 _ _), d1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Rev_sq]
  · rw [Matrix.transpose_mul, Rev_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rev, Rev_sq,
      Matrix.one_mul, d2]

theorem orth_aux (M S : Matrix W8 W8 ℝ) (n : ℝ) (hS : S * S = 1) (hT : Sᵀ = S)
    (m1 : M * Mᵀ = n • 1) (m2 : Mᵀ * M = n • 1) :
    (M * S) * (M * S)ᵀ = n • 1 ∧ (M * S)ᵀ * (M * S) = n • 1 := by
  constructor
  · rw [Matrix.transpose_mul, hT]
    calc M * S * (S * Mᵀ) = M * (S * S) * Mᵀ := by simp only [Matrix.mul_assoc]
      _ = n • 1 := by rw [hS, Matrix.mul_one, m1]
  · rw [Matrix.transpose_mul, hT]
    calc S * Mᵀ * (M * S) = S * (Mᵀ * M) * S := by simp only [Matrix.mul_assoc]
      _ = n • 1 := by rw [m2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS]

/-- **The complex tick is orthogonal up to the norm**: `V' V'ᵀ = V'ᵀ V' = n 1`. -/
theorem Vc_orth (a b c cx sx cy sy cz sz : ℝ) (h : a^2 + b^2 + c^2 = 1) :
    Vc a b c cx sx cy sy cz sz * (Vc a b c cx sx cy sy cz sz)ᵀ =
      ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 ∧
    (Vc a b c cx sx cy sy cz sz)ᵀ * Vc a b c cx sx cy sy cz sz =
      ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
  obtain ⟨m1, m2⟩ := M_orth cx sx cy sy cz sz
  exact orth_aux _ _ _ (Sn_sq a b c h) (Sn_symm a b c h) m1 m2

theorem Vc_orthogonal (a b c cx sx cy sy cz sz : ℝ) (h : a^2 + b^2 + c^2 = 1)
    (hx : cx^2 + sx^2 = 1) (hy : cy^2 + sy^2 = 1) (hz : cz^2 + sz^2 = 1) :
    Vc a b c cx sx cy sy cz sz * (Vc a b c cx sx cy sy cz sz)ᵀ = 1 ∧
    (Vc a b c cx sx cy sy cz sz)ᵀ * Vc a b c cx sx cy sy cz sz = 1 := by
  obtain ⟨h1, h2⟩ := Vc_orth a b c cx sx cy sy cz sz h
  rw [hx, hy, hz] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩


/-- `V'` for the direction `x` of the right turn (`a = 1, b = c = 0`), in the repo's frame; in the frame with
coin vector `1` this is the direction `n'' = y` of run 1714. -/
def Vcx (cx sx cy sy cz sz : ℝ) : Matrix W8 W8 ℝ := Vc 1 0 0 cx sx cy sy cz sz

theorem Vcx_comm (cx sx cy sy cz sz : ℝ) :
    R8 1 0 0 * Vcx cx sx cy sy cz sz = Vcx cx sx cy sy cz sz * R8 1 0 0 :=
  Vc_comm 1 0 0 _ _ _ _ _ _ (by norm_num)

theorem comm_cancel (R M S : Matrix W8 W8 ℝ) (hM : R * M = M * R) (hMo : Mᵀ * M = 1)
    (h : R * (M * S) = (M * S) * R) : Commute R S := by
  have e : M * (R * S) = M * (S * R) := by
    calc M * (R * S) = (M * R) * S := (Matrix.mul_assoc _ _ _).symm
      _ = (R * M) * S := by rw [hM]
      _ = R * (M * S) := Matrix.mul_assoc _ _ _
      _ = (M * S) * R := h
      _ = M * (S * R) := Matrix.mul_assoc _ _ _
  have := congrArg (fun X => Mᵀ * X) e
  simp only [← Matrix.mul_assoc, hMo, Matrix.one_mul] at this
  exact this

/-- The right turn commutes with the hops and with `Rev`, but NOT with the real tick `V*`. -/
theorem R8_not_comm_Vs (a b c cx sx cy sy cz sz : ℝ) (h : a^2 + b^2 + c^2 = 1)
    (hx : cx^2 + sx^2 = 1) (hy : cy^2 + sy^2 = 1) (hz : cz^2 + sz^2 = 1) :
    ¬ Commute (R8 a b c) (Vs cx sx cy sy cz sz) := by
  intro hc
  obtain ⟨m1, m2⟩ := M_orth cx sx cy sy cz sz
  rw [hx, hy, hz] at m1 m2
  simp only [one_mul, one_smul] at m1 m2
  have hM : Commute (R8 a b c) (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) :=
    (R8_comm_Rev a b c).mul_right (R8_comm_hops a b c cx sx cy sy cz sz)
  apply R8_not_comm_S8 a b c h
  have h1 : R8 a b c * ((Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) * S8) =
      ((Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) * S8) * R8 a b c := hc.eq
  exact comm_cancel _ _ _ hM.eq m2 h1

/-! ### 5. The rank dial -/

/-- `Q = (1 + Rev) - C` (twice the meeting projector `P_-`, the symmetric vectors outside the coin). -/
def Qm (C : Matrix W8 W8 ℝ) : Matrix W8 W8 ℝ := (1 + Rev) - C

/-- `Rev S' = 1 - Q`: the reversal turns the coin into `1 - 2 P_-`. -/
theorem Rev_mul_coin (C : Matrix W8 W8 ℝ) (h : Rev * C = C) : Rev * (C - 1) = 1 - Qm C := by
  rw [Qm, mul_sub, h, Matrix.mul_one]; abel

theorem Qm_sq (C : Matrix W8 W8 ℝ) (h : Rev * C = C) (h' : C * Rev = C) (hC : C * C = (2 : ℝ) • C) :
    Qm C * Qm C = (2 : ℝ) • Qm C := by
  have e1 : Rev * Rev = 1 := Rev_sq
  have e2 : C * C = (2 : ℝ) • C := hC
  simp only [Qm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, h, h', e1, e2]
  module

theorem Rev_v8 : Rev *ᵥ v8 = v8 := by
  ext i
  rcases i with i | i <;>
    simp [Rev, v8, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.one_apply] <;> norm_num

theorem vecMul_Rev (x : W8 → ℝ) : x ᵥ* Rev = Rev *ᵥ x := by
  rw [← Matrix.mulVec_transpose, Rev_transpose]

theorem Rev_Cn (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) :
    Rev * Cn (R8 a b c) v8 = Cn (R8 a b c) v8 ∧ Cn (R8 a b c) v8 * Rev = Cn (R8 a b c) v8 := by
  have hu : Rev *ᵥ (R8 a b c *ᵥ v8) = R8 a b c *ᵥ v8 := by
    rw [Matrix.mulVec_mulVec, ← (R8_comm_Rev a b c).eq, ← Matrix.mulVec_mulVec, Rev_v8]
  constructor
  · simp only [Cn, mul_add, Matrix.mul_vecMulVec, Rev_v8, hu]
  · simp only [Cn, add_mul, Matrix.vecMulVec_mul, vecMul_Rev, Rev_v8, hu]

/-- Complex coin: `Rev S' = 1 - Q`, `Q² = 2Q`. -/
theorem dial_complex (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) :
    Rev * Sn a b c = 1 - Qm (Cn (R8 a b c) v8) ∧
    Qm (Cn (R8 a b c) v8) * Qm (Cn (R8 a b c) v8) = (2 : ℝ) • Qm (Cn (R8 a b c) v8) := by
  obtain ⟨r1, r2⟩ := Rev_Cn a b c h
  exact ⟨Rev_mul_coin _ r1, Qm_sq _ r1 r2
    (Cn_sq _ _ (R8_sq a b c h) (R8_T a b c) v8_dot (v8_Rdot a b c))⟩

/-- Real coin `S8 = v vᵀ - 1`: `Rev S8 = 1 - Q`, `Q² = 2Q` as well. -/
theorem dial_real :
    Rev * S8 = 1 - Qm (vecMulVec v8 v8) ∧
    Qm (vecMulVec v8 v8) * Qm (vecMulVec v8 v8) = (2 : ℝ) • Qm (vecMulVec v8 v8) := by
  have r1 : Rev * vecMulVec v8 v8 = vecMulVec v8 v8 := by rw [Matrix.mul_vecMulVec, Rev_v8]
  have r2 : vecMulVec v8 v8 * Rev = vecMulVec v8 v8 := by rw [Matrix.vecMulVec_mul, vecMul_Rev, Rev_v8]
  have r3 : vecMulVec v8 v8 * vecMulVec v8 v8 = (2 : ℝ) • vecMulVec v8 v8 := by
    rw [vecMulVec_mul_vecMulVec, v8_dot, vecMulVec_smul]
  refine ⟨?_, Qm_sq _ r1 r2 r3⟩
  have := Rev_mul_coin _ r1
  rw [S8_eq, one_smul]; exact this

theorem trace_Rev : Matrix.trace Rev = 0 := by
  simp [Matrix.trace, Rev, Fintype.sum_sum_type, Matrix.fromBlocks]

theorem trace_one : Matrix.trace (1 : Matrix W8 W8 ℝ) = 8 := by
  simp [Matrix.trace]

theorem trace_vv (x : W8 → ℝ) : Matrix.trace (vecMulVec x x) = x ⬝ᵥ x := by
  simp [Matrix.trace, vecMulVec_apply, dotProduct]

/-- Rank 3 of `P_-` for the real coin: `tr Q = 6`, so `tr (Q/2) = 3`. -/
theorem trQ_real : Matrix.trace (Qm (vecMulVec v8 v8)) = 6 := by
  simp [Qm, Matrix.trace_sub, Matrix.trace_add, trace_Rev, trace_one, trace_vv, v8_dot]; norm_num

/-- Rank 2 of `P_-` for the complex coin: `tr Q = 4`, so `tr (Q/2) = 2`. -/
theorem trQ_complex (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) :
    Matrix.trace (Qm (Cn (R8 a b c) v8)) = 4 := by
  simp [Qm, Cn, Matrix.trace_sub, Matrix.trace_add, trace_Rev, trace_one, trace_vv, v8_dot,
    Ru_dot _ _ (R8_sq a b c h) (R8_T a b c) v8_dot (v8_Rdot a b c)]
  norm_num

/-- The four right-turn lines `v, Rx v, Ry v, Rz v`. -/
def C4 : Matrix W8 W8 ℝ :=
  vecMulVec v8 v8 + vecMulVec (R8 1 0 0 *ᵥ v8) (R8 1 0 0 *ᵥ v8) +
    vecMulVec (R8 0 1 0 *ᵥ v8) (R8 0 1 0 *ᵥ v8) + vecMulVec (R8 0 0 1 *ᵥ v8) (R8 0 0 1 *ᵥ v8)

theorem C4_eq : C4 = 1 + Rev := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [C4, vecMulVec_apply, v8, R8, D2, Rn, Rx, Ry, Rz, Matrix.mulVec, dotProduct, Rev,
      Matrix.fromBlocks, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

/-- Coin of rank 4 (all four lines): `S' = Rev`. -/
theorem coin4_eq_Rev : C4 - 1 = Rev := by rw [C4_eq]; abel

/-- The tick with the rank-4 coin: `Rev D Rev = diag(B, A)`, two decoupled blocks, orthogonal up to the norm. -/
theorem V_rank4 (cx sx cy sy cz sz : ℝ) :
    Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (C4 - 1) =
      D2 (B cx sx cy sy cz sz) (A cx sx cy sy cz sz) ∧
    D2 (B cx sx cy sy cz sz) (A cx sx cy sy cz sz) *
      (D2 (B cx sx cy sy cz sz) (A cx sx cy sy cz sz))ᵀ =
        ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
  obtain ⟨a1, a2, b1, b2⟩ := AB_orth cx sx cy sy cz sz
  refine ⟨by rw [coin4_eq_Rev, Rev_D2_Rev], ?_⟩
  rw [D2_transpose, D2_mul, a1, b1, D2_smul_one]

/-- The tick with the rank-0 coin (no line): `S' = -1`, `V = -Rev D`, orthogonal up to the norm. -/
theorem V_rank0 (cx sx cy sy cz sz : ℝ) :
    Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (-1) =
      -(Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)) ∧
    (-(Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz))) *
      (-(Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)))ᵀ =
        ((cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2)) • 1 := by
  refine ⟨by simp, ?_⟩
  rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact (M_orth cx sx cy sy cz sz).1

end

end Physics.SpaceTime.ComplexTick