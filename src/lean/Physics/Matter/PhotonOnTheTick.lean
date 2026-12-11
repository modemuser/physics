import Mathlib
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.ComplexTick
import Physics.SpaceTime.BellOnThePair
import Physics.Matter.LightFromSpinOne
import Physics.SpaceTime.GroupSpeedBoundOnTheWalk

/-!
# Photon on the tick: exact axis dispersion `ω = |p|`, helicity `J`, and polarisation splitting

**Records:** CRY-804
**Shows:**
- **Axis specialization of the massless tick (`axisVs`, `axisVs_p`) and `2 + 6` orthogonal decomposition (`Pstat`, `Pmov`):**
- On any coordinate axis `a : Fin 3` (`0 = x, 1 = y, 2 = z`), `axisVs a c s` specializes `CombinedTick.Vs` to `(c, s)` along axis `a` and `(1, 0)` on the other two axes (`axisVs_p a p` takes `c = cos p, s = sin p`). Algebraically, `axisVs a c s = (c • Rev - s • J0 a) * S8` (`axisVs_eq`).
- With `J0 a := BellOnThePair.Jh (axisL a) = Rev * stage (axisL a) (axisL a)` (`J0_sq : J0 a * J0 a = -1`, `J0_t : (J0 a)ᵀ = -J0 a`) and `u8 a := J0 a *ᵥ ComplexTick.v8`: `Pstat a := (1 / 2 : ℝ) • ComplexTick.Cn (J0 a) ComplexTick.v8` and `Pmov a := 1 - Pstat a` are symmetric orthogonal projectors of trace `2` and `6`.
- **Helicity `Jmov` from the tick itself and obstruction for unprojected `J0`:**
- Define `Jmov a := Pmov a * J0 a` (`= J0 a * Pmov a = Pmov a * J0 a * Pmov a`). Then `Jmov a` is skew-symmetric (`Jmov_t`), satisfies `Jmov a * Jmov a = -Pmov a` (`Jmov_sq`) and `Jmov a * Jmov a * Jmov a = -Jmov a` (`Jmov_cube`, tick-side analogue of `LightFromSpinOne.Sk_cube`), and **commutes with `axisVs a c s` for.
**Does not show:**
- Off-axis dispersion and off-axis `J(k)` (away from coordinate axes, `V` has nonzero `O(k²)` dispersion and `J(k)` only approaches `Pmov (Rev k̂·L) Pmov` at small `k`).
- Any derivation of `LightFromSpinOne.maxwell_iff` (`ω F = c (S·k) F`) from `CombinedTick.Vs` (only the algebraic parallel `LightFromSpinOne.Sk_cube` vs `Jmov_cube` is noted).
- Multi-particle photon Fock space, creation/annihilation, or wavepacket dynamics. None (no extra hypotheses on `photon_on_the_tick`; universal over `a : Fin 3`, `p c s : ℝ`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.PhotonOnTheTick

open Matrix Real Complex
open Physics.SpaceTime Physics.Matter Physics.Tick
open Physics.SpaceTime.CombinedTick

set_option linter.unusedSectionVars false

noncomputable section

/-! ### 1. Axis specialization and the `2 + 6` static/moving decomposition -/

/-- Left quaternion turn along coordinate axis `a : Fin 3` (`0 = x, 1 = y, 2 = z`). -/
def axisL (a : Fin 3) : M4 := ![Lx, Ly, Lz] a

/-- Right quaternion turn along coordinate axis `a : Fin 3` (`ComplexTick.Rx, Ry, Rz`). -/
def axisR (a : Fin 3) : M4 := ![ComplexTick.Rx, ComplexTick.Ry, ComplexTick.Rz] a

/-- Massless tick `CombinedTick.Vs` specialized to coordinate axis `a : Fin 3` with parameters `c, s`. -/
def axisVs (a : Fin 3) (c s : ℝ) : Matrix W8 W8 ℝ :=
  match a with
  | 0 => Vs c s 1 0 1 0
  | 1 => Vs 1 0 c s 1 0
  | 2 => Vs 1 0 1 0 c s

/-- Massless tick `axisVs` at momentum parameter `p` (`c = cos p, s = sin p`, where `p = k_a / 2`). -/
def axisVs_p (a : Fin 3) (p : ℝ) : Matrix W8 W8 ℝ :=
  axisVs a (Real.cos p) (Real.sin p)

/-- Unprojected helicity generator `Rev * D2 (axisL a) (axisL a)` (`BellOnThePair.Jh`). -/
def J0 (a : Fin 3) : Matrix W8 W8 ℝ := BellOnThePair.Jh (axisL a)

/-- Unprojected right-turn helicity generator `Rev * D2 (axisR a) (axisR a)`. -/
def JR0 (a : Fin 3) : Matrix W8 W8 ℝ := BellOnThePair.Jh (axisR a)

/-- Adjoint involution `D2 (-L_a R_a, -L_a R_a)` on coordinate axis `a`. -/
def Eaxis (a : Fin 3) : Matrix W8 W8 ℝ :=
  D2 (-(axisL a * axisR a)) (-(axisL a * axisR a))

/-- The rotated coin vector `J0 a *ᵥ v8`. -/
def u8 (a : Fin 3) : W8 → ℝ := J0 a *ᵥ ComplexTick.v8

/-- Rank-2 orthogonal projector onto `span{v8, J0 a *ᵥ v8}`, built with `ComplexTick.Cn`. -/
def Pstat (a : Fin 3) : Matrix W8 W8 ℝ :=
  (1 / 2 : ℝ) • ComplexTick.Cn (J0 a) ComplexTick.v8

/-- Rank-6 orthogonal projector onto the moving subspace. -/
def Pmov (a : Fin 3) : Matrix W8 W8 ℝ := 1 - Pstat a

/-- Projector onto the `Rev = -1` 4-dimensional light-cone subspace. -/
def PrevMinus : Matrix W8 W8 ℝ := (1 / 2 : ℝ) • (1 - Rev)

/-- Projector onto the `Rev = +1` 4-dimensional subspace. -/
def PrevPlus : Matrix W8 W8 ℝ := (1 / 2 : ℝ) • (1 + Rev)

/-- Moving-band helicity operator on axis `a`: `Pmov a * J0 a`. -/
def Jmov (a : Fin 3) : Matrix W8 W8 ℝ := Pmov a * J0 a

/-- Projected right-turn helicity operator on axis `a`. -/
def JRmov (a : Fin 3) : Matrix W8 W8 ℝ := Pmov a * JR0 a * Pmov a

/-- Projected adjoint involution on axis `a`. -/
def Emov (a : Fin 3) : Matrix W8 W8 ℝ := Pmov a * Eaxis a * Pmov a

lemma axisL_sq (a : Fin 3) : axisL a * axisL a = -1 := by
  fin_cases a
  · exact L_sq.1
  · exact L_sq.2.1
  · exact L_sq.2.2

lemma axisL_t (a : Fin 3) : (axisL a)ᵀ = -axisL a := by
  fin_cases a
  · exact Lt.1
  · exact Lt.2.1
  · exact Lt.2.2

lemma axisR_sq (a : Fin 3) : axisR a * axisR a = -1 := by
  fin_cases a
  · exact ComplexTick.R_sq.1
  · exact ComplexTick.R_sq.2.1
  · exact ComplexTick.R_sq.2.2

lemma axisR_t (a : Fin 3) : (axisR a)ᵀ = -axisR a := by
  fin_cases a
  · exact ComplexTick.R_T.1
  · exact ComplexTick.R_T.2.1
  · exact ComplexTick.R_T.2.2

theorem J0_sq (a : Fin 3) : J0 a * J0 a = -1 :=
  BellOnThePair.Jh_sq (axisL a) (axisL_sq a)

theorem J0_t (a : Fin 3) : (J0 a)ᵀ = -J0 a :=
  BellOnThePair.Jh_t (axisL a) (axisL_t a)

theorem JR0_sq (a : Fin 3) : JR0 a * JR0 a = -1 :=
  BellOnThePair.Jh_sq (axisR a) (axisR_sq a)

theorem JR0_t (a : Fin 3) : (JR0 a)ᵀ = -JR0 a :=
  BellOnThePair.Jh_t (axisR a) (axisR_t a)

theorem v8_dot_u8 (a : Fin 3) : ComplexTick.v8 ⬝ᵥ u8 a = 0 := by
  have h : ComplexTick.v8 ⬝ᵥ (J0 a *ᵥ ComplexTick.v8) =
      -(ComplexTick.v8 ⬝ᵥ (J0 a *ᵥ ComplexTick.v8)) := by
    calc ComplexTick.v8 ⬝ᵥ (J0 a *ᵥ ComplexTick.v8)
        = (ComplexTick.v8 ᵥ* J0 a) ⬝ᵥ ComplexTick.v8 := Matrix.dotProduct_mulVec _ _ _
      _ = (-(J0 a *ᵥ ComplexTick.v8)) ⬝ᵥ ComplexTick.v8 := by
          rw [← Matrix.mulVec_transpose, J0_t a, Matrix.neg_mulVec]
      _ = -(ComplexTick.v8 ⬝ᵥ (J0 a *ᵥ ComplexTick.v8)) := by
          rw [neg_dotProduct, dotProduct_comm]
  unfold u8
  linarith

theorem u8_dot (a : Fin 3) : u8 a ⬝ᵥ u8 a = 2 :=
  ComplexTick.Ru_dot (J0 a) ComplexTick.v8 (J0_sq a) (J0_t a) ComplexTick.v8_dot (v8_dot_u8 a)

theorem Pstat_sq (a : Fin 3) : Pstat a * Pstat a = Pstat a := by
  unfold Pstat
  have hcn := ComplexTick.Cn_sq (J0 a) ComplexTick.v8 (J0_sq a) (J0_t a)
    ComplexTick.v8_dot (v8_dot_u8 a)
  rw [Matrix.smul_mul, Matrix.mul_smul, hcn, smul_smul, smul_smul]
  congr 1; norm_num

theorem Pstat_symm (a : Fin 3) : (Pstat a)ᵀ = Pstat a := by
  unfold Pstat
  rw [Matrix.transpose_smul,
    ComplexTick.Cn_symm (J0 a) ComplexTick.v8 (J0_sq a) (J0_t a) ComplexTick.v8_dot (v8_dot_u8 a)]

theorem Pstat_trace (a : Fin 3) : Matrix.trace (Pstat a) = 2 := by
  unfold Pstat ComplexTick.Cn
  rw [Matrix.trace_smul, Matrix.trace_add, ComplexTick.trace_vv, ComplexTick.trace_vv,
    ComplexTick.v8_dot]
  have hu : J0 a *ᵥ ComplexTick.v8 ⬝ᵥ J0 a *ᵥ ComplexTick.v8 = 2 := u8_dot a
  rw [hu]; norm_num

theorem Pmov_sq (a : Fin 3) : Pmov a * Pmov a = Pmov a := by
  unfold Pmov
  have h := Pstat_sq a
  calc (1 - Pstat a) * (1 - Pstat a)
      = 1 - Pstat a - Pstat a + Pstat a * Pstat a := by noncomm_ring
    _ = 1 - Pstat a := by rw [h]; abel

theorem Pmov_symm (a : Fin 3) : (Pmov a)ᵀ = Pmov a := by
  unfold Pmov
  rw [Matrix.transpose_sub, Matrix.transpose_one, Pstat_symm a]

theorem Pmov_trace (a : Fin 3) : Matrix.trace (Pmov a) = 6 := by
  unfold Pmov
  rw [Matrix.trace_sub, ComplexTick.trace_one, Pstat_trace a]
  norm_num

theorem Pstat_mul_Pmov (a : Fin 3) : Pstat a * Pmov a = 0 := by
  unfold Pmov
  rw [Matrix.mul_sub, Matrix.mul_one, Pstat_sq a, sub_self]

theorem Pmov_mul_Pstat (a : Fin 3) : Pmov a * Pstat a = 0 := by
  unfold Pmov
  rw [Matrix.sub_mul, Matrix.one_mul, Pstat_sq a, sub_self]

theorem J0_comm_Pstat (a : Fin 3) : Commute (J0 a) (Pstat a) := by
  unfold Pstat
  exact (ComplexTick.Cn_comm (J0 a) ComplexTick.v8 (J0_sq a) (J0_t a)
    ComplexTick.v8_dot (v8_dot_u8 a)).smul_right (1 / 2)

theorem J0_comm_Pmov (a : Fin 3) : Commute (J0 a) (Pmov a) :=
  (Commute.one_right (J0 a)).sub_right (J0_comm_Pstat a)

theorem Jmov_eq_J0_Pmov (a : Fin 3) : Jmov a = J0 a * Pmov a :=
  (J0_comm_Pmov a).eq.symm

theorem Jmov_eq_PJP (a : Fin 3) : Jmov a = Pmov a * J0 a * Pmov a := by
  unfold Jmov
  rw [Matrix.mul_assoc, (J0_comm_Pmov a).eq, ← Matrix.mul_assoc, Pmov_sq a]

theorem Jmov_t (a : Fin 3) : (Jmov a)ᵀ = -Jmov a := by
  have h1 : (Pmov a * J0 a)ᵀ = -(J0 a * Pmov a) := by
    rw [Matrix.transpose_mul, J0_t a, Pmov_symm a, Matrix.neg_mul]
  calc (Jmov a)ᵀ = -(J0 a * Pmov a) := h1
    _ = -Jmov a := by rw [← Jmov_eq_J0_Pmov a]

theorem Jmov_sq (a : Fin 3) : Jmov a * Jmov a = -Pmov a := by
  calc Jmov a * Jmov a = (Pmov a * J0 a) * (J0 a * Pmov a) := by
          rw [← Jmov_eq_J0_Pmov a]; rfl
    _ = Pmov a * (J0 a * J0 a) * Pmov a := by simp only [Matrix.mul_assoc]
    _ = -Pmov a := by rw [J0_sq a, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Pmov_sq a]

theorem Jmov_cube (a : Fin 3) : Jmov a * Jmov a * Jmov a = -Jmov a := by
  rw [Jmov_sq a, Matrix.neg_mul]
  unfold Jmov
  rw [← Matrix.mul_assoc, Pmov_sq a]

theorem Jmov_mul_Pstat (a : Fin 3) : Jmov a * Pstat a = 0 := by
  rw [Jmov_eq_J0_Pmov a, Matrix.mul_assoc, Pmov_mul_Pstat a, Matrix.mul_zero]

theorem Pstat_mul_Jmov (a : Fin 3) : Pstat a * Jmov a = 0 := by
  unfold Jmov
  rw [← Matrix.mul_assoc, Pstat_mul_Pmov a, Matrix.zero_mul]

/-! ### 2. Exact algebraic structure of `axisVs a c s` -/

lemma F_one_zero : Fx 1 0 = (1 : M4) ∧ Fy 1 0 = (1 : M4) ∧ Fz 1 0 = (1 : M4) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fx, Fy, Fz]

theorem axisVs_eq (a : Fin 3) (c s : ℝ) :
    axisVs a c s = (c • Rev - s • J0 a) * S8 := by
  have h10 := F_one_zero
  have hAB : ∀ X : M4, Rev * D2 (c • (1 : M4) - s • X) (c • (1 : M4) - s • X) =
      c • Rev - s • BellOnThePair.Jh X := by
    intro X
    have hd : D2 (c • (1 : M4) - s • X) (c • (1 : M4) - s • X) =
        c • (1 : Matrix W8 W8 ℝ) - s • D2 X X := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [D2, Matrix.fromBlocks, Matrix.one_apply]
    rw [hd, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    rfl
  fin_cases a
  · simp [axisVs, Vs, A, B, h10.2.1, h10.2.2, Fx, axisL, J0, hAB]
  · simp [axisVs, Vs, A, B, h10.1, h10.2.2, Fy, axisL, J0, hAB]
  · simp [axisVs, Vs, A, B, h10.1, h10.2.1, Fz, axisL, J0, hAB]

theorem Rev_comm_J0 (a : Fin 3) : Commute Rev (J0 a) := by
  show Rev * (Rev * D2 (axisL a) (axisL a)) = (Rev * D2 (axisL a) (axisL a)) * Rev
  rw [Matrix.mul_assoc Rev (D2 (axisL a) (axisL a)), BellOnThePair.Rev_D2_comm (axisL a),
    ← Matrix.mul_assoc, BellOnThePair.Rev_D2_comm (axisL a)]

theorem Rev_u8 (a : Fin 3) : Rev *ᵥ u8 a = u8 a := by
  unfold u8
  rw [Matrix.mulVec_mulVec, (Rev_comm_J0 a).eq, ← Matrix.mulVec_mulVec, ComplexTick.Rev_v8]

theorem Rev_comm_Pstat (a : Fin 3) : Rev * Pstat a = Pstat a ∧ Pstat a * Rev = Pstat a := by
  have hu : Rev *ᵥ (J0 a *ᵥ ComplexTick.v8) = J0 a *ᵥ ComplexTick.v8 := Rev_u8 a
  unfold Pstat ComplexTick.Cn
  rw [Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · congr 1
    rw [Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, ComplexTick.Rev_v8, hu]
  · congr 1
    rw [Matrix.add_mul, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
      ComplexTick.vecMul_Rev, ComplexTick.vecMul_Rev, ComplexTick.Rev_v8, hu]

theorem Rev_comm_Pmov (a : Fin 3) : Commute Rev (Pmov a) := by
  show Rev * (1 - Pstat a) = (1 - Pstat a) * Rev
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    (Rev_comm_Pstat a).1, (Rev_comm_Pstat a).2]

theorem S8_v8 : S8 *ᵥ ComplexTick.v8 = ComplexTick.v8 := by
  rw [ComplexTick.S8_eq, ComplexTick.coin_mulVec, ComplexTick.v8_dot]
  module

theorem S8_u8 (a : Fin 3) : S8 *ᵥ u8 a = -u8 a := by
  rw [ComplexTick.S8_eq, ComplexTick.coin_mulVec, v8_dot_u8 a]
  module

theorem S8_comm_Pstat (a : Fin 3) : Commute S8 (Pstat a) := by
  unfold Pstat ComplexTick.Cn
  apply Commute.smul_right
  have hv : ComplexTick.v8 ᵥ* S8 = ComplexTick.v8 := by
    rw [← Matrix.mulVec_transpose, S8_symm, S8_v8]
  have hu : u8 a ᵥ* S8 = -u8 a := by
    rw [← Matrix.mulVec_transpose, S8_symm, S8_u8 a]
  have hS_u : S8 *ᵥ (J0 a *ᵥ ComplexTick.v8) = -(J0 a *ᵥ ComplexTick.v8) := S8_u8 a
  have hS_u' : (J0 a *ᵥ ComplexTick.v8) ᵥ* S8 = -(J0 a *ᵥ ComplexTick.v8) := hu
  show S8 * (vecMulVec ComplexTick.v8 ComplexTick.v8 + vecMulVec (J0 a *ᵥ ComplexTick.v8) (J0 a *ᵥ ComplexTick.v8)) =
      (vecMulVec ComplexTick.v8 ComplexTick.v8 + vecMulVec (J0 a *ᵥ ComplexTick.v8) (J0 a *ᵥ ComplexTick.v8)) * S8
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    S8_v8, hS_u, hv, hS_u', vecMulVec_neg, neg_vecMulVec, neg_neg]

theorem S8_comm_Pmov (a : Fin 3) : Commute S8 (Pmov a) :=
  (Commute.one_right S8).sub_right (S8_comm_Pstat a)

theorem Pstat_v8 (a : Fin 3) : Pstat a *ᵥ ComplexTick.v8 = ComplexTick.v8 := by
  unfold Pstat ComplexTick.Cn
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
    ComplexTick.v8_dot]
  have hvu : (J0 a *ᵥ ComplexTick.v8) ⬝ᵥ ComplexTick.v8 = 0 := by
    rw [dotProduct_comm]; exact v8_dot_u8 a
  rw [hvu]
  simp only [op_smul_eq_smul, zero_smul, add_zero, smul_smul]
  norm_num

theorem Pstat_u8 (a : Fin 3) : Pstat a *ᵥ u8 a = u8 a := by
  unfold Pstat ComplexTick.Cn
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  have hvu : ComplexTick.v8 ⬝ᵥ u8 a = 0 := v8_dot_u8 a
  have huu : (J0 a *ᵥ ComplexTick.v8) ⬝ᵥ u8 a = 2 := u8_dot a
  rw [hvu, huu]
  change (1 / 2 : ℝ) • (MulOpposite.op (0 : ℝ) • ComplexTick.v8 + MulOpposite.op (2 : ℝ) • u8 a) = u8 a
  simp only [op_smul_eq_smul, zero_smul, zero_add, smul_smul]
  norm_num

theorem S8_mul_Pmov (a : Fin 3) : S8 * Pmov a = -Pmov a := by
  have hv : ComplexTick.v8 ᵥ* Pmov a = 0 := by
    rw [← Matrix.mulVec_transpose, Pmov_symm a]
    unfold Pmov
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pstat_v8 a, sub_self]
  rw [ComplexTick.S8_eq, one_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul, hv,
    vecMulVec_zero, zero_sub]

theorem Pmov_mul_S8 (a : Fin 3) : Pmov a * S8 = -Pmov a := by
  rw [← (S8_comm_Pmov a).eq, S8_mul_Pmov a]

theorem axisVs_comm_Pstat (a : Fin 3) (c s : ℝ) : Commute (axisVs a c s) (Pstat a) := by
  rw [axisVs_eq a c s]
  have h1 : Commute Rev (Pstat a) := by
    show Rev * Pstat a = Pstat a * Rev
    rw [(Rev_comm_Pstat a).1, (Rev_comm_Pstat a).2]
  show (c • Rev - s • J0 a) * S8 * Pstat a = Pstat a * ((c • Rev - s • J0 a) * S8)
  rw [Matrix.mul_assoc, (S8_comm_Pstat a).eq, ← Matrix.mul_assoc,
    ((h1.smul_left c).sub_left ((J0_comm_Pstat a).smul_left s)).eq, Matrix.mul_assoc]

theorem axisVs_comm_Pmov (a : Fin 3) (c s : ℝ) : Commute (axisVs a c s) (Pmov a) :=
  (Commute.one_right (axisVs a c s)).sub_right (axisVs_comm_Pstat a c s)

theorem Rev_comm_S8 : Commute Rev S8 := by
  show Rev * S8 = S8 * Rev
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [Rev, S8, J8, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.one_apply]

theorem Rev_comm_axisVs (a : Fin 3) (c s : ℝ) : Commute Rev (axisVs a c s) := by
  rw [axisVs_eq a c s]
  exact (((Commute.refl Rev).smul_right c).sub_right ((Rev_comm_J0 a).smul_right s)).mul_right Rev_comm_S8

theorem axisVs_mul_Pmov (a : Fin 3) (c s : ℝ) :
    axisVs a c s * Pmov a = (-c • Rev + s • J0 a) * Pmov a := by
  rw [axisVs_eq a c s, Matrix.mul_assoc, S8_mul_Pmov a, Matrix.mul_neg,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, neg_sub]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, neg_smul, sub_eq_add_neg, add_comm]

theorem Jmov_comm_axisVs (a : Fin 3) (c s : ℝ) :
    Jmov a * axisVs a c s = axisVs a c s * Jmov a := by
  have hL : Jmov a * axisVs a c s = J0 a * (Pmov a * axisVs a c s) := by
    rw [Jmov_eq_J0_Pmov a, Matrix.mul_assoc]
  have hR : axisVs a c s * Jmov a = (axisVs a c s * Pmov a) * J0 a := by
    unfold Jmov; rw [← Matrix.mul_assoc]
  rw [hL, ← (axisVs_comm_Pmov a c s).eq, hR, axisVs_mul_Pmov a c s]
  calc J0 a * ((-c • Rev + s • J0 a) * Pmov a)
      = (-c • (J0 a * Rev) + s • (J0 a * J0 a)) * Pmov a := by
          simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
            Matrix.smul_mul]
    _ = (-c • (Rev * J0 a) + s • (J0 a * J0 a)) * Pmov a := by rw [(Rev_comm_J0 a).eq]
    _ = (-c • Rev + s • J0 a) * (J0 a * Pmov a) := by
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = (-c • Rev + s • J0 a) * (Pmov a * J0 a) := by rw [(J0_comm_Pmov a).eq]
    _ = (-c • Rev + s • J0 a) * Pmov a * J0 a := by simp only [Matrix.mul_assoc]

theorem J0_S8_on_Pstat (a : Fin 3) : (J0 a * S8 + S8 * J0 a) * Pstat a = 0 := by
  have hv : (J0 a * S8 + S8 * J0 a) *ᵥ ComplexTick.v8 = 0 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, S8_v8]
    change J0 a *ᵥ ComplexTick.v8 + S8 *ᵥ u8 a = 0
    rw [S8_u8 a]
    unfold u8; abel
  have hu : (J0 a * S8 + S8 * J0 a) *ᵥ u8 a = 0 := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, S8_u8 a,
      Matrix.mulVec_neg]
    have hJu : J0 a *ᵥ u8 a = -ComplexTick.v8 := by
      unfold u8; rw [Matrix.mulVec_mulVec, J0_sq a, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hJu, Matrix.mulVec_neg, S8_v8]; abel
  have hu' : (J0 a * S8 + S8 * J0 a) *ᵥ (J0 a *ᵥ ComplexTick.v8) = 0 := hu
  unfold Pstat ComplexTick.Cn
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hv, hu',
    zero_vecMulVec, zero_vecMulVec, add_zero, smul_zero]

theorem axisVs_sub_transpose (a : Fin 3) (c s : ℝ) :
    axisVs a c s - (axisVs a c s)ᵀ = (2 * s) • Jmov a := by
  have hT : (axisVs a c s)ᵀ = S8 * (c • Rev + s • J0 a) := by
    rw [axisVs_eq a c s, Matrix.transpose_mul, S8_symm, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_smul, Rev_transpose, J0_t a, smul_neg, sub_neg_eq_add]
  have hPstat : (axisVs a c s - (axisVs a c s)ᵀ) * Pstat a = 0 := by
    rw [Matrix.sub_mul, hT, axisVs_eq a c s]
    have h1 : (c • Rev - s • J0 a) * S8 * Pstat a =
        (c • (S8 * Rev) - s • (J0 a * S8)) * Pstat a := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Rev_comm_S8.eq]
    have h2 : S8 * (c • Rev + s • J0 a) * Pstat a =
        (c • (S8 * Rev) + s • (S8 * J0 a)) * Pstat a := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.sub_mul]
    have h3 : (c • (S8 * Rev) - s • (J0 a * S8)) - (c • (S8 * Rev) + s • (S8 * J0 a)) =
        -(s • (J0 a * S8 + S8 * J0 a)) := by
      rw [smul_add]; abel
    rw [h3, Matrix.neg_mul, Matrix.smul_mul, J0_S8_on_Pstat a, smul_zero, neg_zero]
  have hPmov : (axisVs a c s - (axisVs a c s)ᵀ) * Pmov a = (2 * s) • Jmov a := by
    have hTP : S8 * (c • Rev + s • J0 a) * Pmov a = -(c • Rev + s • J0 a) * Pmov a := by
      calc S8 * (c • Rev + s • J0 a) * Pmov a
          = S8 * ((c • Rev + s • J0 a) * Pmov a) := Matrix.mul_assoc _ _ _
        _ = S8 * (Pmov a * (c • Rev + s • J0 a)) := by
              rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
                (Rev_comm_Pmov a).eq, (J0_comm_Pmov a).eq,
                ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add]
        _ = (S8 * Pmov a) * (c • Rev + s • J0 a) := (Matrix.mul_assoc _ _ _).symm
        _ = (-Pmov a) * (c • Rev + s • J0 a) := by rw [S8_mul_Pmov a]
        _ = -(Pmov a * (c • Rev + s • J0 a)) := Matrix.neg_mul _ _
        _ = -((c • Rev + s • J0 a) * Pmov a) := by
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
                ← (Rev_comm_Pmov a).eq, ← (J0_comm_Pmov a).eq,
                ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.add_mul]
        _ = -(c • Rev + s • J0 a) * Pmov a := (Matrix.neg_mul _ _).symm
    rw [Matrix.sub_mul, axisVs_mul_Pmov a c s, hT, hTP, Matrix.neg_mul, sub_neg_eq_add,
      ← Matrix.add_mul]
    have hsum : (-c • Rev + s • J0 a) + (c • Rev + s • J0 a) = (2 * s) • J0 a := by
      rw [neg_smul, two_mul, add_smul]; abel
    rw [hsum, Matrix.smul_mul, ← Jmov_eq_J0_Pmov a]
  calc axisVs a c s - (axisVs a c s)ᵀ
      = (axisVs a c s - (axisVs a c s)ᵀ) * (Pstat a + Pmov a) := by
          have hp : Pstat a + Pmov a = 1 := by unfold Pmov; abel
          rw [hp, Matrix.mul_one]
    _ = (2 * s) • Jmov a := by rw [Matrix.mul_add, hPstat, hPmov, zero_add]

/-- Whenever `s ≠ 0`, `Jmov a` equals `(1 / (2 * s)) • (V - Vᵀ)`: an operator built purely from the tick. -/
theorem Jmov_from_tick (a : Fin 3) (c s : ℝ) (hs : s ≠ 0) :
    Jmov a = (1 / (2 * s)) • (axisVs a c s - (axisVs a c s)ᵀ) := by
  rw [axisVs_sub_transpose a c s, smul_smul]
  have h2s : (1 / (2 * s)) * (2 * s) = 1 := by field_simp
  rw [h2s, one_smul]

/-- No-go: unprojected `J0 a` cannot commute with `S8` (`ComplexTick.no_complex_structure`). -/
theorem J0_not_comm_S8 (a : Fin 3) : ¬ Commute (J0 a) S8 := by
  intro hc
  apply ComplexTick.no_complex_structure 1 ComplexTick.v8
    (by rw [ComplexTick.v8_dot]; norm_num) (J0 a) (J0_sq a)
  rw [← ComplexTick.S8_eq]
  exact hc.eq

/-- On the 2-dimensional static subspace `Pstat a`, `J0 a` anticommutes with `axisVs a c s`. -/
theorem J0_anticomm_axisVs_Pstat (a : Fin 3) (c s : ℝ) :
    (J0 a * axisVs a c s + axisVs a c s * J0 a) * Pstat a = 0 := by
  rw [axisVs_eq a c s]
  have hJ0S : J0 a * S8 * Pstat a = -(S8 * J0 a * Pstat a) := by
    have h := J0_S8_on_Pstat a; rw [Matrix.add_mul] at h; exact eq_neg_of_add_eq_zero_left h
  have hS0J : S8 * J0 a * Pstat a = -(J0 a * S8 * Pstat a) := by
    rw [hJ0S, neg_neg]
  calc (J0 a * ((c • Rev - s • J0 a) * S8) + (c • Rev - s • J0 a) * S8 * J0 a) * Pstat a
      = c • ((J0 a * Rev) * (S8 * Pstat a)) - s • (J0 a * (J0 a * (S8 * Pstat a)))
        + c • (Rev * (S8 * J0 a * Pstat a)) - s • (J0 a * (S8 * J0 a * Pstat a)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; abel
    _ = c • (Rev * (J0 a * S8 * Pstat a)) - s • (-(S8 * Pstat a))
        + c • (Rev * (-(J0 a * S8 * Pstat a))) - s • (J0 a * (-(J0 a * S8 * Pstat a))) := by
          rw [← (Rev_comm_J0 a).eq, Matrix.mul_assoc Rev (J0 a),
            ← Matrix.mul_assoc (J0 a) (J0 a), J0_sq a, Matrix.neg_mul, Matrix.one_mul, hS0J]
          simp only [Matrix.mul_assoc]
    _ = s • (S8 * Pstat a) + s • (J0 a * (J0 a * (S8 * Pstat a))) := by
          simp only [Matrix.mul_neg, smul_neg, sub_neg_eq_add, Matrix.mul_assoc]; abel
    _ = 0 := by
          rw [← Matrix.mul_assoc (J0 a) (J0 a), J0_sq a, Matrix.neg_mul, Matrix.one_mul,
            smul_neg, add_neg_cancel]

/-- Unprojected `J0 a` does NOT commute with `axisVs a c s` whenever `(c, s) ≠ (0, 0)`. -/
theorem J0_not_comm_axisVs (a : Fin 3) (c s : ℝ) (hcs : c ≠ 0 ∨ s ≠ 0) :
    ¬ Commute (J0 a) (axisVs a c s) := by
  intro hc
  have h1 := J0_anticomm_axisVs_Pstat a c s
  rw [← hc.eq] at h1
  have h2 : (2 : ℝ) • ((J0 a * axisVs a c s) * Pstat a) = 0 := by
    rw [two_smul, ← Matrix.add_mul]; exact h1
  have h3 : (J0 a * axisVs a c s) * Pstat a = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h4 : axisVs a c s * Pstat a = 0 := by
    have := congrArg (fun M => J0 a * M) h3
    simp only [← Matrix.mul_assoc, J0_sq a, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_zero] at this
    exact neg_eq_zero.mp this
  have hv : (axisVs a c s * Pstat a) *ᵥ ComplexTick.v8 = 0 := by rw [h4, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, Pstat_v8 a, axisVs_eq a c s, ← Matrix.mulVec_mulVec, S8_v8,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ComplexTick.Rev_v8] at hv
  change c • ComplexTick.v8 - s • u8 a = 0 at hv
  have hv0 : (c • ComplexTick.v8 - s • u8 a) ⬝ᵥ ComplexTick.v8 = 0 := by
    rw [hv, zero_dotProduct]
  have hu0 : (c • ComplexTick.v8 - s • u8 a) ⬝ᵥ u8 a = 0 := by
    rw [hv, zero_dotProduct]
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, ComplexTick.v8_dot, u8_dot a,
    v8_dot_u8 a, dotProduct_comm (u8 a) ComplexTick.v8] at hv0 hu0
  rcases hcs with hc0 | hs0
  · exact hc0 (by linarith)
  · exact hs0 (by linarith)

/-- On the 6-dimensional moving subspace, `J0 a` equals `Jmov a`. -/
theorem J0_eq_Jmov_on_Pmov (a : Fin 3) : J0 a * Pmov a = Jmov a :=
  (Jmov_eq_J0_Pmov a).symm

theorem axisVs_orth (a : Fin 3) (c s : ℝ) :
    axisVs a c s * (axisVs a c s)ᵀ = (c ^ 2 + s ^ 2) • 1 ∧
    (axisVs a c s)ᵀ * axisVs a c s = (c ^ 2 + s ^ 2) • 1 := by
  fin_cases a
  · simpa [axisVs] using Vs_orth c s 1 0 1 0
  · simpa [axisVs] using Vs_orth 1 0 c s 1 0
  · simpa [axisVs] using Vs_orth 1 0 1 0 c s

/-- Static subspace squared law: `V² Pstat = (c² + s²) Pstat`. -/
theorem axisVs_sq_Pstat (a : Fin 3) (c s : ℝ) :
    axisVs a c s * axisVs a c s * Pstat a = (c ^ 2 + s ^ 2) • Pstat a := by
  have hT : (axisVs a c s)ᵀ * Pstat a = axisVs a c s * Pstat a := by
    have hsub := congrArg (fun M => M * Pstat a) (axisVs_sub_transpose a c s)
    rw [Matrix.sub_mul, Matrix.smul_mul, Jmov_mul_Pstat a, smul_zero, sub_eq_zero] at hsub
    exact hsub.symm
  calc axisVs a c s * axisVs a c s * Pstat a
      = axisVs a c s * (axisVs a c s * Pstat a) := Matrix.mul_assoc _ _ _
    _ = axisVs a c s * ((axisVs a c s)ᵀ * Pstat a) := by rw [hT]
    _ = (axisVs a c s * (axisVs a c s)ᵀ) * Pstat a := (Matrix.mul_assoc _ _ _).symm
    _ = ((c ^ 2 + s ^ 2) • (1 : Matrix W8 W8 ℝ)) * Pstat a := by rw [(axisVs_orth a c s).1]
    _ = (c ^ 2 + s ^ 2) • Pstat a := by rw [Matrix.smul_mul, Matrix.one_mul]

/-! ### 2b. `PrevMinus` / `PrevPlus`, exact moving-band equations, and `JRmov` / `Emov` -/

lemma PrevMinus_sq : PrevMinus * PrevMinus = PrevMinus := by
  unfold PrevMinus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 - Rev) * (1 - Rev) = (2 : ℝ) • (1 - Rev) := by
    have h0 : (1 - Rev) * (1 - Rev) = 1 - Rev - Rev + Rev * Rev := by noncomm_ring
    rw [h0, Rev_sq, two_smul]; abel
  rw [h, smul_smul]
  congr 1; norm_num

lemma PrevMinus_mul_Pstat (a : Fin 3) : PrevMinus * Pstat a = 0 := by
  unfold PrevMinus
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, (Rev_comm_Pstat a).1, sub_self, smul_zero]

lemma Pstat_mul_PrevMinus (a : Fin 3) : Pstat a * PrevMinus = 0 := by
  unfold PrevMinus
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, (Rev_comm_Pstat a).2, sub_self, smul_zero]

lemma PrevMinus_mul_Pmov (a : Fin 3) : PrevMinus * Pmov a = PrevMinus := by
  unfold Pmov
  rw [Matrix.mul_sub, Matrix.mul_one, PrevMinus_mul_Pstat a, sub_zero]

lemma Pmov_mul_PrevMinus (a : Fin 3) : Pmov a * PrevMinus = PrevMinus := by
  unfold Pmov
  rw [Matrix.sub_mul, Matrix.one_mul, Pstat_mul_PrevMinus a, sub_zero]

lemma Rev_mul_PrevMinus : Rev * PrevMinus = -PrevMinus := by
  unfold PrevMinus
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Rev_sq, ← smul_neg, neg_sub]

lemma Rev_mul_PrevPlus : Rev * PrevPlus = PrevPlus := by
  unfold PrevPlus
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Rev_sq, add_comm]

lemma PrevPlus_add_PrevMinus : PrevPlus + PrevMinus = 1 := by
  unfold PrevPlus PrevMinus
  rw [← smul_add, show (1 + Rev) + (1 - Rev) = (2 : ℝ) • (1 : Matrix W8 W8 ℝ) by rw [two_smul]; abel,
    smul_smul]
  norm_num

theorem axisVs_on_PrevMinus (a : Fin 3) (c s : ℝ) :
    axisVs a c s * PrevMinus = (c • (1 : Matrix W8 W8 ℝ) + s • Jmov a) * PrevMinus := by
  have h1 : axisVs a c s * PrevMinus = (axisVs a c s * Pmov a) * PrevMinus := by
    rw [Matrix.mul_assoc, Pmov_mul_PrevMinus a]
  rw [h1, axisVs_mul_Pmov a c s, Matrix.mul_assoc, Pmov_mul_PrevMinus a, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Rev_mul_PrevMinus, smul_neg, neg_smul, neg_neg,
    Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  congr 1
  rw [Jmov_eq_J0_Pmov a, Matrix.mul_assoc, Pmov_mul_PrevMinus a]

theorem axisVs_on_staggered (a : Fin 3) (c s : ℝ) :
    axisVs a c s * (Pmov a * PrevPlus) =
      ((-c) • (1 : Matrix W8 W8 ℝ) + s • Jmov a) * (Pmov a * PrevPlus) := by
  calc axisVs a c s * (Pmov a * PrevPlus)
      = (axisVs a c s * Pmov a) * PrevPlus := (Matrix.mul_assoc _ _ _).symm
    _ = ((-c • Rev + s • J0 a) * Pmov a) * PrevPlus := by rw [axisVs_mul_Pmov a c s]
    _ = (-c • (Pmov a * Rev) + s • (Pmov a * J0 a)) * PrevPlus := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← (Rev_comm_Pmov a).eq,
            ← (J0_comm_Pmov a).eq]
    _ = (-c • (Pmov a * (Rev * PrevPlus))) + (s • ((Pmov a * J0 a) * PrevPlus)) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (Pmov a) Rev]
    _ = (-c • (Pmov a * PrevPlus)) + (s • (Jmov a * (Pmov a * PrevPlus))) := by
          have hj : Jmov a * Pmov a = Jmov a := by
            rw [Jmov_eq_J0_Pmov a, Matrix.mul_assoc, Pmov_sq a]
          rw [Rev_mul_PrevPlus, ← Matrix.mul_assoc (Jmov a) (Pmov a), hj]; rfl
    _ = ((-c) • (1 : Matrix W8 W8 ℝ) + s • Jmov a) * (Pmov a * PrevPlus) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, neg_smul]

theorem axisVs_moving_W_sq (a : Fin 3) (c s : ℝ) :
    ((axisVs a c s + (axisVs a c s)ᵀ) * (axisVs a c s + (axisVs a c s)ᵀ) -
      (4 * c ^ 2) • (1 : Matrix W8 W8 ℝ)) * Pmov a = 0 := by
  have hW : (axisVs a c s + (axisVs a c s)ᵀ) * Pmov a = (-2 * c) • (Rev * Pmov a) := by
    have hV := axisVs_mul_Pmov a c s
    have hsub := axisVs_sub_transpose a c s
    have hT : (axisVs a c s)ᵀ * Pmov a = (-c • Rev - s • J0 a) * Pmov a := by
      have e : (axisVs a c s)ᵀ = axisVs a c s - (2 * s) • Jmov a := by
        rw [← hsub]; abel
      rw [e, Matrix.sub_mul, hV, Matrix.smul_mul, Jmov_eq_J0_Pmov a, Matrix.mul_assoc (J0 a),
        Pmov_sq a, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Matrix.add_mul, hV, hT, ← Matrix.add_mul]
    have hsum : (-c • Rev + s • J0 a) + (-c • Rev - s • J0 a) = (-2 * c) • Rev := by
      rw [sub_eq_add_neg, add_assoc, add_left_comm (s • J0 a), add_neg_cancel, add_zero,
        ← two_smul ℝ, smul_smul]
      congr 1; ring
    rw [hsum, Matrix.smul_mul]
  have hWP : (axisVs a c s + (axisVs a c s)ᵀ) * Pmov a = Pmov a * (axisVs a c s + (axisVs a c s)ᵀ) := by
    have hc1 := (axisVs_comm_Pmov a c s).eq
    have hc2 : (axisVs a c s)ᵀ * Pmov a = Pmov a * (axisVs a c s)ᵀ := by
      have e : ((axisVs a c s)ᵀ * Pmov a)ᵀ = (Pmov a * (axisVs a c s)ᵀ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Pmov_symm a, hc1]
      exact Matrix.transpose_injective e
    rw [Matrix.add_mul, Matrix.mul_add, hc1, hc2]
  set W := axisVs a c s + (axisVs a c s)ᵀ
  calc (W * W - (4 * c ^ 2) • (1 : Matrix W8 W8 ℝ)) * Pmov a
      = W * (W * Pmov a) - (4 * c ^ 2) • Pmov a := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    _ = (W * Pmov a) * (W * Pmov a) - (4 * c ^ 2) • Pmov a := by
          congr 1
          calc W * (W * Pmov a) = W * (Pmov a * (W * Pmov a)) := by
                rw [hWP, ← Matrix.mul_assoc (Pmov a), Pmov_sq a]
            _ = (W * Pmov a) * (W * Pmov a) := (Matrix.mul_assoc _ _ _).symm
    _ = ((-2 * c) • (Rev * Pmov a)) * ((-2 * c) • (Rev * Pmov a)) - (4 * c ^ 2) • Pmov a := by
          rw [hW]
    _ = 0 := by
          have hRR : (Rev * Pmov a) * (Rev * Pmov a) = Pmov a := by
            calc (Rev * Pmov a) * (Rev * Pmov a)
                = Rev * (Pmov a * Rev) * Pmov a := by simp only [Matrix.mul_assoc]
              _ = Rev * (Rev * Pmov a) * Pmov a := by rw [← (Rev_comm_Pmov a).eq]
              _ = (Rev * Rev) * (Pmov a * Pmov a) := by simp only [Matrix.mul_assoc]
              _ = Pmov a := by rw [Rev_sq, Pmov_sq a, Matrix.one_mul]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRR]
          have h4 : (-2 * c) * (-2 * c) = 4 * c ^ 2 := by ring
          rw [h4, sub_self]

lemma axisL_comm_axisR (a : Fin 3) : Commute (axisL a) (axisR a) := by
  fin_cases a
  · simpa [axisL, axisR, ComplexTick.Rn] using (ComplexTick.R_comm_L 1 0 0).1.symm
  · simpa [axisL, axisR, ComplexTick.Rn] using (ComplexTick.R_comm_L 0 1 0).2.1.symm
  · simpa [axisL, axisR, ComplexTick.Rn] using (ComplexTick.R_comm_L 0 0 1).2.2.symm

lemma J0_comm_JR0 (a : Fin 3) : Commute (J0 a) (JR0 a) := by
  show (Rev * D2 (axisL a) (axisL a)) * (Rev * D2 (axisR a) (axisR a)) =
    (Rev * D2 (axisR a) (axisR a)) * (Rev * D2 (axisL a) (axisL a))
  have h1 : Commute (D2 (axisL a) (axisL a)) (D2 (axisR a) (axisR a)) := by
    show D2 (axisL a) (axisL a) * D2 (axisR a) (axisR a) =
      D2 (axisR a) (axisR a) * D2 (axisL a) (axisL a)
    rw [D2_mul, D2_mul, (axisL_comm_axisR a).eq]
  calc Rev * D2 (axisL a) (axisL a) * (Rev * D2 (axisR a) (axisR a))
      = Rev * (D2 (axisL a) (axisL a) * Rev) * D2 (axisR a) (axisR a) := by simp only [Matrix.mul_assoc]
    _ = Rev * (Rev * D2 (axisL a) (axisL a)) * D2 (axisR a) (axisR a) := by
          rw [BellOnThePair.Rev_D2_comm]
    _ = (Rev * Rev) * (D2 (axisL a) (axisL a) * D2 (axisR a) (axisR a)) := by simp only [Matrix.mul_assoc]
    _ = (Rev * Rev) * (D2 (axisR a) (axisR a) * D2 (axisL a) (axisL a)) := by rw [h1.eq]
    _ = Rev * (Rev * D2 (axisR a) (axisR a)) * D2 (axisL a) (axisL a) := by simp only [Matrix.mul_assoc]
    _ = Rev * (D2 (axisR a) (axisR a) * Rev) * D2 (axisL a) (axisL a) := by
          rw [BellOnThePair.Rev_D2_comm]
    _ = Rev * D2 (axisR a) (axisR a) * (Rev * D2 (axisL a) (axisL a)) := by simp only [Matrix.mul_assoc]

lemma Rev_comm_JR0 (a : Fin 3) : Commute Rev (JR0 a) := by
  show Rev * (Rev * D2 (axisR a) (axisR a)) = (Rev * D2 (axisR a) (axisR a)) * Rev
  rw [Matrix.mul_assoc Rev (D2 (axisR a) (axisR a)), BellOnThePair.Rev_D2_comm (axisR a),
    ← Matrix.mul_assoc, BellOnThePair.Rev_D2_comm (axisR a)]

lemma J0_eq_fromBlocks (a : Fin 3) : J0 a = Matrix.fromBlocks 0 (axisL a) (axisL a) 0 := by
  unfold J0 BellOnThePair.Jh Rev D2
  simp [Matrix.fromBlocks_multiply]

lemma JR0_eq_fromBlocks (a : Fin 3) : JR0 a = Matrix.fromBlocks 0 (axisR a) (axisR a) 0 := by
  unfold JR0 BellOnThePair.Jh Rev D2
  simp [Matrix.fromBlocks_multiply]

lemma fromBlocks_mulVec_elim (A : M4) (x : Fin 4 → ℝ) :
    Matrix.fromBlocks 0 A A 0 *ᵥ Sum.elim x x = Sum.elim (A *ᵥ x) (A *ᵥ x) := by
  ext i
  rcases i with i | i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

lemma vecMulVec_elim (x : Fin 4 → ℝ) :
    vecMulVec (Sum.elim x x) (Sum.elim x x) =
      Matrix.fromBlocks (vecMulVec x x) (vecMulVec x x) (vecMulVec x x) (vecMulVec x x) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [vecMulVec_apply, Matrix.fromBlocks]

lemma elim_dot_elim (x y : Fin 4 → ℝ) :
    Sum.elim x x ⬝ᵥ Sum.elim y y = 2 * (x ⬝ᵥ y) := by
  simp [dotProduct, Fintype.sum_sum_type]; ring

private def v4 : Fin 4 → ℝ := fun _ => 1 / 2

lemma axis4_basis_norm (a : Fin 3) :
    (1 : M4) = vecMulVec v4 v4 + vecMulVec (axisL a *ᵥ v4) (axisL a *ᵥ v4) +
      vecMulVec (axisR a *ᵥ v4) (axisR a *ᵥ v4) +
      vecMulVec (axisR a *ᵥ (axisL a *ᵥ v4)) (axisR a *ᵥ (axisL a *ᵥ v4)) ∧
    v4 ⬝ᵥ (axisR a *ᵥ v4) = 0 ∧ (axisL a *ᵥ v4) ⬝ᵥ (axisR a *ᵥ v4) = 0 ∧
    v4 ⬝ᵥ (axisR a *ᵥ (axisL a *ᵥ v4)) = 0 ∧
    (axisL a *ᵥ v4) ⬝ᵥ (axisR a *ᵥ (axisL a *ᵥ v4)) = 0 := by
  fin_cases a
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [v4, axisL, axisR, Lx, ComplexTick.Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          vecMulVec_apply, Matrix.one_apply] <;> norm_num
    all_goals
      (simp [v4, axisL, axisR, Lx, ComplexTick.Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_four];
       try norm_num)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [v4, axisL, axisR, Ly, ComplexTick.Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          vecMulVec_apply, Matrix.one_apply] <;> norm_num
    all_goals
      (simp [v4, axisL, axisR, Ly, ComplexTick.Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_four];
       try norm_num)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [v4, axisL, axisR, Lz, ComplexTick.Rz, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          vecMulVec_apply, Matrix.one_apply] <;> norm_num
    all_goals
      (simp [v4, axisL, axisR, Lz, ComplexTick.Rz, Matrix.mulVec, dotProduct, Fin.sum_univ_four];
       try norm_num)

lemma PrevPlus_eq_Pstat_add (a : Fin 3) :
    PrevPlus = Pstat a + (1 / 2 : ℝ) • (vecMulVec (JR0 a *ᵥ ComplexTick.v8) (JR0 a *ᵥ ComplexTick.v8) +
      vecMulVec (JR0 a *ᵥ u8 a) (JR0 a *ᵥ u8 a)) := by
  have hv8 : ComplexTick.v8 = Sum.elim v4 v4 := rfl
  have hu8 : u8 a = Sum.elim (axisL a *ᵥ v4) (axisL a *ᵥ v4) := by
    unfold u8; rw [J0_eq_fromBlocks, hv8, fromBlocks_mulVec_elim]
  have hw1 : JR0 a *ᵥ ComplexTick.v8 = Sum.elim (axisR a *ᵥ v4) (axisR a *ᵥ v4) := by
    rw [JR0_eq_fromBlocks, hv8, fromBlocks_mulVec_elim]
  have hw2 : JR0 a *ᵥ u8 a = Sum.elim (axisR a *ᵥ (axisL a *ᵥ v4)) (axisR a *ᵥ (axisL a *ᵥ v4)) := by
    rw [JR0_eq_fromBlocks, hu8, fromBlocks_mulVec_elim]
  have hPP : PrevPlus = (1 / 2 : ℝ) • Matrix.fromBlocks (1 : M4) 1 1 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [PrevPlus, Rev, Matrix.fromBlocks, Matrix.one_apply]
  have hPst : Pstat a = (1 / 2 : ℝ) • Matrix.fromBlocks
      (vecMulVec v4 v4 + vecMulVec (axisL a *ᵥ v4) (axisL a *ᵥ v4))
      (vecMulVec v4 v4 + vecMulVec (axisL a *ᵥ v4) (axisL a *ᵥ v4))
      (vecMulVec v4 v4 + vecMulVec (axisL a *ᵥ v4) (axisL a *ᵥ v4))
      (vecMulVec v4 v4 + vecMulVec (axisL a *ᵥ v4) (axisL a *ᵥ v4)) := by
    unfold Pstat ComplexTick.Cn
    change (1 / 2 : ℝ) • (vecMulVec ComplexTick.v8 ComplexTick.v8 + vecMulVec (u8 a) (u8 a)) = _
    rw [hv8, hu8, vecMulVec_elim, vecMulVec_elim, Matrix.fromBlocks_add]
  have hPw : (1 / 2 : ℝ) • (vecMulVec (JR0 a *ᵥ ComplexTick.v8) (JR0 a *ᵥ ComplexTick.v8) +
      vecMulVec (JR0 a *ᵥ u8 a) (JR0 a *ᵥ u8 a)) = (1 / 2 : ℝ) • Matrix.fromBlocks
      (vecMulVec (axisR a *ᵥ v4) (axisR a *ᵥ v4) + vecMulVec (axisR a *ᵥ (axisL a *ᵥ v4)) (axisR a *ᵥ (axisL a *ᵥ v4)))
      (vecMulVec (axisR a *ᵥ v4) (axisR a *ᵥ v4) + vecMulVec (axisR a *ᵥ (axisL a *ᵥ v4)) (axisR a *ᵥ (axisL a *ᵥ v4)))
      (vecMulVec (axisR a *ᵥ v4) (axisR a *ᵥ v4) + vecMulVec (axisR a *ᵥ (axisL a *ᵥ v4)) (axisR a *ᵥ (axisL a *ᵥ v4)))
      (vecMulVec (axisR a *ᵥ v4) (axisR a *ᵥ v4) + vecMulVec (axisR a *ᵥ (axisL a *ᵥ v4)) (axisR a *ᵥ (axisL a *ᵥ v4))) := by
    rw [hw1, hw2, vecMulVec_elim, vecMulVec_elim, Matrix.fromBlocks_add]
  rw [hPP, hPst, hPw, ← smul_add, Matrix.fromBlocks_add]
  congr 1
  have h1 := (axis4_basis_norm a).1
  rw [h1, add_assoc]

lemma JR0_PrevPlus_Pmov (a : Fin 3) : Pmov a * JR0 a * (Pmov a * PrevPlus) = 0 := by
  let w1 := JR0 a *ᵥ ComplexTick.v8
  let w2 := JR0 a *ᵥ u8 a
  let Pw : Matrix W8 W8 ℝ := (1 / 2 : ℝ) • (vecMulVec w1 w1 + vecMulVec w2 w2)
  have hPP : PrevPlus = Pstat a + Pw := PrevPlus_eq_Pstat_add a
  have hPw_Pstat : Pstat a * Pw = 0 := by
    have hv8 : ComplexTick.v8 = Sum.elim v4 v4 := rfl
    have hu8 : u8 a = Sum.elim (axisL a *ᵥ v4) (axisL a *ᵥ v4) := by
      unfold u8; rw [J0_eq_fromBlocks, hv8, fromBlocks_mulVec_elim]
    have hw1 : w1 = Sum.elim (axisR a *ᵥ v4) (axisR a *ᵥ v4) := by
      dsimp [w1]; rw [JR0_eq_fromBlocks, hv8, fromBlocks_mulVec_elim]
    have hw2 : w2 = Sum.elim (axisR a *ᵥ (axisL a *ᵥ v4)) (axisR a *ᵥ (axisL a *ᵥ v4)) := by
      dsimp [w2]; rw [JR0_eq_fromBlocks, hu8, fromBlocks_mulVec_elim]
    obtain ⟨_, h1', h2', h3', h4'⟩ := axis4_basis_norm a
    have hv1 : ComplexTick.v8 ⬝ᵥ w1 = 0 := by rw [hv8, hw1, elim_dot_elim, h1', mul_zero]
    have hu1 : u8 a ⬝ᵥ w1 = 0 := by rw [hu8, hw1, elim_dot_elim, h2', mul_zero]
    have hv2 : ComplexTick.v8 ⬝ᵥ w2 = 0 := by rw [hv8, hw2, elim_dot_elim, h3', mul_zero]
    have hu2 : u8 a ⬝ᵥ w2 = 0 := by rw [hu8, hw2, elim_dot_elim, h4', mul_zero]
    have h1 : Pstat a *ᵥ w1 = 0 := by
      unfold Pstat ComplexTick.Cn
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul, op_smul_eq_smul,
        hv1, show (J0 a *ᵥ ComplexTick.v8) ⬝ᵥ w1 = u8 a ⬝ᵥ w1 from rfl, hu1,
        zero_smul, zero_smul, add_zero, smul_zero]
    have h2 : Pstat a *ᵥ w2 = 0 := by
      unfold Pstat ComplexTick.Cn
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul, op_smul_eq_smul,
        hv2, show (J0 a *ᵥ ComplexTick.v8) ⬝ᵥ w2 = u8 a ⬝ᵥ w2 from rfl, hu2,
        zero_smul, zero_smul, add_zero, smul_zero]
    simp only [Pw, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_vecMulVec, h1, h2,
      zero_vecMulVec, add_zero, smul_zero]
  have hPmov_PP : Pmov a * PrevPlus = Pw := by
    rw [hPP, Matrix.mul_add, Pmov_mul_Pstat a, zero_add]
    unfold Pmov; rw [Matrix.sub_mul, Matrix.one_mul, hPw_Pstat, sub_zero]
  have hJR_Pw : JR0 a * Pw = Pstat a * JR0 a := by
    have hw1 : JR0 a *ᵥ w1 = -ComplexTick.v8 := by
      dsimp [w1]; rw [Matrix.mulVec_mulVec, JR0_sq a, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hw2 : JR0 a *ᵥ w2 = -u8 a := by
      dsimp [w2]; rw [Matrix.mulVec_mulVec, JR0_sq a, Matrix.neg_mulVec, Matrix.one_mulVec]
    have hv : ComplexTick.v8 ᵥ* JR0 a = -w1 := by
      rw [← Matrix.mulVec_transpose, JR0_t a, Matrix.neg_mulVec]
    have hu : u8 a ᵥ* JR0 a = -w2 := by
      rw [← Matrix.mulVec_transpose, JR0_t a, Matrix.neg_mulVec]
    simp only [Pw, Pstat, ComplexTick.Cn, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hw1, hw2, hv, hu,
      vecMulVec_neg, neg_vecMulVec, show J0 a *ᵥ ComplexTick.v8 = u8 a from rfl]
  rw [hPmov_PP, Matrix.mul_assoc (Pmov a) (JR0 a) Pw, hJR_Pw,
    ← Matrix.mul_assoc (Pmov a) (Pstat a), Pmov_mul_Pstat a, Matrix.zero_mul]

theorem JRmov_eq (a : Fin 3) : JRmov a = JR0 a * PrevMinus := by
  have h1 : JRmov a = JRmov a * (PrevPlus + PrevMinus) := by
    rw [PrevPlus_add_PrevMinus, Matrix.mul_one]
  have hPlus : JRmov a * PrevPlus = 0 := by
    unfold JRmov
    rw [Matrix.mul_assoc _ (Pmov a) PrevPlus]
    exact JR0_PrevPlus_Pmov a
  have hMinus : JRmov a * PrevMinus = JR0 a * PrevMinus := by
    have hcomm : Commute (JR0 a) PrevMinus := by
      unfold PrevMinus
      exact ((Commute.one_right _).sub_right (Rev_comm_JR0 a).symm).smul_right (1 / 2)
    unfold JRmov
    rw [Matrix.mul_assoc _ (Pmov a) PrevMinus, Pmov_mul_PrevMinus a,
      Matrix.mul_assoc (Pmov a), hcomm.eq, ← Matrix.mul_assoc (Pmov a),
      Pmov_mul_PrevMinus a, ← hcomm.eq]
  rw [h1, Matrix.mul_add, hPlus, hMinus, zero_add]

/-- `JRmov a` commutes with `axisVs a c s` for all `c, s : ℝ`. -/
theorem JRmov_comm_axisVs (a : Fin 3) (c s : ℝ) :
    JRmov a * axisVs a c s = axisVs a c s * JRmov a := by
  have hPV : Commute PrevMinus (axisVs a c s) := by
    unfold PrevMinus
    exact ((Commute.one_left _).sub_left (Rev_comm_axisVs a c s)).smul_left (1 / 2)
  have hJR_PM : Commute (JR0 a) PrevMinus := by
    unfold PrevMinus
    exact ((Commute.one_right _).sub_right (Rev_comm_JR0 a).symm).smul_right (1 / 2)
  have hJR_J0 : JR0 a * (Jmov a * PrevMinus) = Jmov a * (JR0 a * PrevMinus) := by
    calc JR0 a * (Jmov a * PrevMinus)
        = JR0 a * (J0 a * Pmov a * PrevMinus) := by rw [Jmov_eq_J0_Pmov a]
      _ = JR0 a * (J0 a * (Pmov a * PrevMinus)) := by rw [Matrix.mul_assoc (J0 a)]
      _ = (JR0 a * J0 a) * PrevMinus := by rw [Pmov_mul_PrevMinus a, Matrix.mul_assoc]
      _ = (J0 a * JR0 a) * PrevMinus := by rw [(J0_comm_JR0 a).eq]
      _ = J0 a * (JR0 a * PrevMinus) := Matrix.mul_assoc _ _ _
      _ = J0 a * (PrevMinus * JR0 a) := by rw [hJR_PM.eq]
      _ = J0 a * ((Pmov a * PrevMinus) * JR0 a) := by rw [Pmov_mul_PrevMinus a]
      _ = (J0 a * Pmov a) * (PrevMinus * JR0 a) := by
            rw [Matrix.mul_assoc (J0 a) (Pmov a), Matrix.mul_assoc (Pmov a) PrevMinus]
      _ = Jmov a * (JR0 a * PrevMinus) := by rw [← Jmov_eq_J0_Pmov a, hJR_PM.eq]
  rw [JRmov_eq a]
  calc JR0 a * PrevMinus * axisVs a c s
      = JR0 a * (PrevMinus * axisVs a c s) := Matrix.mul_assoc _ _ _
    _ = JR0 a * (axisVs a c s * PrevMinus) := by rw [hPV.eq]
    _ = JR0 a * ((c • (1 : Matrix W8 W8 ℝ) + s • Jmov a) * PrevMinus) := by
          rw [axisVs_on_PrevMinus a c s]
    _ = c • (JR0 a * PrevMinus) + s • (JR0 a * (Jmov a * PrevMinus)) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
            Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    _ = c • (PrevMinus * JR0 a) + s • (Jmov a * (PrevMinus * JR0 a)) := by
          rw [hJR_J0, hJR_PM.eq]
    _ = (c • (1 : Matrix W8 W8 ℝ) + s • Jmov a) * PrevMinus * JR0 a := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
            Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (Jmov a)]
    _ = axisVs a c s * PrevMinus * JR0 a := by rw [← axisVs_on_PrevMinus a c s]
    _ = axisVs a c s * (JR0 a * PrevMinus) := by rw [Matrix.mul_assoc, hJR_PM.eq]

lemma Eaxis_eq (a : Fin 3) : Eaxis a = -(J0 a * JR0 a) := by
  have hRev : Rev * (Rev * D2 (axisL a) (axisL a)) = D2 (axisL a) (axisL a) := by
    rw [← Matrix.mul_assoc, Rev_sq, Matrix.one_mul]
  have hmid : (Rev * D2 (axisL a) (axisL a)) * (Rev * D2 (axisR a) (axisR a)) =
      D2 (axisL a) (axisL a) * D2 (axisR a) (axisR a) := by
    calc (Rev * D2 (axisL a) (axisL a)) * (Rev * D2 (axisR a) (axisR a))
        = Rev * (D2 (axisL a) (axisL a) * Rev) * D2 (axisR a) (axisR a) := by
            simp only [Matrix.mul_assoc]
      _ = Rev * (Rev * D2 (axisL a) (axisL a)) * D2 (axisR a) (axisR a) := by
            rw [BellOnThePair.Rev_D2_comm]
      _ = D2 (axisL a) (axisL a) * D2 (axisR a) (axisR a) := by rw [hRev]
  unfold Eaxis J0 JR0 BellOnThePair.Jh
  rw [hmid, D2_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [D2, Matrix.fromBlocks]

/-- `Emov a` equals `-Jmov a * JRmov a` and `Eaxis a * PrevMinus`, and commutes with `axisVs a c s`. -/
theorem Emov_eq (a : Fin 3) : Emov a = -(Jmov a * JRmov a) := by
  unfold Emov JRmov
  rw [Eaxis_eq a, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  calc Pmov a * (J0 a * JR0 a) * Pmov a
      = (Pmov a * J0 a) * (JR0 a * Pmov a) := by simp only [Matrix.mul_assoc]
    _ = (Pmov a * J0 a * Pmov a) * (JR0 a * Pmov a) := by
          rw [← Jmov_eq_PJP a]; rfl
    _ = Pmov a * J0 a * (Pmov a * JR0 a * Pmov a) := by simp only [Matrix.mul_assoc]

theorem Emov_eq_Eaxis_PrevMinus (a : Fin 3) : Emov a = Eaxis a * PrevMinus := by
  have hcomm : Commute (JR0 a) PrevMinus := by
    unfold PrevMinus
    exact ((Commute.one_right _).sub_right (Rev_comm_JR0 a).symm).smul_right (1 / 2)
  rw [Emov_eq a, JRmov_eq a, Eaxis_eq a, Matrix.neg_mul, Jmov_eq_J0_Pmov a]
  congr 1
  calc J0 a * Pmov a * (JR0 a * PrevMinus)
      = J0 a * (Pmov a * (PrevMinus * JR0 a)) := by
          rw [Matrix.mul_assoc (J0 a), hcomm.eq]
    _ = J0 a * (PrevMinus * JR0 a) := by rw [← Matrix.mul_assoc (Pmov a), Pmov_mul_PrevMinus a]
    _ = J0 a * JR0 a * PrevMinus := by rw [← hcomm.eq, Matrix.mul_assoc]

theorem Emov_comm_axisVs (a : Fin 3) (c s : ℝ) :
    Emov a * axisVs a c s = axisVs a c s * Emov a := by
  rw [Emov_eq a, Matrix.neg_mul, Matrix.mul_neg]
  congr 1
  calc Jmov a * JRmov a * axisVs a c s
      = Jmov a * (JRmov a * axisVs a c s) := Matrix.mul_assoc _ _ _
    _ = Jmov a * (axisVs a c s * JRmov a) := by rw [JRmov_comm_axisVs a c s]
    _ = (Jmov a * axisVs a c s) * JRmov a := (Matrix.mul_assoc _ _ _).symm
    _ = (axisVs a c s * Jmov a) * JRmov a := by rw [Jmov_comm_axisVs a c s]
    _ = axisVs a c s * (Jmov a * JRmov a) := Matrix.mul_assoc _ _ _

/-- `JRmov a * JRmov a = -PrevMinus` (vanishes on the static and staggered sectors, `-1` on the 4-dim light cone). -/
theorem JRmov_sq (a : Fin 3) : JRmov a * JRmov a = -PrevMinus := by
  have hcomm : Commute (JR0 a) PrevMinus := by
    unfold PrevMinus
    exact ((Commute.one_right _).sub_right (Rev_comm_JR0 a).symm).smul_right (1 / 2)
  rw [JRmov_eq a]
  calc (JR0 a * PrevMinus) * (JR0 a * PrevMinus)
      = JR0 a * (PrevMinus * JR0 a) * PrevMinus := by simp only [Matrix.mul_assoc]
    _ = JR0 a * (JR0 a * PrevMinus) * PrevMinus := by rw [hcomm.eq]
    _ = (JR0 a * JR0 a) * (PrevMinus * PrevMinus) := by simp only [Matrix.mul_assoc]
    _ = -PrevMinus := by rw [JR0_sq a, PrevMinus_sq, Matrix.neg_mul, Matrix.one_mul]

/-- `Emov a * Emov a = PrevMinus`. -/
theorem Emov_sq (a : Fin 3) : Emov a * Emov a = PrevMinus := by
  have hE2 : Eaxis a * Eaxis a = 1 := by
    rw [Eaxis_eq a, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc J0 a * JR0 a * (J0 a * JR0 a)
        = J0 a * (JR0 a * J0 a) * JR0 a := by simp only [Matrix.mul_assoc]
      _ = J0 a * (J0 a * JR0 a) * JR0 a := by rw [(J0_comm_JR0 a).eq]
      _ = (J0 a * J0 a) * (JR0 a * JR0 a) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [J0_sq a, JR0_sq a, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul]
  have hcomm : Commute (Eaxis a) PrevMinus := by
    rw [Eaxis_eq a]
    have h1 : Commute (J0 a) PrevMinus := by
      unfold PrevMinus
      exact ((Commute.one_right _).sub_right (Rev_comm_J0 a).symm).smul_right (1 / 2)
    have h2 : Commute (JR0 a) PrevMinus := by
      unfold PrevMinus
      exact ((Commute.one_right _).sub_right (Rev_comm_JR0 a).symm).smul_right (1 / 2)
    exact (h1.mul_left h2).neg_left
  rw [Emov_eq_Eaxis_PrevMinus a]
  calc (Eaxis a * PrevMinus) * (Eaxis a * PrevMinus)
      = Eaxis a * (PrevMinus * Eaxis a) * PrevMinus := by simp only [Matrix.mul_assoc]
    _ = Eaxis a * (Eaxis a * PrevMinus) * PrevMinus := by rw [hcomm.eq]
    _ = (Eaxis a * Eaxis a) * (PrevMinus * PrevMinus) := by simp only [Matrix.mul_assoc]
    _ = PrevMinus := by rw [hE2, PrevMinus_sq, Matrix.one_mul]

/-! ### 3. Complexified space, complete 8-vector orthogonal eigenbasis, and `ω = |p|` -/

/-- Complexification of a real 8×8 matrix on `W8`. -/
def ofC (M : Matrix W8 W8 ℝ) : Matrix W8 W8 ℂ := M.map (algebraMap ℝ ℂ)

def Vℂ (a : Fin 3) (p : ℝ) : Matrix W8 W8 ℂ := ofC (axisVs_p a p)
def J0ℂ (a : Fin 3) : Matrix W8 W8 ℂ := ofC (J0 a)
def Jmovℂ (a : Fin 3) : Matrix W8 W8 ℂ := ofC (Jmov a)
def JRmovℂ (a : Fin 3) : Matrix W8 W8 ℂ := ofC (JRmov a)
def Emovℂ (a : Fin 3) : Matrix W8 W8 ℂ := ofC (Emov a)
def Pmovℂ (a : Fin 3) : Matrix W8 W8 ℂ := ofC (Pmov a)
def Pstatℂ (a : Fin 3) : Matrix W8 W8 ℂ := ofC (Pstat a)

lemma ofC_mul (M N : Matrix W8 W8 ℝ) : ofC (M * N) = ofC M * ofC N :=
  Matrix.map_mul

lemma ofC_smul (r : ℝ) (M : Matrix W8 W8 ℝ) : ofC (r • M) = (r : ℂ) • ofC M := by
  ext i j; simp [ofC]

lemma ofC_add (M N : Matrix W8 W8 ℝ) : ofC (M + N) = ofC M + ofC N := by
  ext i j; simp [ofC]

lemma ofC_sub (M N : Matrix W8 W8 ℝ) : ofC (M - N) = ofC M - ofC N := by
  ext i j; simp [ofC]

lemma ofC_neg (M : Matrix W8 W8 ℝ) : ofC (-M) = -ofC M := by
  ext i j; simp [ofC]

lemma ofC_one : ofC (1 : Matrix W8 W8 ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [ofC, Matrix.one_apply, h]

lemma ofC_transpose (M : Matrix W8 W8 ℝ) : ofC (Mᵀ) = (ofC M)ᵀ := by
  ext i j; simp [ofC]

lemma ofC_mulVec_real (M : Matrix W8 W8 ℝ) (v : W8 → ℝ) :
    ofC M *ᵥ (fun i => (v i : ℂ)) = fun i => ((M *ᵥ v) i : ℂ) := by
  ext i
  simp [ofC, Matrix.mulVec, dotProduct]

lemma ofC_mulVec_conj (M : Matrix W8 W8 ℝ) (v : W8 → ℂ) (μ : ℂ)
    (hv : ofC M *ᵥ v = μ • v) :
    ofC M *ᵥ (fun i => star (v i)) = (star μ) • (fun i => star (v i)) := by
  ext i
  have hi := congrArg star (congrFun hv i)
  simp only [ofC, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, star_sum, star_mul'] at hi ⊢
  simpa [mul_comm, Complex.conj_ofReal] using hi

/-- First `+p` light-cone eigenvector (`V = exp(I p)`, `Jmov = +I`, `JRmov = +I`, `Emov = +1`). -/
def ePlus1 (a : Fin 3) : W8 → ℂ :=
  match a with
  | 0 => Sum.elim ![I, -1, 0, 0] ![-I, 1, 0, 0]
  | 1 => Sum.elim ![I, 0, -1, 0] ![-I, 0, 1, 0]
  | 2 => Sum.elim ![I, 0, 0, -1] ![-I, 0, 0, 1]

/-- Second `+p` light-cone eigenvector (`V = exp(I p)`, `Jmov = +I`, `JRmov = -I`, `Emov = -1`). -/
def ePlus2 (a : Fin 3) : W8 → ℂ :=
  match a with
  | 0 => Sum.elim ![0, 0, I, -1] ![0, 0, -I, 1]
  | 1 => Sum.elim ![0, -I, 0, -1] ![0, I, 0, 1]
  | 2 => Sum.elim ![0, I, -1, 0] ![0, -I, 1, 0]

/-- First `-p` light-cone eigenvector (`V = exp(-I p)`, `Jmov = -I`, `JRmov = -I`, `Emov = +1`). -/
def eMinus1 (a : Fin 3) : W8 → ℂ := fun i => star (ePlus1 a i)

/-- Second `-p` light-cone eigenvector (`V = exp(-I p)`, `Jmov = -I`, `JRmov = +I`, `Emov = -1`). -/
def eMinus2 (a : Fin 3) : W8 → ℂ := fun i => star (ePlus2 a i)

/-- Staggered moving eigenvector (`V = -exp(-I p)`, `Jmov = +I`, `JRmov = 0`, `Emov = 0`). -/
def ePiPlus (a : Fin 3) : W8 → ℂ :=
  match a with
  | 0 => Sum.elim ![-I, -1, I, 1] ![-I, -1, I, 1]
  | 1 => Sum.elim ![-1, -I, I, 1] ![-1, -I, I, 1]
  | 2 => Sum.elim ![I, -I, -1, 1] ![I, -I, -1, 1]

/-- Staggered moving eigenvector (`V = -exp(I p)`, `Jmov = -I`, `JRmov = 0`, `Emov = 0`). -/
def ePiMinus (a : Fin 3) : W8 → ℂ := fun i => star (ePiPlus a i)

/-- Static `+1` real eigenvector (`V = +1`, `Jmov = 0`, nonzero for all `p`). -/
def eStatPlus (a : Fin 3) (p : ℝ) : W8 → ℝ :=
  if 0 ≤ Real.cos p then
    (1 + Real.cos p) • ComplexTick.v8 - Real.sin p • u8 a
  else
    (-Real.sin p) • ComplexTick.v8 + (1 - Real.cos p) • u8 a

/-- Static `-1` real eigenvector (`V = -1`, `Jmov = 0`, nonzero for all `p`). -/
def eStatMinus (a : Fin 3) (p : ℝ) : W8 → ℝ :=
  if 0 ≤ Real.cos p then
    Real.sin p • ComplexTick.v8 + (1 + Real.cos p) • u8 a
  else
    (1 - Real.cos p) • ComplexTick.v8 + Real.sin p • u8 a

/-- The 8-vector basis on `W8 → ℂ` for axis `a` and momentum parameter `p`. -/
def eigenvec8 (a : Fin 3) (p : ℝ) : Fin 8 → (W8 → ℂ)
  | 0 => ePlus1 a
  | 1 => ePlus2 a
  | 2 => eMinus1 a
  | 3 => eMinus2 a
  | 4 => ePiPlus a
  | 5 => ePiMinus a
  | 6 => fun i => (eStatPlus a p i : ℂ)
  | 7 => fun i => (eStatMinus a p i : ℂ)

lemma Pstatℂ_zero_of_dots (a : Fin 3) (v : W8 → ℂ)
    (hv : (fun k => (ComplexTick.v8 k : ℂ)) ⬝ᵥ v = 0)
    (hu : (fun k => (u8 a k : ℂ)) ⬝ᵥ v = 0) :
    Pstatℂ a *ᵥ v = 0 := by
  have hS : Pstatℂ a = (1 / 2 : ℂ) • (vecMulVec (fun k => (ComplexTick.v8 k : ℂ)) (fun k => (ComplexTick.v8 k : ℂ)) +
      vecMulVec (fun k => (u8 a k : ℂ)) (fun k => (u8 a k : ℂ))) := by
    unfold Pstatℂ Pstat ComplexTick.Cn
    ext i j
    simp [ofC, u8, vecMulVec_apply]
    push_cast; ring
  rw [hS, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul,
    hv, hu, zero_smul, zero_smul, add_zero, smul_zero]

lemma Pmovℂ_of_Pstatℂ_zero (a : Fin 3) (v : W8 → ℂ) (h : Pstatℂ a *ᵥ v = 0) :
    Pmovℂ a *ᵥ v = v := by
  unfold Pmovℂ Pmov
  rw [ofC_sub, ofC_one, Matrix.sub_mulVec, Matrix.one_mulVec]
  unfold Pstatℂ at h
  rw [h, sub_zero]

lemma ePlus1_base (a : Fin 3) :
    Pmovℂ a *ᵥ ePlus1 a = ePlus1 a ∧
    ofC Rev *ᵥ ePlus1 a = -ePlus1 a ∧
    J0ℂ a *ᵥ ePlus1 a = I • ePlus1 a ∧
    ofC (JR0 a) *ᵥ ePlus1 a = I • ePlus1 a := by
  have hPstat : Pstatℂ a *ᵥ ePlus1 a = 0 := by
    apply Pstatℂ_zero_of_dots a
    · fin_cases a <;>
        simp [ComplexTick.v8, ePlus1, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
        ring
    · fin_cases a <;>
        simp [u8, J0_eq_fromBlocks, ComplexTick.v8, axisL, Lx, Ly, Lz, ePlus1, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks] <;>
        ring
  refine ⟨Pmovℂ_of_Pstatℂ_zero a _ hPstat, ?_, ?_, ?_⟩
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [ofC, Rev, ePlus1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
        Matrix.fromBlocks, Matrix.one_apply]
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [J0ℂ, J0_eq_fromBlocks, ofC, axisL, Lx, Ly, Lz, ePlus1, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [JR0_eq_fromBlocks, ofC, axisR, ComplexTick.Rx, ComplexTick.Ry, ComplexTick.Rz, ePlus1,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]

lemma ePlus2_base (a : Fin 3) :
    Pmovℂ a *ᵥ ePlus2 a = ePlus2 a ∧
    ofC Rev *ᵥ ePlus2 a = -ePlus2 a ∧
    J0ℂ a *ᵥ ePlus2 a = I • ePlus2 a ∧
    ofC (JR0 a) *ᵥ ePlus2 a = (-I) • ePlus2 a := by
  have hPstat : Pstatℂ a *ᵥ ePlus2 a = 0 := by
    apply Pstatℂ_zero_of_dots a
    · fin_cases a <;>
        simp [ComplexTick.v8, ePlus2, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
        ring
    · fin_cases a <;>
        simp [u8, J0_eq_fromBlocks, ComplexTick.v8, axisL, Lx, Ly, Lz, ePlus2, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks] <;>
        ring
  refine ⟨Pmovℂ_of_Pstatℂ_zero a _ hPstat, ?_, ?_, ?_⟩
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [ofC, Rev, ePlus2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
        Matrix.fromBlocks, Matrix.one_apply]
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [J0ℂ, J0_eq_fromBlocks, ofC, axisL, Lx, Ly, Lz, ePlus2, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [JR0_eq_fromBlocks, ofC, axisR, ComplexTick.Rx, ComplexTick.Ry, ComplexTick.Rz, ePlus2,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]

lemma ePiPlus_base (a : Fin 3) :
    Pmovℂ a *ᵥ ePiPlus a = ePiPlus a ∧
    ofC Rev *ᵥ ePiPlus a = ePiPlus a ∧
    J0ℂ a *ᵥ ePiPlus a = I • ePiPlus a := by
  have hPstat : Pstatℂ a *ᵥ ePiPlus a = 0 := by
    apply Pstatℂ_zero_of_dots a
    · fin_cases a <;>
        simp [ComplexTick.v8, ePiPlus, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four] <;>
        ring
    · fin_cases a <;>
        simp [u8, J0_eq_fromBlocks, ComplexTick.v8, axisL, Lx, Ly, Lz, ePiPlus, Matrix.mulVec,
          dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks] <;>
        ring
  refine ⟨Pmovℂ_of_Pstatℂ_zero a _ hPstat, ?_, ?_⟩
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [ofC, Rev, ePiPlus, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
        Matrix.fromBlocks, Matrix.one_apply]
  · fin_cases a <;> ext i <;> rcases i with i | i <;> fin_cases i <;>
      simp [J0ℂ, J0_eq_fromBlocks, ofC, axisL, Lx, Ly, Lz, ePiPlus, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.fromBlocks]

lemma moving_eigen_helper (a : Fin 3) (p : ℝ) (v : W8 → ℂ)
    (hP : Pmovℂ a *ᵥ v = v) (hJ : J0ℂ a *ᵥ v = I • v) :
    Jmovℂ a *ᵥ v = I • v ∧
    ((ofC Rev *ᵥ v = -v) → Vℂ a p *ᵥ v = Complex.exp (I * p) • v) ∧
    ((ofC Rev *ᵥ v = v) → Vℂ a p *ᵥ v = (-Complex.exp (-I * p)) • v) := by
  have hJm : Jmovℂ a *ᵥ v = I • v := by
    unfold Jmovℂ Jmov
    rw [ofC_mul, ← Matrix.mulVec_mulVec]
    change Pmovℂ a *ᵥ (J0ℂ a *ᵥ v) = I • v
    rw [hJ, Matrix.mulVec_smul, hP]
  have hS8 : ofC S8 *ᵥ v = -v := by
    have hs := congrArg ofC (S8_mul_Pmov a)
    rw [ofC_mul, ofC_neg] at hs
    calc ofC S8 *ᵥ v = ofC S8 *ᵥ (Pmovℂ a *ᵥ v) := by rw [hP]
      _ = (ofC S8 * Pmovℂ a) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = -(Pmovℂ a *ᵥ v) := by unfold Pmovℂ; rw [hs, Matrix.neg_mulVec]
      _ = -v := by rw [hP]
  have hV_form : Vℂ a p *ᵥ v =
      (-(Real.cos p : ℂ)) • (ofC Rev *ᵥ v) + (Real.sin p : ℂ) • (J0ℂ a *ᵥ v) := by
    unfold Vℂ axisVs_p
    rw [axisVs_eq a (Real.cos p) (Real.sin p), ofC_mul, ← Matrix.mulVec_mulVec, hS8,
      Matrix.mulVec_neg, ofC_sub, ofC_smul, ofC_smul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
    change -((Real.cos p : ℂ) • (ofC Rev *ᵥ v) - (Real.sin p : ℂ) • (J0ℂ a *ᵥ v)) = _
    rw [neg_sub, neg_smul, sub_eq_add_neg, add_comm]
  refine ⟨hJm, ?_, ?_⟩
  · intro hR
    rw [hV_form, hR, hJ, smul_neg, neg_smul, neg_neg, smul_smul, ← add_smul,
      show I * (p : ℂ) = (p : ℂ) * I by ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  · intro hR
    rw [hV_form, hR, hJ, smul_smul]
    have h1 : -I * (p : ℂ) = ((-p : ℝ) : ℂ) * I := by push_cast; ring
    have hexp : Complex.exp (-I * (p : ℂ)) = (Real.cos p : ℂ) - (Real.sin p : ℂ) * I := by
      rw [h1, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hexp, ← add_smul]
    congr 1; ring

theorem ePlus1_eigen (a : Fin 3) (p : ℝ) :
    Vℂ a p *ᵥ ePlus1 a = Complex.exp (I * p) • ePlus1 a ∧
    Jmovℂ a *ᵥ ePlus1 a = I • ePlus1 a ∧
    J0ℂ a *ᵥ ePlus1 a = I • ePlus1 a ∧
    JRmovℂ a *ᵥ ePlus1 a = I • ePlus1 a ∧
    Emovℂ a *ᵥ ePlus1 a = (1 : ℂ) • ePlus1 a ∧
    Pmovℂ a *ᵥ ePlus1 a = ePlus1 a := by
  obtain ⟨hP, hR, hJ, hJR0⟩ := ePlus1_base a
  obtain ⟨hJm, hV, _⟩ := moving_eigen_helper a p (ePlus1 a) hP hJ
  have hPM : ofC PrevMinus *ᵥ ePlus1 a = ePlus1 a := by
    unfold PrevMinus
    rw [ofC_smul, ofC_sub, ofC_one, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hR, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  have hJR : JRmovℂ a *ᵥ ePlus1 a = I • ePlus1 a := by
    unfold JRmovℂ
    rw [JRmov_eq a, ofC_mul, ← Matrix.mulVec_mulVec, hPM, hJR0]
  have hE : Emovℂ a *ᵥ ePlus1 a = (1 : ℂ) • ePlus1 a := by
    unfold Emovℂ
    rw [Emov_eq a, ofC_neg, ofC_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    change -(Jmovℂ a *ᵥ (JRmovℂ a *ᵥ ePlus1 a)) = (1 : ℂ) • ePlus1 a
    rw [hJR, Matrix.mulVec_smul, hJm, smul_smul, I_mul_I, neg_one_smul, neg_neg, one_smul]
  exact ⟨hV hR, hJm, hJ, hJR, hE, hP⟩

theorem ePlus2_eigen (a : Fin 3) (p : ℝ) :
    Vℂ a p *ᵥ ePlus2 a = Complex.exp (I * p) • ePlus2 a ∧
    Jmovℂ a *ᵥ ePlus2 a = I • ePlus2 a ∧
    J0ℂ a *ᵥ ePlus2 a = I • ePlus2 a ∧
    JRmovℂ a *ᵥ ePlus2 a = (-I) • ePlus2 a ∧
    Emovℂ a *ᵥ ePlus2 a = (-1 : ℂ) • ePlus2 a ∧
    Pmovℂ a *ᵥ ePlus2 a = ePlus2 a := by
  obtain ⟨hP, hR, hJ, hJR0⟩ := ePlus2_base a
  obtain ⟨hJm, hV, _⟩ := moving_eigen_helper a p (ePlus2 a) hP hJ
  have hPM : ofC PrevMinus *ᵥ ePlus2 a = ePlus2 a := by
    unfold PrevMinus
    rw [ofC_smul, ofC_sub, ofC_one, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hR, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  have hJR : JRmovℂ a *ᵥ ePlus2 a = (-I) • ePlus2 a := by
    unfold JRmovℂ
    rw [JRmov_eq a, ofC_mul, ← Matrix.mulVec_mulVec, hPM, hJR0]
  have hE : Emovℂ a *ᵥ ePlus2 a = (-1 : ℂ) • ePlus2 a := by
    unfold Emovℂ
    rw [Emov_eq a, ofC_neg, ofC_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    change -(Jmovℂ a *ᵥ (JRmovℂ a *ᵥ ePlus2 a)) = (-1 : ℂ) • ePlus2 a
    rw [hJR, Matrix.mulVec_smul, hJm, smul_smul]
    simp [I_mul_I]
  exact ⟨hV hR, hJm, hJ, hJR, hE, hP⟩

theorem eMinus1_eigen (a : Fin 3) (p : ℝ) :
    Vℂ a p *ᵥ eMinus1 a = Complex.exp (-I * p) • eMinus1 a ∧
    Jmovℂ a *ᵥ eMinus1 a = (-I) • eMinus1 a ∧
    J0ℂ a *ᵥ eMinus1 a = (-I) • eMinus1 a ∧
    JRmovℂ a *ᵥ eMinus1 a = (-I) • eMinus1 a ∧
    Emovℂ a *ᵥ eMinus1 a = (1 : ℂ) • eMinus1 a ∧
    Pmovℂ a *ᵥ eMinus1 a = eMinus1 a := by
  obtain ⟨hV, hJm, hJ0, hJR, hE, hP⟩ := ePlus1_eigen a p
  have h1 := ofC_mulVec_conj (axisVs_p a p) (ePlus1 a) (Complex.exp (I * p)) hV
  have h2 := ofC_mulVec_conj (Jmov a) (ePlus1 a) I hJm
  have h3 := ofC_mulVec_conj (J0 a) (ePlus1 a) I hJ0
  have h4 := ofC_mulVec_conj (JRmov a) (ePlus1 a) I hJR
  have h5 := ofC_mulVec_conj (Emov a) (ePlus1 a) 1 hE
  have h6 := ofC_mulVec_conj (Pmov a) (ePlus1 a) 1 (by simpa [Pmovℂ] using hP)
  have hexp : star (Complex.exp (I * (p : ℂ))) = Complex.exp (-I * (p : ℂ)) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp] at h1; exact h1
  · rw [Complex.star_def, Complex.conj_I] at h2; exact h2
  · rw [Complex.star_def, Complex.conj_I] at h3; exact h3
  · rw [Complex.star_def, Complex.conj_I] at h4; exact h4
  · rw [star_one] at h5; exact h5
  · rw [star_one, one_smul] at h6; exact h6

theorem eMinus2_eigen (a : Fin 3) (p : ℝ) :
    Vℂ a p *ᵥ eMinus2 a = Complex.exp (-I * p) • eMinus2 a ∧
    Jmovℂ a *ᵥ eMinus2 a = (-I) • eMinus2 a ∧
    J0ℂ a *ᵥ eMinus2 a = (-I) • eMinus2 a ∧
    JRmovℂ a *ᵥ eMinus2 a = I • eMinus2 a ∧
    Emovℂ a *ᵥ eMinus2 a = (-1 : ℂ) • eMinus2 a ∧
    Pmovℂ a *ᵥ eMinus2 a = eMinus2 a := by
  obtain ⟨hV, hJm, hJ0, hJR, hE, hP⟩ := ePlus2_eigen a p
  have h1 := ofC_mulVec_conj (axisVs_p a p) (ePlus2 a) (Complex.exp (I * p)) hV
  have h2 := ofC_mulVec_conj (Jmov a) (ePlus2 a) I hJm
  have h3 := ofC_mulVec_conj (J0 a) (ePlus2 a) I hJ0
  have h4 := ofC_mulVec_conj (JRmov a) (ePlus2 a) (-I) hJR
  have h5 := ofC_mulVec_conj (Emov a) (ePlus2 a) (-1) hE
  have h6 := ofC_mulVec_conj (Pmov a) (ePlus2 a) 1 (by simpa [Pmovℂ] using hP)
  have hexp : star (Complex.exp (I * (p : ℂ))) = Complex.exp (-I * (p : ℂ)) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp] at h1; exact h1
  · rw [Complex.star_def, Complex.conj_I] at h2; exact h2
  · rw [Complex.star_def, Complex.conj_I] at h3; exact h3
  · rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg] at h4; exact h4
  · rw [star_neg, star_one] at h5; exact h5
  · rw [star_one, one_smul] at h6; exact h6

theorem ePiPlus_eigen (a : Fin 3) (p : ℝ) :
    Vℂ a p *ᵥ ePiPlus a = (-Complex.exp (-I * p)) • ePiPlus a ∧
    Jmovℂ a *ᵥ ePiPlus a = I • ePiPlus a ∧
    J0ℂ a *ᵥ ePiPlus a = I • ePiPlus a ∧
    JRmovℂ a *ᵥ ePiPlus a = 0 ∧
    Emovℂ a *ᵥ ePiPlus a = 0 ∧
    Pmovℂ a *ᵥ ePiPlus a = ePiPlus a := by
  obtain ⟨hP, hR, hJ⟩ := ePiPlus_base a
  obtain ⟨hJm, _, hV⟩ := moving_eigen_helper a p (ePiPlus a) hP hJ
  have hPM : ofC PrevMinus *ᵥ ePiPlus a = 0 := by
    unfold PrevMinus
    rw [ofC_smul, ofC_sub, ofC_one, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hR, sub_self, smul_zero]
  have hJR : JRmovℂ a *ᵥ ePiPlus a = 0 := by
    unfold JRmovℂ
    rw [JRmov_eq a, ofC_mul, ← Matrix.mulVec_mulVec, hPM, Matrix.mulVec_zero]
  have hE : Emovℂ a *ᵥ ePiPlus a = 0 := by
    unfold Emovℂ
    rw [Emov_eq_Eaxis_PrevMinus a, ofC_mul, ← Matrix.mulVec_mulVec, hPM, Matrix.mulVec_zero]
  exact ⟨hV hR, hJm, hJ, hJR, hE, hP⟩

theorem ePiMinus_eigen (a : Fin 3) (p : ℝ) :
    Vℂ a p *ᵥ ePiMinus a = (-Complex.exp (I * p)) • ePiMinus a ∧
    Jmovℂ a *ᵥ ePiMinus a = (-I) • ePiMinus a ∧
    J0ℂ a *ᵥ ePiMinus a = (-I) • ePiMinus a ∧
    JRmovℂ a *ᵥ ePiMinus a = 0 ∧
    Emovℂ a *ᵥ ePiMinus a = 0 ∧
    Pmovℂ a *ᵥ ePiMinus a = ePiMinus a := by
  obtain ⟨hV, hJm, hJ0, hJR, hE, hP⟩ := ePiPlus_eigen a p
  have h1 := ofC_mulVec_conj (axisVs_p a p) (ePiPlus a) (-Complex.exp (-I * p)) hV
  have h2 := ofC_mulVec_conj (Jmov a) (ePiPlus a) I hJm
  have h3 := ofC_mulVec_conj (J0 a) (ePiPlus a) I hJ0
  have h4 := ofC_mulVec_conj (JRmov a) (ePiPlus a) 0 (by simpa [JRmovℂ, zero_smul] using hJR)
  have h5 := ofC_mulVec_conj (Emov a) (ePiPlus a) 0 (by simpa [Emovℂ, zero_smul] using hE)
  have h6 := ofC_mulVec_conj (Pmov a) (ePiPlus a) 1 (by simpa [Pmovℂ] using hP)
  have hexp : star (-Complex.exp (-I * (p : ℂ))) = -Complex.exp (I * (p : ℂ)) := by
    simp only [star_neg, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp] at h1; exact h1
  · rw [Complex.star_def, Complex.conj_I] at h2; exact h2
  · rw [Complex.star_def, Complex.conj_I] at h3; exact h3
  · rw [star_zero, zero_smul] at h4; exact h4
  · rw [star_zero, zero_smul] at h5; exact h5
  · rw [star_one, one_smul] at h6; exact h6

lemma axisVs_p_v8_u8 (a : Fin 3) (p : ℝ) :
    axisVs_p a p *ᵥ ComplexTick.v8 = Real.cos p • ComplexTick.v8 - Real.sin p • u8 a ∧
    axisVs_p a p *ᵥ u8 a = (-Real.sin p) • ComplexTick.v8 - Real.cos p • u8 a := by
  constructor
  · unfold axisVs_p
    rw [axisVs_eq a, ← Matrix.mulVec_mulVec, S8_v8, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, ComplexTick.Rev_v8]; rfl
  · unfold axisVs_p
    rw [axisVs_eq a, ← Matrix.mulVec_mulVec, S8_u8 a, Matrix.mulVec_neg, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Rev_u8 a]
    have hJu : J0 a *ᵥ u8 a = -ComplexTick.v8 := by
      unfold u8
      rw [Matrix.mulVec_mulVec, J0_sq a, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hJu, smul_neg]
    ext i; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem eStat_eigen (a : Fin 3) (p : ℝ) :
    axisVs_p a p *ᵥ eStatPlus a p = eStatPlus a p ∧
    axisVs_p a p *ᵥ eStatMinus a p = -eStatMinus a p ∧
    Pstat a *ᵥ eStatPlus a p = eStatPlus a p ∧
    Pstat a *ᵥ eStatMinus a p = eStatMinus a p ∧
    Jmov a *ᵥ eStatPlus a p = 0 ∧
    Jmov a *ᵥ eStatMinus a p = 0 := by
  obtain ⟨hVv, hVu⟩ := axisVs_p_v8_u8 a p
  have hPv := Pstat_v8 a
  have hPu := Pstat_u8 a
  have hsc : Real.cos p ^ 2 + Real.sin p ^ 2 = 1 := Real.cos_sq_add_sin_sq p
  have hJ : ∀ w : W8 → ℝ, Pstat a *ᵥ w = w → Jmov a *ᵥ w = 0 := by
    intro w hw
    calc Jmov a *ᵥ w = Jmov a *ᵥ (Pstat a *ᵥ w) := by rw [hw]
      _ = (Jmov a * Pstat a) *ᵥ w := Matrix.mulVec_mulVec _ _ _
      _ = 0 := by rw [Jmov_mul_Pstat a, Matrix.zero_mulVec]
  have hPlus : axisVs_p a p *ᵥ eStatPlus a p = eStatPlus a p := by
    unfold eStatPlus
    split_ifs
    · have s1 : Real.cos p * (1 + Real.cos p) - Real.sin p * (-Real.sin p) = 1 + Real.cos p := by
        linear_combination hsc
      have s2 : -(Real.sin p * (1 + Real.cos p)) - -(Real.cos p * Real.sin p) = -Real.sin p := by
        ring
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hVv, hVu]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (ComplexTick.v8 i) * s1 + (u8 a i) * s2
    · have s1 : -(Real.cos p * Real.sin p) + (1 - Real.cos p) * (-Real.sin p) = -Real.sin p := by
        ring
      have s2 : -(-(Real.sin p * Real.sin p)) - Real.cos p * (1 - Real.cos p) = 1 - Real.cos p := by
        linear_combination hsc
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hVv, hVu]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (ComplexTick.v8 i) * s1 + (u8 a i) * s2
  have hMinus : axisVs_p a p *ᵥ eStatMinus a p = -eStatMinus a p := by
    unfold eStatMinus
    split_ifs
    · have s1 : Real.sin p * Real.cos p + (1 + Real.cos p) * (-Real.sin p) = -Real.sin p := by
        ring
      have s2 : -(Real.sin p * Real.sin p) - (1 + Real.cos p) * Real.cos p = -(1 + Real.cos p) := by
        linear_combination -hsc
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hVv, hVu]
      ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (ComplexTick.v8 i) * s1 + (u8 a i) * s2
    · have s1 : (1 - Real.cos p) * Real.cos p + Real.sin p * (-Real.sin p) = -(1 - Real.cos p) := by
        linear_combination -hsc
      have s2 : -((1 - Real.cos p) * Real.sin p) - Real.sin p * Real.cos p = -Real.sin p := by
        ring
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hVv, hVu]
      ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (ComplexTick.v8 i) * s1 + (u8 a i) * s2
  have hP1 : Pstat a *ᵥ eStatPlus a p = eStatPlus a p := by
    unfold eStatPlus
    split_ifs <;> simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hPv, hPu]
  have hP2 : Pstat a *ᵥ eStatMinus a p = eStatMinus a p := by
    unfold eStatMinus
    split_ifs <;> simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hPv, hPu]
  exact ⟨hPlus, hMinus, hP1, hP2, hJ _ hP1, hJ _ hP2⟩

theorem eStat_dot (a : Fin 3) (p : ℝ) :
    eStatPlus a p ⬝ᵥ eStatPlus a p ≠ 0 ∧
    eStatMinus a p ⬝ᵥ eStatMinus a p ≠ 0 ∧
    eStatPlus a p ⬝ᵥ eStatMinus a p = 0 := by
  have hv := ComplexTick.v8_dot
  have hu := u8_dot a
  have hvu := v8_dot_u8 a
  have huv : u8 a ⬝ᵥ ComplexTick.v8 = 0 := by rw [dotProduct_comm]; exact hvu
  have hsc : Real.cos p ^ 2 + Real.sin p ^ 2 = 1 := Real.cos_sq_add_sin_sq p
  refine ⟨?_, ?_, ?_⟩
  · unfold eStatPlus
    split_ifs with hc
    · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hv, hu, hvu, huv]
      simp only [smul_eq_mul]; nlinarith [hsc, hc]
    · have hc' : Real.cos p < 0 := lt_of_not_ge hc
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hv, hu, hvu, huv]
      simp only [smul_eq_mul]; nlinarith [hsc, hc']
  · unfold eStatMinus
    split_ifs with hc
    · rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hv, hu, hvu, huv]
      simp only [smul_eq_mul]; nlinarith [hsc, hc]
    · have hc' : Real.cos p < 0 := lt_of_not_ge hc
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hv, hu, hvu, huv]
      simp only [smul_eq_mul]; nlinarith [hsc, hc']
  · unfold eStatPlus eStatMinus
    split_ifs with hc
    · rw [sub_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hv, hu, hvu, huv]; ring
    · rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hv, hu, hvu, huv]; ring

lemma moving6_gram (a : Fin 3) :
    let m : Fin 6 → (W8 → ℂ) := ![ePlus1 a, ePlus2 a, eMinus1 a, eMinus2 a, ePiPlus a, ePiMinus a]
    (∀ i : Fin 6, (fun k => star (m i k)) ⬝ᵥ m i ≠ 0) ∧
    (∀ i j : Fin 6, i ≠ j → (fun k => star (m i k)) ⬝ᵥ m j = 0) := by
  intro m
  constructor
  · intro i
    fin_cases a <;> fin_cases i <;>
      simp [m, ePlus1, ePlus2, eMinus1, eMinus2, ePiPlus, ePiMinus, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_four] <;> norm_num
  · intro i j hij
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [m, ePlus1, ePlus2, eMinus1, eMinus2, ePiPlus, ePiMinus, dotProduct,
          Fintype.sum_sum_type, Fin.sum_univ_four] <;> norm_num)

lemma Pmov_Pstat_orth (u v : W8 → ℂ) (a : Fin 3)
    (hu : Pmovℂ a *ᵥ u = u) (hv : Pstatℂ a *ᵥ v = v) :
    (fun k => star (u k)) ⬝ᵥ v = 0 := by
  have h0 : Pmov a * Pstat a = 0 := Pmov_mul_Pstat a
  have h0C : Pmovℂ a * Pstatℂ a = 0 := by
    unfold Pmovℂ Pstatℂ
    rw [← ofC_mul, h0]
    ext i j; simp [ofC]
  have hT : (Pmovℂ a)ᵀ = Pmovℂ a := by
    unfold Pmovℂ
    rw [← ofC_transpose, Pmov_symm a]
  have hu' : (fun k => star (u k)) ⬝ᵥ v = ((fun k => star (u k)) ᵥ* Pmovℂ a) ⬝ᵥ v := by
    have hs : Pmovℂ a *ᵥ (fun k => star (u k)) = fun k => star (u k) := by
      have hc := ofC_mulVec_conj (Pmov a) u 1 (by simpa [Pmovℂ] using hu)
      simpa [Pmovℂ] using hc
    rw [← Matrix.mulVec_transpose, hT, hs]
  rw [hu', ← Matrix.dotProduct_mulVec, ← hv, Matrix.mulVec_mulVec, h0C, Matrix.zero_mulVec,
    dotProduct_zero]

/-- All 8 vectors `eigenvec8 a p` are nonzero and mutually Hermitian-orthogonal. -/
theorem eigenbasis_orthogonal_nonzero (a : Fin 3) (p : ℝ) :
    (∀ i : Fin 8, (fun k => star (eigenvec8 a p i k)) ⬝ᵥ eigenvec8 a p i ≠ 0) ∧
    (∀ i j : Fin 8, i ≠ j → (fun k => star (eigenvec8 a p i k)) ⬝ᵥ eigenvec8 a p j = 0) := by
  obtain ⟨hm_nz, hm_orth⟩ := moving6_gram a
  obtain ⟨hs1, hs2, hs12⟩ := eStat_dot a p
  obtain ⟨_, _, hPs1, hPs2, _, _⟩ := eStat_eigen a p
  have hPstatC : ∀ w : W8 → ℝ, Pstat a *ᵥ w = w →
      Pstatℂ a *ᵥ (fun k => (w k : ℂ)) = fun k => (w k : ℂ) := by
    intro w hw
    unfold Pstatℂ
    rw [ofC_mulVec_real, hw]
  have hstat_nz : ∀ w : W8 → ℝ, w ⬝ᵥ w ≠ 0 →
      (fun k => star (w k : ℂ)) ⬝ᵥ (fun k => (w k : ℂ)) ≠ 0 := by
    intro w hw heq
    apply hw
    have hre : ((fun k => ((w k : ℂ))) ⬝ᵥ (fun k => (w k : ℂ))).re = 0 := by
      simpa [Complex.conj_ofReal] using congrArg Complex.re heq
    simpa [dotProduct] using hre
  have hP1 := hPstatC _ hPs1
  have hP2 := hPstatC _ hPs2
  have hPm0 := (ePlus1_eigen a p).2.2.2.2.2
  have hPm1 := (ePlus2_eigen a p).2.2.2.2.2
  have hPm2 := (eMinus1_eigen a p).2.2.2.2.2
  have hPm3 := (eMinus2_eigen a p).2.2.2.2.2
  have hPm4 := (ePiPlus_eigen a p).2.2.2.2.2
  have hPm5 := (ePiMinus_eigen a p).2.2.2.2.2
  constructor
  · intro i
    fin_cases i
    · exact hm_nz 0
    · exact hm_nz 1
    · exact hm_nz 2
    · exact hm_nz 3
    · exact hm_nz 4
    · exact hm_nz 5
    · exact hstat_nz _ hs1
    · exact hstat_nz _ hs2
  · intro i j hij
    have hsym : ∀ u v : W8 → ℂ, (fun k => star (u k)) ⬝ᵥ v = 0 →
        (fun k => star (v k)) ⬝ᵥ u = 0 := by
      intro u v huv
      have := congrArg star huv
      simpa [dotProduct, star_sum, star_mul', mul_comm] using this
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hm_orth 0 1 (by decide)
    · exact hm_orth 0 2 (by decide)
    · exact hm_orth 0 3 (by decide)
    · exact hm_orth 0 4 (by decide)
    · exact hm_orth 0 5 (by decide)
    · exact Pmov_Pstat_orth _ _ a hPm0 hP1
    · exact Pmov_Pstat_orth _ _ a hPm0 hP2
    · exact hm_orth 1 0 (by decide)
    · exact absurd rfl hij
    · exact hm_orth 1 2 (by decide)
    · exact hm_orth 1 3 (by decide)
    · exact hm_orth 1 4 (by decide)
    · exact hm_orth 1 5 (by decide)
    · exact Pmov_Pstat_orth _ _ a hPm1 hP1
    · exact Pmov_Pstat_orth _ _ a hPm1 hP2
    · exact hm_orth 2 0 (by decide)
    · exact hm_orth 2 1 (by decide)
    · exact absurd rfl hij
    · exact hm_orth 2 3 (by decide)
    · exact hm_orth 2 4 (by decide)
    · exact hm_orth 2 5 (by decide)
    · exact Pmov_Pstat_orth _ _ a hPm2 hP1
    · exact Pmov_Pstat_orth _ _ a hPm2 hP2
    · exact hm_orth 3 0 (by decide)
    · exact hm_orth 3 1 (by decide)
    · exact hm_orth 3 2 (by decide)
    · exact absurd rfl hij
    · exact hm_orth 3 4 (by decide)
    · exact hm_orth 3 5 (by decide)
    · exact Pmov_Pstat_orth _ _ a hPm3 hP1
    · exact Pmov_Pstat_orth _ _ a hPm3 hP2
    · exact hm_orth 4 0 (by decide)
    · exact hm_orth 4 1 (by decide)
    · exact hm_orth 4 2 (by decide)
    · exact hm_orth 4 3 (by decide)
    · exact absurd rfl hij
    · exact hm_orth 4 5 (by decide)
    · exact Pmov_Pstat_orth _ _ a hPm4 hP1
    · exact Pmov_Pstat_orth _ _ a hPm4 hP2
    · exact hm_orth 5 0 (by decide)
    · exact hm_orth 5 1 (by decide)
    · exact hm_orth 5 2 (by decide)
    · exact hm_orth 5 3 (by decide)
    · exact hm_orth 5 4 (by decide)
    · exact absurd rfl hij
    · exact Pmov_Pstat_orth _ _ a hPm5 hP1
    · exact Pmov_Pstat_orth _ _ a hPm5 hP2
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm0 hP1)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm1 hP1)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm2 hP1)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm3 hP1)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm4 hP1)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm5 hP1)
    · exact absurd rfl hij
    · simp only [eigenvec8, Complex.star_def, Complex.conj_ofReal, dotProduct,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
      exact hs12
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm0 hP2)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm1 hP2)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm2 hP2)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm3 hP2)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm4 hP2)
    · exact hsym _ _ (Pmov_Pstat_orth _ _ a hPm5 hP2)
    · simp only [eigenvec8, Complex.star_def, Complex.conj_ofReal, dotProduct,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
      simpa [dotProduct, mul_comm] using hs12
    · exact absurd rfl hij

/-- The 8 explicit eigenvectors form a linearly independent family (hence a complete basis of `W8 → ℂ`). -/
theorem eigenbasis_linearIndependent (a : Fin 3) (p : ℝ) :
    LinearIndependent ℂ (eigenvec8 a p) := by
  obtain ⟨hnz, horth⟩ := eigenbasis_orthogonal_nonzero a p
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hdot : (fun k => star (eigenvec8 a p j k)) ⬝ᵥ (∑ i, c i • eigenvec8 a p i) = 0 := by
    rw [hc, dotProduct_zero]
  have hsum : (fun k => star (eigenvec8 a p j k)) ⬝ᵥ (∑ i, c i • eigenvec8 a p i) =
      ∑ i, c i * ((fun k => star (eigenvec8 a p j k)) ⬝ᵥ eigenvec8 a p i) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at hdot
  have hsingle : ∑ i, c i * ((fun k => star (eigenvec8 a p j k)) ⬝ᵥ eigenvec8 a p i) =
      c j * ((fun k => star (eigenvec8 a p j k)) ⬝ᵥ eigenvec8 a p j) := by
    refine Finset.sum_eq_single j ?_ (by simp)
    intro i _ hij
    rw [horth j i hij.symm, mul_zero]
  rw [hsingle, mul_eq_zero] at hdot
  exact hdot.resolve_right (hnz j)

/-! ### 3b. Exact linear dispersion `ω = |p|` (speed `1`, zero dispersion) -/

/-- Exact dispersion on `[-π, π]`: `arccos (cos p) = |p|`. -/
theorem arccos_cos_eq_abs {p : ℝ} (hp1 : -Real.pi ≤ p) (hp2 : p ≤ Real.pi) :
    Real.arccos (Real.cos p) = |p| := by
  rcases le_total 0 p with hp0 | hp0
  · rw [abs_of_nonneg hp0, Real.arccos_cos hp0 hp2]
  · rw [abs_of_nonpos hp0, ← Real.cos_neg, Real.arccos_cos (neg_nonneg.mpr hp0) (by linarith)]

theorem hasDerivAt_arccos_cos_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < Real.pi) :
    HasDerivAt (fun x => Real.arccos (Real.cos x)) 1 p := by
  have hev : (fun x => Real.arccos (Real.cos x)) =ᶠ[nhds p] id := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact Real.arccos_cos hx.1.le hx.2.le
  exact (hasDerivAt_id p).congr_of_eventuallyEq hev

theorem hasDerivAt_arccos_cos_neg {p : ℝ} (hp0 : -Real.pi < p) (hp1 : p < 0) :
    HasDerivAt (fun x => Real.arccos (Real.cos x)) (-1) p := by
  have hev : (fun x => Real.arccos (Real.cos x)) =ᶠ[nhds p] (fun x => -x) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    rw [← Real.cos_neg]
    exact Real.arccos_cos (by linarith [hx.2]) (by linarith [hx.1])
  exact ((hasDerivAt_id p).neg).congr_of_eventuallyEq hev

theorem deriv2_arccos_cos_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < Real.pi) :
    deriv (deriv (fun x => Real.arccos (Real.cos x))) p = 0 := by
  have hev : deriv (fun x => Real.arccos (Real.cos x)) =ᶠ[nhds p] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact (hasDerivAt_arccos_cos_pos hx.1 hx.2).deriv
  rw [hev.deriv_eq, deriv_const]

theorem deriv2_arccos_cos_neg {p : ℝ} (hp0 : -Real.pi < p) (hp1 : p < 0) :
    deriv (deriv (fun x => Real.arccos (Real.cos x))) p = 0 := by
  have hev : deriv (fun x => Real.arccos (Real.cos x)) =ᶠ[nhds p] fun _ => (-1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact (hasDerivAt_arccos_cos_neg hx.1 hx.2).deriv
  rw [hev.deriv_eq, deriv_const]

/-- Link to `GroupSpeedBoundOnTheWalk`: the scalar band `ω = arccos (F a b c 0)` on any axis has speed `1`. -/
theorem scalar_axis_speed_one (a' b' c' : ℝ)
    (hF : |Physics.SpaceTime.WalkOnLinksLaw.F a' b' c' 0| < 1)
    (haxis : (b' = 0 ∧ c' = 0) ∨ (a' = 0 ∧ c' = 0) ∨ (a' = 0 ∧ b' = 0)) :
    ∃ ωa ωb ωc : ℝ,
      HasDerivAt (fun x => Real.arccos (Physics.SpaceTime.WalkOnLinksLaw.F x b' c' 0)) ωa a' ∧
      HasDerivAt (fun x => Real.arccos (Physics.SpaceTime.WalkOnLinksLaw.F a' x c' 0)) ωb b' ∧
      HasDerivAt (fun x => Real.arccos (Physics.SpaceTime.WalkOnLinksLaw.F a' b' x 0)) ωc c' ∧
      ωa ^ 2 + ωb ^ 2 + ωc ^ 2 = 1 := by
  obtain ⟨_, hbox⟩ := Physics.SpaceTime.GroupSpeedBoundOnTheWalk.group_speed_bound a' b' c' 0
  obtain ⟨ωa, ωb, ωc, ha, hb, hc, _, _, hmassless⟩ := hbox hF
  refine ⟨ωa, ωb, ωc, ha, hb, hc, ?_⟩
  exact hmassless ⟨rfl, haxis⟩

/-! ### 4. Answer to the "two polarisations" question -/

/-- Because `V - Vᵀ = (2 * sin p) • Jmov a`, whenever `sin p ≠ 0`, EVERY eigenvector of `Vℂ a p`
at eigenvalue `exp (I * p)` is forced to have `Jmov = +I`, and every eigenvector at `exp (-I * p)`
is forced to have `Jmov = -I`. Thus `±I` of `Jmov` separates conjugate frequencies, not the
2-dimensional degeneracy at a single frequency `exp (I * p)`. -/
theorem Jmov_locked_to_eigenphase (a : Fin 3) (p : ℝ) (hs : Real.sin p ≠ 0) (v : W8 → ℂ) :
    (Vℂ a p *ᵥ v = Complex.exp (I * p) • v → Jmovℂ a *ᵥ v = I • v) ∧
    (Vℂ a p *ᵥ v = Complex.exp (-I * p) • v → Jmovℂ a *ᵥ v = (-I) • v) := by
  have hskew : Vℂ a p - (Vℂ a p)ᵀ = (2 * (Real.sin p : ℂ)) • Jmovℂ a := by
    have h := congrArg ofC (axisVs_sub_transpose a (Real.cos p) (Real.sin p))
    simpa [Vℂ, Jmovℂ, axisVs_p, ofC_sub, ofC_transpose, ofC_smul] using h
  have horth : (Vℂ a p)ᵀ * Vℂ a p = 1 := by
    have h := (axisVs_orth a (Real.cos p) (Real.sin p)).2
    rw [Real.cos_sq_add_sin_sq p, one_smul] at h
    have hC := congrArg ofC h
    simpa [Vℂ, axisVs_p, ofC_mul, ofC_transpose, ofC_one] using hC
  have hinv : ∀ μ : ℂ, μ ≠ 0 → Vℂ a p *ᵥ v = μ • v → (Vℂ a p)ᵀ *ᵥ v = μ⁻¹ • v := by
    intro μ hμ hv
    have h1 : (Vℂ a p)ᵀ *ᵥ (Vℂ a p *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
    rw [hv, Matrix.mulVec_smul] at h1
    have h2 := congrArg (fun x => μ⁻¹ • x) h1
    rw [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
    exact h2
  have hsC : (2 * (Real.sin p : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs)
  constructor
  · intro hv
    have hT := hinv _ (Complex.exp_ne_zero _) hv
    have hexp : Complex.exp (I * p) - (Complex.exp (I * p))⁻¹ =
        (2 * (Real.sin p : ℂ)) * I := by
      rw [← Complex.exp_neg, show -(I * (p : ℂ)) = ((-p : ℝ) : ℂ) * I by push_cast; ring,
        show I * (p : ℂ) = (p : ℂ) * I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_neg, Complex.ofReal_sin]
      ring
    have hdiff : (2 * (Real.sin p : ℂ)) • (Jmovℂ a *ᵥ v) =
        (2 * (Real.sin p : ℂ)) • (I • v) := by
      calc (2 * (Real.sin p : ℂ)) • (Jmovℂ a *ᵥ v)
          = (Vℂ a p - (Vℂ a p)ᵀ) *ᵥ v := by rw [hskew, Matrix.smul_mulVec]
        _ = (Complex.exp (I * p) - (Complex.exp (I * p))⁻¹) • v := by
            rw [Matrix.sub_mulVec, hv, hT, sub_smul]
        _ = (2 * (Real.sin p : ℂ)) • (I • v) := by rw [hexp, mul_smul]
    exact smul_right_injective (W8 → ℂ) hsC hdiff
  · intro hv
    have hT := hinv _ (Complex.exp_ne_zero _) hv
    have hexp : Complex.exp (-I * p) - (Complex.exp (-I * p))⁻¹ =
        (2 * (Real.sin p : ℂ)) * (-I) := by
      have h1 : -I * (p : ℂ) = ((-p : ℝ) : ℂ) * I := by push_cast; ring
      have h2 : -(-I * (p : ℂ)) = (p : ℂ) * I := by ring
      rw [← Complex.exp_neg, h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_neg, Complex.ofReal_sin]
      ring
    have hdiff : (2 * (Real.sin p : ℂ)) • (Jmovℂ a *ᵥ v) =
        (2 * (Real.sin p : ℂ)) • ((-I) • v) := by
      calc (2 * (Real.sin p : ℂ)) • (Jmovℂ a *ᵥ v)
          = (Vℂ a p - (Vℂ a p)ᵀ) *ᵥ v := by rw [hskew, Matrix.smul_mulVec]
        _ = (Complex.exp (-I * p) - (Complex.exp (-I * p))⁻¹) • v := by
            rw [Matrix.sub_mulVec, hv, hT, sub_smul]
        _ = (2 * (Real.sin p : ℂ)) • ((-I) • v) := by rw [hexp, mul_smul]
    exact smul_right_injective (W8 → ℂ) hsC hdiff

/-- On the 2-dimensional `exp (I * p)` eigenspace `span{ePlus1 a, ePlus2 a}`, `JRmov` commutes with
`axisVs` and splits the two degenerate light-cone polarisations into `+I` (`ePlus1 a`) and `-I`
(`ePlus2 a`). -/
theorem JRmov_splits_lightCone (a : Fin 3) (p : ℝ) :
    (∀ c s : ℝ, JRmov a * axisVs a c s = axisVs a c s * JRmov a) ∧
    (JRmov a * JRmov a = -PrevMinus) ∧
    (Vℂ a p *ᵥ ePlus1 a = Complex.exp (I * p) • ePlus1 a ∧
      Vℂ a p *ᵥ ePlus2 a = Complex.exp (I * p) • ePlus2 a) ∧
    (JRmovℂ a *ᵥ ePlus1 a = I • ePlus1 a ∧
      JRmovℂ a *ᵥ ePlus2 a = (-I) • ePlus2 a) ∧
    (Emovℂ a *ᵥ ePlus1 a = (1 : ℂ) • ePlus1 a ∧
      Emovℂ a *ᵥ ePlus2 a = (-1 : ℂ) • ePlus2 a) := by
  obtain ⟨hV1, _, _, hJR1, hE1, _⟩ := ePlus1_eigen a p
  obtain ⟨hV2, _, _, hJR2, hE2, _⟩ := ePlus2_eigen a p
  exact ⟨fun c s => JRmov_comm_axisVs a c s, JRmov_sq a, ⟨hV1, hV2⟩, ⟨hJR1, hJR2⟩, ⟨hE1, hE2⟩⟩

/-! ### 5. Collecting theorem -/

/-- **Photon on the tick (`CRY-151`).**
For the tower's massless tick `CombinedTick.Vs` specialized to any coordinate axis `a : Fin 3`
(`axisVs a c s`, and `axisVs_p a p` with `c = cos p, s = sin p`):
1. **Static/moving `2 + 6` split:** `Pstat a` (trace `2`) and `Pmov a = 1 - Pstat a` (trace `6`)
   are symmetric orthogonal projectors commuting with `axisVs a c s` for all `c, s : ℝ`.
2. **Helicity `Jmov` from the tick itself and its commutation:**
   `Jmov a := Pmov a * (Rev * D2 (axisL a) (axisL a))` satisfies `Jmov a * Jmov a = -Pmov a`,
   `Jmov a * Jmov a * Jmov a = -Jmov a`, commutes with `axisVs a c s` for all `c, s : ℝ`, and
   equals `(1 / (2 * s)) • (axisVs a c s - (axisVs a c s)ᵀ)` whenever `s ≠ 0` (`V - Vᵀ = (2 * s) • Jmov`).
3. **Obstruction on the 2 static bands:** unprojected `J0 a := Rev * D2 (axisL a) (axisL a)`
   does NOT commute with `S8`, anticommutes with `axisVs a c s` on `Pstat a`, and fails to
   commute with `axisVs a c s` whenever `c ≠ 0 ∨ s ≠ 0` (while agreeing with `Jmov a` on `Pmov a`).
4. **Exact dispersion `ω = |p|` (speed `1`, no dispersion) and complete 8-vector orthogonal eigenbasis:**
   Over `ℂ`, `eigenvec8 a p` is a linearly independent, mutually orthogonal family of 8 nonzero
   eigenvectors of `Vℂ a p` and `Jmovℂ a`:
   - 4 light-cone states `ePlus1, ePlus2` (eigenvalue `exp (I * p)`, `Jmov = +I`) and
     `eMinus1, eMinus2` (eigenvalue `exp (-I * p)`, `Jmov = -I`);
   - 2 staggered moving states `ePiPlus` (`-exp (-I * p)`, `Jmov = +I`) and
     `ePiMinus` (`-exp (I * p)`, `Jmov = -I`);
   - 2 static states `eStatPlus, eStatMinus` (`+1, -1`, `Jmov = 0`);
   with `arccos (cos p) = |p|` on `[-π, π]` and exact `HasDerivAt` group speed `±1` / zero
   second derivative on `(0, π)` and `(-π, 0)`.
5. **Two polarisations:** whenever `sin p ≠ 0`, `Jmov = ±I` is locked to the conjugate eigenphases
   `exp (±I * p)` (`Jmov_locked_to_eigenphase`); inside the 2-dim `exp (I * p)` eigenspace, the
   two degenerate polarisations `ePlus1 a, ePlus2 a` are split into `+I` and `-I` by the commuting
   projected right-turn operator `JRmov a` (`JRmov_comm_axisVs`, `JRmov_sq`). -/
theorem photon_on_the_tick (a : Fin 3) (p c s : ℝ) :
    -- 1. Static/moving 2 + 6 projectors
    (Pstat a * Pstat a = Pstat a ∧ Pmov a * Pmov a = Pmov a ∧
      Matrix.trace (Pstat a) = 2 ∧ Matrix.trace (Pmov a) = 6 ∧
      Commute (axisVs a c s) (Pstat a) ∧ Commute (axisVs a c s) (Pmov a)) ∧
    -- 2. Commuting helicity Jmov from the tick's skew part
    (Jmov a * Jmov a = -Pmov a ∧
      Jmov a * Jmov a * Jmov a = -Jmov a ∧
      Jmov a * axisVs a c s = axisVs a c s * Jmov a ∧
      axisVs a c s - (axisVs a c s)ᵀ = (2 * s) • Jmov a ∧
      (s ≠ 0 → Jmov a = (1 / (2 * s)) • (axisVs a c s - (axisVs a c s)ᵀ))) ∧
    -- 3. Obstruction for unprojected J0
    (¬ Commute (J0 a) S8 ∧
      (J0 a * axisVs a c s + axisVs a c s * J0 a) * Pstat a = 0 ∧
      ((c ≠ 0 ∨ s ≠ 0) → ¬ Commute (J0 a) (axisVs a c s)) ∧
      J0 a * Pmov a = Jmov a) ∧
    -- 4. Complete 8-vector orthogonal eigenbasis over ℂ and ω = |p| (speed 1, no dispersion)
    (LinearIndependent ℂ (eigenvec8 a p) ∧
      (Vℂ a p *ᵥ ePlus1 a = Complex.exp (I * p) • ePlus1 a ∧ Jmovℂ a *ᵥ ePlus1 a = I • ePlus1 a) ∧
      (Vℂ a p *ᵥ ePlus2 a = Complex.exp (I * p) • ePlus2 a ∧ Jmovℂ a *ᵥ ePlus2 a = I • ePlus2 a) ∧
      (Vℂ a p *ᵥ eMinus1 a = Complex.exp (-I * p) • eMinus1 a ∧ Jmovℂ a *ᵥ eMinus1 a = (-I) • eMinus1 a) ∧
      (Vℂ a p *ᵥ eMinus2 a = Complex.exp (-I * p) • eMinus2 a ∧ Jmovℂ a *ᵥ eMinus2 a = (-I) • eMinus2 a) ∧
      (Vℂ a p *ᵥ ePiPlus a = (-Complex.exp (-I * p)) • ePiPlus a ∧ Jmovℂ a *ᵥ ePiPlus a = I • ePiPlus a) ∧
      (Vℂ a p *ᵥ ePiMinus a = (-Complex.exp (I * p)) • ePiMinus a ∧ Jmovℂ a *ᵥ ePiMinus a = (-I) • ePiMinus a) ∧
      (axisVs_p a p *ᵥ eStatPlus a p = eStatPlus a p ∧
        axisVs_p a p *ᵥ eStatMinus a p = -eStatMinus a p ∧
        Jmov a *ᵥ eStatPlus a p = 0 ∧ Jmov a *ᵥ eStatMinus a p = 0) ∧
      ((-Real.pi ≤ p ∧ p ≤ Real.pi) → Real.arccos (Real.cos p) = |p|) ∧
      ((0 < p ∧ p < Real.pi) → HasDerivAt (fun x => Real.arccos (Real.cos x)) 1 p ∧
        deriv (deriv (fun x => Real.arccos (Real.cos x))) p = 0) ∧
      ((-Real.pi < p ∧ p < 0) → HasDerivAt (fun x => Real.arccos (Real.cos x)) (-1) p ∧
        deriv (deriv (fun x => Real.arccos (Real.cos x))) p = 0)) ∧
    -- 5. Answer to the two-polarisations question
    ((Real.sin p ≠ 0 → ∀ v : W8 → ℂ,
        (Vℂ a p *ᵥ v = Complex.exp (I * p) • v → Jmovℂ a *ᵥ v = I • v) ∧
        (Vℂ a p *ᵥ v = Complex.exp (-I * p) • v → Jmovℂ a *ᵥ v = (-I) • v)) ∧
      (JRmov a * axisVs a c s = axisVs a c s * JRmov a ∧
        JRmov a * JRmov a = -PrevMinus ∧
        JRmovℂ a *ᵥ ePlus1 a = I • ePlus1 a ∧
        JRmovℂ a *ᵥ ePlus2 a = (-I) • ePlus2 a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Pstat_sq a, Pmov_sq a, Pstat_trace a, Pmov_trace a,
      axisVs_comm_Pstat a c s, axisVs_comm_Pmov a c s⟩
  · exact ⟨Jmov_sq a, Jmov_cube a, Jmov_comm_axisVs a c s, axisVs_sub_transpose a c s,
      fun hs => Jmov_from_tick a c s hs⟩
  · exact ⟨J0_not_comm_S8 a, J0_anticomm_axisVs_Pstat a c s,
      fun hcs => J0_not_comm_axisVs a c s hcs, J0_eq_Jmov_on_Pmov a⟩
  · obtain ⟨hV1, hJm1, _, hJR1, _, _⟩ := ePlus1_eigen a p
    obtain ⟨hV2, hJm2, _, hJR2, _, _⟩ := ePlus2_eigen a p
    obtain ⟨hVm1, hJmm1, _, _, _, _⟩ := eMinus1_eigen a p
    obtain ⟨hVm2, hJmm2, _, _, _, _⟩ := eMinus2_eigen a p
    obtain ⟨hVp1, hJmp1, _, _, _, _⟩ := ePiPlus_eigen a p
    obtain ⟨hVp2, hJmp2, _, _, _, _⟩ := ePiMinus_eigen a p
    obtain ⟨hs1, hs2, _, _, hsJ1, hsJ2⟩ := eStat_eigen a p
    exact ⟨eigenbasis_linearIndependent a p, ⟨hV1, hJm1⟩, ⟨hV2, hJm2⟩, ⟨hVm1, hJmm1⟩,
      ⟨hVm2, hJmm2⟩, ⟨hVp1, hJmp1⟩, ⟨hVp2, hJmp2⟩, ⟨hs1, hs2, hsJ1, hsJ2⟩,
      fun ⟨hp1, hp2⟩ => arccos_cos_eq_abs hp1 hp2,
      fun ⟨hp0, hp1⟩ => ⟨hasDerivAt_arccos_cos_pos hp0 hp1, deriv2_arccos_cos_pos hp0 hp1⟩,
      fun ⟨hp0, hp1⟩ => ⟨hasDerivAt_arccos_cos_neg hp0 hp1, deriv2_arccos_cos_neg hp0 hp1⟩⟩
  · obtain ⟨_, _, _, hJR1, _, _⟩ := ePlus1_eigen a p
    obtain ⟨_, _, _, hJR2, _, _⟩ := ePlus2_eigen a p
    exact ⟨fun hs v => Jmov_locked_to_eigenphase a p hs v,
      ⟨JRmov_comm_axisVs a c s, JRmov_sq a, hJR1, hJR2⟩⟩

end

end Physics.Matter.PhotonOnTheTick

#print axioms Physics.Matter.PhotonOnTheTick.photon_on_the_tick
