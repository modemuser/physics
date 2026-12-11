import Mathlib
import Physics.SpaceTime.BellOnThePair
import Physics.SpaceTime.DiracOnThePair

/-!
# Bell's inequality `2 √2` on the twofold light eigenspace of a cube axis

**Records:** CRY-875
**Shows:**
- §1 **The twofold light eigenspace `E` on a cube axis**: for `X ∈ {Lx, Ly, Lz}`, the cube-axis step `Vaxis X c s = Rev · stage(c - s X, c - s X) · S8` agrees with `CombinedTick.Vs` on each of the three cube axes (`Vaxis_x`, `Vaxis_y`, `Vaxis_z`).
- §2 **Quarter turn `J` and Pauli operators `σ_a = -J stage(R_a, R_a)`**: defining `Jlight X = -(stage X X * qE)` (which equals `BellOnThePair.Jh X * qE`, satisfies `(Jlight X)ᵀ = -Jlight X`, `(Jlight X)² = -qE`, and `Vaxis X c s * qE = c • qE + s • Jlight X` — uniquely determined on `E` by `s ≠ 0`), we define `sigma X.
- §3 **Abstract `LightQubit` over `ℂ` with `J` as the imaginary unit**: given a real subspace projector `P`, complex structure `J` (`J² = -P`), `J`-linear symmetric Pauli triple `(σ_x, σ_y, σ_z)`, and real basis `(v0, v1)` in `im(P)` (`σ_z v0 = v0`, `σ_x v0 = v1`, `σ_y v0 = J v1`), the complex kets `ket0 = (v0 - i J.
- §4 **model instantiation on all three cube axes**: `lightQubitX`, `lightQubitY`, `lightQubitZ` instantiate `LightQubit W8` from `Jlight X` and `sigX X, sigY X, sigZ X` for `X = Lx, Ly, Lz`, collected in `bell_on_the_light_band`.
**Does not show:**
- **Band restriction (put-in):** both walkers are placed in the twofold light eigenspace `E = im(qE)` on a cube axis of `V*`, rather than in the older `BellOnThePair` state (`CRY-778`).
- **Shared time sense / complex tensor product (put-in):** both walkers are taken in the positive-frequency sector for the shared quarter turn of time (`J_L = J_R = i`, i.e., `bellState_JL` and `bellState_JR`), placing the pair in `E ⊗_ℂ E` rather than `E ⊗_ℝ E`.
- **Source state (put-in):** that a physical source produces the maximally entangled state `bellState = (ket0 ⊗ ket0 + ket1 ⊗ ket1)/√2` is put in, not derived from the tick or from many-walker dynamics.
- **Born rule & measurements (put-in):** `corrC` is read as the quantum expectation of `±1`-valued observables via the Born rule; no locality or loophole analysis is given (`|S| ≤ 2` is in `Physics/BellAndSpeedLimit`).
**Rests on:** BornRule, LightPairSourceStateC, OneSharedI
-/

namespace Physics.SpaceTime.BellOnTheLightBand

open Matrix
open Physics.SpaceTime.CombinedTick
open Physics.Matter.RightHandIsBackward

noncomputable section

/-! ### §1. Cube-axis step and the twofold light eigenspace `E = im(qE)` -/

section LightBand

/-- Orthogonal projector onto `E = {(w, -w) : w ∈ ℝ⁴}` inside `W8 = Fin 4 ⊕ Fin 4`. -/
abbrev qE : Matrix W8 W8 ℝ := Physics.SpaceTime.DiracOnThePair.q

/-- The cube-axis step `V*(c, s)` along the axis of `X` (`Lx`, `Ly`, or `Lz`). -/
def Vaxis (X : M4) (c s : ℝ) : Matrix W8 W8 ℝ :=
  Rev * D2 (c • (1 : M4) - s • X) (c • (1 : M4) - s • X) * S8

theorem Vaxis_x (c s : ℝ) : Vaxis Lx c s = Vs c s 1 0 1 0 := by
  simp [Vaxis, Vs, A, B, Fx, Fy, Fz]

theorem Vaxis_y (c s : ℝ) : Vaxis Ly c s = Vs 1 0 c s 1 0 := by
  simp [Vaxis, Vs, A, B, Fx, Fy, Fz]

theorem Vaxis_z (c s : ℝ) : Vaxis Lz c s = Vs 1 0 1 0 c s := by
  simp [Vaxis, Vs, A, B, Fx, Fy, Fz]

theorem qE_symm : qEᵀ = qE := by
  unfold qE Physics.SpaceTime.DiracOnThePair.q
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Rev_transpose]

theorem Rev_qE : Rev * qE = -qE := by
  unfold qE Physics.SpaceTime.DiracOnThePair.q
  rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Rev_sq, ← smul_neg, neg_sub]

theorem qE_Rev : qE * Rev = -qE := by
  unfold qE Physics.SpaceTime.DiracOnThePair.q
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Rev_sq, ← smul_neg, neg_sub]

theorem qE_idemp : qE * qE = qE := by
  calc qE * qE = qE * ((1 / 2 : ℝ) • (1 - Rev)) := rfl
    _ = (1 / 2 : ℝ) • (qE * (1 : Matrix W8 W8 ℝ) - qE * Rev) := by
        rw [Matrix.mul_smul, Matrix.mul_sub]
    _ = (1 / 2 : ℝ) • (qE + qE) := by rw [Matrix.mul_one, qE_Rev, sub_neg_eq_add]
    _ = qE := by rw [← two_smul ℝ qE, smul_smul]; norm_num

private theorem qE_S8 : qE * S8 = -qE := Physics.SpaceTime.DiracOnThePair.q_S8
private theorem S8_qE : S8 * qE = -qE := Physics.SpaceTime.DiracOnThePair.S8_q
private theorem D2_qE (X : M4) : D2 X X * qE = qE * D2 X X := Physics.SpaceTime.DiracOnThePair.D2_q X
private theorem Rev_D2_comm' (X : M4) : Rev * D2 X X = D2 X X * Rev := Physics.SpaceTime.DiracOnThePair.Rev_D2 X

private theorem D2_linear_combo (X : M4) (c s : ℝ) :
    D2 (c • (1 : M4) - s • X) (c • (1 : M4) - s • X) =
      c • (1 : Matrix W8 W8 ℝ) - s • D2 X X := by
  rw [Physics.SpaceTime.DiracOnThePair.D2_sub, Physics.SpaceTime.DiracOnThePair.D2_smul,
    Physics.SpaceTime.DiracOnThePair.D2_smul, Physics.SpaceTime.DiracOnThePair.D2_one]

/-- On `E = im(qE)`, `Vaxis X c s` acts from the right as `(c • 1 - s • D2 X X) * qE`. -/
theorem Vaxis_qE (X : M4) (c s : ℝ) :
    Vaxis X c s * qE = (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE := by
  unfold Vaxis
  rw [D2_linear_combo]
  calc Rev * (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * S8 * qE
      = Rev * ((c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * (S8 * qE)) := by
        simp only [Matrix.mul_assoc]
    _ = -(Rev * ((c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE)) := by
        rw [S8_qE, Matrix.mul_neg, Matrix.mul_neg]
    _ = -(c • (Rev * qE) - s • (D2 X X * (Rev * qE))) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc Rev (D2 X X),
          Rev_D2_comm', Matrix.mul_assoc]
    _ = c • qE - s • (D2 X X * qE) := by
        rw [Rev_qE, Matrix.mul_neg]
        simp only [smul_neg]
        abel
    _ = (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

/-- `qE` commutes with `Vaxis X c s`. -/
theorem qE_Vaxis (X : M4) (c s : ℝ) :
    qE * Vaxis X c s = (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE := by
  unfold Vaxis
  rw [D2_linear_combo]
  calc qE * (Rev * (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * S8)
      = ((qE * Rev) * (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X)) * S8 := by
        simp only [Matrix.mul_assoc]
    _ = -(c • (qE * S8) - s • (D2 X X * (qE * S8))) := by
        rw [qE_Rev, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_smul,
          Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
          ← D2_qE, Matrix.mul_assoc]
    _ = c • qE - s • (D2 X X * qE) := by
        rw [qE_S8, Matrix.mul_neg]
        simp only [smul_neg]
        abel
    _ = (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem Vaxis_comm_qE (X : M4) (c s : ℝ) : Vaxis X c s * qE = qE * Vaxis X c s := by
  rw [Vaxis_qE, qE_Vaxis]

theorem Vaxis_T_qE (X : M4) (hXt : Xᵀ = -X) (c s : ℝ) :
    (Vaxis X c s)ᵀ * qE = (c • (1 : Matrix W8 W8 ℝ) + s • D2 X X) * qE := by
  have h1 : (qE * Vaxis X c s)ᵀ = ((c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE)ᵀ :=
    congrArg Matrix.transpose (qE_Vaxis X c s)
  rw [Matrix.transpose_mul, qE_symm, Matrix.transpose_mul, qE_symm, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, D2_transpose, hXt] at h1
  have hD : D2 (-X) (-X) = -D2 X X := by
    simp [D2, Matrix.fromBlocks_neg]
  rw [hD, smul_neg, sub_neg_eq_add] at h1
  rw [h1, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    ← D2_qE, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

/-- Every vector in `im(qE)` is a `(2c)`-eigenvector of `Vaxis X c s + (Vaxis X c s)ᵀ`. -/
theorem Vaxis_add_T_qE (X : M4) (hXt : Xᵀ = -X) (c s : ℝ) :
    (Vaxis X c s + (Vaxis X c s)ᵀ) * qE = (2 * c) • qE := by
  rw [Matrix.add_mul, Vaxis_qE, Vaxis_T_qE X hXt]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  calc c • qE - s • (D2 X X * qE) + (c • qE + s • (D2 X X * qE))
      = (2 : ℝ) • (c • qE) := by rw [two_smul]; abel
    _ = (2 * c) • qE := smul_smul 2 c qE

private def J4 : M4 := Matrix.of fun _ _ => (1 : ℝ)
private def S4 : M4 := (1 / 2 : ℝ) • J4 - 1

private theorem S8_sum_elim (w : Fin 4 → ℝ) :
    S8 *ᵥ Sum.elim w w = Sum.elim (S4 *ᵥ w) (S4 *ᵥ w) := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [S8, J8, S4, J4, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four,
      Matrix.one_apply] <;>
    ring

private theorem D2_sum_elim (M : M4) (w : Fin 4 → ℝ) :
    D2 M M *ᵥ Sum.elim w w = Sum.elim (M *ᵥ w) (M *ᵥ w) := by
  funext i
  rcases i with i | i <;> simp [D2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private theorem Rev_sum_elim (w : Fin 4 → ℝ) :
    Rev *ᵥ Sum.elim w w = Sum.elim w w := by
  funext i
  rcases i with i | i <;>
    simp [Rev, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private theorem Vaxis_sum_elim (X : M4) (c s : ℝ) (w : Fin 4 → ℝ) :
    Vaxis X c s *ᵥ Sum.elim w w =
      Sum.elim (((c • (1 : M4) - s • X) * S4) *ᵥ w) (((c • (1 : M4) - s • X) * S4) *ᵥ w) := by
  unfold Vaxis
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, S8_sum_elim, D2_sum_elim, Rev_sum_elim,
    Matrix.mulVec_mulVec]

private theorem Vaxis_T_sum_elim (X : M4) (hXt : Xᵀ = -X) (c s : ℝ) (w : Fin 4 → ℝ) :
    (Vaxis X c s)ᵀ *ᵥ Sum.elim w w =
      Sum.elim ((S4 * (c • (1 : M4) + s • X)) *ᵥ w) ((S4 * (c • (1 : M4) + s • X)) *ᵥ w) := by
  have hT : (Vaxis X c s)ᵀ = S8 * D2 (c • (1 : M4) + s • X) (c • (1 : M4) + s • X) * Rev := by
    unfold Vaxis
    rw [Matrix.transpose_mul, Matrix.transpose_mul, S8_symm, Rev_transpose, D2_transpose,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      hXt, smul_neg, sub_neg_eq_add, Matrix.mul_assoc]
  rw [hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Rev_sum_elim, D2_sum_elim, S8_sum_elim,
    Matrix.mulVec_mulVec]

/-- On `im(1 - qE)` (the `Rev = +1` block `Sum.elim w w`), `V + Vᵀ - 2c` has trivial kernel
when `c ≠ 0` and `s ≠ 0` along each of the three cube axes `Lx, Ly, Lz`. -/
private theorem rev_pos_light_ker_trivial (X : M4) (hX : X = Lx ∨ X = Ly ∨ X = Lz)
    {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) (w : Fin 4 → ℝ)
    (hw : (Vaxis X c s + (Vaxis X c s)ᵀ - (2 * c) • (1 : Matrix W8 W8 ℝ)) *ᵥ
      Sum.elim w w = 0) :
    w = 0 := by
  have hXt : Xᵀ = -X := by
    rcases hX with rfl | rfl | rfl
    · exact Lt.1
    · exact Lt.2.1
    · exact Lt.2.2
  have h4 : (((c • (1 : M4) - s • X) * S4 + S4 * (c • (1 : M4) + s • X) - (2 * c) • (1 : M4)) *ᵥ
      w) = 0 := by
    have hsplit : (Vaxis X c s + (Vaxis X c s)ᵀ - (2 * c) • (1 : Matrix W8 W8 ℝ)) *ᵥ
        Sum.elim w w =
        Sum.elim
          (((c • (1 : M4) - s • X) * S4 + S4 * (c • (1 : M4) + s • X) - (2 * c) • (1 : M4)) *ᵥ w)
          (((c • (1 : M4) - s • X) * S4 + S4 * (c • (1 : M4) + s • X) - (2 * c) • (1 : M4)) *ᵥ w) := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Vaxis_sum_elim, Vaxis_T_sum_elim X hXt,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      funext i
      rcases i with i | i <;>
        simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsplit] at hw
    funext i
    have := congrFun hw (Sum.inl i)
    simpa using this
  have hpt : ∀ i : Fin 4,
      (((c • (1 : M4) - s • X) * S4 + S4 * (c • (1 : M4) + s • X) - (2 * c) • (1 : M4)) *ᵥ w)
        i = 0 := fun i => congrFun h4 i
  rcases hX with rfl | rfl | rfl
  · have h0 := hpt 0; have h1 := hpt 1; have h2 := hpt 2; have h3 := hpt 3
    simp [S4, J4, Lx, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply] at h0 h1 h2 h3
    ring_nf at h0 h1 h2 h3
    have h02 : c * (w 0 - w 2) = 0 := by linarith
    have h13 : c * (w 1 - w 3) = 0 := by linarith
    have hw02 : w 0 = w 2 := sub_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left hc)
    have hw13 : w 1 = w 3 := sub_eq_zero.mp ((mul_eq_zero.mp h13).resolve_left hc)
    have hsum : s * (w 0 - w 1) = 0 := by
      have : s * (w 0 - w 1 + w 2 - w 3) = 0 := by linarith
      rw [hw02, hw13] at this
      linarith
    have hw01 : w 0 = w 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hs)
    have hw0 : s * w 0 = 0 := by
      rw [← hw13, ← hw02, ← hw01] at h0
      ring_nf at h0
      linarith
    have z0 : w 0 = 0 := (mul_eq_zero.mp hw0).resolve_left hs
    funext i; fin_cases i
    · exact z0
    · exact hw01.symm.trans z0
    · exact hw02.symm.trans z0
    · exact hw13.symm.trans (hw01.symm.trans z0)
  · have h0 := hpt 0; have h1 := hpt 1; have h2 := hpt 2; have h3 := hpt 3
    simp [S4, J4, Ly, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply] at h0 h1 h2 h3
    ring_nf at h0 h1 h2 h3
    have h03 : c * (w 0 - w 3) = 0 := by linarith
    have h12 : c * (w 1 - w 2) = 0 := by linarith
    have hw03 : w 0 = w 3 := sub_eq_zero.mp ((mul_eq_zero.mp h03).resolve_left hc)
    have hw12 : w 1 = w 2 := sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hc)
    have hsum : s * (w 0 - w 1) = 0 := by
      have : s * (w 0 - w 1 - w 2 + w 3) = 0 := by linarith
      rw [hw03, hw12] at this
      linarith
    have hw01 : w 0 = w 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hs)
    have hw0 : s * w 0 = 0 := by
      rw [← hw12, ← hw03, ← hw01] at h0
      ring_nf at h0
      linarith
    have z0 : w 0 = 0 := (mul_eq_zero.mp hw0).resolve_left hs
    funext i; fin_cases i
    · exact z0
    · exact hw01.symm.trans z0
    · exact hw12.symm.trans (hw01.symm.trans z0)
    · exact hw03.symm.trans z0
  · have h0 := hpt 0; have h1 := hpt 1; have h2 := hpt 2; have h3 := hpt 3
    simp [S4, J4, Lz, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply] at h0 h1 h2 h3
    ring_nf at h0 h1 h2 h3
    have h01 : c * (w 0 - w 1) = 0 := by linarith
    have h23 : c * (w 2 - w 3) = 0 := by linarith
    have hw01 : w 0 = w 1 := sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left hc)
    have hw23 : w 2 = w 3 := sub_eq_zero.mp ((mul_eq_zero.mp h23).resolve_left hc)
    have hsum : s * (w 0 - w 2) = 0 := by
      have : s * (w 0 + w 1 - w 2 - w 3) = 0 := by linarith
      rw [hw01, hw23] at this
      linarith
    have hw02 : w 0 = w 2 := sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hs)
    have hw0 : s * w 0 = 0 := by
      rw [← hw23, ← hw02, ← hw01] at h0
      ring_nf at h0
      linarith
    have z0 : w 0 = 0 := (mul_eq_zero.mp hw0).resolve_left hs
    funext i; fin_cases i
    · exact z0
    · exact hw01.symm.trans z0
    · exact hw02.symm.trans z0
    · exact hw23.symm.trans (hw02.symm.trans z0)

/-- **Exact identification of the twofold light eigenspace on a cube axis:**
for `X ∈ {Lx, Ly, Lz}` and `c ≠ 0, s ≠ 0` (e.g. `k_a ∈ (0, π)`), `v` lies in the
`2c`-eigenspace of `Vaxis X c s + (Vaxis X c s)ᵀ` if and only if `qE *ᵥ v = v`. -/
theorem light_eigenspace_iff (X : M4) (hX : X = Lx ∨ X = Ly ∨ X = Lz)
    {c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) (v : W8 → ℝ) :
    (Vaxis X c s + (Vaxis X c s)ᵀ) *ᵥ v = (2 * c) • v ↔ qE *ᵥ v = v := by
  have hXt : Xᵀ = -X := by
    rcases hX with rfl | rfl | rfl
    · exact Lt.1
    · exact Lt.2.1
    · exact Lt.2.2
  constructor
  · intro hv
    set v' : W8 → ℝ := ((1 : Matrix W8 W8 ℝ) - qE) *ᵥ v with hv'
    have hRev : Rev *ᵥ v' = v' := by
      have hprod : Rev * (1 - qE) = 1 - qE := by
        rw [Matrix.mul_sub, Matrix.mul_one, Rev_qE, sub_neg_eq_add]
        unfold qE Physics.SpaceTime.DiracOnThePair.q
        module
      rw [hv', Matrix.mulVec_mulVec, hprod]
    let w : Fin 4 → ℝ := fun i => v' (Sum.inl i)
    have hv'eq : v' = Sum.elim w w := by
      funext i
      rcases i with i | i
      · rfl
      · have := congrFun hRev (Sum.inl i)
        simpa [w, Rev, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using this
    have hK : (Vaxis X c s + (Vaxis X c s)ᵀ - (2 * c) • (1 : Matrix W8 W8 ℝ)) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
    have hKq : (Vaxis X c s + (Vaxis X c s)ᵀ - (2 * c) • (1 : Matrix W8 W8 ℝ)) *ᵥ (qE *ᵥ v) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Vaxis_add_T_qE X hXt c s, Matrix.smul_mulVec, sub_self]
    have hv_split : v' = v - qE *ᵥ v := by
      rw [hv', Matrix.sub_mulVec, Matrix.one_mulVec]
    have hKv' : (Vaxis X c s + (Vaxis X c s)ᵀ - (2 * c) • (1 : Matrix W8 W8 ℝ)) *ᵥ v' = 0 := by
      rw [hv_split, Matrix.mulVec_sub, hK, hKq, sub_zero]
    rw [hv'eq] at hKv'
    have hw0 : w = 0 := rev_pos_light_ker_trivial X hX hc hs w hKv'
    have hv'0 : v' = 0 := by rw [hv'eq, hw0]; funext i; rcases i with i | i <;> rfl
    rw [hv', Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv'0
    exact hv'0.symm
  · intro hv
    calc (Vaxis X c s + (Vaxis X c s)ᵀ) *ᵥ v
        = (Vaxis X c s + (Vaxis X c s)ᵀ) *ᵥ (qE *ᵥ v) := by rw [hv]
      _ = ((Vaxis X c s + (Vaxis X c s)ᵀ) * qE) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = ((2 * c) • qE) *ᵥ v := by rw [Vaxis_add_T_qE X hXt c s]
      _ = (2 * c) • (qE *ᵥ v) := Matrix.smul_mulVec _ _ _
      _ = (2 * c) • v := by rw [hv]

end LightBand

/-! ### §2. Quarter turn `J` and the Pauli algebra `σ_a = -J D2(R_a, R_a)` on `E` -/

section Pauli

/-- The walk's quarter turn of time restricted to the light band `E = im(qE)` along axis `X`
(for `s > 0`): `Jlight X = -(D2 X X * qE)`. -/
def Jlight (X : M4) : Matrix W8 W8 ℝ := -(D2 X X * qE)

/-- `Jlight X` equals `BellOnThePair.Jh X` compressed to `E`. -/
theorem Jlight_eq_Jh_qE (X : M4) :
    Jlight X = Physics.SpaceTime.BellOnThePair.Jh X * qE := by
  unfold Jlight Physics.SpaceTime.BellOnThePair.Jh
  rw [Rev_D2_comm', Matrix.mul_assoc, Rev_qE, Matrix.mul_neg]

theorem qE_Jlight (X : M4) : qE * Jlight X = Jlight X := by
  unfold Jlight
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← D2_qE, Matrix.mul_assoc, qE_idemp]

theorem Jlight_qE (X : M4) : Jlight X * qE = Jlight X := by
  unfold Jlight
  rw [Matrix.neg_mul, Matrix.mul_assoc, qE_idemp]

theorem Jlight_transpose (X : M4) (hXt : Xᵀ = -X) : (Jlight X)ᵀ = -Jlight X := by
  unfold Jlight
  rw [Matrix.transpose_neg, Matrix.transpose_mul, qE_symm, D2_transpose, hXt]
  have hD : D2 (-X) (-X) = -D2 X X := by simp [D2, Matrix.fromBlocks_neg]
  rw [hD, Matrix.mul_neg, neg_neg, ← D2_qE, neg_neg]

theorem Jlight_sq (X : M4) (hX2 : X * X = -1) : Jlight X * Jlight X = -qE := by
  unfold Jlight
  calc -(D2 X X * qE) * -(D2 X X * qE)
      = D2 X X * (qE * D2 X X) * qE := by rw [neg_mul_neg]; simp only [Matrix.mul_assoc]
    _ = (D2 X X * D2 X X) * (qE * qE) := by
        rw [← D2_qE]; simp only [Matrix.mul_assoc]
    _ = D2 (-1 : M4) (-1 : M4) * qE := by rw [D2_mul, hX2, qE_idemp]
    _ = -qE := by rw [Physics.SpaceTime.DiracOnThePair.D2_neg_one, Matrix.neg_mul, Matrix.one_mul]

/-- On `E`, the cube-axis step is `c • qE + s • Jlight X`. -/
theorem Vaxis_on_E (X : M4) (c s : ℝ) :
    Vaxis X c s * qE = c • qE + s • Jlight X := by
  rw [Vaxis_qE, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  unfold Jlight
  rw [smul_neg, sub_eq_add_neg]

/-- Uniqueness of the quarter turn on `E` for `s ≠ 0`: any operator `J'` on `E` satisfying
`Vaxis X c s * qE = c • qE + s • J'` equals `Jlight X`. -/
theorem Jlight_unique (X : M4) (c s : ℝ) (hs : s ≠ 0) (J' : Matrix W8 W8 ℝ)
    (hV : Vaxis X c s * qE = c • qE + s • J') : J' = Jlight X := by
  rw [Vaxis_on_E] at hV
  have h0 : s • (J' - Jlight X) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.mpr (add_left_cancel hV.symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hs)

/-- **The light-band Pauli operator** `σ_R = -J D2(R, R)` on `E` along cube axis `X`. -/
def sigma (X R : M4) : Matrix W8 W8 ℝ := -(Jlight X * D2 R R)

/-- Explicit simplified form `σ_R = D2 (X * R) (X * R) * qE`. -/
theorem sigma_eq (X R : M4) : sigma X R = D2 (X * R) (X * R) * qE := by
  unfold sigma Jlight
  rw [Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← D2_qE, ← Matrix.mul_assoc, D2_mul]

theorem qE_sigma (X R : M4) : qE * sigma X R = sigma X R := by
  rw [sigma_eq, ← Matrix.mul_assoc, ← D2_qE, Matrix.mul_assoc, qE_idemp]

theorem sigma_qE (X R : M4) : sigma X R * qE = sigma X R := by
  rw [sigma_eq, Matrix.mul_assoc, qE_idemp]

/-- `sigma X R` is `Jlight X`-linear (`J` commutes with the entire Pauli algebra). -/
theorem sigma_comm_J (X R : M4) (hXR : X * R = R * X) :
    Jlight X * sigma X R = sigma X R * Jlight X := by
  rw [sigma_eq]
  unfold Jlight
  have hD : D2 X X * D2 R R = D2 R R * D2 X X := by rw [D2_mul, D2_mul, hXR]
  rw [Matrix.neg_mul, Matrix.mul_neg]
  congr 1
  calc D2 X X * qE * (D2 (X * R) (X * R) * qE)
      = D2 X X * (qE * D2 (X * R) (X * R)) * qE := by simp only [Matrix.mul_assoc]
    _ = D2 X X * D2 (X * R) (X * R) * qE := by
        rw [← D2_qE, ← Matrix.mul_assoc (D2 X X) (D2 (X * R) (X * R)) qE,
          Matrix.mul_assoc (D2 X X * D2 (X * R) (X * R)) qE qE, qE_idemp]
    _ = D2 X X * (D2 X X * D2 R R) * qE := by rw [← D2_mul]
    _ = D2 X X * (D2 R R * D2 X X) * qE := by rw [hD]
    _ = D2 (X * R) (X * R) * D2 X X * qE := by rw [← Matrix.mul_assoc (D2 X X) (D2 R R), D2_mul]
    _ = D2 (X * R) (X * R) * qE * (D2 X X * qE) := by
        calc D2 (X * R) (X * R) * D2 X X * qE
            = D2 (X * R) (X * R) * (D2 X X * (qE * qE)) := by rw [qE_idemp, Matrix.mul_assoc]
          _ = D2 (X * R) (X * R) * ((D2 X X * qE) * qE) := by rw [Matrix.mul_assoc (D2 X X) qE qE]
          _ = D2 (X * R) (X * R) * ((qE * D2 X X) * qE) := by rw [D2_qE]
          _ = D2 (X * R) (X * R) * qE * (D2 X X * qE) := by simp only [Matrix.mul_assoc]

/-- `sigma X R` commutes with the cube-axis step `Vaxis X c s` on all of `W8`. -/
theorem sigma_comm_Vaxis (X R : M4) (hXR : X * R = R * X) (c s : ℝ) :
    Vaxis X c s * sigma X R = sigma X R * Vaxis X c s := by
  have hD : D2 X X * D2 R R = D2 R R * D2 X X := by rw [D2_mul, D2_mul, hXR]
  calc Vaxis X c s * sigma X R
      = (Vaxis X c s * qE) * sigma X R := by rw [Matrix.mul_assoc, qE_sigma]
    _ = (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE * sigma X R := by rw [Vaxis_qE]
    _ = (c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * (D2 (X * R) (X * R) * qE) := by
        rw [Matrix.mul_assoc, qE_sigma, sigma_eq]
    _ = (D2 X X * D2 R R) * ((c • (1 : Matrix W8 W8 ℝ) - s • D2 X X) * qE) := by
        rw [← D2_mul]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_assoc]
        have h1 : D2 X X * (D2 R R * (D2 X X * qE)) = D2 X X * (D2 X X * (D2 R R * qE)) := by
          rw [← Matrix.mul_assoc (D2 R R) (D2 X X) qE, ← hD, Matrix.mul_assoc (D2 X X) (D2 R R) qE]
        rw [h1]
    _ = sigma X R * Vaxis X c s := by
        rw [D2_mul, ← qE_Vaxis, ← Matrix.mul_assoc, ← sigma_eq]

/-- `sigma X R` is symmetric (Hermitian over `ℂ`). -/
theorem sigma_symm (X R : M4) (hXt : Xᵀ = -X) (hRt : Rᵀ = -R) (hXR : X * R = R * X) :
    (sigma X R)ᵀ = sigma X R := by
  rw [sigma_eq, Matrix.transpose_mul, qE_symm, D2_transpose, Matrix.transpose_mul, hXt, hRt,
    neg_mul_neg, ← hXR, ← D2_qE, ← sigma_eq]

/-- Multiplication rule for `sigma`: `sigma X R1 * sigma X R2 = -(qE * D2 (R1 * R2) (R1 * R2))`
when `X^2 = -1` and `X` commutes with `R1, R2`. -/
theorem sigma_mul (X R1 R2 : M4) (hX2 : X * X = -1) (hXR1 : X * R1 = R1 * X)
    (_hXR2 : X * R2 = R2 * X) :
    sigma X R1 * sigma X R2 = -(qE * D2 (R1 * R2) (R1 * R2)) := by
  unfold sigma
  rw [neg_mul_neg]
  have hcomm : D2 R1 R1 * Jlight X = Jlight X * D2 R1 R1 := by
    unfold Jlight
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, D2_mul, ← hXR1, ← D2_mul,
      Matrix.mul_assoc, D2_qE, ← Matrix.mul_assoc]
  calc Jlight X * D2 R1 R1 * (Jlight X * D2 R2 R2)
      = Jlight X * (D2 R1 R1 * Jlight X) * D2 R2 R2 := by simp only [Matrix.mul_assoc]
    _ = (Jlight X * Jlight X) * (D2 R1 R1 * D2 R2 R2) := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = -(qE * D2 (R1 * R2) (R1 * R2)) := by
        rw [Jlight_sq X hX2, D2_mul, Matrix.neg_mul]

/-- `σ_a² = qE` (`= 1` on `E`). -/
theorem sigma_sq (X R : M4) (hX2 : X * X = -1) (hR2 : R * R = -1) (hXR : X * R = R * X) :
    sigma X R * sigma X R = qE := by
  rw [sigma_mul X R R hX2 hXR hXR, hR2, Physics.SpaceTime.DiracOnThePair.D2_neg_one,
    Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-- `{σ_a, σ_b} = 0` when `R1 * R2 + R2 * R1 = 0`. -/
theorem sigma_anti (X R1 R2 : M4) (hX2 : X * X = -1) (hXR1 : X * R1 = R1 * X)
    (hXR2 : X * R2 = R2 * X) (hR : R1 * R2 + R2 * R1 = 0) :
    sigma X R1 * sigma X R2 + sigma X R2 * sigma X R1 = 0 := by
  rw [sigma_mul X R1 R2 hX2 hXR1 hXR2, sigma_mul X R2 R1 hX2 hXR2 hXR1, ← neg_add,
    ← Matrix.mul_add, ← Physics.SpaceTime.DiracOnThePair.D2_add, hR,
    Physics.SpaceTime.DiracOnThePair.D2_zero, Matrix.mul_zero, neg_zero]

/-- Cyclic Pauli law `σ_a σ_b = J σ_c` when `R1 * R2 = -R3`. -/
theorem sigma_cyc (X R1 R2 R3 : M4) (hX2 : X * X = -1) (hXR1 : X * R1 = R1 * X)
    (hXR2 : X * R2 = R2 * X) (hR : R1 * R2 = -R3) :
    sigma X R1 * sigma X R2 = Jlight X * sigma X R3 := by
  rw [sigma_mul X R1 R2 hX2 hXR1 hXR2, hR]
  have hD : D2 (-R3) (-R3) = -D2 R3 R3 := by simp [D2, Matrix.fromBlocks_neg]
  rw [hD, Matrix.mul_neg, neg_neg]
  unfold sigma
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, Jlight_sq X hX2, Matrix.neg_mul, neg_neg]

/-- Cyclic products of `Rx, Ry, Rz`: `Rx * Ry = -Rz`, `Ry * Rz = -Rx`, `Rz * Rx = -Ry`. -/
theorem R_cyc : Rx * Ry = -Rz ∧ Ry * Rz = -Rx ∧ Rz * Rx = -Ry := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Ry, Rz, Matrix.mul_apply, Fin.sum_univ_four])

/-- The three Pauli operators along a cube axis `X`: `σ_x, σ_y, σ_z`. -/
def sigX (X : M4) : Matrix W8 W8 ℝ := sigma X Rx
def sigY (X : M4) : Matrix W8 W8 ℝ := sigma X Ry
def sigZ (X : M4) : Matrix W8 W8 ℝ := sigma X Rz

theorem sig_all (X : M4) (hXt : Xᵀ = -X) (hX2 : X * X = -1)
    (hRx : X * Rx = Rx * X) (hRy : X * Ry = Ry * X) (hRz : X * Rz = Rz * X) :
    (Jlight X * Jlight X = -qE ∧ (Jlight X)ᵀ = -Jlight X) ∧
    (qE * sigX X = sigX X ∧ sigX X * qE = sigX X ∧
     qE * sigY X = sigY X ∧ sigY X * qE = sigY X ∧
     qE * sigZ X = sigZ X ∧ sigZ X * qE = sigZ X) ∧
    (Jlight X * sigX X = sigX X * Jlight X ∧
     Jlight X * sigY X = sigY X * Jlight X ∧
     Jlight X * sigZ X = sigZ X * Jlight X) ∧
    ((sigX X)ᵀ = sigX X ∧ (sigY X)ᵀ = sigY X ∧ (sigZ X)ᵀ = sigZ X) ∧
    (sigX X * sigX X = qE ∧ sigY X * sigY X = qE ∧ sigZ X * sigZ X = qE) ∧
    (sigX X * sigY X + sigY X * sigX X = 0 ∧
     sigX X * sigZ X + sigZ X * sigX X = 0 ∧
     sigY X * sigZ X + sigZ X * sigY X = 0) ∧
    (sigX X * sigY X = Jlight X * sigZ X ∧
     sigY X * sigZ X = Jlight X * sigX X ∧
     sigZ X * sigX X = Jlight X * sigY X) := by
  obtain ⟨r1, r2, r3⟩ := R_sq
  obtain ⟨a1, a2, a3⟩ := Physics.SpaceTime.DiracOnThePair.R_anti
  obtain ⟨c1, c2, c3⟩ := R_cyc
  refine ⟨⟨Jlight_sq X hX2, Jlight_transpose X hXt⟩,
    ⟨qE_sigma X Rx, sigma_qE X Rx, qE_sigma X Ry, sigma_qE X Ry, qE_sigma X Rz, sigma_qE X Rz⟩,
    ⟨sigma_comm_J X Rx hRx, sigma_comm_J X Ry hRy, sigma_comm_J X Rz hRz⟩,
    ⟨sigma_symm X Rx hXt Rt.1 hRx, sigma_symm X Ry hXt Rt.2.1 hRy, sigma_symm X Rz hXt Rt.2.2 hRz⟩,
    ⟨sigma_sq X Rx hX2 r1 hRx, sigma_sq X Ry hX2 r2 hRy, sigma_sq X Rz hX2 r3 hRz⟩,
    ⟨sigma_anti X Rx Ry hX2 hRx hRy a1, sigma_anti X Rx Rz hX2 hRx hRz a2,
     sigma_anti X Ry Rz hX2 hRy hRz a3⟩,
    ⟨sigma_cyc X Rx Ry Rz hX2 hRx hRy c1, sigma_cyc X Ry Rz Rx hX2 hRy hRz c2,
     sigma_cyc X Rz Rx Ry hX2 hRz hRx c3⟩⟩

end Pauli

/-! ### §3. Complexification, complex tensor-product Bell state (`J_L = J_R = i`), and CHSH `2 √2` -/

section ComplexQubit

section CMapBasics

variable {n : Type*}

/-- Map a real `n × n` matrix to a complex `n × n` matrix entrywise. -/
def cMap (A : Matrix n n ℝ) : Matrix n n ℂ := A.map (fun r : ℝ => (r : ℂ))

theorem cMap_add (A B : Matrix n n ℝ) : cMap (A + B) = cMap A + cMap B := by
  ext i j; simp [cMap]

theorem cMap_smul (c : ℝ) (A : Matrix n n ℝ) : cMap (c • A) = (c : ℂ) • cMap A := by
  ext i j; simp [cMap]

theorem cMap_mulVec_ofReal [Fintype n] (A : Matrix n n ℝ) (v : n → ℝ) :
    cMap A *ᵥ (fun p => (v p : ℂ)) = fun p => ((A *ᵥ v) p : ℂ) := by
  funext p
  simp only [cMap, Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rfl

theorem quad4C [Fintype n] (u v : n → n → ℂ) :
    ∑ p, ∑ q, ∑ p', ∑ q', u p p' * v q q' = (∑ p, ∑ p', u p p') * (∑ q, ∑ q', v q q') := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul_sum]

end CMapBasics

section BilCBasics

variable {n : Type*} [Fintype n]

/-- Complex sesquilinear form `⟨u, A v⟩ = ∑ p p', star (u p) * A_{p p'} * v p'`. -/
def bilC (u : n → ℂ) (A : Matrix n n ℝ) (v : n → ℂ) : ℂ := star u ⬝ᵥ (cMap A *ᵥ v)

theorem bilC_eq (u : n → ℂ) (A : Matrix n n ℝ) (v : n → ℂ) :
    bilC u A v = ∑ p, ∑ p', star (u p) * cMap A p p' * v p' := by
  unfold bilC
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring

theorem bilC_add_smul (u v : n → ℂ) (A B : Matrix n n ℝ) (c d : ℝ) :
    bilC u (c • A + d • B) v = (c : ℂ) * bilC u A v + (d : ℂ) * bilC u B v := by
  unfold bilC
  rw [cMap_add, cMap_smul, cMap_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]

theorem quad_bilC (u u' v v' : n → ℂ) (A B : Matrix n n ℝ) :
    ∑ p, ∑ q, ∑ p', ∑ q',
        ((star (u p) * cMap A p p' * u' p') * (star (v q) * cMap B q q' * v' q')) =
      bilC u A u' * bilC v B v' := by
  rw [quad4C (fun p p' => star (u p) * cMap A p p' * u' p')
      (fun q q' => star (v q) * cMap B q q' * v' q'), bilC_eq, bilC_eq]

end BilCBasics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Complex tensor-product correlator `⟨ψ, (A ⊗ B) ψ⟩` for `ψ : n → n → ℂ` and real operators `A, B`. -/
def corrC (ψ : n → n → ℂ) (A B : Matrix n n ℝ) : ℂ :=
  ∑ p, ∑ q, ∑ p', ∑ q', star (ψ p q) * cMap A p p' * cMap B q q' * ψ p' q'

/-- Abstract light-band qubit: subspace projector `P`, quarter turn `J` (`J² = -P`), `J`-linear
symmetric Pauli triple `(σx, σy, σz)`, and real orthonormal basis `(v0, J v0, v1, J v1)` of `im(P)`. -/
structure LightQubit (n : Type*) [Fintype n] [DecidableEq n] where
  P : Matrix n n ℝ
  J : Matrix n n ℝ
  σx : Matrix n n ℝ
  σy : Matrix n n ℝ
  σz : Matrix n n ℝ
  v0 : n → ℝ
  v1 : n → ℝ
  hPt : Pᵀ = P
  hP2 : P * P = P
  hJt : Jᵀ = -J
  hJ2 : J * J = -P
  hPJ : P * J = J
  hJP : J * P = J
  hPx : P * σx = σx
  hxP : σx * P = σx
  hPy : P * σy = σy
  hyP : σy * P = σy
  hPz : P * σz = σz
  hzP : σz * P = σz
  hJx : J * σx = σx * J
  hJy : J * σy = σy * J
  hJz : J * σz = σz * J
  hxt : σxᵀ = σx
  hyt : σyᵀ = σy
  hzt : σzᵀ = σz
  hx2 : σx * σx = P
  hy2 : σy * σy = P
  hz2 : σz * σz = P
  hxy_ac : σx * σy + σy * σx = 0
  hxz_ac : σx * σz + σz * σx = 0
  hyz_ac : σy * σz + σz * σy = 0
  hxy_cyc : σx * σy = J * σz
  hyz_cyc : σy * σz = J * σx
  hzx_cyc : σz * σx = J * σy
  hPv0 : P *ᵥ v0 = v0
  hPv1 : P *ᵥ v1 = v1
  hv00 : v0 ⬝ᵥ v0 = 1
  hv11 : v1 ⬝ᵥ v1 = 1
  hv01 : v0 ⬝ᵥ v1 = 0
  hv0J1 : v0 ⬝ᵥ (J *ᵥ v1) = 0
  hz_v0 : σz *ᵥ v0 = v0
  hx_v0 : σx *ᵥ v0 = v1
  hy_v0 : σy *ᵥ v0 = J *ᵥ v1

namespace LightQubit

variable (qb : LightQubit n)

/-- Complex `+i` eigenket built from a real vector `v ∈ im(P)`: `(v - i J v) / √2`. -/
def ket (v : n → ℝ) : n → ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (fun p => (v p : ℂ) - Complex.I * ((qb.J *ᵥ v) p : ℂ))

def ket0 : n → ℂ := qb.ket qb.v0
def ket1 : n → ℂ := qb.ket qb.v1

/-- Complex orthonormal pair `(ket0, ket1)`. -/
def ketVec : Fin 2 → n → ℂ := ![qb.ket0, qb.ket1]

/-- `J`-linear analyser at angle `a` in the `(σ_z, σ_x)` great circle:
`cos(2a) σ_z + sin(2a) σ_x`. -/
def obs (a : ℝ) : Matrix n n ℝ := Real.cos (2 * a) • qb.σz + Real.sin (2 * a) • qb.σx

theorem obs_comm_J (a : ℝ) : qb.J * qb.obs a = qb.obs a * qb.J := by
  unfold obs
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, qb.hJz, qb.hJx]

theorem P_obs (a : ℝ) : qb.P * qb.obs a = qb.obs a := by
  unfold obs
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, qb.hPz, qb.hPx]

theorem obs_P (a : ℝ) : qb.obs a * qb.P = qb.obs a := by
  unfold obs
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, qb.hzP, qb.hxP]

theorem obs_sq (a : ℝ) : qb.obs a * qb.obs a = qb.P := by
  unfold obs
  have e : (Real.cos (2 * a) • qb.σz + Real.sin (2 * a) • qb.σx) *
      (Real.cos (2 * a) • qb.σz + Real.sin (2 * a) • qb.σx) =
      (Real.cos (2 * a) * Real.cos (2 * a)) • (qb.σz * qb.σz) +
      (Real.sin (2 * a) * Real.sin (2 * a)) • (qb.σx * qb.σx) +
      (Real.cos (2 * a) * Real.sin (2 * a)) • (qb.σz * qb.σx + qb.σx * qb.σz) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm]
    rw [mul_comm (Real.sin (2 * a)) (Real.cos (2 * a)), smul_add]
    abel
  have hzx : qb.σz * qb.σx + qb.σx * qb.σz = 0 := by rw [add_comm]; exact qb.hxz_ac
  have hs : Real.cos (2 * a) * Real.cos (2 * a) + Real.sin (2 * a) * Real.sin (2 * a) = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq (2 * a)]
  rw [e, qb.hz2, qb.hx2, hzx, smul_zero, add_zero, ← add_smul, hs, one_smul]

/-- `obs a` is `σ_z` rotated by `a` in the `(σ_z, σ_x)` plane under the `J`-linear generator
`J * σ_y = σ_z * σ_x`: `obs a = (cos a · P - sin a · J σ_y) σ_z (cos a · P + sin a · J σ_y)`. -/
theorem obs_rotation (a : ℝ) :
    qb.obs a = (Real.cos a • qb.P - Real.sin a • (qb.J * qb.σy)) * qb.σz *
      (Real.cos a • qb.P + Real.sin a • (qb.J * qb.σy)) := by
  have h1 : qb.σz * (qb.J * qb.σy) = qb.σx := by
    have hzy : qb.σz * qb.σy = -(qb.σy * qb.σz) := eq_neg_of_add_eq_zero_right qb.hyz_ac
    calc qb.σz * (qb.J * qb.σy) = (qb.σz * qb.J) * qb.σy := (Matrix.mul_assoc _ _ _).symm
      _ = (qb.J * qb.σz) * qb.σy := by rw [qb.hJz]
      _ = qb.J * (qb.σz * qb.σy) := Matrix.mul_assoc _ _ _
      _ = -(qb.J * (qb.J * qb.σx)) := by rw [hzy, qb.hyz_cyc, Matrix.mul_neg]
      _ = -((qb.J * qb.J) * qb.σx) := by rw [Matrix.mul_assoc]
      _ = qb.σx := by rw [qb.hJ2, Matrix.neg_mul, neg_neg, qb.hPx]
  have h2 : (qb.J * qb.σy) * qb.σz = -qb.σx := by
    calc (qb.J * qb.σy) * qb.σz = qb.J * (qb.σy * qb.σz) := Matrix.mul_assoc _ _ _
      _ = (qb.J * qb.J) * qb.σx := by rw [qb.hyz_cyc, Matrix.mul_assoc]
      _ = -qb.σx := by rw [qb.hJ2, Matrix.neg_mul, qb.hPx]
  have h3 : (qb.J * qb.σy) * qb.σz * (qb.J * qb.σy) = qb.σz := by
    calc (qb.J * qb.σy) * qb.σz * (qb.J * qb.σy) = (-qb.σx) * (qb.J * qb.σy) := by rw [h2]
      _ = -((qb.σx * qb.J) * qb.σy) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((qb.J * qb.σx) * qb.σy) := by rw [qb.hJx]
      _ = -(qb.J * (qb.σx * qb.σy)) := by rw [Matrix.mul_assoc]
      _ = -((qb.J * qb.J) * qb.σz) := by rw [qb.hxy_cyc, Matrix.mul_assoc]
      _ = qb.σz := by rw [qb.hJ2, Matrix.neg_mul, neg_neg, qb.hPz]
  have c2 : Real.cos (2 * a) = Real.cos a * Real.cos a - Real.sin a * Real.sin a := by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq a]
  have s2 : Real.sin (2 * a) = Real.sin a * Real.cos a + Real.cos a * Real.sin a := by
    rw [Real.sin_two_mul]; ring
  unfold obs
  rw [c2, s2]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [qb.hPz, qb.hzP, h1, h3, Matrix.mul_assoc (qb.J * qb.σy) qb.σz qb.P, qb.hzP, h2]
  module

theorem J_ket {v : n → ℝ} (hv : qb.P *ᵥ v = v) :
    cMap qb.J *ᵥ qb.ket v = Complex.I • qb.ket v := by
  unfold ket
  rw [Matrix.mulVec_smul, smul_comm Complex.I ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  congr 1
  have hsub : (fun p => (v p : ℂ) - Complex.I * ((qb.J *ᵥ v) p : ℂ)) =
      (fun p => (v p : ℂ)) - Complex.I • (fun p => ((qb.J *ᵥ v) p : ℂ)) := rfl
  rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, cMap_mulVec_ofReal, cMap_mulVec_ofReal,
    Matrix.mulVec_mulVec, qb.hJ2, Matrix.neg_mulVec, hv]
  funext p
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_neg]
  calc ((qb.J *ᵥ v) p : ℂ) - Complex.I * -(v p : ℂ)
      = Complex.I * (v p : ℂ) + ((qb.J *ᵥ v) p : ℂ) := by ring
    _ = Complex.I * ((v p : ℂ) - Complex.I * ((qb.J *ᵥ v) p : ℂ)) := by
        rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring

theorem J_ket0 : cMap qb.J *ᵥ qb.ket0 = Complex.I • qb.ket0 := qb.J_ket qb.hPv0
theorem J_ket1 : cMap qb.J *ᵥ qb.ket1 = Complex.I • qb.ket1 := qb.J_ket qb.hPv1

theorem cMap_ket_of_comm (A : Matrix n n ℝ) (hJA : qb.J * A = A * qb.J) (v : n → ℝ) :
    cMap A *ᵥ qb.ket v = qb.ket (A *ᵥ v) := by
  unfold ket
  rw [Matrix.mulVec_smul]
  congr 1
  have hsub : (fun p => (v p : ℂ) - Complex.I * ((qb.J *ᵥ v) p : ℂ)) =
      (fun p => (v p : ℂ)) - Complex.I • (fun p => ((qb.J *ᵥ v) p : ℂ)) := rfl
  rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, cMap_mulVec_ofReal, cMap_mulVec_ofReal,
    Matrix.mulVec_mulVec, ← hJA, ← Matrix.mulVec_mulVec]
  rfl

private theorem vecMul_J (u : n → ℝ) : u ᵥ* qb.J = -(qb.J *ᵥ u) := by
  have hJ' : qb.J = -qb.Jᵀ := by rw [qb.hJt, neg_neg]
  calc u ᵥ* qb.J = u ᵥ* (-qb.Jᵀ) := congrArg (fun M => u ᵥ* M) hJ'
    _ = -(qb.J *ᵥ u) := by rw [Matrix.vecMul_neg, Matrix.vecMul_transpose]

private theorem Jv_dot_Jw (u w : n → ℝ) (hw : qb.P *ᵥ w = w) :
    (qb.J *ᵥ u) ⬝ᵥ (qb.J *ᵥ w) = u ⬝ᵥ w := by
  calc (qb.J *ᵥ u) ⬝ᵥ (qb.J *ᵥ w)
      = (qb.J *ᵥ w) ⬝ᵥ (qb.J *ᵥ u) := dotProduct_comm _ _
    _ = ((qb.J *ᵥ w) ᵥ* qb.J) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
    _ = (-(qb.J *ᵥ (qb.J *ᵥ w))) ⬝ᵥ u := by rw [qb.vecMul_J]
    _ = (-((-qb.P) *ᵥ w)) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec, qb.hJ2]
    _ = w ⬝ᵥ u := by rw [Matrix.neg_mulVec, neg_neg, hw]
    _ = u ⬝ᵥ w := dotProduct_comm _ _

private theorem Jv_dot_w (u w : n → ℝ) :
    (qb.J *ᵥ u) ⬝ᵥ w = -(u ⬝ᵥ (qb.J *ᵥ w)) := by
  calc (qb.J *ᵥ u) ⬝ᵥ w = w ⬝ᵥ (qb.J *ᵥ u) := dotProduct_comm _ _
    _ = (w ᵥ* qb.J) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
    _ = (-(qb.J *ᵥ w)) ⬝ᵥ u := by rw [qb.vecMul_J]
    _ = -(u ⬝ᵥ (qb.J *ᵥ w)) := by rw [neg_dotProduct, dotProduct_comm]

private theorem dot_J_self (u : n → ℝ) : u ⬝ᵥ (qb.J *ᵥ u) = 0 := by
  have h : u ⬝ᵥ (qb.J *ᵥ u) = -(u ⬝ᵥ (qb.J *ᵥ u)) := by
    calc u ⬝ᵥ (qb.J *ᵥ u) = (qb.J *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
      _ = -(u ⬝ᵥ (qb.J *ᵥ u)) := qb.Jv_dot_w u u
  linarith

theorem ket_inner (u w : n → ℝ) (hw : qb.P *ᵥ w = w) :
    star (qb.ket u) ⬝ᵥ qb.ket w =
      ((u ⬝ᵥ w : ℝ) : ℂ) - Complex.I * ((u ⬝ᵥ (qb.J *ᵥ w) : ℝ) : ℂ) := by
  have h1 : (qb.J *ᵥ u) ⬝ᵥ (qb.J *ᵥ w) = u ⬝ᵥ w := qb.Jv_dot_Jw u w hw
  have h2 : (qb.J *ᵥ u) ⬝ᵥ w = -(u ⬝ᵥ (qb.J *ᵥ w)) := qb.Jv_dot_w u w
  have hc : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar : ∀ p : n, star (qb.ket u p) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((u p : ℂ) + Complex.I * ((qb.J *ᵥ u) p : ℂ)) := by
    intro p
    simp only [ket, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul, map_sub,
      map_inv₀, Complex.conj_I, Complex.conj_ofReal]
    ring
  calc star (qb.ket u) ⬝ᵥ qb.ket w
      = ∑ p : n, star (qb.ket u p) * qb.ket w p := rfl
    _ = ∑ p : n, ((1 / 2 : ℝ) : ℂ) *
          (((u p : ℂ) + Complex.I * ((qb.J *ᵥ u) p : ℂ)) *
           ((w p : ℂ) - Complex.I * ((qb.J *ᵥ w) p : ℂ))) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hstar p]
        simp only [ket, Pi.smul_apply, smul_eq_mul]
        rw [← hc]; ring
    _ = ((1 / 2 : ℝ) : ℂ) * ∑ p : n,
          (((u p * w p + (qb.J *ᵥ u) p * (qb.J *ᵥ w) p : ℝ) : ℂ) +
           Complex.I * (((qb.J *ᵥ u) p * w p - u p * (qb.J *ᵥ w) p : ℝ) : ℂ)) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (-((qb.J *ᵥ u) p : ℂ) * ((qb.J *ᵥ w) p : ℂ)) * hI2
    _ = ((1 / 2 : ℝ) : ℂ) *
          (((u ⬝ᵥ w + (qb.J *ᵥ u) ⬝ᵥ (qb.J *ᵥ w) : ℝ) : ℂ) +
           Complex.I * (((qb.J *ᵥ u) ⬝ᵥ w - u ⬝ᵥ (qb.J *ᵥ w) : ℝ) : ℂ)) := by
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [dotProduct]
        push_cast
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ((u ⬝ᵥ w : ℝ) : ℂ) - Complex.I * ((u ⬝ᵥ (qb.J *ᵥ w) : ℝ) : ℂ) := by
        rw [h1, h2]
        push_cast
        ring

theorem bilC_of_comm (A : Matrix n n ℝ) (hPA : qb.P * A = A) (hJA : qb.J * A = A * qb.J)
    (u v : n → ℝ) :
    bilC (qb.ket u) A (qb.ket v) =
      ((u ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) - Complex.I * ((u ⬝ᵥ (qb.J *ᵥ (A *ᵥ v)) : ℝ) : ℂ) := by
  unfold bilC
  rw [qb.cMap_ket_of_comm A hJA v]
  exact qb.ket_inner u (A *ᵥ v) (by rw [Matrix.mulVec_mulVec, hPA])

theorem ket_orthonormal :
    star qb.ket0 ⬝ᵥ qb.ket0 = 1 ∧ star qb.ket0 ⬝ᵥ qb.ket1 = 0 ∧
    star qb.ket1 ⬝ᵥ qb.ket0 = 0 ∧ star qb.ket1 ⬝ᵥ qb.ket1 = 1 := by
  have hv10 : qb.v1 ⬝ᵥ qb.v0 = 0 := by rw [dotProduct_comm]; exact qb.hv01
  have hv1J0 : qb.v1 ⬝ᵥ (qb.J *ᵥ qb.v0) = 0 := by
    rw [← dotProduct_comm, qb.Jv_dot_w, qb.hv0J1, neg_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ket0, qb.ket_inner qb.v0 qb.v0 qb.hPv0, qb.hv00, qb.dot_J_self qb.v0]; simp
  · rw [ket0, ket1, qb.ket_inner qb.v0 qb.v1 qb.hPv1, qb.hv01, qb.hv0J1]; simp
  · rw [ket1, ket0, qb.ket_inner qb.v1 qb.v0 qb.hPv0, hv10, hv1J0]; simp
  · rw [ket1, qb.ket_inner qb.v1 qb.v1 qb.hPv1, qb.hv11, qb.dot_J_self qb.v1]; simp

theorem hx_v1 : qb.σx *ᵥ qb.v1 = qb.v0 := by
  calc qb.σx *ᵥ qb.v1 = qb.σx *ᵥ (qb.σx *ᵥ qb.v0) := by rw [qb.hx_v0]
    _ = qb.P *ᵥ qb.v0 := by rw [Matrix.mulVec_mulVec, qb.hx2]
    _ = qb.v0 := qb.hPv0

theorem hz_v1 : qb.σz *ᵥ qb.v1 = -qb.v1 := by
  have hzx : qb.σz * qb.σx = -(qb.σx * qb.σz) := eq_neg_of_add_eq_zero_right qb.hxz_ac
  calc qb.σz *ᵥ qb.v1 = (qb.σz * qb.σx) *ᵥ qb.v0 := by rw [← qb.hx_v0, Matrix.mulVec_mulVec]
    _ = -(qb.σx *ᵥ (qb.σz *ᵥ qb.v0)) := by rw [hzx, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -qb.v1 := by rw [qb.hz_v0, qb.hx_v0]

theorem hy_v1 : qb.σy *ᵥ qb.v1 = -(qb.J *ᵥ qb.v0) := by
  have hyx : qb.σy * qb.σx = -(qb.σx * qb.σy) := eq_neg_of_add_eq_zero_right qb.hxy_ac
  calc qb.σy *ᵥ qb.v1 = (qb.σy * qb.σx) *ᵥ qb.v0 := by rw [← qb.hx_v0, Matrix.mulVec_mulVec]
    _ = -((qb.J * qb.σz) *ᵥ qb.v0) := by rw [hyx, qb.hxy_cyc, Matrix.neg_mulVec]
    _ = -(qb.J *ᵥ (qb.σz *ᵥ qb.v0)) := by rw [← Matrix.mulVec_mulVec]
    _ = -(qb.J *ᵥ qb.v0) := by rw [qb.hz_v0]

/-- The complex `2 × 2` Pauli tables in `{ket0, ket1}`: `σ_z = Z`, `σ_x = X`, `σ_y = Y`. -/
theorem bilC_pauli_table :
    (bilC qb.ket0 qb.σz qb.ket0 = 1 ∧ bilC qb.ket0 qb.σz qb.ket1 = 0 ∧
     bilC qb.ket1 qb.σz qb.ket0 = 0 ∧ bilC qb.ket1 qb.σz qb.ket1 = -1) ∧
    (bilC qb.ket0 qb.σx qb.ket0 = 0 ∧ bilC qb.ket0 qb.σx qb.ket1 = 1 ∧
     bilC qb.ket1 qb.σx qb.ket0 = 1 ∧ bilC qb.ket1 qb.σx qb.ket1 = 0) ∧
    (bilC qb.ket0 qb.σy qb.ket0 = 0 ∧ bilC qb.ket0 qb.σy qb.ket1 = -Complex.I ∧
     bilC qb.ket1 qb.σy qb.ket0 = Complex.I ∧ bilC qb.ket1 qb.σy qb.ket1 = 0) := by
  have hv10 : qb.v1 ⬝ᵥ qb.v0 = 0 := by rw [dotProduct_comm]; exact qb.hv01
  have hv1J0 : qb.v1 ⬝ᵥ (qb.J *ᵥ qb.v0) = 0 := by
    rw [← dotProduct_comm, qb.Jv_dot_w, qb.hv0J1, neg_zero]
  have hJv1_1 : qb.v1 ⬝ᵥ (qb.J *ᵥ qb.v1) = 0 := qb.dot_J_self qb.v1
  have hJv0_0 : qb.v0 ⬝ᵥ (qb.J *ᵥ qb.v0) = 0 := qb.dot_J_self qb.v0
  have hJJv0 : qb.J *ᵥ (qb.J *ᵥ qb.v0) = -qb.v0 := by
    rw [Matrix.mulVec_mulVec, qb.hJ2, Matrix.neg_mulVec, qb.hPv0]
  have hJJv1 : qb.J *ᵥ (qb.J *ᵥ qb.v1) = -qb.v1 := by
    rw [Matrix.mulVec_mulVec, qb.hJ2, Matrix.neg_mulVec, qb.hPv1]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [ket0, qb.bilC_of_comm qb.σz qb.hPz qb.hJz, qb.hz_v0, qb.hv00, hJv0_0]; simp
  · rw [ket0, ket1, qb.bilC_of_comm qb.σz qb.hPz qb.hJz, qb.hz_v1, dotProduct_neg, qb.hv01,
      Matrix.mulVec_neg, dotProduct_neg, qb.hv0J1]; simp
  · rw [ket1, ket0, qb.bilC_of_comm qb.σz qb.hPz qb.hJz, qb.hz_v0, hv10, hv1J0]; simp
  · rw [ket1, qb.bilC_of_comm qb.σz qb.hPz qb.hJz, qb.hz_v1, dotProduct_neg, qb.hv11,
      Matrix.mulVec_neg, dotProduct_neg, hJv1_1]; simp
  · rw [ket0, qb.bilC_of_comm qb.σx qb.hPx qb.hJx, qb.hx_v0, qb.hv01, qb.hv0J1]; simp
  · rw [ket0, ket1, qb.bilC_of_comm qb.σx qb.hPx qb.hJx, qb.hx_v1, qb.hv00, hJv0_0]; simp
  · rw [ket1, ket0, qb.bilC_of_comm qb.σx qb.hPx qb.hJx, qb.hx_v0, qb.hv11, hJv1_1]; simp
  · rw [ket1, qb.bilC_of_comm qb.σx qb.hPx qb.hJx, qb.hx_v1, hv10, hv1J0]; simp
  · rw [ket0, qb.bilC_of_comm qb.σy qb.hPy qb.hJy, qb.hy_v0, qb.hv0J1, hJJv1, dotProduct_neg,
      qb.hv01]; simp
  · rw [ket0, ket1, qb.bilC_of_comm qb.σy qb.hPy qb.hJy, qb.hy_v1, Matrix.mulVec_neg,
      hJJv0, neg_neg, dotProduct_neg, hJv0_0, qb.hv00]; simp
  · rw [ket1, ket0, qb.bilC_of_comm qb.σy qb.hPy qb.hJy, qb.hy_v0, hJv1_1, hJJv1, dotProduct_neg,
      qb.hv11]; simp
  · rw [ket1, qb.bilC_of_comm qb.σy qb.hPy qb.hJy, qb.hy_v1, Matrix.mulVec_neg, hJJv0,
      neg_neg, dotProduct_neg, hv1J0, hv10]; simp

theorem bilC_obs (a : ℝ) :
    bilC qb.ket0 (qb.obs a) qb.ket0 = (Real.cos (2 * a) : ℂ) ∧
    bilC qb.ket0 (qb.obs a) qb.ket1 = (Real.sin (2 * a) : ℂ) ∧
    bilC qb.ket1 (qb.obs a) qb.ket0 = (Real.sin (2 * a) : ℂ) ∧
    bilC qb.ket1 (qb.obs a) qb.ket1 = -(Real.cos (2 * a) : ℂ) := by
  obtain ⟨⟨z00, z01, z10, z11⟩, ⟨x00, x01, x10, x11⟩, _⟩ := qb.bilC_pauli_table
  unfold obs
  simp only [bilC_add_smul, z00, z01, z10, z11, x00, x01, x10, x11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end LightQubit

/-- **The explicit complex tensor-product Bell state** `(ket0 ⊗ ket0 + ket1 ⊗ ket1)/√2`,
in the `J_L = J_R = i` sector. -/
def bellState (q1 q2 : LightQubit n) : n → n → ℂ :=
  fun p q => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (q1.ket0 p * q2.ket0 q + q1.ket1 p * q2.ket1 q)

theorem bellState_JL (q1 q2 : LightQubit n) (p q : n) :
    ∑ p', cMap q1.J p p' * bellState q1 q2 p' q = Complex.I * bellState q1 q2 p q := by
  have h0 : ∑ p', cMap q1.J p p' * q1.ket0 p' = Complex.I * q1.ket0 p :=
    congrFun q1.J_ket0 p
  have h1 : ∑ p', cMap q1.J p p' * q1.ket1 p' = Complex.I * q1.ket1 p :=
    congrFun q1.J_ket1 p
  simp only [bellState, mul_add, Finset.sum_add_distrib]
  have e : ∀ (x : ℂ) (v : n → ℂ),
      ∑ p', cMap q1.J p p' * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (v p' * x)) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * x * ∑ p', cMap q1.J p p' * v p' := by
    intro x v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => by ring
  rw [e (q2.ket0 q) q1.ket0, e (q2.ket1 q) q1.ket1, h0, h1]
  ring

theorem bellState_JR (q1 q2 : LightQubit n) (p q : n) :
    ∑ q', cMap q2.J q q' * bellState q1 q2 p q' = Complex.I * bellState q1 q2 p q := by
  have h0 : ∑ q', cMap q2.J q q' * q2.ket0 q' = Complex.I * q2.ket0 q :=
    congrFun q2.J_ket0 q
  have h1 : ∑ q', cMap q2.J q q' * q2.ket1 q' = Complex.I * q2.ket1 q :=
    congrFun q2.J_ket1 q
  simp only [bellState, mul_add, Finset.sum_add_distrib]
  have e : ∀ (x : ℂ) (v : n → ℂ),
      ∑ q', cMap q2.J q q' * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (x * v q')) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * x * ∑ q', cMap q2.J q q' * v q' := by
    intro x v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => by ring
  rw [e (q1.ket0 p) q2.ket0, e (q1.ket1 p) q2.ket1, h0, h1]
  ring

theorem bellState_norm (q1 q2 : LightQubit n) :
    ∑ p, ∑ q, star (bellState q1 q2 p q) * bellState q1 q2 p q = 1 := by
  have hc : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar : ∀ p q, star (bellState q1 q2 p q) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (star (q1.ket0 p) * star (q2.ket0 q) + star (q1.ket1 p) * star (q2.ket1 q)) := by
    intro p q
    unfold bellState
    rw [Complex.star_def, map_mul, map_add, map_mul, map_mul, map_inv₀, Complex.conj_ofReal]
  have pt : ∀ p q, star (bellState q1 q2 p q) * bellState q1 q2 p q =
      ((1 / 2 : ℝ) : ℂ) *
        ((star (q1.ket0 p) * q1.ket0 p) * (star (q2.ket0 q) * q2.ket0 q) +
         (star (q1.ket0 p) * q1.ket1 p) * (star (q2.ket0 q) * q2.ket1 q) +
         (star (q1.ket1 p) * q1.ket0 p) * (star (q2.ket1 q) * q2.ket0 q) +
         (star (q1.ket1 p) * q1.ket1 p) * (star (q2.ket1 q) * q2.ket1 q)) := by
    intro p q
    rw [hstar p q]
    unfold bellState
    rw [← hc]
    ring
  have hdot : ∀ u v : n → ℂ, (∑ x, star (u x) * v x) = star u ⬝ᵥ v := fun _ _ => rfl
  simp only [pt, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, hdot]
  obtain ⟨o00, o01, o10, o11⟩ := q1.ket_orthonormal
  obtain ⟨r00, r01, r10, r11⟩ := q2.ket_orthonormal
  rw [o00, o01, o10, o11, r00, r01, r10, r11]
  norm_num

theorem corrC_bellState (q1 q2 : LightQubit n) (A B : Matrix n n ℝ) :
    corrC (bellState q1 q2) A B =
      ((1 / 2 : ℝ) : ℂ) *
        (bilC q1.ket0 A q1.ket0 * bilC q2.ket0 B q2.ket0 +
         bilC q1.ket0 A q1.ket1 * bilC q2.ket0 B q2.ket1 +
         bilC q1.ket1 A q1.ket0 * bilC q2.ket1 B q2.ket0 +
         bilC q1.ket1 A q1.ket1 * bilC q2.ket1 B q2.ket1) := by
  have hc : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar : ∀ p q, star (bellState q1 q2 p q) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        (star (q1.ket0 p) * star (q2.ket0 q) + star (q1.ket1 p) * star (q2.ket1 q)) := by
    intro p q
    unfold bellState
    rw [Complex.star_def, map_mul, map_add, map_mul, map_mul, map_inv₀, Complex.conj_ofReal]
  have pt : ∀ p q p' q', star (bellState q1 q2 p q) * cMap A p p' * cMap B q q' * bellState q1 q2 p' q' =
      ((1 / 2 : ℝ) : ℂ) *
        (((star (q1.ket0 p) * cMap A p p' * q1.ket0 p') * (star (q2.ket0 q) * cMap B q q' * q2.ket0 q')) +
         ((star (q1.ket0 p) * cMap A p p' * q1.ket1 p') * (star (q2.ket0 q) * cMap B q q' * q2.ket1 q')) +
         ((star (q1.ket1 p) * cMap A p p' * q1.ket0 p') * (star (q2.ket1 q) * cMap B q q' * q2.ket0 q')) +
         ((star (q1.ket1 p) * cMap A p p' * q1.ket1 p') * (star (q2.ket1 q) * cMap B q q' * q2.ket1 q'))) := by
    intro p q p' q'
    rw [hstar p q]
    unfold bellState
    rw [← hc]
    ring
  unfold corrC
  simp only [pt, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib]
  rw [quad_bilC, quad_bilC, quad_bilC, quad_bilC]

/-- Exact Pauli expectations on `bellState`: `⟨σ_z ⊗ σ_z⟩ = 1`, `⟨σ_x ⊗ σ_x⟩ = 1`,
`⟨σ_y ⊗ σ_y⟩ = -1` (the complex correlation sign used in Renou's `6 √2` functional). -/
theorem corrC_pauli_diag (q1 q2 : LightQubit n) :
    corrC (bellState q1 q2) q1.σz q2.σz = 1 ∧
    corrC (bellState q1 q2) q1.σx q2.σx = 1 ∧
    corrC (bellState q1 q2) q1.σy q2.σy = -1 := by
  obtain ⟨⟨az00, az01, az10, az11⟩, ⟨ax00, ax01, ax10, ax11⟩, ⟨ay00, ay01, ay10, ay11⟩⟩ :=
    q1.bilC_pauli_table
  obtain ⟨⟨bz00, bz01, bz10, bz11⟩, ⟨bx00, bx01, bx10, bx11⟩, ⟨by00, by01, by10, by11⟩⟩ :=
    q2.bilC_pauli_table
  refine ⟨?_, ?_, ?_⟩
  · rw [corrC_bellState, az00, az01, az10, az11, bz00, bz01, bz10, bz11]; norm_num
  · rw [corrC_bellState, ax00, ax01, ax10, ax11, bx00, bx01, bx10, bx11]; norm_num
  · rw [corrC_bellState, ay00, ay01, ay10, ay11, by00, by01, by10, by11]
    simp only [neg_mul_neg, Complex.I_mul_I]
    norm_num

/-- **`E(a, b) = cos 2(a - b)`** for `bellState` and `J`-linear light-band analysers. -/
theorem corrC_bellState_obs (q1 q2 : LightQubit n) (a b : ℝ) :
    corrC (bellState q1 q2) (q1.obs a) (q2.obs b) = (Real.cos (2 * (a - b)) : ℂ) := by
  rw [corrC_bellState]
  obtain ⟨a00, a01, a10, a11⟩ := q1.bilC_obs a
  obtain ⟨b00, b01, b10, b11⟩ := q2.bilC_obs b
  rw [a00, a01, a10, a11, b00, b01, b10, b11]
  have hcos : Real.cos (2 * (a - b)) =
      Real.cos (2 * a) * Real.cos (2 * b) + Real.sin (2 * a) * Real.sin (2 * b) := by
    rw [show 2 * (a - b) = 2 * a - 2 * b by ring, Real.cos_sub]
  rw [hcos]
  push_cast
  ring

/-- **CHSH `S = 2 √2`** on the complex tensor-product light-band pair (`a = 0, a' = π/4, b = π/8, b' = -π/8`). -/
theorem chsh_light_band (q1 q2 : LightQubit n) :
    corrC (bellState q1 q2) (q1.obs 0) (q2.obs (Real.pi / 8)) +
    corrC (bellState q1 q2) (q1.obs 0) (q2.obs (-(Real.pi / 8))) +
    corrC (bellState q1 q2) (q1.obs (Real.pi / 4)) (q2.obs (Real.pi / 8)) -
    corrC (bellState q1 q2) (q1.obs (Real.pi / 4)) (q2.obs (-(Real.pi / 8))) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
  simp only [corrC_bellState_obs]
  have h1 : Real.cos (2 * (0 - Real.pi / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 - Real.pi / 8) = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
  have h2 : Real.cos (2 * (0 - -(Real.pi / 8))) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 - -(Real.pi / 8)) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have h3 : Real.cos (2 * (Real.pi / 4 - Real.pi / 8)) = Real.sqrt 2 / 2 := by
    rw [show 2 * (Real.pi / 4 - Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have h4 : Real.cos (2 * (Real.pi / 4 - -(Real.pi / 8))) = -(Real.sqrt 2 / 2) := by
    rw [show 2 * (Real.pi / 4 - -(Real.pi / 8)) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  rw [h1, h2, h3, h4]
  push_cast
  ring

end ComplexQubit

/-! ### §4. Tower instantiation on all three cube axes (`x`, `y`, `z`) -/

section TowerInstance

/-- Embed `w : Fin 4 → ℝ` into `E = im(qE) ⊂ W8` as `(w, -w)`. -/
def mkEvec (w : Fin 4 → ℝ) : W8 → ℝ := Sum.elim w (-w)

private theorem qE_mkEvec (w : Fin 4 → ℝ) : qE *ᵥ mkEvec w = mkEvec w := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [qE, Physics.SpaceTime.DiracOnThePair.q, mkEvec, Rev, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply] <;>
    ring

private theorem D2_mkEvec (M : M4) (w : Fin 4 → ℝ) :
    D2 M M *ᵥ mkEvec w = mkEvec (M *ᵥ w) := by
  funext i
  rcases i with i | i
  · simp [D2, mkEvec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [D2, mkEvec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_neg,
      Finset.sum_neg_distrib]

private theorem Jlight_mkEvec (X : M4) (w : Fin 4 → ℝ) :
    Jlight X *ᵥ mkEvec w = mkEvec ((-X) *ᵥ w) := by
  unfold Jlight
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, qE_mkEvec, D2_mkEvec]
  funext i
  rcases i with i | i <;> simp [mkEvec, Matrix.neg_mulVec]

private theorem sigma_mkEvec (X R : M4) (w : Fin 4 → ℝ) :
    sigma X R *ᵥ mkEvec w = mkEvec ((X * R) *ᵥ w) := by
  rw [sigma_eq, ← Matrix.mulVec_mulVec, qE_mkEvec, D2_mkEvec]

private theorem dot_mkEvec (u v : Fin 4 → ℝ) :
    mkEvec u ⬝ᵥ mkEvec v = 2 * (u ⬝ᵥ v) := by
  simp only [mkEvec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, neg_mul_neg]
  ring

/-- Helper to construct a `LightQubit W8` on any cube axis `X` (`Lx`, `Ly`, or `Lz`) given
real basis vectors `w0, w1 : Fin 4 → ℝ`. -/
def mkAxisLightQubit (X : M4) (hXt : Xᵀ = -X) (hX2 : X * X = -1)
    (hRx : X * Rx = Rx * X) (hRy : X * Ry = Ry * X) (hRz : X * Rz = Rz * X)
    (w0 w1 : Fin 4 → ℝ)
    (hw00 : 2 * (w0 ⬝ᵥ w0) = 1) (hw11 : 2 * (w1 ⬝ᵥ w1) = 1)
    (hw01 : 2 * (w0 ⬝ᵥ w1) = 0) (hw0J1 : 2 * (w0 ⬝ᵥ ((-X) *ᵥ w1)) = 0)
    (hz0 : (X * Rz) *ᵥ w0 = w0) (hx0 : (X * Rx) *ᵥ w0 = w1)
    (hy0 : (X * Ry) *ᵥ w0 = (-X) *ᵥ w1) : LightQubit W8 :=
  let all := sig_all X hXt hX2 hRx hRy hRz
  { P := qE
    J := Jlight X
    σx := sigX X
    σy := sigY X
    σz := sigZ X
    v0 := mkEvec w0
    v1 := mkEvec w1
    hPt := qE_symm
    hP2 := qE_idemp
    hJt := all.1.2
    hJ2 := all.1.1
    hPJ := qE_Jlight X
    hJP := Jlight_qE X
    hPx := all.2.1.1
    hxP := all.2.1.2.1
    hPy := all.2.1.2.2.1
    hyP := all.2.1.2.2.2.1
    hPz := all.2.1.2.2.2.2.1
    hzP := all.2.1.2.2.2.2.2
    hJx := all.2.2.1.1
    hJy := all.2.2.1.2.1
    hJz := all.2.2.1.2.2
    hxt := all.2.2.2.1.1
    hyt := all.2.2.2.1.2.1
    hzt := all.2.2.2.1.2.2
    hx2 := all.2.2.2.2.1.1
    hy2 := all.2.2.2.2.1.2.1
    hz2 := all.2.2.2.2.1.2.2
    hxy_ac := all.2.2.2.2.2.1.1
    hxz_ac := all.2.2.2.2.2.1.2.1
    hyz_ac := all.2.2.2.2.2.1.2.2
    hxy_cyc := all.2.2.2.2.2.2.1
    hyz_cyc := all.2.2.2.2.2.2.2.1
    hzx_cyc := all.2.2.2.2.2.2.2.2
    hPv0 := qE_mkEvec w0
    hPv1 := qE_mkEvec w1
    hv00 := by rw [dot_mkEvec, hw00]
    hv11 := by rw [dot_mkEvec, hw11]
    hv01 := by rw [dot_mkEvec, hw01]
    hv0J1 := by rw [Jlight_mkEvec, dot_mkEvec, hw0J1]
    hz_v0 := by rw [sigZ, sigma_mkEvec, hz0]
    hx_v0 := by rw [sigX, sigma_mkEvec, hx0]
    hy_v0 := by rw [sigY, sigma_mkEvec, Jlight_mkEvec, hy0] }

def w0x : Fin 4 → ℝ := ![1 / 2, 0, -1 / 2, 0]
def w1x : Fin 4 → ℝ := ![-1 / 2, 0, -1 / 2, 0]

def w0y : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
def w1y : Fin 4 → ℝ := ![0, 0, -1 / 2, -1 / 2]

def w0z : Fin 4 → ℝ := ![0, 1 / 2, 1 / 2, 0]
def w1z : Fin 4 → ℝ := ![1 / 2, 0, 0, -1 / 2]

macro "m4q" : tactic =>
  `(tactic| (
    (try (funext i; fin_cases i)) <;>
    simp [w0x, w1x, w0y, w1y, w0z, w1z, Lx, Ly, Lz, Rx, Ry, Rz, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Matrix.neg_mulVec, Fin.sum_univ_four] <;>
    norm_num))

/-- The light-band qubit on the cube `x`-axis (`J = Jlight Lx`, `σ_a = -J D2(R_a, R_a)`). -/
def lightQubitX : LightQubit W8 :=
  mkAxisLightQubit Lx Lt.1 L_sq.1 L_R_comm.1.1 L_R_comm.1.2.1 L_R_comm.1.2.2 w0x w1x
    (by m4q) (by m4q) (by m4q) (by m4q) (by m4q) (by m4q) (by m4q)

/-- The light-band qubit on the cube `y`-axis (`J = Jlight Ly`, `σ_a = -J D2(R_a, R_a)`). -/
def lightQubitY : LightQubit W8 :=
  mkAxisLightQubit Ly Lt.2.1 L_sq.2.1 L_R_comm.2.1.1 L_R_comm.2.1.2.1 L_R_comm.2.1.2.2 w0y w1y
    (by m4q) (by m4q) (by m4q) (by m4q) (by m4q) (by m4q) (by m4q)

/-- The light-band qubit on the cube `z`-axis (`J = Jlight Lz`, `σ_a = -J D2(R_a, R_a)`). -/
def lightQubitZ : LightQubit W8 :=
  mkAxisLightQubit Lz Lt.2.2 L_sq.2.2 L_R_comm.2.2.1 L_R_comm.2.2.2.1 L_R_comm.2.2.2.2 w0z w1z
    (by m4q) (by m4q) (by m4q) (by m4q) (by m4q) (by m4q) (by m4q)

/-- **Bell on the light band.** On any cube axis `X ∈ {Lx, Ly, Lz}` of the walk's step `V*`:
1. The twofold light eigenspace (`(V + Vᵀ) v = 2c v`, `c ≠ 0, s ≠ 0`) is exactly `im(qE)`, on
   which `Vaxis X c s * qE = c • qE + s • Jlight X`, uniquely fixing the quarter turn `J = Jlight X`.
2. The operators `σ_a = -J D2(R_a, R_a)` (`a = x, y, z`) preserve `E`, commute with `Vaxis` and
   with `J` (`J`-linear), are symmetric, square to `qE`, anticommute pairwise, and satisfy
   `σ_x σ_y = J σ_z`, `σ_y σ_z = J σ_x`, `σ_z σ_x = J σ_y`.
3. For any two cube-axis light qubits `q1, q2 ∈ {lightQubitX, lightQubitY, lightQubitZ}` and the
   explicit complex tensor-product state `bellState q1 q2 = (ket0 ⊗ ket0 + ket1 ⊗ ket1)/√2`
   (in the `J_L = J_R = i` sector), `E(a, b) = cos 2(a - b)`, `⟨σ_z⊗σ_z⟩ = ⟨σ_x⊗σ_x⟩ = 1`,
   `⟨σ_y⊗σ_y⟩ = -1`, and `CHSH = 2 √2`.

ASSUMED (put in, not derived): band restriction to `E`, shared positive-frequency sector
(`J_L = J_R = i`), the maximally entangled source state `bellState`, and the Born rule reading. -/
theorem bell_on_the_light_band :
    -- (1) Exact identification of the light band and quarter turn on all three cube axes
    (∀ X : M4, X = Lx ∨ X = Ly ∨ X = Lz → ∀ c s : ℝ, c ≠ 0 → s ≠ 0 →
      (∀ v : W8 → ℝ, (Vaxis X c s + (Vaxis X c s)ᵀ) *ᵥ v = (2 * c) • v ↔ qE *ᵥ v = v) ∧
      Vaxis X c s * qE = c • qE + s • Jlight X) ∧
    -- (2) Exact Pauli algebra of σ_a = -J D2(R_a, R_a) on E (J-linear, commuting with V*)
    (∀ X : M4, X = Lx ∨ X = Ly ∨ X = Lz →
      Jlight X * Jlight X = -qE ∧
      sigX X * sigX X = qE ∧ sigY X * sigY X = qE ∧ sigZ X * sigZ X = qE ∧
      sigX X * sigY X + sigY X * sigX X = 0 ∧
      sigX X * sigZ X + sigZ X * sigX X = 0 ∧
      sigY X * sigZ X + sigZ X * sigY X = 0 ∧
      sigX X * sigY X = Jlight X * sigZ X ∧
      sigY X * sigZ X = Jlight X * sigX X ∧
      sigZ X * sigX X = Jlight X * sigY X ∧
      Jlight X * sigX X = sigX X * Jlight X ∧
      Jlight X * sigY X = sigY X * Jlight X ∧
      Jlight X * sigZ X = sigZ X * Jlight X ∧
      (∀ c s : ℝ,
        Vaxis X c s * sigX X = sigX X * Vaxis X c s ∧
        Vaxis X c s * sigY X = sigY X * Vaxis X c s ∧
        Vaxis X c s * sigZ X = sigZ X * Vaxis X c s)) ∧
    -- (3) Complex Bell correlations and CHSH = 2 √2 for bellState on any pair of axis qubits
    (∀ q1 q2 : LightQubit W8,
      (∀ p q, ∑ p', cMap q1.J p p' * bellState q1 q2 p' q = Complex.I * bellState q1 q2 p q) ∧
      (∀ p q, ∑ q', cMap q2.J q q' * bellState q1 q2 p q' = Complex.I * bellState q1 q2 p q) ∧
      (∀ a b : ℝ, corrC (bellState q1 q2) (q1.obs a) (q2.obs b) = (Real.cos (2 * (a - b)) : ℂ)) ∧
      (corrC (bellState q1 q2) (q1.obs 0) (q2.obs (Real.pi / 8)) +
       corrC (bellState q1 q2) (q1.obs 0) (q2.obs (-(Real.pi / 8))) +
       corrC (bellState q1 q2) (q1.obs (Real.pi / 4)) (q2.obs (Real.pi / 8)) -
       corrC (bellState q1 q2) (q1.obs (Real.pi / 4)) (q2.obs (-(Real.pi / 8))) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX c s hc hs
    exact ⟨light_eigenspace_iff X hX hc hs, Vaxis_on_E X c s⟩
  · intro X hX
    have hprops : Xᵀ = -X ∧ X * X = -1 ∧ X * Rx = Rx * X ∧ X * Ry = Ry * X ∧ X * Rz = Rz * X := by
      rcases hX with rfl | rfl | rfl
      · exact ⟨Lt.1, L_sq.1, L_R_comm.1.1, L_R_comm.1.2.1, L_R_comm.1.2.2⟩
      · exact ⟨Lt.2.1, L_sq.2.1, L_R_comm.2.1.1, L_R_comm.2.1.2.1, L_R_comm.2.1.2.2⟩
      · exact ⟨Lt.2.2, L_sq.2.2, L_R_comm.2.2.1, L_R_comm.2.2.2.1, L_R_comm.2.2.2.2⟩
    obtain ⟨hXt, hX2, hRx, hRy, hRz⟩ := hprops
    obtain ⟨⟨hJ2, -⟩, -, ⟨hJx, hJy, hJz⟩, -, ⟨sx2, sy2, sz2⟩, ⟨axy, axz, ayz⟩, ⟨cxy, cyz, czx⟩⟩ :=
      sig_all X hXt hX2 hRx hRy hRz
    refine ⟨hJ2, sx2, sy2, sz2, axy, axz, ayz, cxy, cyz, czx, hJx, hJy, hJz, fun c s => ?_⟩
    exact ⟨sigma_comm_Vaxis X Rx hRx c s, sigma_comm_Vaxis X Ry hRy c s,
      sigma_comm_Vaxis X Rz hRz c s⟩
  · intro q1 q2
    exact ⟨bellState_JL q1 q2, bellState_JR q1 q2, corrC_bellState_obs q1 q2,
      chsh_light_band q1 q2⟩

end TowerInstance

end

end Physics.SpaceTime.BellOnTheLightBand
