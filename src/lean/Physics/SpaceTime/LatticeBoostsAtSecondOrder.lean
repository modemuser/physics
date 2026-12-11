import Mathlib
import Physics.E8.Basic

/-!
# Lattice boosts at second order

**Records:** CRY-1125
**Shows:**
- `B3_B7_isometries`: `B_3ᵀ * G_4 * B_3 = G_4`, `B_7ᵀ * G_4 * B_7 = G_4`, `B_3 * B_3Inv = 1`, `B_7 * B_7Inv = 1`, `B_3.det = 1`, `B_7.det = 1`.
- `dual_form_eq_walk_cone`: `p ⬝ᵥ (G4inv3 *ᵥ p) = 3 * (qx^2 + qy^2 + qz^2) - 4 * ωL^2` for all `ωL qx qy qz : ℚ`, where `p = M_txᵀ *ᵥ ![-ωL, qx, qy, qz]` and `G4inv3 = 3 • 1 - J_4`.
- `boost_preserves_walk_cone`: for any `B, BInv : Matrix (Fin 4) (Fin 4) ℤ` with `Bᵀ * G_4 * B = G_4` and `B * BInv = 1`, `p ↦ (BInvQᵀ *ᵥ p)` preserves `p ⬝ᵥ (G4inv3Q *ᵥ p)`; instantiated for `B_3` and `B_7` (preserving `3 * (qx^2 + qy^2 + qz^2 - 4 * ω^2)`).
**Does not show:**
- The `4`-link form `G_4 = I_4 - J_4`, the `(T; x)` link-coordinate matrix `M_tx`, and the global clock ratio `ω_L^2 = 3 * ω^2` (`ω_L = √3 ω`).
- Transcribed `B_3`, `B_7`, and their integer inverses from `computation script`.
- Anything at fourth order (`O(|q|^4)` dispersion breaking).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LatticeBoostsAtSecondOrder

open Matrix

def G4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i = j then 0 else -1
def G4inv3 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i = j then 2 else -1
def B3 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![8, 10, 2, 17],
    ![-1, 0, 0, -1],
    ![12, 15, 2, 23],
    ![-4, -6, -1, -9]]
def B3Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![3, 7, 2, 10],
    ![1, 4, 1, 4],
    ![9, 20, 4, 25],
    ![-3, -8, -2, -10]]
def B7 : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![0, 1, 0, 0],
    ![1, 9, 6, 12],
    ![0, 3, 3, 4],
    ![0, -3, -2, -3]]
def B7Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![9, 1, 6, 12],
    ![1, 0, 0, 0],
    ![3, 0, 3, 4],
    ![-3, 0, -2, -3]]

theorem B3_B7_isometries :
    B3ᵀ * G4 * B3 = G4 ∧ B3 * B3Inv = 1 ∧ B3Inv * B3 = 1 ∧ B3.det = 1 ∧
    B7ᵀ * G4 * B7 = G4 ∧ B7 * B7Inv = 1 ∧ B7Inv * B7 = 1 ∧ B7.det = 1 := by
  decide +kernel

def twoMtx : Matrix (Fin 4) (Fin 4) ℚ :=
  ![![2, 2, 2, 2], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
def Mtx : Matrix (Fin 4) (Fin 4) ℚ := (1 / 2 : ℚ) • twoMtx
def G4Q : Matrix (Fin 4) (Fin 4) ℚ := G4.map (Int.castRingHom ℚ)
def G4inv3Q : Matrix (Fin 4) (Fin 4) ℚ := G4inv3.map (Int.castRingHom ℚ)

private lemma G4_mul_G4inv3 : G4Q * G4inv3Q = (3 : ℚ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [G4Q, G4, G4inv3Q, G4inv3, Matrix.mul_apply, Fin.sum_univ_four]

def covecP (ωL qx qy qz : ℚ) : Fin 4 → ℚ := Mtxᵀ *ᵥ ![-ωL, qx, qy, qz]

private lemma Mtx_entry (i j : Fin 4) : Mtx i j = (1 / 2 : ℚ) * twoMtx i j := rfl

private lemma covecP_eq (ωL qx qy qz : ℚ) :
    covecP ωL qx qy qz =
      ![-ωL + (qx + qy + qz) / 2, -ωL + (qx - qy - qz) / 2,
        -ωL + (-qx + qy - qz) / 2, -ωL + (-qx - qy + qz) / 2] := by
  ext i
  fin_cases i <;>
  · simp only [covecP, mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply, Mtx_entry,
      twoMtx, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring

theorem dual_form_eq_walk_cone (ωL qx qy qz : ℚ) :
    covecP ωL qx qy qz ⬝ᵥ (G4inv3Q *ᵥ covecP ωL qx qy qz) =
      3 * (qx ^ 2 + qy ^ 2 + qz ^ 2) - 4 * ωL ^ 2 := by
  rw [covecP_eq]
  simp only [G4inv3Q, G4inv3, dotProduct, mulVec, Fin.sum_univ_four, Matrix.map_apply,
    Int.coe_castRingHom, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num
  ring

private lemma isom_preserves_dual_form (B BInv : Matrix (Fin 4) (Fin 4) ℤ)
    (hiso : Bᵀ * G4 * B = G4) (hinv : B * BInv = 1) (hinvL : BInv * B = 1) (p : Fin 4 → ℚ) :
    let BQ : Matrix (Fin 4) (Fin 4) ℚ := B.map (Int.castRingHom ℚ)
    let BInvQ : Matrix (Fin 4) (Fin 4) ℚ := BInv.map (Int.castRingHom ℚ)
    (BInvQᵀ *ᵥ p) ⬝ᵥ (G4inv3Q *ᵥ (BInvQᵀ *ᵥ p)) = p ⬝ᵥ (G4inv3Q *ᵥ p) := by
  intro BQ BInvQ
  have h1 : BQᵀ * G4Q * BQ = G4Q := by
    ext i j
    have h := congrFun (congrFun hiso i) j
    simp only [BQ, G4Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom] at h ⊢
    exact_mod_cast h
  have hinvQ : BQ * BInvQ = 1 := by
    ext i j
    have h := congrFun (congrFun hinv i) j
    simp only [BQ, BInvQ, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply] at h ⊢
    exact_mod_cast h
  have h2T : BInvQᵀ * BQᵀ = 1 := by
    have := congrArg Matrix.transpose hinvQ
    simpa [Matrix.transpose_mul] using this
  have hinvLQ : BInvQ * BQ = 1 := by
    ext i j
    have h := congrFun (congrFun hinvL i) j
    simp only [BQ, BInvQ, Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply] at h ⊢
    exact_mod_cast h
  have hinvLQT : BQᵀ * BInvQᵀ = 1 := by
    have := congrArg Matrix.transpose hinvLQ
    simpa [Matrix.transpose_mul] using this
  have h3 : BInvQ * G4inv3Q * BInvQᵀ = G4inv3Q := by
    have hG4 : G4Q * (BQ * G4inv3Q * BQᵀ) = (3 : ℚ) • 1 := by
      calc G4Q * (BQ * G4inv3Q * BQᵀ)
          = (BInvQᵀ * BQᵀ) * G4Q * (BQ * G4inv3Q * BQᵀ) := by rw [h2T, one_mul]
        _ = BInvQᵀ * (BQᵀ * G4Q * BQ) * G4inv3Q * BQᵀ := by simp only [Matrix.mul_assoc]
        _ = BInvQᵀ * G4Q * G4inv3Q * BQᵀ := by rw [h1]
        _ = BInvQᵀ * (G4Q * G4inv3Q) * BQᵀ := by simp only [Matrix.mul_assoc]
        _ = BInvQᵀ * ((3 : ℚ) • 1) * BQᵀ := by rw [G4_mul_G4inv3]
        _ = (3 : ℚ) • (BInvQᵀ * BQᵀ) := by simp
        _ = (3 : ℚ) • 1 := by rw [h2T]
    have hG4L : G4inv3Q * G4Q = (3 : ℚ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [G4Q, G4, G4inv3Q, G4inv3, Matrix.mul_apply, Fin.sum_univ_four]
    have h_step : (3 : ℚ) • (BQ * G4inv3Q * BQᵀ) = (3 : ℚ) • G4inv3Q := by
      calc (3 : ℚ) • (BQ * G4inv3Q * BQᵀ)
          = ((3 : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ)) * (BQ * G4inv3Q * BQᵀ) := by simp
        _ = (G4inv3Q * G4Q) * (BQ * G4inv3Q * BQᵀ) := by rw [hG4L]
        _ = G4inv3Q * (G4Q * (BQ * G4inv3Q * BQᵀ)) := by simp only [Matrix.mul_assoc]
        _ = G4inv3Q * ((3 : ℚ) • 1) := by rw [hG4]
        _ = (3 : ℚ) • G4inv3Q := by simp
    have h_eq : BQ * G4inv3Q * BQᵀ = G4inv3Q := by
      ext i j
      have := congrFun (congrFun h_step i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      linarith
    calc BInvQ * G4inv3Q * BInvQᵀ
        = BInvQ * (BQ * G4inv3Q * BQᵀ) * BInvQᵀ := by rw [h_eq]
      _ = (BInvQ * BQ) * G4inv3Q * (BQᵀ * BInvQᵀ) := by simp only [Matrix.mul_assoc]
      _ = G4inv3Q := by rw [hinvLQ, hinvLQT, one_mul, mul_one]
  calc (BInvQᵀ *ᵥ p) ⬝ᵥ (G4inv3Q *ᵥ (BInvQᵀ *ᵥ p))
      = (p ᵥ* BInvQ) ⬝ᵥ (G4inv3Q *ᵥ (BInvQᵀ *ᵥ p)) := by rw [Matrix.mulVec_transpose]
    _ = p ⬝ᵥ (BInvQ *ᵥ (G4inv3Q *ᵥ (BInvQᵀ *ᵥ p))) := by rw [← Matrix.dotProduct_mulVec]
    _ = p ⬝ᵥ ((BInvQ * G4inv3Q * BInvQᵀ) *ᵥ p) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = p ⬝ᵥ (G4inv3Q *ᵥ p) := by rw [h3]

theorem boost_preserves_walk_cone (ω ωL qx qy qz : ℚ) (hclock : ωL ^ 2 = 3 * ω ^ 2) :
    let p := covecP ωL qx qy qz
    let B3InvQ : Matrix (Fin 4) (Fin 4) ℚ := B3Inv.map (Int.castRingHom ℚ)
    let B7InvQ : Matrix (Fin 4) (Fin 4) ℚ := B7Inv.map (Int.castRingHom ℚ)
    ((B3InvQᵀ *ᵥ p) ⬝ᵥ (G4inv3Q *ᵥ (B3InvQᵀ *ᵥ p))) = 3 * (qx ^ 2 + qy ^ 2 + qz ^ 2 - 4 * ω ^ 2) ∧
    ((B7InvQᵀ *ᵥ p) ⬝ᵥ (G4inv3Q *ᵥ (B7InvQᵀ *ᵥ p))) = 3 * (qx ^ 2 + qy ^ 2 + qz ^ 2 - 4 * ω ^ 2) := by
  intro p B3InvQ B7InvQ
  have hcone : (p ⬝ᵥ (G4inv3Q *ᵥ p)) = 3 * (qx ^ 2 + qy ^ 2 + qz ^ 2 - 4 * ω ^ 2) := by
    rw [dual_form_eq_walk_cone, hclock]; ring
  refine ⟨?_, ?_⟩
  · rw [isom_preserves_dual_form B3 B3Inv B3_B7_isometries.1 B3_B7_isometries.2.1 B3_B7_isometries.2.2.1 p, hcone]
  · rw [isom_preserves_dual_form B7 B7Inv B3_B7_isometries.2.2.2.2.1 B3_B7_isometries.2.2.2.2.2.1 B3_B7_isometries.2.2.2.2.2.2.1 p, hcone]

#print axioms B3_B7_isometries
#print axioms dual_form_eq_walk_cone
#print axioms boost_preserves_walk_cone

end Physics.SpaceTime.LatticeBoostsAtSecondOrder
