import Mathlib
import Physics.SpaceTime.MirrorLinks

/-!
# The four links of a place are a quaternion

**Records:** CRY-608
**Shows:**
- The four forward links, in the order of `MirrorLinks.s` (link 0 = (+,+,+), 1 = (+,-,-), 2 = (-,+,-), 3 = (-,-,+)), carry amplitudes read as the quaternion `Ψ = ψ0 + ψ1 e_x + ψ2 e_y + ψ3 e_z`.
- `Lx Ly Lz`, `Rx Ry Rz`: left and right multiplication by the units as signed permutations (`L_sq`, `R_sq`, `Lx_Ly`, `Ly_Lz`, `Lz_Lx`, `Ry_Rx`, `Rz_Ry`, `Rx_Rz`: right multiplication reverses the order, `R_y R_x = R_z`; `L_R_comm`).
- The sign operators `Ex Ey Ez` (diagonal): `E_eq` (`E_a = -L_a R_a`, the adjoint action of the unit), `E_sq`, `E_comm`, `Ex_Ey` (Klein four-group), `Ex_Ey_Ez = 1`; `E_diag_eq_s` (`s j a = (1/2) E_a j j`, with `MirrorLinks.s`).
- Conjugation `C = diag(1,-1,-1,-1)`: `C_sq`, `C_L` (`C L_a C = -R_a`).
- The four-link scattering `S = (1/2) J - 1` of `MirrorLinks`: `S_eq` (`S = L_w R_w C`, i.e. `S Ψ = w Ψ̄ w`), `Pi0_eq` (`2 Π0 - 1 = C`), `S_conj` (`S L_w = L_w C`), `Lw_cube` (`L_w³ = -1`), `Lw_sixth`, `conj_w` (`Ψ ↦ w Ψ w̄` is the cyclic permutation of links 1, 2, 3 fixing link 0), `Rwb_Rw`.
**Does not show:**
- Any walk or dispersion; that the earlier formalisation's spin premise (the move by the left turn alone) follows (it does not, run 1651: the net's move is the adjoint action, the scattering swaps left and right); the eight-link scattering. The words quaternion, left, right, spin, hand, turn are readings.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.LinksAreAQuaternion

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℚ

/-- Left multiplication by `e_x`, `e_y`, `e_z` on `(ψ0,ψ1,ψ2,ψ3)`. -/
def Lx : M4 := !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0]
def Ly : M4 := !![0,0,-1,0; 0,0,0,1; 1,0,0,0; 0,-1,0,0]
def Lz : M4 := !![0,0,0,-1; 0,0,-1,0; 0,1,0,0; 1,0,0,0]
/-- Right multiplication. -/
def Rx : M4 := !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]
def Ry : M4 := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]
def Rz : M4 := !![0,0,0,-1; 0,0,1,0; 0,-1,0,0; 1,0,0,0]
def Ex : M4 := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
def Ey : M4 := !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]
def Ez : M4 := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
def C : M4 := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,-1]
def Pi0 : M4 := (1/4 : ℚ) • (1 + Ex + Ey + Ez)
def Lw : M4 := (1/2 : ℚ) • (1 + Lx + Ly + Lz)
def Rw : M4 := (1/2 : ℚ) • (1 + Rx + Ry + Rz)
/-- `R` of the conjugate `w̄ = (1 - e_x - e_y - e_z)/2`. -/
def Rwb : M4 := (1/2 : ℚ) • (1 - Rx - Ry - Rz)
/-- The cyclic permutation of links 1, 2, 3, fixing link 0. -/
def Pc : M4 := !![1,0,0,0; 0,0,0,1; 0,1,0,0; 0,0,1,0]
def S4 : M4 := Physics.SpaceTime.MirrorLinks.S.map id

macro "m4" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Lx, Ly, Lz, Rx, Ry, Rz, Ex, Ey, Ez, C, Pi0, Lw, Rw,
      Rwb, Pc, S4, Physics.SpaceTime.MirrorLinks.S, Physics.SpaceTime.MirrorLinks.J4] <;> norm_num))

/-! ### 1. Left and right multiplication -/

theorem L_sq : Lx * Lx = -1 ∧ Ly * Ly = -1 ∧ Lz * Lz = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> m4
theorem R_sq : Rx * Rx = -1 ∧ Ry * Ry = -1 ∧ Rz * Rz = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> m4
theorem Lx_Ly : Lx * Ly = Lz := by m4
theorem Ly_Lz : Ly * Lz = Lx := by m4
theorem Lz_Lx : Lz * Lx = Ly := by m4
/-- Right multiplication reverses the order: `R_y R_x = R_z`, `R_z R_y = R_x`, `R_x R_z = R_y`. -/
theorem Ry_Rx : Ry * Rx = Rz := by m4
theorem Rz_Ry : Rz * Ry = Rx := by m4
theorem Rx_Rz : Rx * Rz = Ry := by m4
theorem L_R_comm : (Lx * Rx = Rx * Lx ∧ Lx * Ry = Ry * Lx ∧ Lx * Rz = Rz * Lx) ∧
    (Ly * Rx = Rx * Ly ∧ Ly * Ry = Ry * Ly ∧ Ly * Rz = Rz * Ly) ∧
    (Lz * Rx = Rx * Lz ∧ Lz * Ry = Ry * Lz ∧ Lz * Rz = Rz * Lz) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> m4

/-! ### 2. The sign operators -/

theorem E_eq : Ex = -(Lx * Rx) ∧ Ey = -(Ly * Ry) ∧ Ez = -(Lz * Rz) := by
  refine ⟨?_, ?_, ?_⟩ <;> m4
theorem E_sq : Ex * Ex = 1 ∧ Ey * Ey = 1 ∧ Ez * Ez = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> m4
theorem E_comm : Ex * Ey = Ey * Ex ∧ Ey * Ez = Ez * Ey ∧ Ex * Ez = Ez * Ex := by
  refine ⟨?_, ?_, ?_⟩ <;> m4
theorem Ex_Ey : Ex * Ey = Ez := by m4
theorem Ex_Ey_Ez : Ex * Ey * Ez = 1 := by m4

/-! ### 3. The link's space vector is its three signs -/

theorem E_diag_eq_s (j : Fin 4) :
    Physics.SpaceTime.MirrorLinks.s j 0 = (1/2) * Ex j j ∧
    Physics.SpaceTime.MirrorLinks.s j 1 = (1/2) * Ey j j ∧
    Physics.SpaceTime.MirrorLinks.s j 2 = (1/2) * Ez j j := by
  fin_cases j <;> simp [Physics.SpaceTime.MirrorLinks.s, Ex, Ey, Ez] <;> norm_num

/-! ### 4. Conjugation -/

theorem C_sq : C * C = 1 := by m4
theorem C_L : C * Lx * C = -Rx ∧ C * Ly * C = -Ry ∧ C * Lz * C = -Rz := by
  refine ⟨?_, ?_, ?_⟩ <;> m4

/-! ### 5. The four-link scattering -/

theorem S_eq : S4 = Lw * Rw * C := by m4
theorem Pi0_eq : (2 : ℚ) • Pi0 - 1 = C := by m4
theorem S_conj : S4 * Lw = Lw * C := by m4
theorem Lw_cube : Lw * Lw * Lw = -1 := by m4
theorem Lw_sixth : Lw * Lw * Lw * (Lw * Lw * Lw) = 1 := by m4
theorem Rwb_Rw : Rwb * Rw = 1 := by m4
/-- Conjugation `Ψ ↦ w Ψ w̄` cycles the links 1, 2, 3 and fixes link 0. -/
theorem conj_w : Lw * Rwb = Pc := by m4

/-! ### 6. Non-commutation with the scattering -/

theorem S_not_comm_Lx : S4 * Lx ≠ Lx * S4 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four, S4, Lx, Physics.SpaceTime.MirrorLinks.S,
    Physics.SpaceTime.MirrorLinks.J4] at this
  norm_num at this

theorem S_not_comm_Ex : S4 * Ex ≠ Ex * S4 := by
  intro h
  have := congrFun (congrFun h 0) 2
  simp [Matrix.mul_apply, Fin.sum_univ_four, S4, Ex, Physics.SpaceTime.MirrorLinks.S,
    Physics.SpaceTime.MirrorLinks.J4] at this
  norm_num at this

theorem S_comm_cyc : S4 * Pc = Pc * S4 := by m4

/-- The scattering commutes with every permutation of the four links. -/
theorem S_comm_perm (σ : Equiv.Perm (Fin 4)) :
    S4 * (σ.permMatrix ℚ) = (σ.permMatrix ℚ) * S4 := by
  have hS : S4 = (1/2 : ℚ) • Matrix.of (fun _ _ : Fin 4 => (1:ℚ)) - 1 := rfl
  rw [hS, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  congr 2
  ext i j
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq']
  have : ({x | σ x = j} : Finset (Fin 4)) = {σ.symm j} := by
    ext x; simp [Equiv.eq_symm_apply]
  rw [this]; simp

/-! ### 7. The label of the tetrahedron: the product of the three signs -/

theorem signs_forward (j : Fin 4) :
    (2 * Physics.SpaceTime.MirrorLinks.s j 0) * (2 * Physics.SpaceTime.MirrorLinks.s j 1) *
      (2 * Physics.SpaceTime.MirrorLinks.s j 2) = 1 := by
  fin_cases j <;> simp [Physics.SpaceTime.MirrorLinks.s] <;> norm_num

theorem signs_backward (j : Fin 4) :
    (-(2 * Physics.SpaceTime.MirrorLinks.s j 0)) * (-(2 * Physics.SpaceTime.MirrorLinks.s j 1)) *
      (-(2 * Physics.SpaceTime.MirrorLinks.s j 2)) = -1 := by
  fin_cases j <;> simp [Physics.SpaceTime.MirrorLinks.s] <;> norm_num

theorem E_prod_backward : (-Ex) * (-Ey) * (-Ez) = -1 := by
  have h := Ex_Ey_Ez
  simp only [neg_mul_neg, Matrix.neg_mul, Matrix.mul_neg, h]

end Physics.Tick.LinksAreAQuaternion
