import Mathlib
import Physics.SpaceTime.ThirdsOnLinks

/-!
# The exchange of two alike walkers: what the model's half-turns do and do not fix

**Records:** CRY-772
**Shows:**
- **Shown (exact algebra on `Fin 4 × Fin 4 → ℂ`, the two-walker space of two copies of the model's four numbers; no `sorry`, no axiom).** Let `L_a = ThirdsOnLinks.Lx, Ly, Lz` and let the spinor half-turn of one walker be `R_a = -L_a` (the hop `F_a(π/2) = -L_a`, `CombinedTick`).
- `E_sq`: `E_a (E_a ψ) = ψ` (the sign `(-1)(-1)` of the two `2π` turns cancels).
- `E_comm`: the three exchanges commute.
- `E_prod`: `E_x (E_y (E_z ψ)) = swapV ψ`. (Because `L_x L_y = L_z`, `L_a² = -1`.)
- `swap_parity_of_fixed`: if `E_a ψ = s ψ` for all three axes, then `swapV ψ = s³ ψ`; hence `E_a ψ = ψ` for all `a` gives `swapV ψ = ψ` (symmetric), and `E_a ψ = -ψ` for all `a` gives `swapV ψ = -ψ` (antisymmetric).
**Does not show:**
- The exchange built from the walk's half-turns does NOT single out antisymmetry: the joint `+1` space is symmetric (dimension 1, computed in `sims/run1760`) and the joint `-1` space is antisymmetric (dimension 3).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ExchangeSignOfTwoWalkers

open Matrix Kronecker Physics.SpaceTime Physics.Tick

noncomputable section

abbrev W2 := Fin 4 × Fin 4 → ℂ

def kr (A : ThirdsOnLinks.C4) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := A ⊗ₖ A

def swapV (ψ : W2) : W2 := fun p => ψ p.swap

/-- exchange about an axis whose half-turn is `R` -/
def E (R : ThirdsOnLinks.C4) (ψ : W2) : W2 := swapV (kr R *ᵥ ψ)

theorem swapV_swapV (ψ : W2) : swapV (swapV ψ) = ψ := by
  funext p; simp [swapV]

theorem swapV_mulVec (A : ThirdsOnLinks.C4) (ψ : W2) :
    swapV (kr A *ᵥ ψ) = kr A *ᵥ swapV ψ := by
  funext p
  simp only [swapV, kr, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Prod.fst_swap,
    Prod.snd_swap]
  rw [← (Equiv.prodComm (Fin 4) (Fin 4)).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap]
  ring

theorem kr_mul (A B : ThirdsOnLinks.C4) : kr (A * B) = kr A * kr B := by
  unfold kr; exact Matrix.mul_kronecker_mul A B A B

theorem kr_neg (A : ThirdsOnLinks.C4) : kr (-A) = kr A := by
  unfold kr; ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]

theorem kr_one : kr (1 : ThirdsOnLinks.C4) = 1 := by
  unfold kr; exact Matrix.one_kronecker_one

/-! ### The quaternion rules, directly on the matrices -/

theorem L_sq :
    ThirdsOnLinks.Lx * ThirdsOnLinks.Lx = -1 ∧ ThirdsOnLinks.Ly * ThirdsOnLinks.Ly = -1 ∧
    ThirdsOnLinks.Lz * ThirdsOnLinks.Lz = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz, Matrix.mul_apply, Fin.sum_univ_four])

theorem L_prod :
    ThirdsOnLinks.Lx * ThirdsOnLinks.Ly = ThirdsOnLinks.Lz ∧
    ThirdsOnLinks.Ly * ThirdsOnLinks.Lz = ThirdsOnLinks.Lx ∧
    ThirdsOnLinks.Lz * ThirdsOnLinks.Lx = ThirdsOnLinks.Ly := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz, Matrix.mul_apply, Fin.sum_univ_four])

theorem L_rev :
    ThirdsOnLinks.Ly * ThirdsOnLinks.Lx = -ThirdsOnLinks.Lz ∧
    ThirdsOnLinks.Lz * ThirdsOnLinks.Ly = -ThirdsOnLinks.Lx ∧
    ThirdsOnLinks.Lx * ThirdsOnLinks.Lz = -ThirdsOnLinks.Ly := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz, Matrix.mul_apply, Fin.sum_univ_four])

/-- `kr L_a * kr L_a = 1`. -/
theorem kr_sq :
    kr ThirdsOnLinks.Lx * kr ThirdsOnLinks.Lx = 1 ∧ kr ThirdsOnLinks.Ly * kr ThirdsOnLinks.Ly = 1 ∧
    kr ThirdsOnLinks.Lz * kr ThirdsOnLinks.Lz = 1 := by
  obtain ⟨h1, h2, h3⟩ := L_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [← kr_mul, h1, kr_neg, kr_one]
  · rw [← kr_mul, h2, kr_neg, kr_one]
  · rw [← kr_mul, h3, kr_neg, kr_one]

/-- `kr L_x * kr L_y = kr L_z` and its cyclic and reversed forms. -/
theorem kr_prod :
    kr ThirdsOnLinks.Lx * kr ThirdsOnLinks.Ly = kr ThirdsOnLinks.Lz ∧
    kr ThirdsOnLinks.Ly * kr ThirdsOnLinks.Lz = kr ThirdsOnLinks.Lx ∧
    kr ThirdsOnLinks.Lz * kr ThirdsOnLinks.Lx = kr ThirdsOnLinks.Ly ∧
    kr ThirdsOnLinks.Ly * kr ThirdsOnLinks.Lx = kr ThirdsOnLinks.Lz ∧
    kr ThirdsOnLinks.Lz * kr ThirdsOnLinks.Ly = kr ThirdsOnLinks.Lx ∧
    kr ThirdsOnLinks.Lx * kr ThirdsOnLinks.Lz = kr ThirdsOnLinks.Ly := by
  obtain ⟨h1, h2, h3⟩ := L_prod
  obtain ⟨g1, g2, g3⟩ := L_rev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← kr_mul, h1]
  · rw [← kr_mul, h2]
  · rw [← kr_mul, h3]
  · rw [← kr_mul, g1, kr_neg]
  · rw [← kr_mul, g2, kr_neg]
  · rw [← kr_mul, g3, kr_neg]

/-! ### The exchanges -/

/-- The exchange about each axis (half-turn `-L_a` of each walker, then swap). -/
def Ex (ψ : W2) : W2 := E (-ThirdsOnLinks.Lx) ψ
def Ey (ψ : W2) : W2 := E (-ThirdsOnLinks.Ly) ψ
def Ez (ψ : W2) : W2 := E (-ThirdsOnLinks.Lz) ψ

theorem Ex_eq (ψ : W2) : Ex ψ = swapV (kr ThirdsOnLinks.Lx *ᵥ ψ) := by
  simp [Ex, E, kr_neg]
theorem Ey_eq (ψ : W2) : Ey ψ = swapV (kr ThirdsOnLinks.Ly *ᵥ ψ) := by
  simp [Ey, E, kr_neg]
theorem Ez_eq (ψ : W2) : Ez ψ = swapV (kr ThirdsOnLinks.Lz *ᵥ ψ) := by
  simp [Ez, E, kr_neg]

/-- Generic: `swapV (A *ᵥ swapV (B *ᵥ ψ)) = A *ᵥ B *ᵥ ψ`. -/
theorem sw_A_sw_B (A B : ThirdsOnLinks.C4) (ψ : W2) :
    swapV (kr A *ᵥ swapV (kr B *ᵥ ψ)) = kr A *ᵥ (kr B *ᵥ ψ) := by
  rw [← swapV_mulVec, swapV_swapV]

theorem E_sq :
    (∀ ψ, Ex (Ex ψ) = ψ) ∧ (∀ ψ, Ey (Ey ψ) = ψ) ∧ (∀ ψ, Ez (Ez ψ) = ψ) := by
  obtain ⟨h1, h2, h3⟩ := kr_sq
  refine ⟨fun ψ => ?_, fun ψ => ?_, fun ψ => ?_⟩
  · rw [Ex_eq, Ex_eq, sw_A_sw_B, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  · rw [Ey_eq, Ey_eq, sw_A_sw_B, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  · rw [Ez_eq, Ez_eq, sw_A_sw_B, Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]

theorem E_comm :
    (∀ ψ, Ex (Ey ψ) = Ey (Ex ψ)) ∧ (∀ ψ, Ey (Ez ψ) = Ez (Ey ψ)) ∧
    (∀ ψ, Ex (Ez ψ) = Ez (Ex ψ)) := by
  obtain ⟨h1, h2, h3, g1, g2, g3⟩ := kr_prod
  refine ⟨fun ψ => ?_, fun ψ => ?_, fun ψ => ?_⟩
  · rw [Ex_eq, Ey_eq, Ey_eq, Ex_eq, sw_A_sw_B, sw_A_sw_B, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h1, g1]
  · rw [Ey_eq, Ez_eq, Ez_eq, Ey_eq, sw_A_sw_B, sw_A_sw_B, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h2, g2]
  · rw [Ex_eq, Ez_eq, Ez_eq, Ex_eq, sw_A_sw_B, sw_A_sw_B, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, g3, h3]

/-- The three exchanges composed give the bare swap. -/
theorem E_prod (ψ : W2) : Ex (Ey (Ez ψ)) = swapV ψ := by
  obtain ⟨-, h2, -, -, -, -⟩ := kr_prod
  obtain ⟨h1, -, -⟩ := kr_sq
  rw [Ez_eq, Ey_eq, sw_A_sw_B, Matrix.mulVec_mulVec, h2, Ex_eq, Matrix.mulVec_mulVec, h1,
    Matrix.one_mulVec]

theorem E_smul (R : ThirdsOnLinks.C4) (s : ℂ) (ψ : W2) : E R (s • ψ) = s • E R ψ := by
  funext p
  simp [E, swapV, Matrix.mulVec_smul]

/-- A state with the same exchange sign `s` about every axis has swap sign `s^3`. -/
theorem swap_parity_of_fixed (s : ℂ) (ψ : W2) (hx : Ex ψ = s • ψ) (hy : Ey ψ = s • ψ)
    (hz : Ez ψ = s • ψ) : swapV ψ = (s * (s * s)) • ψ := by
  rw [← E_prod, hz]
  change Ex (Ey (s • ψ)) = _
  have h1 : Ey (s • ψ) = s • Ey ψ := E_smul _ _ _
  rw [h1, hy]
  have h2 : Ex (s • s • ψ) = s • Ex (s • ψ) := E_smul _ _ _
  have h3 : Ex (s • ψ) = s • Ex ψ := E_smul _ _ _
  rw [h2, h3, hx]
  simp [smul_smul]

theorem symmetric_of_fixed_plus (ψ : W2) (hx : Ex ψ = ψ) (hy : Ey ψ = ψ) (hz : Ez ψ = ψ) :
    swapV ψ = ψ := by
  have := swap_parity_of_fixed 1 ψ (by simpa using hx) (by simpa using hy) (by simpa using hz)
  simpa using this

theorem antisymmetric_of_fixed_minus (ψ : W2) (hx : Ex ψ = -ψ) (hy : Ey ψ = -ψ)
    (hz : Ez ψ = -ψ) : swapV ψ = -ψ := by
  have := swap_parity_of_fixed (-1) ψ (by simpa using hx) (by simpa using hy)
    (by simpa using hz)
  simpa using this

/-! ### Both signs occur on the tower's four numbers -/

def psiPlus : W2 := fun p => if p.1 = p.2 then 1 else 0
def psiMinus : W2 := fun p => ThirdsOnLinks.Rx p.1 p.2

theorem psiPlus_fixed : Ex psiPlus = psiPlus ∧ Ey psiPlus = psiPlus ∧ Ez psiPlus = psiPlus := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (funext ⟨i, j⟩
   fin_cases i <;> fin_cases j <;>
   simp [Ex_eq, Ey_eq, Ez_eq, swapV, psiPlus, kr, Matrix.mulVec, dotProduct,
     Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
     ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz])

theorem psiMinus_fixed :
    Ex psiMinus = -psiMinus ∧ Ey psiMinus = -psiMinus ∧ Ez psiMinus = -psiMinus := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (funext ⟨i, j⟩
   fin_cases i <;> fin_cases j <;>
   simp [Ex_eq, Ey_eq, Ez_eq, swapV, psiMinus, kr, Matrix.mulVec, dotProduct,
     Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
     ThirdsOnLinks.Lx, ThirdsOnLinks.Ly, ThirdsOnLinks.Lz, ThirdsOnLinks.Rx])

theorem psiPlus_ne : psiPlus ≠ 0 := by
  intro h
  have := congrFun h (0, 0)
  simp [psiPlus] at this

theorem psiMinus_ne : psiMinus ≠ 0 := by
  intro h
  have := congrFun h (1, 0)
  simp [psiMinus, ThirdsOnLinks.Rx] at this

/-- Summary: the exchange built from the walk's half-turns does not single out antisymmetry. -/
theorem exchange_sign_not_forced :
    (∃ ψ : W2, ψ ≠ 0 ∧ Ex ψ = ψ ∧ Ey ψ = ψ ∧ Ez ψ = ψ ∧ swapV ψ = ψ) ∧
    (∃ ψ : W2, ψ ≠ 0 ∧ Ex ψ = -ψ ∧ Ey ψ = -ψ ∧ Ez ψ = -ψ ∧ swapV ψ = -ψ) := by
  obtain ⟨a, b, c⟩ := psiPlus_fixed
  obtain ⟨d, e, f⟩ := psiMinus_fixed
  exact ⟨⟨psiPlus, psiPlus_ne, a, b, c, symmetric_of_fixed_plus _ a b c⟩,
    ⟨psiMinus, psiMinus_ne, d, e, f, antisymmetric_of_fixed_minus _ d e f⟩⟩

end

end Physics.SpaceTime.ExchangeSignOfTwoWalkers
