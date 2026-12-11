import Mathlib
import Physics.Tick.LinksAreAQuaternion

/-!
# Three identical thirds on the four links: the left turn carried to the net's own sign move

**Records:** CRY-064, CRY-614
**Shows:**
- With `L_a`, `R_a`, `E_a`, and the cyclic link permutation `Pc` (conjugation by `w`) of `LinksAreAQuaternion`:
- `M_a = i L_a`, `S_a = i R_a` are involutions (`M_sq`, `S_sq`), commute (`M_S_comm`), and `E_a = M_a S_a` (`E_eq_MS`).
- The controlled node `W_a = (1 + M_b)/2 + (1 - M_b) S_a/2`, `b = a + 2` cyclically (`W_x` uses `M_z`, `W_y` uses `M_x`, `W_z` uses `M_y`), is unitary (`W_unitary`, `W_herm`: `W_a^† = W_a`, `W_formula`), and carries the net's sign move to the left turn: `W_a E_a W_a^† = M_a` (`W_E_Wd`).
- `Pc` has order 3 (`Pc_cube`), `P M_a P^-1 = M_{a+1}`, `P E_a P^-1 = E_{a+1}` (`P_conj_M`, `P_conj_E`), and `W_{a+1} = P W_a P^-1` (`W_cyclic`).
- `Q = W_x^† P^-1 W_x` has all 16 entries in `{±1, ±i}/2` (`Q_def`), is unitary (`Q_unitary`), `Q^3 = 1` (`Q_cube`) and has trace `1 = 1 + 1 + ω + ω²` (`Q_trace`).
**Does not show:**
- No spectrum, no dispersion, no packets. That the net's move along an axis is replaced by the left turn is PUT IN (the net's own move is `c + i s E_a`; here it is only carried to the left turn by `W_a`). The reversal law is the form put in for the backward block.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ThirdsOnLinks

open Matrix Complex

noncomputable section

abbrev C4 := Matrix (Fin 4) (Fin 4) ℂ

def Lx : C4 := !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0]
def Ly : C4 := !![0,0,-1,0; 0,0,0,1; 1,0,0,0; 0,-1,0,0]
def Lz : C4 := !![0,0,0,-1; 0,0,-1,0; 0,1,0,0; 1,0,0,0]
def Rx : C4 := !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0]
def Ry : C4 := !![0,0,-1,0; 0,0,0,-1; 1,0,0,0; 0,1,0,0]
def Rz : C4 := !![0,0,0,-1; 0,0,1,0; 0,-1,0,0; 1,0,0,0]
def Ex : C4 := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
def Ey : C4 := !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]
def Ez : C4 := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
/-- The cyclic permutation of links 1, 2, 3 (conjugation by `w`) and its inverse. -/
def Pc : C4 := !![1,0,0,0; 0,0,0,1; 0,1,0,0; 0,0,1,0]
def Pi : C4 := !![1,0,0,0; 0,0,1,0; 0,0,0,1; 0,1,0,0]

/-- `M_a = i L_a`, `S_a = i R_a`, written out. -/
def Mx : C4 := !![0,-I,0,0; I,0,0,0; 0,0,0,-I; 0,0,I,0]
def My : C4 := !![0,0,-I,0; 0,0,0,I; I,0,0,0; 0,-I,0,0]
def Mz : C4 := !![0,0,0,-I; 0,0,-I,0; 0,I,0,0; I,0,0,0]
def Sx : C4 := !![0,-I,0,0; I,0,0,0; 0,0,0,I; 0,0,-I,0]
def Sy : C4 := !![0,0,-I,0; 0,0,0,-I; I,0,0,0; 0,I,0,0]
def Sz : C4 := !![0,0,0,-I; 0,0,I,0; 0,-I,0,0; I,0,0,0]

/-- Controlled gates `W_a = (1 + M_b)/2 + (1 - M_b) S_a / 2`, `b = a + 2`, written out
(`Wx_formula`). They are Hermitian, so `W_a^† = W_a` (`W_herm`). -/
def Wx : C4 := (1/2 : ℂ) • !![1, -I, 1, -I; I, 1, -I, -1; 1, I, 1, I; I, -1, -I, 1]
def Wy : C4 := (1/2 : ℂ) • !![1, -I, -I, 1; I, 1, -1, -I; I, -1, 1, -I; 1, I, I, 1]
def Wz : C4 := (1/2 : ℂ) • !![1, 1, -I, -I; 1, 1, I, I; I, -I, 1, -1; I, -I, -1, 1]

/-- The turn `Q = W_x^† P^-1 W_x` and its inverse `W_x^† P W_x`, written out (`Q_def`). -/
def Q : C4 := (1/2 : ℂ) • !![1, -I, -I, 1; 1, I, I, 1; I, -1, 1, -I; I, 1, -1, -I]
def Qi : C4 := (1/2 : ℂ) • !![1, 1, -I, -I; I, -I, -1, 1; I, -I, 1, -1; 1, 1, I, I]

macro "c4" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Lx, Ly, Lz, Rx, Ry, Rz, Ex, Ey, Ez, Pc, Pi,
      Mx, My, Mz, Sx, Sy, Sz, Wx, Wy, Wz, Q, Qi, Complex.ext_iff] <;> norm_num))

/-! ### 1. Involutions and the gates -/

theorem M_eq : Mx = I • Lx ∧ My = I • Ly ∧ Mz = I • Lz ∧ Sx = I • Rx ∧ Sy = I • Ry ∧
    Sz = I • Rz := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> c4
theorem M_sq : Mx * Mx = 1 ∧ My * My = 1 ∧ Mz * Mz = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> c4
theorem S_sq : Sx * Sx = 1 ∧ Sy * Sy = 1 ∧ Sz * Sz = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> c4
theorem M_S_comm : (Mx * Sx = Sx * Mx ∧ Mx * Sy = Sy * Mx ∧ Mx * Sz = Sz * Mx) ∧
    (My * Sx = Sx * My ∧ My * Sy = Sy * My ∧ My * Sz = Sz * My) ∧
    (Mz * Sx = Sx * Mz ∧ Mz * Sy = Sy * Mz ∧ Mz * Sz = Sz * Mz) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> c4
theorem E_eq_MS : Ex = Mx * Sx ∧ Ey = My * Sy ∧ Ez = Mz * Sz := by
  refine ⟨?_, ?_, ?_⟩ <;> c4

/-- The gates are the controlled gates `(1 + M_b)/2 + (1 - M_b) S_a/2`, `b = a + 2`. -/
theorem W_formula :
    Wx = (1/2 : ℂ) • ((1 + Mz) + (1 - Mz) * Sx) ∧
    Wy = (1/2 : ℂ) • ((1 + Mx) + (1 - Mx) * Sy) ∧
    Wz = (1/2 : ℂ) • ((1 + My) + (1 - My) * Sz) := by
  refine ⟨?_, ?_, ?_⟩ <;> c4

theorem W_herm : Wxᴴ = Wx ∧ Wyᴴ = Wy ∧ Wzᴴ = Wz := by
  refine ⟨?_, ?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Wx, Wy, Wz, Matrix.conjTranspose_apply])
/-- Unitary (`W^† = W`, `W W = 1`). -/
theorem W_unitary : Wx * Wx = 1 ∧ Wy * Wy = 1 ∧ Wz * Wz = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> c4

/-- `W_a E_a W_a^† = M_a`: the net's link-diagonal sign is carried to the left turn. -/
theorem W_E_Wd : Wx * Ex * Wxᴴ = Mx ∧ Wy * Ey * Wyᴴ = My ∧ Wz * Ez * Wzᴴ = Mz := by
  rw [W_herm.1, W_herm.2.1, W_herm.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> c4

/-! ### 2. The cyclic permutation -/

theorem Pc_Pi : Pc * Pi = 1 ∧ Pi * Pc = 1 := by refine ⟨?_, ?_⟩ <;> c4
theorem Pc_cube : Pc * Pc * Pc = 1 := by c4
theorem P_conj_M : Pc * Mx * Pi = My ∧ Pc * My * Pi = Mz ∧ Pc * Mz * Pi = Mx := by
  refine ⟨?_, ?_, ?_⟩ <;> c4
theorem P_conj_S : Pc * Sx * Pi = Sy ∧ Pc * Sy * Pi = Sz ∧ Pc * Sz * Pi = Sx := by
  refine ⟨?_, ?_, ?_⟩ <;> c4
theorem P_conj_E : Pc * Ex * Pi = Ey ∧ Pc * Ey * Pi = Ez ∧ Pc * Ez * Pi = Ex := by
  refine ⟨?_, ?_, ?_⟩ <;> c4
theorem W_cyclic : Wy = Pc * Wx * Pi ∧ Wz = Pc * Wy * Pi ∧ Wx = Pc * Wz * Pi := by
  refine ⟨?_, ?_, ?_⟩ <;> c4

/-! ### 3. The turn `Q` -/

/-- `Q = W_x^† P^-1 W_x`, `Q^-1 = W_x^† P W_x`; entries of `2 Q` are `±1, ±i`, all sixteen non-zero. -/
theorem Q_def : Q = Wxᴴ * Pi * Wx ∧ Qi = Wxᴴ * Pc * Wx := by
  rw [W_herm.1]
  refine ⟨?_, ?_⟩ <;> c4
theorem Q_unitary : Q * Qᴴ = 1 ∧ Qᴴ * Q = 1 := by
  refine ⟨?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Q,
      Complex.ext_iff] <;> norm_num)
theorem Q_Qi : Q * Qi = 1 ∧ Qi * Q = 1 := by refine ⟨?_, ?_⟩ <;> c4
theorem Q_cube : Q * Q * Q = 1 := by c4
/-- The trace is `1 + 1 + ω + ω² = 1`. -/
theorem Q_trace : Matrix.trace Q = 1 := by
  simp [Matrix.trace, Fin.sum_univ_four, Q, Complex.ext_iff]
  norm_num

/-! ### 4. Three identical thirds -/

/-- The left turn `c - s L_a` and the net's move `c + i s E_a`. -/
def Fx (c s : ℂ) : C4 := c • 1 - s • Lx
def Fy (c s : ℂ) : C4 := c • 1 - s • Ly
def Fz (c s : ℂ) : C4 := c • 1 - s • Lz
def Dx (c s : ℂ) : C4 := c • 1 + (Complex.I * s) • Ex
def Dy (c s : ℂ) : C4 := c • 1 + (Complex.I * s) • Ey
def Dz (c s : ℂ) : C4 := c • 1 + (Complex.I * s) • Ez

theorem conj_comb (W V E : C4) (c t : ℂ) (h : W * V = 1) :
    W * (c • 1 + t • E) * V = c • 1 + t • (W * E * V) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h]

theorem I_mul_I_aux (s : ℂ) : Complex.I * s * Complex.I = -s := by
  linear_combination s * Complex.I_mul_I

/-- Per axis: `c - s L_a = W_a (c + i s E_a) W_a^†`. -/
theorem F_eq_WDWd (c s : ℂ) :
    Fx c s = Wx * Dx c s * Wxᴴ ∧ Fy c s = Wy * Dy c s * Wyᴴ ∧ Fz c s = Wz * Dz c s * Wzᴴ := by
  have h := W_E_Wd
  rw [W_herm.1, W_herm.2.1, W_herm.2.2] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Dx, conj_comb _ _ _ _ _ W_unitary.1, h.1, M_eq.1, smul_smul, I_mul_I_aux, Fx, neg_smul,
      sub_eq_add_neg]
  · rw [Dy, conj_comb _ _ _ _ _ W_unitary.2.1, h.2.1, M_eq.2.1, smul_smul, I_mul_I_aux, Fy,
      neg_smul, sub_eq_add_neg]
  · rw [Dz, conj_comb _ _ _ _ _ W_unitary.2.2, h.2.2, M_eq.2.2.1, smul_smul, I_mul_I_aux, Fz,
      neg_smul, sub_eq_add_neg]

theorem D_cyclic (c s : ℂ) : Dy c s = Pc * Dx c s * Pi ∧ Dz c s = Pc * Dy c s * Pi := by
  refine ⟨?_, ?_⟩
  · rw [Dx, conj_comb _ _ _ _ _ Pc_Pi.1, P_conj_E.1]; rfl
  · rw [Dy, conj_comb _ _ _ _ _ Pc_Pi.1, P_conj_E.2.1]; rfl

/-- The group algebra behind the identity. -/
theorem chain_alg {G : Type*} [Monoid G] (P Pi W Wd D1 D2 D3 : G)
    (hP : ∀ X, P * (Pi * X) = X) (hPi : ∀ X, Pi * (P * X) = X)
    (hW : ∀ X, W * (Wd * X) = X) :
    (P * P * W * (Pi * Pi)) * (P * P * D3 * (Pi * Pi)) * (P * P * Wd * (Pi * Pi)) *
      ((P * W * Pi) * (P * D2 * Pi) * (P * Wd * Pi)) * (W * D1 * Wd) =
    (P * P * W * (Pi * Pi)) * (P * P) * ((Wd * P * W) *
      (((Wd * Pi * W) * D3) * ((Wd * Pi * W) * D2) * ((Wd * Pi * W) * D1))) * Wd := by
  simp only [mul_assoc, hP, hPi, hW]

theorem three_thirds (c1 s1 c2 s2 c3 s3 : ℂ) :
    Fz c3 s3 * Fy c2 s2 * Fx c1 s1 =
      Wz * (Pc * Pc) * Qi * ((Q * Dx c3 s3) * (Q * Dx c2 s2) * (Q * Dx c1 s1)) * Wxᴴ := by
  have hy : Wy = Pc * Wx * Pi := W_cyclic.1
  have hz : Wz = Pc * Pc * Wx * (Pi * Pi) := by
    rw [W_cyclic.2.1, hy]; simp only [mul_assoc]
  have hdy : Dy c2 s2 = Pc * Dx c2 s2 * Pi := (D_cyclic c2 s2).1
  have hdz : Dz c3 s3 = Pc * Pc * Dx c3 s3 * (Pi * Pi) := by
    rw [(D_cyclic c3 s3).2, (D_cyclic c3 s3).1]; simp only [mul_assoc]
  have hP : ∀ X : C4, Pc * (Pi * X) = X := fun X => by rw [← mul_assoc, Pc_Pi.1, one_mul]
  have hPi : ∀ X : C4, Pi * (Pc * X) = X := fun X => by rw [← mul_assoc, Pc_Pi.2, one_mul]
  have hW : ∀ X : C4, Wx * (Wxᴴ * X) = X := fun X => by
    rw [W_herm.1, ← mul_assoc, W_unitary.1, one_mul]
  have key := chain_alg Pc Pi Wx Wxᴴ (Dx c1 s1) (Dx c2 s2) (Dx c3 s3) hP hPi hW
  rw [(F_eq_WDWd c1 s1).1, (F_eq_WDWd c2 s2).2.1, (F_eq_WDWd c3 s3).2.2, W_herm.2.1, W_herm.2.2,
    hy, hz, hdy, hdz, Q_def.1, Q_def.2]
  rw [W_herm.1] at key ⊢
  simp only [mul_assoc] at key ⊢
  exact key

/-! ### 5. The reversal law, abstractly -/

section reversal
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `diag(A, B)` on `n ⊕ n`. -/
def D2 (A B : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A 0 0 B
/-- The block swap. -/
def Rev : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 1 1 0
/-- `U(A,B) = Rev diag(A,B) S`. -/
def U (S : Matrix (n ⊕ n) (n ⊕ n) ℂ) (A B : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Rev * D2 A B * S

theorem D2_mul (A B C D : Matrix n n ℂ) : D2 A B * D2 C D = D2 (A * C) (B * D) := by
  simp [D2, Matrix.fromBlocks_multiply]

theorem Rev_D2_Rev (A B : Matrix n n ℂ) (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (Rev : Matrix (n ⊕ n) (n ⊕ n) ℂ) * (D2 A B * (Rev * Y)) = D2 B A * Y := by
  have : (Rev : Matrix (n ⊕ n) (n ⊕ n) ℂ) * D2 A B * Rev = D2 B A := by
    simp [Rev, D2, Matrix.fromBlocks_multiply]
  rw [← mul_assoc, ← mul_assoc, this]

theorem D2_eq_one (X Y : Matrix n n ℂ) : D2 X Y = 1 ↔ X = 1 ∧ Y = 1 := by
  have h1 : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) = D2 1 1 := by simp [D2]
  rw [h1]
  simp only [D2, Matrix.fromBlocks_inj]
  simp

theorem reversal_law (S : Matrix (n ⊕ n) (n ⊕ n) ℂ) (hS : S * S = 1)
    (A A' B B' : Matrix n n ℂ)
    (hA : A * Aᴴ = 1 ∧ Aᴴ * A = 1) (hB : B * Bᴴ = 1 ∧ Bᴴ * B = 1) :
    S * U S A' B' * S * U S A B = 1 ↔ A' = Bᴴ ∧ B' = Aᴴ := by
  have hS' : ∀ X : Matrix (n ⊕ n) (n ⊕ n) ℂ, S * (S * X) = X := fun X => by
    rw [← mul_assoc, hS, one_mul]
  have e : S * U S A' B' * S * U S A B = S * (D2 (B' * A) (A' * B) * S) := by
    simp only [U, mul_assoc, hS']
    rw [Rev_D2_Rev, ← mul_assoc (D2 B' A'), D2_mul]
  rw [e]
  have h2 : S * (D2 (B' * A) (A' * B) * S) = 1 ↔ D2 (B' * A) (A' * B) = 1 := by
    constructor
    · intro h
      have := congrArg (fun X => S * (X * S)) h
      simp only [mul_assoc, hS', mul_one] at this
      simpa [← mul_assoc, hS, mul_assoc] using this
    · intro h; rw [h]; simpa using hS
  rw [h2, D2_eq_one]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · calc A' = A' * (B * Bᴴ) := by rw [hB.1, mul_one]
        _ = (A' * B) * Bᴴ := by rw [mul_assoc]
        _ = Bᴴ := by rw [h2, one_mul]
    · calc B' = B' * (A * Aᴴ) := by rw [hA.1, mul_one]
        _ = (B' * A) * Aᴴ := by rw [mul_assoc]
        _ = Aᴴ := by rw [h1, one_mul]
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h2]; exact hA.2, by rw [h1]; exact hB.2⟩

end reversal

end

end Physics.SpaceTime.ThirdsOnLinks
