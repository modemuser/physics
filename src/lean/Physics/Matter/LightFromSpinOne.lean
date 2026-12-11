import Physics.E8.Basic
import Mathlib

/-!
# Light from spin one: the algebra behind run 1647

**Records:** CRY-602
**Shows:**
- Exact finite matrix algebra over `ℂ` (all `Fin 2`/`Fin 3` matrices written out):
- `sx sy sz` (Pauli): squares are `1`, the six products `σ_a σ_b = i ε_abc σ_c`, Hermitian, traceless.
- `Sx Sy Sz`, spin one in the vector basis `(S_a)_{bc} = -i ε_abc`: Hermitian, `[S_a, S_b] = i ε_abc S_c`, `S_x² + S_y² + S_z² = 2`, `S_a³ = S_a`.
- `Sk_mulVec_eq_cross`: `(S·k) v = i (k × v)`, so `S·k` is `i` times the curl at momentum `k`.
- `Sk_cube`: `(S·k)³ = (k·k) (S·k)` (eigenvalues `0, ±|k|`); `Sk_mulVec_self`: `(S·k) k = 0` (the longitudinal mode is static); `Sk_sq_transverse`: `k·v = 0` gives `(S·k)² v = (k·k) v`; `dot_Sk_mulVec`: `k · ((S·k) v) = 0` (the image of the curl is divergence free).
**Does not show:**
- The walk itself (products of exponentials, the exact dispersion `cos E = c_x c_y c_z − s_x s_y s_z`: run 1647, computed); that the model's net realises it (it does not: run 1647, the net has no curl; the spin walk lives on the half-step cubic lattice and rests on AXES); the first-order split between the two.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.LightFromSpinOne

open Matrix Complex

/-! ### 1. Pauli -/

def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

local macro "m2" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp))

theorem sx_sq : sx * sx = 1 := by m2
theorem sy_sq : sy * sy = 1 := by m2
theorem sz_sq : sz * sz = 1 := by m2
theorem sx_sy : sx * sy = I • sz := by m2
theorem sy_sx : sy * sx = -I • sz := by m2
theorem sy_sz : sy * sz = I • sx := by m2
theorem sz_sy : sz * sy = -I • sx := by m2
theorem sz_sx : sz * sx = I • sy := by m2
theorem sx_sz : sx * sz = -I • sy := by m2

theorem sx_herm : sxᴴ = sx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sx]
theorem sy_herm : syᴴ = sy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sy]
theorem sz_herm : szᴴ = sz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sz]

theorem sx_trace : sx.trace = 0 := by simp [sx, Matrix.trace, Fin.sum_univ_succ]
theorem sy_trace : sy.trace = 0 := by simp [sy, Matrix.trace, Fin.sum_univ_succ]
theorem sz_trace : sz.trace = 0 := by simp [sz, Matrix.trace, Fin.sum_univ_succ]

/-! ### 2. Spin one in the vector basis -/

def Sx : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, -I; 0, I, 0]
def Sy : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, I; 0, 0, 0; -I, 0, 0]
def Sz : Matrix (Fin 3) (Fin 3) ℂ := !![0, -I, 0; I, 0, 0; 0, 0, 0]

local macro "m3" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sx, Sy, Sz, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp))

theorem Sx_herm : Sxᴴ = Sx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sx]
theorem Sy_herm : Syᴴ = Sy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sy]
theorem Sz_herm : Szᴴ = Sz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sz]

theorem comm_xy : Sx * Sy - Sy * Sx = I • Sz := by m3
theorem comm_yz : Sy * Sz - Sz * Sy = I • Sx := by m3
theorem comm_zx : Sz * Sx - Sx * Sz = I • Sy := by m3

theorem casimir : Sx * Sx + Sy * Sy + Sz * Sz = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sx, Sy, Sz, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp

theorem Sx_cube : Sx * Sx * Sx = Sx := by m3
theorem Sy_cube : Sy * Sy * Sy = Sy := by m3
theorem Sz_cube : Sz * Sz * Sz = Sz := by m3

/-! ### 3. The curl -/

def cross (k v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![k 1 * v 2 - k 2 * v 1, k 2 * v 0 - k 0 * v 2, k 0 * v 1 - k 1 * v 0]

def dot (k v : Fin 3 → ℂ) : ℂ := k 0 * v 0 + k 1 * v 1 + k 2 * v 2

def Sk (k : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := k 0 • Sx + k 1 • Sy + k 2 • Sz

theorem Sk_mulVec_eq_cross (k v : Fin 3 → ℂ) : Sk k *ᵥ v = I • cross k v := by
  ext i; fin_cases i <;>
    simp [Sk, Sx, Sy, Sz, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-! ### 4. Spectrum -/

theorem Sk_cube (k : Fin 3 → ℂ) : Sk k * Sk k * Sk k = dot k k • Sk k := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sk, dot, Sx, Sy, Sz, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp <;> ring_nf

theorem Sk_mulVec_self (k : Fin 3 → ℂ) : Sk k *ᵥ k = 0 := by
  rw [Sk_mulVec_eq_cross]
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem Sk_sq_transverse (k v : Fin 3 → ℂ) (h : dot k v = 0) :
    Sk k *ᵥ (Sk k *ᵥ v) = dot k k • v := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  simp only [dot] at h ⊢
  ext i; fin_cases i
  · simp [Sk, Sx, Sy, Sz, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (I ^ 2 * k 0) * h + (-(k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * v 0) * hI
  · simp [Sk, Sx, Sy, Sz, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (I ^ 2 * k 1) * h + (-(k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * v 1) * hI
  · simp [Sk, Sx, Sy, Sz, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (I ^ 2 * k 2) * h + (-(k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) * v 2) * hI

theorem dot_Sk_mulVec (k v : Fin 3 → ℂ) : dot k (Sk k *ᵥ v) = 0 := by
  simp [Sk, Sx, Sy, Sz, dot, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

/-! ### 5. Maxwell's pair for `F = E + iB` -/

def crossR (k v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![k 1 * v 2 - k 2 * v 1, k 2 * v 0 - k 0 * v 2, k 0 * v 1 - k 1 * v 0]

/-- `ω F = c (S·k) F` with `F = E + iB` iff `ω E = -c k × B` and `ω B = c k × E`. -/
theorem maxwell_iff (k E B : Fin 3 → ℝ) (ω c : ℝ) :
    ((ω : ℂ) • (fun i => (E i : ℂ) + I * (B i : ℂ)) =
      (c : ℂ) • (Sk (fun i => (k i : ℂ)) *ᵥ (fun i => (E i : ℂ) + I * (B i : ℂ)))) ↔
    ((∀ i, ω * E i = -c * crossR k B i) ∧ (∀ i, ω * B i = c * crossR k E i)) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Sk, Sx, Sy, Sz, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    simp only [Complex.ext_iff] at h0 h1 h2
    simp at h0 h1 h2
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [crossR] <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · rintro ⟨hE, hB⟩
    have e0 := hE 0
    have e1 := hE 1
    have e2 := hE 2
    have b0 := hB 0
    have b1 := hB 1
    have b2 := hB 2
    simp [crossR] at e0 e1 e2 b0 b1 b2
    funext i; fin_cases i <;>
      simp [Sk, Sx, Sy, Sz, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      apply Complex.ext <;> simp <;> linarith

/-! ### 6. A vector is the adjoint of a spinor -/

def X (v : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := v 0 • sx + v 1 • sy + v 2 • sz

local macro "mx" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [X, sx, sy, sz, Sx, Sy, Sz, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring_nf <;> simp <;> ring_nf))

theorem adjoint_x (v : Fin 3 → ℂ) : sx * X v - X v * sx = (2 : ℂ) • X (Sx *ᵥ v) := by mx
theorem adjoint_y (v : Fin 3 → ℂ) : sy * X v - X v * sy = (2 : ℂ) • X (Sy *ᵥ v) := by mx
theorem adjoint_z (v : Fin 3 → ℂ) : sz * X v - X v * sz = (2 : ℂ) • X (Sz *ᵥ v) := by mx

/-! ### 7. The handed term -/

theorem bch_term (k : Fin 3 → ℂ) :
    (k 2 * k 1) • (Sz * Sy - Sy * Sz) + (k 2 * k 0) • (Sz * Sx - Sx * Sz)
      + (k 1 * k 0) • (Sy * Sx - Sx * Sy)
    = -I • ((k 1 * k 2) • Sx - (k 0 * k 2) • Sy + (k 0 * k 1) • Sz) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Sx, Sy, Sz, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp <;> ring_nf

end Physics.Matter.LightFromSpinOne
