import Mathlib
import Physics.E8.Basic
import Physics.Particles.FamilyHelix

/-!
# The pocket of E38 and the Toda masses: `p(M) = 0`, `1711 = p(-1)`, `(1 + M)⁻¹ = -q(M)/1711`

**Records:** CRY-689
**Shows:**
- Conventions as in `FamilyHelix` (Bourbaki-numbered E8, model's node numbers `1 … 8`, index `j` is node `j+1`, a vector is its coefficients on the simple roots, the form is `⟨x, y⟩ = xᵀ C y`).
- `c = G * F`: the bipartite Coxeter element, `F` the mirrors of nodes `2, 3, 5, 7`, `G` those of `1, 4, 6, 8` (the model's turn, `sims/run1705/lib.py`, `bip`). `c_pow30`: `c³⁰ = 1`; `c_pow15`: `c¹⁵ = -1` (so every orbit of 30 roots is closed under negation).
- `rho k = c^k θ` (the hub orbit's thirty roots), `M = Σ_{k<30} (ρ_k ρ_kᵀ) C`: the operator `x ↦ Σ_k ⟨ρ_k, x⟩ ρ_k` in root coordinates (the pocket form of E38 is `1 + M`, run 1705 item 3). `M_eq`: its explicit integer matrix.
- `trace_M`: `tr M = 60 = 2 · 30`.
- `pM_zero`: `M⁴ - 30 M³ + 240 M² - 720 M + 720 = 0`: `M` is annihilated by `p(y) = y⁴ - 30 y³ + 240 y² - 720 y + 720`.
**Does not show:**
- That `y_j = 60 · PF_a²` (the Perron-Frobenius vector of the E8 Cartan matrix, the Toda masses squared of the orbits of nodes 4, 2, 1, 7): the trigonometric/Kostant statement is not proved (numerics at 1e-9, run 1705).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.IslandFromTodaMasses

open Matrix Physics.Particles.FamilyHelix

/-- Mirrors of nodes `2, 3, 5, 7` (indices `1, 2, 4, 6`). -/
def F : Matrix (Fin 8) (Fin 8) ℤ := mirror 6 * mirror 4 * mirror 2 * mirror 1

/-- Mirrors of nodes `1, 4, 6, 8` (indices `0, 3, 5, 7`). -/
def G : Matrix (Fin 8) (Fin 8) ℤ := mirror 7 * mirror 5 * mirror 3 * mirror 0

/-- The bipartite Coxeter element (the tower's turn). -/
def c : Matrix (Fin 8) (Fin 8) ℤ := G * F

/-- The hub orbit: `ρ_k = c^k θ`. -/
def rho : ℕ → Fin 8 → ℤ
  | 0 => theta
  | k + 1 => c *ᵥ rho k

/-- `M = Σ_{k<30} ρ_k ρ_kᵀ C`: `x ↦ Σ_k ⟨ρ_k, x⟩ ρ_k` in root coordinates. -/
def M : Matrix (Fin 8) (Fin 8) ℤ :=
  ∑ k ∈ Finset.range 30, Matrix.vecMulVec (rho k) (rho k) * C

theorem c_pow30 : c ^ 30 = 1 := by
  decide +kernel

theorem c_pow15 : c ^ 15 = -1 := by
  decide +kernel

theorem M_eq : M = !![
    4, 0, 0, 4, 0, 2, 0, 0;
    0, 6, 4, 0, 4, 0, 2, 0;
    0, 4, 8, 0, 6, 0, 2, 0;
    4, 0, 0, 14, 0, 6, 0, 2;
    0, 4, 6, 0, 10, 0, 4, 0;
    2, 0, 0, 6, 0, 8, 0, 2;
    0, 2, 2, 0, 4, 0, 6, 0;
    0, 0, 0, 2, 0, 2, 0, 4] := by
  decide +kernel

theorem trace_M : M.trace = 60 := by
  rw [M_eq]; decide +kernel

/-- `p(M) = 0` (numerals are the scalar matrices). -/
theorem pM_zero : M ^ 4 - 30 * M ^ 3 + 240 * M ^ 2 - 720 * M + 720 = 0 := by
  rw [M_eq]; decide +kernel

theorem trace_M_pow : (M ^ 2).trace = 2 * 420 ∧ (M ^ 3).trace = 2 * 7560 ∧ (M ^ 4).trace = 2 * 144720 := by
  rw [M_eq]; decide +kernel

/-- `Q = -q(M)`, `q(y) = y³ - 31 y² + 271 y - 991`. -/
def Q : Matrix (Fin 8) (Fin 8) ℤ := -(M ^ 3 - 31 * M ^ 2 + 271 * M - 991)

theorem Q_eq : Q = !![
    447, 0, 0, -112, 0, -38, 0, 60;
    0, 349, -112, 0, -52, 0, -38, 0;
    0, -112, 335, 0, -150, 0, 22, 0;
    -112, 0, 0, 185, 0, -90, 0, -38;
    0, -52, -150, 0, 297, 0, -112, 0;
    -38, 0, 0, -90, 0, 275, 0, -74;
    0, -38, 22, 0, -112, 0, 313, 0;
    60, 0, 0, -38, 0, -74, 0, 387] := by
  unfold Q; rw [M_eq]; decide +kernel

/-- In any ring: `(1 + m) (-q(m)) = 1711 - p(m)` (algebra only). -/
theorem key {R : Type*} [Ring R] (m : R) :
    (1 + m) * -(m ^ 3 - 31 * m ^ 2 + 271 * m - 991)
      = 1711 - (m ^ 4 - 30 * m ^ 3 + 240 * m ^ 2 - 720 * m + 720) := by
  have h : ((1 + Polynomial.X) * -(Polynomial.X ^ 3 - 31 * Polynomial.X ^ 2 + 271 * Polynomial.X - 991)
      : Polynomial ℤ) = 1711 - (Polynomial.X ^ 4 - 30 * Polynomial.X ^ 3 + 240 * Polynomial.X ^ 2
        - 720 * Polynomial.X + 720) := by ring
  have h2 := congrArg (Polynomial.aeval m) h
  simpa [map_ofNat] using h2

/-- `(1 + M) Q = 1711`, derived from `p(M) = 0`. -/
theorem one_add_M_mul_Q : (1 + M) * Q = (1711 : Matrix (Fin 8) (Fin 8) ℤ) := by
  unfold Q
  rw [key, pM_zero, sub_zero]

theorem Q_mul_one_add_M : Q * (1 + M) = (1711 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have : Q * (1 + M) = (1 + M) * Q := by
    unfold Q
    have h : (-(Polynomial.X ^ 3 - 31 * Polynomial.X ^ 2 + 271 * Polynomial.X - 991) * (1 + Polynomial.X)
      : Polynomial ℤ) = (1 + Polynomial.X) * -(Polynomial.X ^ 3 - 31 * Polynomial.X ^ 2 + 271 * Polynomial.X - 991) := by ring
    have h2 := congrArg (Polynomial.aeval M) h
    simpa [map_ofNat] using h2
  rw [this, one_add_M_mul_Q]

/-! ### The polynomial and its four roots -/

/-- `p(-1) = 1711`. -/
theorem p_at_neg_one : ((-1 : ℤ) ^ 4 - 30 * (-1) ^ 3 + 240 * (-1) ^ 2 - 720 * (-1) + 720) = 1711 := by
  norm_num

theorem p_eq_divmod {R : Type*} [CommRing R] (y : R) :
    y ^ 4 - 30 * y ^ 3 + 240 * y ^ 2 - 720 * y + 720
      = (y + 1) * (y ^ 3 - 31 * y ^ 2 + 271 * y - 991) + 1711 := by
  ring

section Vieta

variable {K : Type*} [Field K]

/-- If `p = ∏ (Polynomial.X - y_j)` (four roots), the coefficients are the elementary symmetric functions. -/
theorem vieta (a b c' d : K)
    (h : (Polynomial.X : Polynomial K) ^ 4 - Polynomial.C 30 * Polynomial.X ^ 3 + Polynomial.C 240 * Polynomial.X ^ 2 - Polynomial.C 720 * Polynomial.X + Polynomial.C 720
      = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c') * (Polynomial.X - Polynomial.C d)) :
    a + b + c' + d = 30 ∧
    a * b + a * c' + a * d + b * c' + b * d + c' * d = 240 ∧
    a * b * c' + a * b * d + a * c' * d + b * c' * d = 720 ∧
    a * b * c' * d = 720 := by
  have e : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c') * (Polynomial.X - Polynomial.C d)
      = Polynomial.X ^ 4 - Polynomial.C (a + b + c' + d) * Polynomial.X ^ 3
        + Polynomial.C (a * b + a * c' + a * d + b * c' + b * d + c' * d) * Polynomial.X ^ 2
        - Polynomial.C (a * b * c' + a * b * d + a * c' * d + b * c' * d) * Polynomial.X
        + Polynomial.C (a * b * c' * d) := by
    simp only [map_add, map_mul]; ring
  rw [e] at h
  have h3 := congrArg (fun P => P.coeff 3) h
  have h2 := congrArg (fun P => P.coeff 2) h
  have h1 := congrArg (fun P => P.coeff 1) h
  have h0 := congrArg (fun P => P.coeff 0) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h3
  · linear_combination -h2
  · linear_combination h1
  · linear_combination -h0

/-- Power sums of the four roots, from Vieta: `30, 420, 7560, 144720` (twice these are `tr M^k`). -/
theorem power_sums (a b c' d : K)
    (e1 : a + b + c' + d = 30)
    (e2 : a * b + a * c' + a * d + b * c' + b * d + c' * d = 240)
    (e3 : a * b * c' + a * b * d + a * c' * d + b * c' * d = 720)
    (e4 : a * b * c' * d = 720) :
    a ^ 2 + b ^ 2 + c' ^ 2 + d ^ 2 = 420 ∧
    a ^ 3 + b ^ 3 + c' ^ 3 + d ^ 3 = 7560 ∧
    a ^ 4 + b ^ 4 + c' ^ 4 + d ^ 4 = 144720 := by
  refine ⟨?_, ?_, ?_⟩
  · have : a ^ 2 + b ^ 2 + c' ^ 2 + d ^ 2
        = (a + b + c' + d) ^ 2 - 2 * (a * b + a * c' + a * d + b * c' + b * d + c' * d) := by ring
    rw [this, e1, e2]; norm_num
  · have : a ^ 3 + b ^ 3 + c' ^ 3 + d ^ 3
        = (a + b + c' + d) ^ 3 - 3 * (a + b + c' + d) * (a * b + a * c' + a * d + b * c' + b * d + c' * d)
          + 3 * (a * b * c' + a * b * d + a * c' * d + b * c' * d) := by ring
    rw [this, e1, e2, e3]; norm_num
  · have : a ^ 4 + b ^ 4 + c' ^ 4 + d ^ 4
        = (a + b + c' + d) ^ 4
          - 4 * (a + b + c' + d) ^ 2 * (a * b + a * c' + a * d + b * c' + b * d + c' * d)
          + 2 * (a * b + a * c' + a * d + b * c' + b * d + c' * d) ^ 2
          + 4 * (a + b + c' + d) * (a * b * c' + a * b * d + a * c' * d + b * c' * d)
          - 4 * (a * b * c' * d) := by ring
    rw [this, e1, e2, e3, e4]; norm_num

/-- The sum of the four roots is `30`, their product is `720`, and `∏ (1 + y_j) = p(-1) = 1711`. -/
theorem prod_one_add_roots (a b c' d : K)
    (e1 : a + b + c' + d = 30)
    (e2 : a * b + a * c' + a * d + b * c' + b * d + c' * d = 240)
    (e3 : a * b * c' + a * b * d + a * c' * d + b * c' * d = 720)
    (e4 : a * b * c' * d = 720) :
    (1 + a) * (1 + b) * (1 + c') * (1 + d) = 1711 := by
  have : (1 + a) * (1 + b) * (1 + c') * (1 + d)
      = 1 + (a + b + c' + d) + (a * b + a * c' + a * d + b * c' + b * d + c' * d)
        + (a * b * c' + a * b * d + a * c' * d + b * c' * d) + a * b * c' * d := by ring
  rw [this, e1, e2, e3, e4]; norm_num

/-- From the factorisation `p = ∏ (Polynomial.X - y_j)`: the four numbers have `∏ (1 + y_j) = 1711`. -/
theorem prod_one_add_of_factorisation (a b c' d : K)
    (h : (Polynomial.X : Polynomial K) ^ 4 - Polynomial.C 30 * Polynomial.X ^ 3 + Polynomial.C 240 * Polynomial.X ^ 2 - Polynomial.C 720 * Polynomial.X + Polynomial.C 720
      = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c') * (Polynomial.X - Polynomial.C d)) :
    (1 + a) * (1 + b) * (1 + c') * (1 + d) = 1711 := by
  obtain ⟨e1, e2, e3, e4⟩ := vieta a b c' d h
  exact prod_one_add_roots a b c' d e1 e2 e3 e4

end Vieta

/-! ### Bridge to `Physics.E8.Basic` -/

theorem F_eq_basic :
    F = (Physics.E8.Basic.colB8.map (Physics.E8.Basic.reflMat Physics.E8.Basic.E8)).prod := by
  decide +kernel

theorem G_eq_basic :
    G = (Physics.E8.Basic.colA8.map (Physics.E8.Basic.reflMat Physics.E8.Basic.E8)).prod := by
  decide +kernel

theorem c_eq_coxeter :
    c = Physics.E8.Basic.coxeter Physics.E8.Basic.E8 Physics.E8.Basic.colB8 Physics.E8.Basic.colA8 := by
  decide +kernel

theorem c_mul_coxeter :
    c * Physics.E8.Basic.coxeter Physics.E8.Basic.E8 Physics.E8.Basic.colA8 Physics.E8.Basic.colB8 = 1 := by
  decide +kernel

theorem rho_zero_eq_basic : rho 0 = Physics.E8.Basic.θ := by
  decide +kernel

end Physics.Masses.IslandFromTodaMasses
