import Physics.E8.Basic
import Mathlib

/-!
# A meeting that inverts the tick gives the mass shell `cos ω = cos m cos φ`

**Records:** CRY-618, CRY-620
**Shows:**
- `meeting_mass` (abstract theorem): if `X X = 1`, `U U' = 1 = U' U` and `X U X = U'`, and `c² + s² = 1`, then `M = c - i s X` has inverse `M' = c + i s X`, `W = M U` has inverse `W' = U' M'`, and `W + W' = c (U + U')`.
- `meeting_mass_cos`: the same with `c = cos m`, `s = sin m`.
- `mass_shell_forward`: if `U v = e^{iφ} v` then `(W + W') v = 2 cos m cos φ · v` (also `mass_shell_forward'` from `(U + U') v = 2 cos φ v`).
- `mass_shell_converse`: if `W v = e^{iω} v`, `v ≠ 0` and `cos m ≠ 0`, then `(U + U') v = (2 cos ω / cos m) v`, i.e. every band of `W` obeys `cos ω = cos m cos φ` where `2 cos φ` is the eigenvalue of `U + U'` at `v` (`mass_shell_converse'`).
- `swap_involution`, `swap_inverts` (block swap construction): for `T A T⁻¹ = B⁻¹` the matrix `X = [[0, T⁻¹], [T, 0]]` is an involution and `X diag(A,B) X = diag(A,B)⁻¹`; `swap_inverts_unitary` for unitary `T` (`T⁻¹ = Tᴴ`, the form of run 1657's `swapW`).
**Does not show:**
- That an `X` with `X U0 X = U0⁻¹` exists for the model's tick is NUMERICS (run 1657: `X1 = swap(T1)`, `T1 = -S8 T2`, `T2 = L_wbar C` on each tetrahedron, error 1e-15, unique up to a phase).
- The pair of chi (left and right tick), the swap and the angle `m` are PUT IN. The meeting rate `sin² (n m)` and Dirac's `alpha`, `beta` are not shown.
- Light gets the same mass (numerics): `X` inverts every band of the 16, nothing is chosen.
- The same law for the body's turn (`SphericalPythagoras`, `cos E = cos θ cos E₀`, `TurnIsTimeSpacePhase`) is the SAME FORM only: there `cos E₀` and `cos θ` are two given real numbers with no involution `X` and no inverse pair `U, U'` in that file, and `SphericalPythagoras` is pure real analysis.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.MeetingGivesMass

open Matrix

/-! ### 1. The abstract theorem -/

section Abstract

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `M = c - i s X` and `M' = c + i s X`. -/
def Mt (c s : ℂ) (X : R) : R := c • (1 : R) - (Complex.I * s) • X
def Mi (c s : ℂ) (X : R) : R := c • (1 : R) + (Complex.I * s) • X

theorem Mt_Mi (c s : ℂ) (X : R) (hX : X * X = 1) (h : c ^ 2 + s ^ 2 = 1) :
    Mt c s X * Mi c s X = 1 ∧ Mi c s X * Mt c s X = 1 := by
  have e : (Complex.I * s) * (Complex.I * s) = -(s ^ 2) := by
    linear_combination (s ^ 2) * Complex.I_mul_I
  have hBB : ((Complex.I * s) • X) * ((Complex.I * s) • X) = (-(s ^ 2)) • (1 : R) := by
    rw [smul_mul_smul_comm, hX, e]
  have hAA : (c • (1 : R)) * (c • (1 : R)) = (c ^ 2) • (1 : R) := by
    rw [smul_mul_smul_comm, mul_one, sq]
  have hAB : (c • (1 : R)) * ((Complex.I * s) • X) = ((Complex.I * s) • X) * (c • (1 : R)) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, one_mul, mul_comm]
  have key : (c ^ 2) • (1 : R) - (-(s ^ 2)) • (1 : R) = 1 := by
    rw [← sub_smul, show c ^ 2 - -s ^ 2 = 1 by linear_combination h, one_smul]
  constructor
  · unfold Mt Mi
    rw [sub_mul, mul_add, mul_add, hAB, hAA, hBB]
    refine Eq.trans ?_ key; abel
  · unfold Mt Mi
    rw [add_mul, mul_sub, mul_sub, hAB, hAA, hBB]
    refine Eq.trans ?_ key; abel

/-- **The meeting theorem.** `X` an involution that inverts `U`; `W = (c - i s X) U`. -/
theorem meeting_mass (X U U' : R) (c s : ℂ) (hX : X * X = 1) (hU : U * U' = 1)
    (hU' : U' * U = 1) (hXU : X * U * X = U') (h : c ^ 2 + s ^ 2 = 1) :
    (Mt c s X * U) * (U' * Mi c s X) = 1 ∧ (U' * Mi c s X) * (Mt c s X * U) = 1 ∧
    Mt c s X * U + U' * Mi c s X = c • (U + U') := by
  obtain ⟨h1, h2⟩ := Mt_Mi c s X hX h
  refine ⟨?_, ?_, ?_⟩
  · calc Mt c s X * U * (U' * Mi c s X) = Mt c s X * (U * U') * Mi c s X := by
          simp only [mul_assoc]
      _ = 1 := by rw [hU, mul_one, h1]
  · calc U' * Mi c s X * (Mt c s X * U) = U' * (Mi c s X * Mt c s X) * U := by
          simp only [mul_assoc]
      _ = 1 := by rw [h2, mul_one, hU']
  · have hc : X * U = U' * X := by
      calc X * U = X * U * (X * X) := by rw [hX, mul_one]
        _ = (X * U * X) * X := by simp only [mul_assoc]
        _ = U' * X := by rw [hXU]
    simp only [Mt, Mi, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_add]
    rw [hc, mul_one]
    abel

/-- With `c = cos m`, `s = sin m`. -/
theorem meeting_mass_cos (X U U' : R) (m : ℝ) (hX : X * X = 1) (hU : U * U' = 1)
    (hU' : U' * U = 1) (hXU : X * U * X = U') :
    ((Real.cos m : ℂ) • (1 : R) - (Complex.I * (Real.sin m : ℂ)) • X) * U *
        (U' * ((Real.cos m : ℂ) • (1 : R) + (Complex.I * (Real.sin m : ℂ)) • X)) = 1 ∧
    ((Real.cos m : ℂ) • (1 : R) - (Complex.I * (Real.sin m : ℂ)) • X) * U +
        U' * ((Real.cos m : ℂ) • (1 : R) + (Complex.I * (Real.sin m : ℂ)) • X) =
      (Real.cos m : ℂ) • (U + U') := by
  have h : (Real.cos m : ℂ) ^ 2 + (Real.sin m : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq m
  have := meeting_mass X U U' (Real.cos m : ℂ) (Real.sin m : ℂ) hX hU hU' hXU h
  exact ⟨this.1, this.2.2⟩

end Abstract

/-! ### 2. Eigenvalues -/

theorem exp_add_exp_neg (φ : ℝ) :
    Complex.exp (φ * Complex.I) + Complex.exp (-(φ * Complex.I)) = 2 * (Real.cos φ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have : -((φ : ℂ) * Complex.I) = -(φ : ℂ) * Complex.I := by ring
  rw [this]; ring

section Eigen

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `(U + U') v = 2 cos φ v` then `(W + W') v = 2 cos m cos φ v`. -/
theorem mass_shell_forward' (X U U' : Matrix n n ℂ) (m φ : ℝ) (v : n → ℂ)
    (hX : X * X = 1) (hU : U * U' = 1) (hU' : U' * U = 1) (hXU : X * U * X = U')
    (hv : (U + U') *ᵥ v = (2 * (Real.cos φ : ℂ)) • v) :
    (Mt (Real.cos m : ℂ) (Real.sin m : ℂ) X * U + U' * Mi (Real.cos m : ℂ) (Real.sin m : ℂ) X) *ᵥ v =
      (2 * (Real.cos m : ℂ) * (Real.cos φ : ℂ)) • v := by
  have h : (Real.cos m : ℂ) ^ 2 + (Real.sin m : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq m
  rw [(meeting_mass X U U' _ _ hX hU hU' hXU h).2.2, Matrix.smul_mulVec, hv, smul_smul]
  congr 1; ring

/-- If `U v = e^{iφ} v` then `(W + W') v = 2 cos m cos φ v`. -/
theorem mass_shell_forward (X U U' : Matrix n n ℂ) (m φ : ℝ) (v : n → ℂ)
    (hX : X * X = 1) (hU : U * U' = 1) (hU' : U' * U = 1) (hXU : X * U * X = U')
    (hv : U *ᵥ v = Complex.exp (φ * Complex.I) • v) :
    (Mt (Real.cos m : ℂ) (Real.sin m : ℂ) X * U + U' * Mi (Real.cos m : ℂ) (Real.sin m : ℂ) X) *ᵥ v =
      (2 * (Real.cos m : ℂ) * (Real.cos φ : ℂ)) • v := by
  apply mass_shell_forward' X U U' m φ v hX hU hU' hXU
  have h2 : U' *ᵥ v = Complex.exp (-(φ * Complex.I)) • v := by
    have : U' *ᵥ (U *ᵥ v) = v := by rw [mulVec_mulVec, hU', one_mulVec]
    rw [hv, mulVec_smul] at this
    have he : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    calc U' *ᵥ v = (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I)) • (U' *ᵥ v) := by
          rw [he, one_smul]
      _ = Complex.exp (-(φ * Complex.I)) • (Complex.exp (φ * Complex.I) • (U' *ᵥ v)) := by
          rw [smul_smul]
      _ = Complex.exp (-(φ * Complex.I)) • v := by rw [this]
  rw [Matrix.add_mulVec, hv, h2, ← add_smul, exp_add_exp_neg]

/-- The converse: if `W v = e^{iω} v`, `v ≠ 0` and `cos m ≠ 0`, then
`(U + U') v = (2 cos ω / cos m) v`. -/
theorem mass_shell_converse' (X U U' : Matrix n n ℂ) (m ω : ℝ) (v : n → ℂ)
    (hX : X * X = 1) (hU : U * U' = 1) (hU' : U' * U = 1) (hXU : X * U * X = U')
    (hm : (Real.cos m : ℂ) ≠ 0)
    (hv : (Mt (Real.cos m : ℂ) (Real.sin m : ℂ) X * U) *ᵥ v = Complex.exp (ω * Complex.I) • v) :
    (U + U') *ᵥ v = (2 * (Real.cos ω : ℂ) / (Real.cos m : ℂ)) • v := by
  have h : (Real.cos m : ℂ) ^ 2 + (Real.sin m : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq m
  obtain ⟨hW1, hW2, hsum⟩ := meeting_mass X U U' _ _ hX hU hU' hXU h
  set W := Mt (Real.cos m : ℂ) (Real.sin m : ℂ) X * U
  set W' := U' * Mi (Real.cos m : ℂ) (Real.sin m : ℂ) X
  have hW'v : W' *ᵥ v = Complex.exp (-(ω * Complex.I)) • v := by
    have : W' *ᵥ (W *ᵥ v) = v := by rw [mulVec_mulVec, hW2, one_mulVec]
    rw [hv, mulVec_smul] at this
    have he : Complex.exp (-(ω * Complex.I)) * Complex.exp (ω * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    calc W' *ᵥ v = (Complex.exp (-(ω * Complex.I)) * Complex.exp (ω * Complex.I)) • (W' *ᵥ v) := by
          rw [he, one_smul]
      _ = Complex.exp (-(ω * Complex.I)) • (Complex.exp (ω * Complex.I) • (W' *ᵥ v)) := by
          rw [smul_smul]
      _ = Complex.exp (-(ω * Complex.I)) • v := by rw [this]
  have h3 : (W + W') *ᵥ v = (2 * (Real.cos ω : ℂ)) • v := by
    rw [Matrix.add_mulVec, hv, hW'v, ← add_smul, exp_add_exp_neg]
  rw [hsum, Matrix.smul_mulVec] at h3
  have : (U + U') *ᵥ v = (Real.cos m : ℂ)⁻¹ • ((Real.cos m : ℂ) • ((U + U') *ᵥ v)) := by
    rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
  rw [this, h3, smul_smul]
  congr 1; field_simp

/-- The band form: if `(U + U') v = 2 cos φ v`, `v ≠ 0`, `W v = e^{iω} v`, then
`cos ω = cos m cos φ`. -/
theorem mass_shell_converse (X U U' : Matrix n n ℂ) (m ω φ : ℝ) (v : n → ℂ) (hv0 : v ≠ 0)
    (hX : X * X = 1) (hU : U * U' = 1) (hU' : U' * U = 1) (hXU : X * U * X = U')
    (hm : (Real.cos m : ℂ) ≠ 0)
    (hW : (Mt (Real.cos m : ℂ) (Real.sin m : ℂ) X * U) *ᵥ v = Complex.exp (ω * Complex.I) • v)
    (hv : (U + U') *ᵥ v = (2 * (Real.cos φ : ℂ)) • v) :
    Real.cos ω = Real.cos m * Real.cos φ := by
  have h1 := mass_shell_converse' X U U' m ω v hX hU hU' hXU hm hW
  rw [hv] at h1
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv0 (funext hcon)
  have h2 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have h3 := mul_right_cancel₀ hi h2
  have h4 : (Real.cos ω : ℂ) = (Real.cos m : ℂ) * (Real.cos φ : ℂ) := by
    rw [eq_div_iff hm] at h3; linear_combination (-1 / 2 : ℂ) * h3
  exact_mod_cast h4

end Eigen

/-! ### 3. The swap construction -/

section Swap

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `X = [[0, T'], [T, 0]]`, with `T' = T⁻¹`. -/
def swapX (T T' : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 T' T 0

/-- `diag(A, B)`. -/
def dblk (A B : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A 0 0 B

theorem swap_involution (T T' : Matrix n n ℂ) (h1 : T' * T = 1) (h2 : T * T' = 1) :
    swapX T T' * swapX T T' = 1 := by
  simp only [swapX, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, h1, h2]
  exact Matrix.fromBlocks_one

/-- `X diag(A,B) X = diag(A', B')` when `T A T' = B'` (and `A', B'` are the inverses). -/
theorem swap_inverts (T T' A A' B B' : Matrix n n ℂ) (h1 : T' * T = 1) (h2 : T * T' = 1)
    (hA : A * A' = 1) (hA' : A' * A = 1) (hB : B * B' = 1) (hB' : B' * B = 1)
    (hconj : T * A * T' = B') :
    swapX T T' * dblk A B * swapX T T' = dblk A' B' := by
  have e1 : T' * B * T = A' := by
    have step : T' * B * T * A = 1 := by
      calc T' * B * T * A = T' * B * (T * A * T') * T := by
            simp only [mul_assoc]
            rw [h1, mul_one]
        _ = 1 := by
            rw [hconj, mul_assoc T' B B', hB, mul_one, h1]
    calc T' * B * T = T' * B * T * (A * A') := by rw [hA, mul_one]
      _ = (T' * B * T * A) * A' := by simp only [mul_assoc]
      _ = A' := by rw [step, one_mul]
  simp only [swapX, dblk, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, e1, hconj]

/-- For a unitary `T` (`T' = Tᴴ`). -/
theorem swap_inverts_unitary (T A A' B B' : Matrix n n ℂ) (h1 : Tᴴ * T = 1) (h2 : T * Tᴴ = 1)
    (hA : A * A' = 1) (hA' : A' * A = 1) (hB : B * B' = 1) (hB' : B' * B = 1)
    (hconj : T * A * Tᴴ = B') :
    swapX T Tᴴ * dblk A B * swapX T Tᴴ = dblk A' B' :=
  swap_inverts T Tᴴ A A' B B' h1 h2 hA hA' hB hB' hconj

/-- `dblk A B` has inverse `dblk A' B'`. -/
theorem dblk_inv (A A' B B' : Matrix n n ℂ) (hA : A * A' = 1) (hA' : A' * A = 1)
    (hB : B * B' = 1) (hB' : B' * B = 1) :
    dblk A B * dblk A' B' = 1 ∧ dblk A' B' * dblk A B = 1 := by
  simp [dblk, Matrix.fromBlocks_multiply, hA, hA', hB, hB', ← Matrix.fromBlocks_one]

/-- The pair: a left tick `A` and a right tick `B` with `T A T⁻¹ = B⁻¹`; the swap meets them,
and `W + W' = cos m (U + U')` for `U = diag(A, B)`. -/
theorem pair_mass (T T' A A' B B' : Matrix n n ℂ) (m : ℝ) (h1 : T' * T = 1) (h2 : T * T' = 1)
    (hA : A * A' = 1) (hA' : A' * A = 1) (hB : B * B' = 1) (hB' : B' * B = 1)
    (hconj : T * A * T' = B') :
    (Mt (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX T T') * dblk A B) *
        (dblk A' B' * Mi (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX T T')) = 1 ∧
    Mt (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX T T') * dblk A B +
        dblk A' B' * Mi (Real.cos m : ℂ) (Real.sin m : ℂ) (swapX T T') =
      (Real.cos m : ℂ) • (dblk A B + dblk A' B') := by
  have h : (Real.cos m : ℂ) ^ 2 + (Real.sin m : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq m
  obtain ⟨d1, d2⟩ := dblk_inv A A' B B' hA hA' hB hB'
  have := meeting_mass (swapX T T') (dblk A B) (dblk A' B') _ _ (swap_involution T T' h1 h2) d1 d2
    (swap_inverts T T' A A' B B' h1 h2 hA hA' hB hB' hconj) h
  exact ⟨this.1, this.2.2⟩

end Swap

end Physics.Matter.MeetingGivesMass
