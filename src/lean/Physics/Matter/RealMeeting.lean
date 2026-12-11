import Mathlib
import Physics.SpaceTime.CombinedTick
import Physics.Matter.MeetingGivesMass
import Physics.Matter.RightHandIsBackward

/-!
# The mass meeting over the reals: a real `K` with `K² = -1` inverting the tick

**Records:** CRY-088, CRY-726
**Shows:**
- `real_meeting` (any ring `R` that is an algebra over a commutative ring `k`; `c, s : k`): if `U U' = 1 = U' U`, `K K = -1`, `K U = U' K` and `c² + s² = 1`, then `K U' = U K` (`K_U'`), `W = (c - s K) U` has inverse `W' = U' (c + s K)` and `W + W' = c (U + U')`.
- `real_meeting_orth` (matrices over `ℝ`): `U` orthogonal, `Kᵀ = -K`, `K² = -1`, `K U = Uᵀ K` give `W` orthogonal, `Wᵀ = W'` and `W + Wᵀ = c (U + Uᵀ)`.
- `pairK`, `pairU`: the two-hand instance over `ℝ`. For orthogonal `T`, `A`, `B` with `T A Tᵀ = Bᵀ`: `K = [[0, -Tᵀ],[T, 0]]` has `K² = -1` (`pairK_sq`), `Kᵀ = -K` (`pairK_transpose`), `K U = Uᵀ K` for `U = diag(A, B)` (`pairK_inverts`), and `K = X Z` with `X = [[0, Tᵀ],[T, 0]]`, `Z = diag(1, -1)` (`pairK_eq_XZ`), `X K =.
- `chain real meeting`: the repo's own pair, `A = V*(c,s)` (`Vs`), `B = V_R(c,s)` (`VsR`), `T = T1`, `c_a² + s_a² = 1` for all three `a` (so `n = 1`): the real tick `W_R = (cos m - sin m K) U` is orthogonal and `W_R + W_Rᵀ = cos m (U + Uᵀ)`.
- `quad_sq` (any ring, `X X = 1`, `K K = -1`, `X K = -K X`): `(a X + b K)² = a² - b²`.
**Does not show:**
- That `K = X Z` is the unique real square root of `-1` among intertwiners (run 1741: a nullspace of dimension 2 at five random `k`, numerics) is not proven; step is the `k`-independence of `T1`.
- That every eigenvalue of `W` lies on such an eigenspace of `U + Uᵀ` is not shown (the converse direction: for `cos m ≠ 0` one would need a common eigenbasis; only the forward reading on a given eigenvector is proven).
- The quaternion triple (`J_tot` anticommuting with `K`), the antilinear Kramers symmetry, the position-space complex structure, the meeting rate and Dirac's algebra are not here. The pair of hands, the swap `T1` and the angle `m` are PUT IN as in `MeetingGivesMass`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.RealMeeting

open Matrix Physics.SpaceTime.CombinedTick Physics.Matter.RightHandIsBackward

/-! ### 1. The abstract law -/

section Abstract

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

theorem K_U' (K U U' : R) (hK : K * K = -1) (hKU : K * U = U' * K) :
    K * U' = U * K := by
  have h1 : K * U' * K = -U := by
    calc K * U' * K = K * (U' * K) := by rw [mul_assoc]
      _ = K * (K * U) := by rw [hKU]
      _ = (K * K) * U := by rw [mul_assoc]
      _ = -U := by rw [hK]; simp
  calc K * U' = -((K * U' * K) * K) := by
        rw [mul_assoc, hK]; simp
    _ = U * K := by rw [h1]; simp

/-- `W = (c - s K) U`, `W' = U' (c + s K)`. -/
def Wt (c s : k) (K U : R) : R := (c • (1 : R) - s • K) * U
def Wi (c s : k) (K U' : R) : R := U' * (c • (1 : R) + s • K)

theorem real_meeting (K U U' : R) (c s : k) (hK : K * K = -1) (hU : U * U' = 1)
    (hU' : U' * U = 1) (hKU : K * U = U' * K) (h : c ^ 2 + s ^ 2 = 1) :
    Wt c s K U * Wi c s K U' = 1 ∧ Wi c s K U' * Wt c s K U = 1 ∧
    Wt c s K U + Wi c s K U' = c • (U + U') := by
  have hBB : (s • K) * (s • K) = (-(s ^ 2)) • (1 : R) := by
    rw [smul_mul_smul_comm, hK, smul_neg, ← neg_smul, sq]
  have hAA : (c • (1 : R)) * (c • (1 : R)) = (c ^ 2) • (1 : R) := by
    rw [smul_mul_smul_comm, mul_one, sq]
  have hAB : (c • (1 : R)) * (s • K) = (s • K) * (c • (1 : R)) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, one_mul, mul_comm]
  have key : (c ^ 2) • (1 : R) - (-(s ^ 2)) • (1 : R) = 1 := by
    rw [← sub_smul, show c ^ 2 - -s ^ 2 = 1 by linear_combination h, one_smul]
  have m1 : (c • (1 : R) - s • K) * (c • (1 : R) + s • K) = 1 := by
    rw [sub_mul, mul_add, mul_add, hAB, hAA, hBB]
    refine Eq.trans ?_ key; abel
  have m2 : (c • (1 : R) + s • K) * (c • (1 : R) - s • K) = 1 := by
    rw [add_mul, mul_sub, mul_sub, hAB, hAA, hBB]
    refine Eq.trans ?_ key; abel
  refine ⟨?_, ?_, ?_⟩
  · calc Wt c s K U * Wi c s K U' = (c • (1 : R) - s • K) * (U * U') * (c • (1 : R) + s • K) := by
          simp only [Wt, Wi, mul_assoc]
      _ = 1 := by rw [hU, mul_one, m1]
  · calc Wi c s K U' * Wt c s K U = U' * ((c • (1 : R) + s • K) * (c • (1 : R) - s • K)) * U := by
          simp only [Wt, Wi, mul_assoc]
      _ = 1 := by rw [m2, mul_one, hU']
  · simp only [Wt, Wi, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
    rw [hKU]
    abel

/-- `(a X + b K)² = a² - b²` when `X² = 1`, `K² = -1`, `X K = -K X`. -/
theorem quad_sq (X K : R) (a b : k) (hX : X * X = 1) (hK : K * K = -1) (hXK : X * K = -(K * X)) :
    (a • X + b • K) * (a • X + b • K) = (a ^ 2 - b ^ 2) • (1 : R) := by
  have e : (a • X + b • K) * (a • X + b • K) =
      (a * a) • (X * X) + (a * b) • (X * K) + (b * a) • (K * X) + (b * b) • (K * K) := by
    simp only [add_mul, mul_add, smul_mul_smul_comm]; abel
  rw [e, hX, hK, hXK, mul_comm b a]
  simp only [smul_neg]
  rw [sub_smul, sq, sq]; abel

end Abstract

/-! ### 2. Matrices over `ℝ`: orthogonal `W` -/

section Orth

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem real_meeting_orth (K U : Matrix n n ℝ) (c s : ℝ) (hU : Uᵀ * U = 1) (hK : K * K = -1)
    (hKt : Kᵀ = -K) (hKU : K * U = Uᵀ * K) (h : c ^ 2 + s ^ 2 = 1) :
    Wt c s K U * (Wt c s K U)ᵀ = 1 ∧ (Wt c s K U)ᵀ * Wt c s K U = 1 ∧
    (Wt c s K U)ᵀ = Wi c s K Uᵀ ∧ Wt c s K U + (Wt c s K U)ᵀ = c • (U + Uᵀ) := by
  have hU2 : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  obtain ⟨h1, h2, h3⟩ := real_meeting K U Uᵀ c s hK hU2 hU hKU h
  have ht : (Wt c s K U)ᵀ = Wi c s K Uᵀ := by
    simp only [Wt, Wi, Matrix.transpose_mul, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, hKt, smul_neg, sub_neg_eq_add]
  rw [ht]
  exact ⟨h1, h2, rfl, h3⟩

end Orth

/-! ### 3. The two-hand instance over `ℝ` -/

section Pair

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `K = [[0, -Tᵀ],[T, 0]]`. -/
def pairK (T : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 0 (-Tᵀ) T 0
/-- `X = [[0, Tᵀ],[T, 0]]` (the swap, as in `MeetingGivesMass.swapX`, here over `ℝ`). -/
def pairX (T : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 0 Tᵀ T 0
/-- `U = diag(A, B)`. -/
def pairU (A B : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks A 0 0 B
/-- `Z = diag(1, -1)`, the hand chirality. -/
def pairZ : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 0 0 (-1)

theorem pairK_sq (T : Matrix n n ℝ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1) :
    pairK T * pairK T = -1 := by
  simp [pairK, Matrix.fromBlocks_multiply, h1, h2, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_neg]

theorem pairX_sq (T : Matrix n n ℝ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1) :
    pairX T * pairX T = 1 := by
  simp [pairX, Matrix.fromBlocks_multiply, h1, h2, ← Matrix.fromBlocks_one]

theorem pairK_transpose (T : Matrix n n ℝ) : (pairK T)ᵀ = -pairK T := by
  simp [pairK, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

theorem pairU_transpose (A B : Matrix n n ℝ) : (pairU A B)ᵀ = pairU Aᵀ Bᵀ := by
  simp [pairU, Matrix.fromBlocks_transpose]

theorem pairU_orth (A B : Matrix n n ℝ) (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (pairU A B)ᵀ * pairU A B = 1 := by
  simp [pairU, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hA, hB,
    ← Matrix.fromBlocks_one]

/-- `K U = Uᵀ K` from `T A Tᵀ = Bᵀ` and the orthogonality of `T`. -/
theorem pairK_inverts (T A B : Matrix n n ℝ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1)
    (hconj : T * A * Tᵀ = Bᵀ) :
    pairK T * pairU A B = (pairU A B)ᵀ * pairK T := by
  have e1 : T * A = Bᵀ * T := by
    calc T * A = T * A * (Tᵀ * T) := by rw [h1, Matrix.mul_one]
      _ = (T * A * Tᵀ) * T := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * T := by rw [hconj]
  have e2 : Tᵀ * B = Aᵀ * Tᵀ := by
    have h := congrArg Matrix.transpose hconj
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h
    calc Tᵀ * B = Tᵀ * (T * (Aᵀ * Tᵀ)) := by rw [h]
      _ = (Tᵀ * T) * (Aᵀ * Tᵀ) := by rw [Matrix.mul_assoc]
      _ = Aᵀ * Tᵀ := by rw [h1, Matrix.one_mul]
  simp [pairK, pairU, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, e1, e2]

theorem pairK_eq_XZ (T : Matrix n n ℝ) : pairK T = pairX T * pairZ := by
  simp [pairK, pairX, pairZ, Matrix.fromBlocks_multiply]

theorem X_K_anticomm (T : Matrix n n ℝ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1) :
    pairX T * pairK T = -(pairK T * pairX T) := by
  simp [pairK, pairX, Matrix.fromBlocks_multiply, h1, h2, Matrix.fromBlocks_neg]

/-- `X U = Uᵀ X` as well (the symmetric swap also inverts `U`). -/
theorem pairX_inverts (T A B : Matrix n n ℝ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1)
    (hconj : T * A * Tᵀ = Bᵀ) :
    pairX T * pairU A B = (pairU A B)ᵀ * pairX T := by
  have e1 : T * A = Bᵀ * T := by
    calc T * A = T * A * (Tᵀ * T) := by rw [h1, Matrix.mul_one]
      _ = (T * A * Tᵀ) * T := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * T := by rw [hconj]
  have e2 : Tᵀ * B = Aᵀ * Tᵀ := by
    have h := congrArg Matrix.transpose hconj
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h
    calc Tᵀ * B = Tᵀ * (T * (Aᵀ * Tᵀ)) := by rw [h]
      _ = (Tᵀ * T) * (Aᵀ * Tᵀ) := by rw [Matrix.mul_assoc]
      _ = Aᵀ * Tᵀ := by rw [h1, Matrix.one_mul]
  simp [pairX, pairU, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, e1, e2]

/-- **The real pair tick.** -/
theorem pair_real_meeting (T A B : Matrix n n ℝ) (m : ℝ) (h1 : Tᵀ * T = 1) (h2 : T * Tᵀ = 1)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hconj : T * A * Tᵀ = Bᵀ) :
    Wt (Real.cos m) (Real.sin m) (pairK T) (pairU A B) *
        (Wt (Real.cos m) (Real.sin m) (pairK T) (pairU A B))ᵀ = 1 ∧
    (Wt (Real.cos m) (Real.sin m) (pairK T) (pairU A B))ᵀ *
        Wt (Real.cos m) (Real.sin m) (pairK T) (pairU A B) = 1 ∧
    Wt (Real.cos m) (Real.sin m) (pairK T) (pairU A B) +
        (Wt (Real.cos m) (Real.sin m) (pairK T) (pairU A B))ᵀ =
      Real.cos m • (pairU A B + (pairU A B)ᵀ) := by
  obtain ⟨a, b, _, c⟩ := real_meeting_orth (pairK T) (pairU A B) (Real.cos m) (Real.sin m)
    (pairU_orth A B hA hB) (pairK_sq T h1 h2) (pairK_transpose T) (pairK_inverts T A B h1 h2 hconj)
    (Real.cos_sq_add_sin_sq m)
  exact ⟨a, b, c⟩

end Pair

/-! ### 4. The repo's own pair -/

section Tower

/-- **The tower's real tick.** `U = diag(V*, V_R)`, `K = [[0, -T1ᵀ],[T1, 0]]`, `c_a² + s_a² = 1`:
`W_R = (cos m - sin m K) U` is orthogonal and `W_R + W_Rᵀ = cos m (U + Uᵀ)`. -/
theorem tower_real_meeting (cx sx cy sy cz sz m : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    Wt (Real.cos m) (Real.sin m) (pairK T1)
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz)) *
      (Wt (Real.cos m) (Real.sin m) (pairK T1)
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz)))ᵀ = 1 ∧
    (Wt (Real.cos m) (Real.sin m) (pairK T1)
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz)))ᵀ *
      Wt (Real.cos m) (Real.sin m) (pairK T1)
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz)) = 1 ∧
    Wt (Real.cos m) (Real.sin m) (pairK T1)
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz)) +
      (Wt (Real.cos m) (Real.sin m) (pairK T1)
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz)))ᵀ =
    Real.cos m • (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz) +
      (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz))ᵀ) := by
  have hn : (cx^2 + sx^2) * (cy^2 + sy^2) * (cz^2 + sz^2) = 1 := by rw [hx, hy, hz]; norm_num
  obtain ⟨t1, t2⟩ := T1_orth
  obtain ⟨a1, a2⟩ := Vs_orth cx sx cy sy cz sz
  obtain ⟨b1, b2⟩ := VsR_orth cx sx cy sy cz sz
  rw [hn, one_smul] at a1 a2 b1 b2
  exact pair_real_meeting T1 _ _ m t2 t1 a2 b2 (backward_Vs_one cx sx cy sy cz sz hn)

end Tower

/-! ### 5. The eigenphase reading on a given eigenvector -/

section Eigen

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real matrix read over `ℂ`. -/
def cM (X : Matrix n n ℝ) : Matrix n n ℂ := X.map Complex.ofRealHom

/-- **The shell on an eigenvector.** `W` real orthogonal with `W + Wᵀ = c (U + Uᵀ)`; a complex
`v ≠ 0` with `W v = e^{iω} v` and `(U + Uᵀ) v = 2 cos φ v` gives `cos ω = c cos φ`. -/
theorem real_eigen_shell (W U : Matrix n n ℝ) (c ω φ : ℝ) (v : n → ℂ) (hv0 : v ≠ 0)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1) (hsum : W + Wᵀ = c • (U + Uᵀ))
    (hW : cM W *ᵥ v = Complex.exp (ω * Complex.I) • v)
    (hU : cM (U + Uᵀ) *ᵥ v = (2 * (Real.cos φ : ℂ)) • v) :
    Real.cos ω = c * Real.cos φ := by
  have hWt : cM Wᵀ *ᵥ v = Complex.exp (-(ω * Complex.I)) • v := by
    have h1 : cM Wᵀ *ᵥ (cM W *ᵥ v) = v := by
      have : cM Wᵀ * cM W = 1 := by
        unfold cM; rw [← Matrix.map_mul, hW2]; ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [Matrix.mulVec_mulVec, this, Matrix.one_mulVec]
    rw [hW, Matrix.mulVec_smul] at h1
    have he : Complex.exp (-(ω * Complex.I)) * Complex.exp (ω * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    calc cM Wᵀ *ᵥ v
        = (Complex.exp (-(ω * Complex.I)) * Complex.exp (ω * Complex.I)) • (cM Wᵀ *ᵥ v) := by
          rw [he, one_smul]
      _ = Complex.exp (-(ω * Complex.I)) • (Complex.exp (ω * Complex.I) • (cM Wᵀ *ᵥ v)) := by
          rw [smul_smul]
      _ = Complex.exp (-(ω * Complex.I)) • v := by rw [h1]
  have h3 : cM (W + Wᵀ) *ᵥ v = (2 * (Real.cos ω : ℂ)) • v := by
    have : cM (W + Wᵀ) = cM W + cM Wᵀ := by unfold cM; ext i j; simp
    rw [this, Matrix.add_mulVec, hW, hWt, ← add_smul, MeetingGivesMass.exp_add_exp_neg]
  have h4 : cM (W + Wᵀ) *ᵥ v = (2 * (c : ℂ) * (Real.cos φ : ℂ)) • v := by
    have : cM (c • (U + Uᵀ)) = (c : ℂ) • cM (U + Uᵀ) := by
      unfold cM; ext i j; simp; ring
    rw [hsum, this, Matrix.smul_mulVec, hU, smul_smul]; congr 1; ring
  rw [h3] at h4
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv0 (funext hcon)
  have h5 := congrFun h4 i
  simp only [Pi.smul_apply, smul_eq_mul] at h5
  have h6 := mul_right_cancel₀ hi h5
  have h7 : (Real.cos ω : ℂ) = (c : ℂ) * (Real.cos φ : ℂ) := by linear_combination (1 / 2 : ℂ) * h6
  exact_mod_cast h7

/-- The tower's own real tick on an eigenvector of `U + Uᵀ`: `cos ω = cos m cos φ`. -/
theorem tower_real_shell (cx sx cy sy cz sz m ω φ : ℝ)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1)
    (v : (Fin 4 ⊕ Fin 4) ⊕ (Fin 4 ⊕ Fin 4) → ℂ) (hv0 : v ≠ 0)
    (hW : cM (Wt (Real.cos m) (Real.sin m) (pairK T1)
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz))) *ᵥ v =
        Complex.exp (ω * Complex.I) • v)
    (hU : cM (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz) +
        (pairU (Vs cx sx cy sy cz sz) (VsR cx sx cy sy cz sz))ᵀ) *ᵥ v =
        (2 * (Real.cos φ : ℂ)) • v) :
    Real.cos ω = Real.cos m * Real.cos φ := by
  obtain ⟨a, b, c⟩ := tower_real_meeting cx sx cy sy cz sz m hx hy hz
  exact real_eigen_shell _ _ (Real.cos m) ω φ v hv0 a b c hW hU

end Eigen

end Physics.Matter.RealMeeting
