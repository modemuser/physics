import Mathlib
import Physics.SpaceTime.SpinNeedsADivisionAlgebra
import Physics.SpaceTime.SpaceTimeNullLinks

/-!
# Radon–Hurwitz walks on the link simplices at `n = 2` (`E₁₀`) and `n = 8` (`E₁₆`)

**Records:** CRY-908
**Shows:**
- §1 **Link simplices & scattering framework (`E₁₀`, `E₁₆`):**
- `e10_link_simplex`, `e16_link_simplex`: `linkGramD 1 = 1 - J_2` (`det = -1`, `timeVec² = -2`) and `linkGramD 7 = 1 - J_8` (`det = -7`, `timeVec² = -56`).
- General `S2m`, `Rev`, `stage` algebra (`S2m_sq`, `S2m_symm`, `Rev_sq`, `Rev_symm`, `Rev_D2_Rev`).
- §2 **`n = 2` walk on the 2-link / 4-link simplex (`E₁₀`):**
- `V2 c s = Rev 2 * stage (F2 c s) (F2 c s) * S2m 2` with `F2 c s = c • 1 - s • Lc` and `B2 = A2(-s)ᵀ`.
**Does not show:**
- The forward null-link simplex geometry `linkGramD d = 1 - J` at `d = 1` (`E₁₀`, `n = 2`) and `d = 7` (`E₁₆`, `n = 8`) from `SpaceTimeNullLinks`.
- The explicit division-algebra left-turn matrices `complexLInt 0` (`n = 2`) and `octLInt a` (`a : Fin 7`, `n = 8`) from `SpinNeedsADivisionAlgebra`, and the combined-step ansatz `V_{2m} = Rev_{m} * diag(A, B) * S_{2m}` with `S_{2m} = (1 / m) J_{2m} - I_{2m}` (`m = 2, 8`) and `B(c, s) = A(c, -s)ᵀ`.
- Classification of all `2520` spectral classes of `S₇` at arbitrary momenta (checked numerically in `computation script`).
- Explicit eigenspace decomposition (`9`-dim `+1` vs `7`-dim `-1`, `Spin(7)` spinor + `SO(7)` vector) of `V8` at `k ≠ 0`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.RadonHurwitzWalks

open Matrix Finset
open Physics.SpaceTime.SpinNeedsADivisionAlgebra
open Physics.SpaceTime.SpaceTimeNullLinks
open Physics.Particles.E10126AndE11E12GravityLine (pairE)

noncomputable section

/-! ## §1 Simplex of links (`E₁₀`, `E₁₆`) and generic block / scattering operators -/

/-- At `E₁₀` (`d = 1`), the two forward null links have Gram matrix `1 - J_2`, determinant `-1`,
and time vector norm² `-2`. -/
theorem e10_link_simplex :
    linkGramD 1 = 1 - Matrix.of (fun _ _ : Fin 2 => (1 : ℤ)) ∧
    (linkGramD 1).det = -1 ∧
    pairE 10 (timeVec 1) (timeVec 1) = -2 :=
  ⟨linkGramD_eq_one_sub_J 1, det_linkGramD 1, timeVec_square 1⟩

/-- At `E₁₆` (`d = 7`), the eight forward null links have Gram matrix `1 - J_8`, determinant `-7`,
and time vector norm² `-56`. -/
theorem e16_link_simplex :
    linkGramD 7 = 1 - Matrix.of (fun _ _ : Fin 8 => (1 : ℤ)) ∧
    (linkGramD 7).det = -7 ∧
    pairE 16 (timeVec 7) (timeVec 7) = -56 :=
  ⟨linkGramD_eq_one_sub_J 7, det_linkGramD 7, timeVec_square 7⟩

/-- All-ones `2m × 2m` matrix over `ℝ`. -/
def J2m (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun _ _ => 1

/-- Simplex scattering matrix `S_{2m} = (1 / m) J_{2m} - I_{2m}` (`m ≠ 0`). -/
def S2m (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  (1 / (m : ℝ)) • J2m m - 1

/-- Block reversal swapping forward (`inl`) and backward (`inr`) links. -/
def Rev (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 1 1 0

/-- Block diagonal matrix `diag(X, Y)`. -/
def D2 {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks X 0 0 Y

lemma J2m_mul_J2m (m : ℕ) : J2m m * J2m m = (2 * (m : ℝ)) • J2m m := by
  ext i j
  simp [J2m, Matrix.mul_apply, Finset.card_univ, Fintype.card_fin]
  ring

theorem S2m_sq (m : ℕ) [NeZero m] : S2m m * S2m m = 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [S2m, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, J2m_mul_J2m, smul_smul]
  ext i j
  by_cases hij : i = j <;>
    simp [J2m, Matrix.one_apply, hij] <;>
    field_simp <;>
    ring

theorem S2m_symm (m : ℕ) : (S2m m)ᵀ = S2m m := by
  ext i j
  simp [S2m, J2m, Matrix.one_apply, Matrix.transpose_apply, eq_comm]

theorem Rev_sq (m : ℕ) : Rev m * Rev m = 1 := by
  simp [Rev, Matrix.fromBlocks_multiply]

theorem Rev_symm (m : ℕ) : (Rev m)ᵀ = Rev m := by
  simp [Rev, Matrix.fromBlocks_transpose]

theorem D2_mul {m : ℕ} (X Y X' Y' : Matrix (Fin m) (Fin m) ℝ) :
    D2 X Y * D2 X' Y' = D2 (X * X') (Y * Y') := by
  simp [D2, Matrix.fromBlocks_multiply]

theorem D2_transpose {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) :
    (D2 X Y)ᵀ = D2 Xᵀ Yᵀ := by
  simp [D2, Matrix.fromBlocks_transpose]

theorem D2_smul_one {m : ℕ} (a : ℝ) :
    D2 (a • (1 : Matrix (Fin m) (Fin m) ℝ)) (a • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      a • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [D2, Matrix.fromBlocks, Matrix.one_apply]

theorem Rev_D2_Rev {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) :
    Rev m * D2 X Y * Rev m = D2 Y X := by
  simp [Rev, D2, Matrix.fromBlocks_multiply]

/-! ### Taylor helper bounds (`cos x - 1`, `sin x - x`) and orthogonal entry lemmas -/

private lemma abs_cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  have h1 : Real.cos x - 1 = -2 * (Real.sin (x / 2)) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have hsq : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    linarith
  rw [h1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hs2 : |Real.sin (x / 2)| ^ 2 ≤ (x / 2) ^ 2 := by
    calc |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hs 2
      _ = (x / 2) ^ 2 := sq_abs (x / 2)
  linarith

private lemma abs_sin_sub_id_le_pos {x : ℝ} (hx : 0 < x) : |Real.sin x - x| ≤ x ^ 3 / 2 := by
  let f : ℝ → ℝ := fun t => Real.sin t - t
  have hcont : ContinuousOn f (Set.Icc 0 x) :=
    (Real.continuous_sin.sub continuous_id).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt f (Real.cos t - 1) t := fun t _ =>
    (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
  obtain ⟨c, ⟨hc0, hcx⟩, hmv⟩ := exists_hasDerivAt_eq_slope f (fun t => Real.cos t - 1) hx hcont hderiv
  simp only [f, Real.sin_zero, sub_zero] at hmv
  have hdiff : Real.sin x - x = (Real.cos c - 1) * x := by
    have hxne : x ≠ 0 := ne_of_gt hx
    field_simp [hxne] at hmv
    linarith
  rw [hdiff, abs_mul, abs_of_pos hx]
  have hc2 : c ^ 2 ≤ x ^ 2 := by nlinarith
  calc |Real.cos c - 1| * x ≤ (c ^ 2 / 2) * x :=
        mul_le_mul_of_nonneg_right (abs_cos_sub_one_le c) (le_of_lt hx)
    _ ≤ (x ^ 2 / 2) * x := by nlinarith
    _ = x ^ 3 / 2 := by ring

private lemma abs_sin_sub_id_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 2 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxpos : 0 < -x := neg_pos.mpr hx
    have h := abs_sin_sub_id_le_pos hxpos
    rw [Real.sin_neg] at h
    have hrew : |-Real.sin x - -x| = |Real.sin x - x| := by
      rw [show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg]
    have hpow : (-x) ^ 3 / 2 = |x| ^ 3 / 2 := by rw [abs_of_neg hx]
    rwa [hrew, hpow] at h
  · simp
  · simpa [abs_of_pos hx] using abs_sin_sub_id_le_pos hx

private lemma abs_sin_half_sub_le (k : ℝ) : |Real.sin (k / 2) - k / 2| ≤ |k| ^ 3 / 16 := by
  have h := abs_sin_sub_id_le (k / 2)
  have h1 : |k / 2| ^ 3 / 2 = |k| ^ 3 / 16 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  linarith

private lemma abs_cos_half_sub_one_le (k : ℝ) : |Real.cos (k / 2) - 1| ≤ k ^ 2 / 8 := by
  have h := abs_cos_sub_one_le (k / 2)
  have h1 : (k / 2) ^ 2 / 2 = k ^ 2 / 8 := by ring
  linarith

private lemma abs_entry_le_one_of_orth {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) (i j : Fin m) : |Q i j| ≤ 1 := by
  have hjj := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j j) hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
  have hsq : Q i j * Q i j ≤ 1 := by
    rw [← hjj]
    exact Finset.single_le_sum (f := fun r => Q r j * Q r j)
      (fun r _ => mul_self_nonneg (Q r j)) (Finset.mem_univ i)
  have hsq' : (Q i j) ^ 2 ≤ 1 ^ 2 := by linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq' (by norm_num))

private lemma orth_from_skew_sq {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (hsq : L * L = -1) (ht : Lᵀ = -L) (c s : ℝ) :
    (c • 1 - s • L) * (c • 1 - s • L)ᵀ = (c ^ 2 + s ^ 2) • 1 := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    ht, smul_neg, sub_neg_eq_add]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hsq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, Matrix.one_apply]
  ring

/-! ## §2 `n = 2` walk on the 2-link / 4-link simplex (`E₁₀`) and 1D Weyl equation -/

/-- Real `2 × 2` complex structure `L₀` cast from `SpinNeedsADivisionAlgebra.complexLInt 0`. -/
def Lc : Matrix (Fin 2) (Fin 2) ℝ :=
  (complexLInt 0).map (Int.castRingHom ℝ)

private lemma intMap_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (-A).map (Int.castRingHom ℝ) = -(A.map (Int.castRingHom ℝ)) := by
  ext i j; simp

theorem Lc_sq : Lc * Lc = -1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) (complexLInt_sq 0)
  rw [Matrix.map_mul, intMap_neg] at h
  simpa [Lc] using h

theorem Lc_transpose : Lcᵀ = -Lc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lc, complexLInt, Matrix.transpose_apply]

/-- Forward directional turn on `ℂ ≃ ℝ²`: `F₂(c, s) = c I₂ - s Lc`. -/
def F2 (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  c • 1 - s • Lc

theorem F2_transpose (c s : ℝ) : (F2 c s)ᵀ = F2 c (-s) := by
  rw [F2, F2, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, Lc_transpose, smul_neg, neg_smul, sub_neg_eq_add]

theorem F2_mul_T (c s : ℝ) : F2 c s * (F2 c s)ᵀ = (c ^ 2 + s ^ 2) • 1 :=
  orth_from_skew_sq Lc Lc_sq Lc_transpose c s

theorem T_mul_F2 (c s : ℝ) : (F2 c s)ᵀ * F2 c s = (c ^ 2 + s ^ 2) • 1 := by
  calc (F2 c s)ᵀ * F2 c s
      = F2 c (-s) * (F2 c (-s))ᵀ := by rw [F2_transpose, F2_transpose, neg_neg]
    _ = (c ^ 2 + (-s) ^ 2) • 1 := F2_mul_T c (-s)
    _ = (c ^ 2 + s ^ 2) • 1 := by ring_nf

/-- For `n = 2`, the backward block `F₂(c, s)` equals `F₂(c, -s)ᵀ`. -/
theorem B2_eq_A2T (c s : ℝ) : F2 c s = (F2 c (-s))ᵀ := by
  rw [F2_transpose, neg_neg]

/-- Combined walk step on the 4 links of `E₁₀`: `V₂(c, s) = Rev₂ diag(F₂(c, s), F₂(c, s)) S₄`. -/
def V2 (c s : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Rev 2 * D2 (F2 c s) (F2 c s) * S2m 2

theorem V2_orth (c s : ℝ) :
    V2 c s * (V2 c s)ᵀ = (c ^ 2 + s ^ 2) • 1 ∧
    (V2 c s)ᵀ * V2 c s = (c ^ 2 + s ^ 2) • 1 := by
  have hD1 : D2 (F2 c s) (F2 c s) * (D2 (F2 c s) (F2 c s))ᵀ = (c ^ 2 + s ^ 2) • 1 := by
    rw [D2_transpose, D2_mul, F2_mul_T, D2_smul_one]
  have hD2 : (D2 (F2 c s) (F2 c s))ᵀ * D2 (F2 c s) (F2 c s) = (c ^ 2 + s ^ 2) • 1 := by
    rw [D2_transpose, D2_mul, T_mul_F2, D2_smul_one]
  refine ⟨?_, ?_⟩
  · calc V2 c s * (V2 c s)ᵀ
        = Rev 2 * (D2 (F2 c s) (F2 c s) * (S2m 2 * (S2m 2)ᵀ) *
            (D2 (F2 c s) (F2 c s))ᵀ) * (Rev 2)ᵀ := by
          simp only [V2, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rev 2 * (D2 (F2 c s) (F2 c s) * (D2 (F2 c s) (F2 c s))ᵀ) * Rev 2 := by
          rw [S2m_symm, S2m_sq, Matrix.mul_one, Rev_symm]
      _ = (c ^ 2 + s ^ 2) • (Rev 2 * Rev 2) := by
          rw [hD1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (c ^ 2 + s ^ 2) • 1 := by rw [Rev_sq]
  · calc (V2 c s)ᵀ * V2 c s
        = S2m 2 * ((D2 (F2 c s) (F2 c s))ᵀ * (Rev 2 * Rev 2) * D2 (F2 c s) (F2 c s)) * S2m 2 := by
          simp only [V2, Matrix.transpose_mul, S2m_symm, Rev_symm, Matrix.mul_assoc]
      _ = S2m 2 * ((D2 (F2 c s) (F2 c s))ᵀ * D2 (F2 c s) (F2 c s)) * S2m 2 := by
          rw [Rev_sq, Matrix.mul_one]
      _ = (c ^ 2 + s ^ 2) • (S2m 2 * S2m 2) := by
          rw [hD2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (c ^ 2 + s ^ 2) • 1 := by rw [S2m_sq]

theorem V2_orthogonal {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    V2 c s * (V2 c s)ᵀ = 1 ∧ (V2 c s)ᵀ * V2 c s = 1 := by
  simpa [hcs] using V2_orth c s

private lemma D2_mul_Rev {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ) :
    D2 X Y * Rev m = Rev m * D2 Y X := by
  simp [D2, Rev, Matrix.fromBlocks_multiply]

/-- Reversal law (T2) for the `n = 2` walk: `S₄ V₂(c, -s) S₄ V₂(c, s) = (c² + s²) 1`. -/
theorem reversal_V2 (c s : ℝ) :
    S2m 2 * V2 c (-s) * S2m 2 * V2 c s = (c ^ 2 + s ^ 2) • 1 := by
  have hneg : V2 c (-s) = S2m 2 * (V2 c s)ᵀ * S2m 2 := by
    simp only [V2, Matrix.transpose_mul, S2m_symm, Rev_symm, D2_transpose, F2_transpose]
    simp only [← Matrix.mul_assoc]
    rw [S2m_sq, Matrix.one_mul, D2_mul_Rev]
  calc S2m 2 * V2 c (-s) * S2m 2 * V2 c s
      = (S2m 2 * S2m 2) * (V2 c s)ᵀ * (S2m 2 * S2m 2) * V2 c s := by
        rw [hneg]; simp only [Matrix.mul_assoc]
    _ = (V2 c s)ᵀ * V2 c s := by simp [S2m_sq]
    _ = (c ^ 2 + s ^ 2) • 1 := (V2_orth c s).2

/-- Exact polynomial annihilator of `V₂(c, s)` for all `c, s : ℝ` (without `c² + s² = 1`):
`(V₂² - (c² + s²) 1) (V₂ + V₂ᵀ - 2 c 1) = 0`. -/
theorem V2_annihilator (c s : ℝ) :
    (V2 c s * V2 c s - (c ^ 2 + s ^ 2) • 1) *
      (V2 c s + (V2 c s)ᵀ - (2 * c) • 1) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
  · fin_cases i <;> fin_cases j <;>
    simp [V2, Rev, D2, F2, Lc, complexLInt, S2m, J2m, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.transpose_apply] <;>
    ring

/-- Orthonormal `4 × 4` Walsh basis `W₂`: `inl ↦ {1_+, φ_+}` (`Rev = +1`), `inr ↦ {1_-, -φ_-}` (`Rev = -1`). -/
def W2 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    !![(1/2 : ℝ), (1/2 : ℝ); (1/2 : ℝ), (-1/2 : ℝ)]
    !![(1/2 : ℝ), (-1/2 : ℝ); (1/2 : ℝ), (1/2 : ℝ)]
    !![(1/2 : ℝ), (1/2 : ℝ); (1/2 : ℝ), (-1/2 : ℝ)]
    !![(-1/2 : ℝ), (1/2 : ℝ); (-1/2 : ℝ), (-1/2 : ℝ)]

theorem W2_orth : W2ᵀ * W2 = 1 ∧ W2 * W2ᵀ = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
    · fin_cases i <;> fin_cases j <;>
      simp [W2, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.transpose_apply] <;>
      norm_num

/-- In the Walsh basis `W₂`, `V₂(c, s)` decouples cleanly into the `Rev = +1` reflection block
`[[c, s], [s, -c]]` (flat `±1` bands when `c² + s² = 1`) and the `Rev = -1` Weyl block `F₂(c, s)`. -/
theorem W2_conj_V2 (c s : ℝ) :
    W2ᵀ * V2 c s * W2 = D2 !![c, s; s, -c] (F2 c s) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
  · fin_cases i <;> fin_cases j <;>
    simp [W2, V2, Rev, D2, F2, Lc, complexLInt, S2m, J2m, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    ring

/-- The symmetric (`Rev = +1`) block of `V₂` squares to `(c² + s²) I₂` (exact flat bands `±1`). -/
theorem V2_symm_block_sq (c s : ℝ) :
    (!![c, s; s, -c] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = (c ^ 2 + s ^ 2) • 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- The `n = 2` Weyl generator `(1/2) • Lc` squares to `-(1/4) • 1` (exact 1D cone speed `1/2`). -/
theorem Lc_half_sq : ((1 / 2 : ℝ) • Lc) * ((1 / 2 : ℝ) • Lc) = -(1 / 4 : ℝ) • 1 := by
  rw [smul_mul_smul_comm, Lc_sq, smul_neg, ← neg_smul]
  norm_num

/-- Exact small-momentum `O(k²)` error bound for the `n = 2` Weyl block `F₂(cos(k/2), sin(k/2))`
around `1 - (k / 2) • Lc` (the 1D massless Weyl equation on a line). -/
theorem F2_small_k_weyl (k : ℝ) (i j : Fin 2) :
    |F2 (Real.cos (k / 2)) (Real.sin (k / 2)) i j - (1 - (k / 2) • Lc) i j| ≤
      k ^ 2 / 8 + |k| ^ 3 / 16 := by
  have hc := abs_cos_half_sub_one_le k
  have hs := abs_sin_half_sub_le k
  have hL : |Lc i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [Lc, complexLInt]
  have hid : F2 (Real.cos (k / 2)) (Real.sin (k / 2)) i j - (1 - (k / 2) • Lc) i j =
      (Real.cos (k / 2) - 1) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j -
        (Real.sin (k / 2) - k / 2) * Lc i j := by
    simp only [F2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  have htri := abs_sub ((Real.cos (k / 2) - 1) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    ((Real.sin (k / 2) - k / 2) * Lc i j)
  have hone : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  have hm1 : |(Real.cos (k / 2) - 1) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ k ^ 2 / 8 := by
    rw [abs_mul]
    exact (mul_le_mul hc hone (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hm2 : |(Real.sin (k / 2) - k / 2) * Lc i j| ≤ |k| ^ 3 / 16 := by
    rw [abs_mul]
    exact (mul_le_mul hs hL (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  linarith

/-- Linearized `4 × 4` small-momentum step `V2_lin k = V₂(1, 0) - (k / 2) • Rev₂ D2(Lc, Lc) S₄`
agrees with `V₂(cos(k/2), sin(k/2))` to `O(k²)` everywhere (`≤ 2 * (k^2/8 + |k|^3/16)`). -/
def V2_lin (k : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Rev 2 * S2m 2 - (k / 2) • (Rev 2 * D2 Lc Lc * S2m 2)

theorem V2_small_k_weyl (k : ℝ) (i j : Fin 2 ⊕ Fin 2) :
    |V2 (Real.cos (k / 2)) (Real.sin (k / 2)) i j - V2_lin k i j| ≤
      2 * (k ^ 2 / 8 + |k| ^ 3 / 16) := by
  let E := F2 (Real.cos (k / 2)) (Real.sin (k / 2)) - (1 - (k / 2) • Lc)
  have hE : ∀ a b : Fin 2, |E a b| ≤ k ^ 2 / 8 + |k| ^ 3 / 16 := fun a b =>
    F2_small_k_weyl k a b
  have hdiff : V2 (Real.cos (k / 2)) (Real.sin (k / 2)) - V2_lin k =
      Rev 2 * D2 E E * S2m 2 := by
    ext p q
    rcases p with p | p <;> rcases q with q | q <;>
    · fin_cases p <;> fin_cases q <;>
      simp [V2, V2_lin, E, Rev, D2, S2m, J2m, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Matrix.one_apply] <;>
      ring
  rw [← Matrix.sub_apply, hdiff]
  have hB : 0 ≤ k ^ 2 / 8 + |k| ^ 3 / 16 := by positivity
  have h2 : ∀ a b x y : ℝ, |a| ≤ (2⁻¹ : ℝ) → |b| ≤ (2⁻¹ : ℝ) →
      |x| ≤ k ^ 2 / 8 + |k| ^ 3 / 16 → |y| ≤ k ^ 2 / 8 + |k| ^ 3 / 16 →
      |x * a + y * b| ≤ 2 * (k ^ 2 / 8 + |k| ^ 3 / 16) := by
    intro a b x y ha hb hx hy
    have htri := abs_add_le (x * a) (y * b)
    rw [abs_mul, abs_mul] at htri
    have hxa : |x| * |a| ≤ (k ^ 2 / 8 + |k| ^ 3 / 16) * (2⁻¹ : ℝ) :=
      mul_le_mul hx ha (abs_nonneg _) hB
    have hyb : |y| * |b| ≤ (k ^ 2 / 8 + |k| ^ 3 / 16) * (2⁻¹ : ℝ) :=
      mul_le_mul hy hb (abs_nonneg _) hB
    linarith
  rcases i with i | i <;> rcases j with j | j <;>
  · simp [Rev, D2, S2m, J2m, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
    exact h2 _ _ _ _ (by norm_num) (by norm_num) (hE _ _) (hE _ _)

/-! ## §3 `n = 8` octonion walk on the 8-link / 16-link simplex (`E₁₆`) -/

/-- The 7 real `8 × 8` octonion left-turn matrices `L₀ .. L₆` cast from
`SpinNeedsADivisionAlgebra.octLInt`. -/
def Lo (a : Fin 7) : Matrix (Fin 8) (Fin 8) ℝ :=
  (octLInt a).map (Int.castRingHom ℝ)

theorem Lo_sq (a : Fin 7) : Lo a * Lo a = -1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) (octLInt_sq a)
  rw [Matrix.map_mul, intMap_neg] at h
  simpa [Lo] using h

theorem Lo_anti {a b : Fin 7} (hab : a ≠ b) : Lo a * Lo b = -(Lo b * Lo a) := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) (octLInt_anti a b hab)
  rw [Matrix.map_mul, intMap_neg, Matrix.map_mul] at h
  simpa [Lo] using h

private theorem octLInt_skew (a : Fin 7) : (octLInt a)ᵀ = -octLInt a := by
  fin_cases a <;> decide +kernel

theorem Lo_transpose (a : Fin 7) : (Lo a)ᵀ = -Lo a := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) (octLInt_skew a)
  rw [intMap_neg] at h
  simpa [Lo, Matrix.transpose_map] using h

private theorem octLInt_row_abs_sum (a : Fin 7) (i : Fin 8) :
    ∑ j : Fin 8, |octLInt a i j| = 1 := by
  fin_cases a <;> fin_cases i <;> decide +kernel

theorem Lo_row_abs_sum (a : Fin 7) (i : Fin 8) :
    ∑ j : Fin 8, |Lo a i j| = 1 := by
  have h : ((∑ j : Fin 8, |octLInt a i j| : ℤ) : ℝ) = 1 := by
    rw [octLInt_row_abs_sum a i]; norm_num
  simpa [Lo, Matrix.map_apply, Int.cast_sum, Int.cast_abs] using h

/-- Directional turn along octonion unit `a : Fin 7`: `F_a(c, s) = c I₈ - s L_a`. -/
def Fo (a : Fin 7) (c s : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  c • 1 - s • Lo a

theorem Fo_transpose (a : Fin 7) (c s : ℝ) : (Fo a c s)ᵀ = Fo a c (-s) := by
  rw [Fo, Fo, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, Lo_transpose a, smul_neg, neg_smul, sub_neg_eq_add]

theorem Fo_mul_T (a : Fin 7) (c s : ℝ) : Fo a c s * (Fo a c s)ᵀ = (c ^ 2 + s ^ 2) • 1 :=
  orth_from_skew_sq (Lo a) (Lo_sq a) (Lo_transpose a) c s

theorem T_mul_Fo (a : Fin 7) (c s : ℝ) : (Fo a c s)ᵀ * Fo a c s = (c ^ 2 + s ^ 2) • 1 := by
  calc (Fo a c s)ᵀ * Fo a c s
      = Fo a c (-s) * (Fo a c (-s))ᵀ := by rw [Fo_transpose, Fo_transpose, neg_neg]
    _ = (c ^ 2 + (-s) ^ 2) • 1 := Fo_mul_T a c (-s)
    _ = (c ^ 2 + s ^ 2) • 1 := by ring_nf

/-- Ordered product `A_σ(c, s) = ∏_{a ∈ σ} F_a(c_a, s_a)`. -/
def A_ord (σ : List (Fin 7)) (c s : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (σ.map (fun a => Fo a (c a) (s a))).prod

/-- Reversed product `B_σ(c, s) = A_{σ.reverse}(c, s)`. -/
def B_ord (σ : List (Fin 7)) (c s : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  A_ord σ.reverse c s

/-- Scalar norm factor along list `σ`: `∏_{a ∈ σ} (c_a² + s_a²)`. -/
def listNorm (σ : List (Fin 7)) (c s : Fin 7 → ℝ) : ℝ :=
  (σ.map (fun a => c a ^ 2 + s a ^ 2)).prod

theorem B_ord_eq_A_ord_neg_transpose (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    B_ord σ c s = (A_ord σ c (-s))ᵀ := by
  induction σ with
  | nil => simp [B_ord, A_ord]
  | cons a τ ih =>
    simp only [B_ord, A_ord, List.reverse_cons, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons, Matrix.transpose_mul]
    have h1 : (A_ord τ.reverse c s) = B_ord τ c s := rfl
    change A_ord τ.reverse c s * (Fo a (c a) (s a) * 1) =
      (A_ord τ c (-s))ᵀ * (Fo a (c a) ((-s) a))ᵀ
    rw [Matrix.mul_one, h1, ih, Fo_transpose, Pi.neg_apply, neg_neg]

theorem A_ord_neg_transpose (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    A_ord σ c s = (B_ord σ c (-s))ᵀ := by
  have h := congrArg Matrix.transpose (B_ord_eq_A_ord_neg_transpose σ c (-s))
  simpa [neg_neg] using h.symm

theorem A_ord_orth (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    A_ord σ c s * (A_ord σ c s)ᵀ = listNorm σ c s • 1 ∧
    (A_ord σ c s)ᵀ * A_ord σ c s = listNorm σ c s • 1 := by
  induction σ with
  | nil => simp [A_ord, listNorm]
  | cons a τ ih =>
    simp only [A_ord, listNorm, List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · calc (Fo a (c a) (s a) * A_ord τ c s) * (Fo a (c a) (s a) * A_ord τ c s)ᵀ
          = Fo a (c a) (s a) * (A_ord τ c s * (A_ord τ c s)ᵀ) * (Fo a (c a) (s a))ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = listNorm τ c s • (Fo a (c a) (s a) * (Fo a (c a) (s a))ᵀ) := by
            rw [ih.1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = ((c a ^ 2 + s a ^ 2) * listNorm τ c s) • 1 := by
            rw [Fo_mul_T, smul_smul]; ring_nf
    · calc (Fo a (c a) (s a) * A_ord τ c s)ᵀ * (Fo a (c a) (s a) * A_ord τ c s)
          = (A_ord τ c s)ᵀ * ((Fo a (c a) (s a))ᵀ * Fo a (c a) (s a)) * A_ord τ c s := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (c a ^ 2 + s a ^ 2) • ((A_ord τ c s)ᵀ * A_ord τ c s) := by
            rw [T_mul_Fo, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = ((c a ^ 2 + s a ^ 2) * listNorm τ c s) • 1 := by
            rw [ih.2, smul_smul]

theorem listNorm_reverse (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    listNorm σ.reverse c s = listNorm σ c s := by
  unfold listNorm
  rw [List.map_reverse, List.prod_reverse]

theorem B_ord_orth (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    B_ord σ c s * (B_ord σ c s)ᵀ = listNorm σ c s • 1 ∧
    (B_ord σ c s)ᵀ * B_ord σ c s = listNorm σ c s • 1 := by
  simpa [B_ord, listNorm_reverse] using A_ord_orth σ.reverse c s

/-- Combined 16-link walk on `E₁₆` for arbitrary move ordering `σ`:
`V₈(σ, c, s) = Rev₈ diag(A_σ, B_σ) S₁₆`. -/
def V8 (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  Rev 8 * D2 (A_ord σ c s) (B_ord σ c s) * S2m 8

theorem V8_orth (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    V8 σ c s * (V8 σ c s)ᵀ = listNorm σ c s • 1 ∧
    (V8 σ c s)ᵀ * V8 σ c s = listNorm σ c s • 1 := by
  have hA := A_ord_orth σ c s
  have hB := B_ord_orth σ c s
  have hD1 : D2 (A_ord σ c s) (B_ord σ c s) * (D2 (A_ord σ c s) (B_ord σ c s))ᵀ =
      listNorm σ c s • 1 := by
    rw [D2_transpose, D2_mul, hA.1, hB.1, D2_smul_one]
  have hD2 : (D2 (A_ord σ c s) (B_ord σ c s))ᵀ * D2 (A_ord σ c s) (B_ord σ c s) =
      listNorm σ c s • 1 := by
    rw [D2_transpose, D2_mul, hA.2, hB.2, D2_smul_one]
  refine ⟨?_, ?_⟩
  · calc V8 σ c s * (V8 σ c s)ᵀ
        = Rev 8 * (D2 (A_ord σ c s) (B_ord σ c s) * (S2m 8 * S2m 8) *
            (D2 (A_ord σ c s) (B_ord σ c s))ᵀ) * (Rev 8)ᵀ := by
          simp only [V8, Matrix.transpose_mul, S2m_symm, Matrix.mul_assoc]
      _ = Rev 8 * (D2 (A_ord σ c s) (B_ord σ c s) * (D2 (A_ord σ c s) (B_ord σ c s))ᵀ) *
            Rev 8 := by
          rw [S2m_sq, Matrix.mul_one, Rev_symm]
      _ = listNorm σ c s • (Rev 8 * Rev 8) := by
          rw [hD1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = listNorm σ c s • 1 := by rw [Rev_sq]
  · calc (V8 σ c s)ᵀ * V8 σ c s
        = S2m 8 * ((D2 (A_ord σ c s) (B_ord σ c s))ᵀ * (Rev 8 * Rev 8) *
            D2 (A_ord σ c s) (B_ord σ c s)) * S2m 8 := by
          simp only [V8, Matrix.transpose_mul, S2m_symm, Rev_symm, Matrix.mul_assoc]
      _ = S2m 8 * ((D2 (A_ord σ c s) (B_ord σ c s))ᵀ * D2 (A_ord σ c s) (B_ord σ c s)) *
            S2m 8 := by
          rw [Rev_sq, Matrix.mul_one]
      _ = listNorm σ c s • (S2m 8 * S2m 8) := by
          rw [hD2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = listNorm σ c s • 1 := by rw [S2m_sq]

theorem V8_orthogonal (σ : List (Fin 7)) {c s : Fin 7 → ℝ}
    (hcs : ∀ a ∈ σ, c a ^ 2 + s a ^ 2 = 1) :
    V8 σ c s * (V8 σ c s)ᵀ = 1 ∧ (V8 σ c s)ᵀ * V8 σ c s = 1 := by
  have hn : listNorm σ c s = 1 := by
    unfold listNorm
    exact List.prod_eq_one fun x hx => by
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact hcs a ha
  simpa [hn] using V8_orth σ c s

/-- Reversal law (T2) for `n = 8` under ANY move ordering `σ`:
`S₁₆ V₈(σ, c, -s) S₁₆ V₈(σ, c, s) = listNorm σ c s • 1`. -/
theorem reversal_V8 (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    S2m 8 * V8 σ c (-s) * S2m 8 * V8 σ c s = listNorm σ c s • 1 := by
  have hneg : V8 σ c (-s) = S2m 8 * (V8 σ c s)ᵀ * S2m 8 := by
    have hAT : (B_ord σ c s)ᵀ = A_ord σ c (-s) := by
      rw [B_ord_eq_A_ord_neg_transpose, Matrix.transpose_transpose]
    have hBT : (A_ord σ c s)ᵀ = B_ord σ c (-s) := by
      rw [A_ord_neg_transpose, Matrix.transpose_transpose]
    simp only [V8, Matrix.transpose_mul, S2m_symm, Rev_symm, D2_transpose]
    simp only [← Matrix.mul_assoc]
    rw [S2m_sq, Matrix.one_mul, D2_mul_Rev, hAT, hBT]
  calc S2m 8 * V8 σ c (-s) * S2m 8 * V8 σ c s
      = (S2m 8 * S2m 8) * (V8 σ c s)ᵀ * (S2m 8 * S2m 8) * V8 σ c s := by
        rw [hneg]; simp only [Matrix.mul_assoc]
    _ = (V8 σ c s)ᵀ * V8 σ c s := by simp [S2m_sq]
    _ = listNorm σ c s • 1 := (V8_orth σ c s).2

/-! ### Exact `n = 8` small-momentum `O(k)` Weyl analogue (order-independent through `O(k)`) -/

/-- The 7D Clifford/Weyl generator on `ℝ⁸`: `H₇(k) = ∑ a, (k_a / 2) L_a`. -/
def H7 (k : Fin 7 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ a : Fin 7, (k a / 2) • Lo a

theorem H7_transpose (k : Fin 7 → ℝ) : (H7 k)ᵀ = -H7 k := by
  unfold H7
  rw [transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.transpose_smul, Lo_transpose, smul_neg]

/-- The exact `n = 8` analogue of the 1D Weyl square:
`H₇(k)² = -((∑ a, k_a²) / 4) I₈` (`Cl(0,7)` isotropic cone with speed `1/2`). -/
theorem H7_sq (k : Fin 7 → ℝ) :
    H7 k * H7 k = (-(∑ a : Fin 7, k a ^ 2) / 4) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  unfold H7
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hsplit2 : (∑ a : Fin 7, ∑ b : Fin 7, ((k a / 2) * (k b / 2)) • (Lo a * Lo b)) =
      (∑ a : Fin 7, ((k a / 2) * (k a / 2)) • (Lo a * Lo a)) +
      (∑ a : Fin 7, ∑ b : Fin 7,
        (if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
          else ((k a / 2) * (k b / 2)) • (Lo a * Lo b))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpt : ((k a / 2) * (k a / 2)) • (Lo a * Lo a) +
        (∑ b : Fin 7, (if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
          else ((k a / 2) * (k b / 2)) • (Lo a * Lo b))) =
        ∑ b : Fin 7, ((k a / 2) * (k b / 2)) • (Lo a * Lo b) := by
      rw [← Finset.add_sum_erase (f := fun b => if a = b then 0 else ((k a / 2) * (k b / 2)) • (Lo a * Lo b))
        Finset.univ (Finset.mem_univ a)]
      simp only [ite_true, zero_add]
      have her : (∑ x ∈ Finset.univ.erase a,
          if a = x then (0 : Matrix (Fin 8) (Fin 8) ℝ)
          else ((k a / 2) * (k x / 2)) • (Lo a * Lo x)) =
          ∑ x ∈ Finset.univ.erase a, ((k a / 2) * (k x / 2)) • (Lo a * Lo x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : a ≠ x := (Finset.mem_erase.mp hx).1.symm
        simp [hne]
      rw [her, Finset.add_sum_erase (f := fun x => ((k a / 2) * (k x / 2)) • (Lo a * Lo x))
        Finset.univ (Finset.mem_univ a)]
    exact hpt.symm
  rw [hsplit2]
  have hoff : (∑ a : Fin 7, ∑ b : Fin 7,
      (if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
        else ((k a / 2) * (k b / 2)) • (Lo a * Lo b))) = 0 := by
    have hS_comm : (∑ a : Fin 7, ∑ b : Fin 7,
        (if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
          else ((k a / 2) * (k b / 2)) • (Lo a * Lo b))) =
        ∑ b : Fin 7, ∑ a : Fin 7,
        (if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
          else ((k a / 2) * (k b / 2)) • (Lo a * Lo b)) := Finset.sum_comm
    have hS_neg : (∑ b : Fin 7, ∑ a : Fin 7,
        (if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
          else ((k a / 2) * (k b / 2)) • (Lo a * Lo b))) =
        -(∑ a : Fin 7, ∑ b : Fin 7,
        (if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
          else ((k a / 2) * (k b / 2)) • (Lo a * Lo b))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hab : a = b
      · subst hab; simp
      · have hne : b ≠ a := Ne.symm hab
        simp only [hab, hne, ite_false]
        rw [Lo_anti hne, smul_neg, neg_neg, mul_comm (k b / 2)]
    have hsumEq := hS_comm.trans hS_neg
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) hsumEq
    rw [Matrix.neg_apply] at hij
    have hz : (∑ a : Fin 7, ∑ b : Fin 7,
        if a = b then (0 : Matrix (Fin 8) (Fin 8) ℝ)
        else ((k a / 2) * (k b / 2)) • (Lo a * Lo b)) i j = 0 := by
      linarith
    simpa [Matrix.zero_apply] using hz
  rw [hoff, add_zero]
  ext i j
  simp only [Lo_sq, Matrix.sum_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
    smul_eq_mul, Fin.sum_univ_seven]
  split_ifs <;> ring

/-- Helper: `A_ord σ (cos(k/2)) (sin(k/2)) - 1` entrywise bound `(σ.map (fun a => |k a|)).sum`. -/
private lemma A_ord_sub_one_le (σ : List (Fin 7)) (k : Fin 7 → ℝ) (hk : ∀ a, |k a| ≤ 1)
    (i j : Fin 8) :
    |(A_ord σ (fun a => Real.cos (k a / 2)) (fun a => Real.sin (k a / 2)) - 1) i j| ≤
      (σ.map (fun a => |k a|)).sum := by
  let c : Fin 7 → ℝ := fun a => Real.cos (k a / 2)
  let s : Fin 7 → ℝ := fun a => Real.sin (k a / 2)
  have hcs : ∀ a, c a ^ 2 + s a ^ 2 = 1 := fun a => by
    dsimp [c, s]; exact Real.cos_sq_add_sin_sq (k a / 2)
  induction σ generalizing i j with
  | nil => simp [A_ord]
  | cons a τ ih =>
    let Q := A_ord τ c s
    have hQorth : Qᵀ * Q = 1 := by
      have h := (A_ord_orth τ c s).2
      have hnorm : listNorm τ c s = 1 := by
        unfold listNorm
        exact List.prod_eq_one fun x hx => by
          rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
          exact hcs b
      simpa [Q, hnorm] using h
    have hLQorth : (Lo a * Q)ᵀ * (Lo a * Q) = 1 := by
      calc (Lo a * Q)ᵀ * (Lo a * Q)
          = Qᵀ * ((Lo a)ᵀ * Lo a) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Qᵀ * (1 : Matrix (Fin 8) (Fin 8) ℝ) * Q := by
            rw [Lo_transpose, neg_mul, Lo_sq, neg_neg]
        _ = 1 := by simpa using hQorth
    have hQij : |Q i j| ≤ 1 := abs_entry_le_one_of_orth hQorth i j
    have hLQij : |(Lo a * Q) i j| ≤ 1 := abs_entry_le_one_of_orth hLQorth i j
    have hFstep : A_ord (a :: τ) c s - 1 =
        (c a - 1) • Q - s a • (Lo a * Q) + (Q - 1) := by
      simp only [A_ord, List.map_cons, List.prod_cons, Fo, Q]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hFstep]
    have hca : |c a - 1| ≤ k a ^ 2 / 8 := abs_cos_half_sub_one_le (k a)
    have hsa : |s a| ≤ |k a| / 2 := by
      have := Real.abs_sin_le_abs (x := k a / 2)
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    have hka2 : k a ^ 2 ≤ |k a| := by
      rw [← sq_abs (k a)]
      nlinarith [abs_nonneg (k a), hk a]
    have hterm1 : |((c a - 1) • Q - s a • (Lo a * Q)) i j| ≤ |k a| := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hm1 : |(c a - 1) * Q i j| ≤ k a ^ 2 / 8 := by
        rw [abs_mul]; exact (mul_le_mul hca hQij (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hm2 : |s a * (Lo a * Q) i j| ≤ |k a| / 2 := by
        rw [abs_mul]; exact (mul_le_mul hsa hLQij (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have hsub := abs_sub ((c a - 1) * Q i j) (s a * (Lo a * Q) i j)
      linarith [hca, hka2, hm1, hm2, hsub, abs_nonneg (k a)]
    have htri := abs_add_le (((c a - 1) • Q - s a • (Lo a * Q)) i j) ((Q - 1) i j)
    have hsum : ((a :: τ).map (fun b => |k b|)).sum = |k a| + (τ.map (fun b => |k b|)).sum := by
      simp
    rw [Matrix.add_apply, hsum]
    linarith [ih i j]

private lemma A_ord_list_small_k_aux (L : List (Fin 7)) (hnd : L.Nodup) (k : Fin 7 → ℝ)
    (hk : ∀ a, |k a| ≤ 1) (i j : Fin 8) :
    |(A_ord L (fun a => Real.cos (k a / 2)) (fun a => Real.sin (k a / 2)) -
        (1 - (L.map (fun a => (k a / 2) • Lo a)).sum)) i j| ≤
      (L.map (fun a => (3 / 16 : ℝ) * k a ^ 2 + (|k a| / 2) * (∑ b : Fin 7, |k b|))).sum := by
  let c : Fin 7 → ℝ := fun a => Real.cos (k a / 2)
  let s : Fin 7 → ℝ := fun a => Real.sin (k a / 2)
  have hcs : ∀ a, c a ^ 2 + s a ^ 2 = 1 := fun a => by
    dsimp [c, s]; exact Real.cos_sq_add_sin_sq (k a / 2)
  induction L generalizing i j with
  | nil => simp [A_ord]
  | cons a τ ih =>
    have hndτ : τ.Nodup := (List.nodup_cons.mp hnd).2
    let Q := A_ord τ c s
    let H := (τ.map (fun b => (k b / 2) • Lo b)).sum
    have hQorth : Qᵀ * Q = 1 := by
      have h := (A_ord_orth τ c s).2
      have hnorm : listNorm τ c s = 1 := by
        unfold listNorm
        exact List.prod_eq_one fun x hx => by
          rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
          exact hcs b
      simpa [Q, hnorm] using h
    have hLQorth : (Lo a * Q)ᵀ * (Lo a * Q) = 1 := by
      calc (Lo a * Q)ᵀ * (Lo a * Q)
          = Qᵀ * ((Lo a)ᵀ * Lo a) * Q := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [Lo_transpose, neg_mul, Lo_sq, neg_neg]
        _ = 1 := by simpa using hQorth
    have hQij : |Q i j| ≤ 1 := abs_entry_le_one_of_orth hQorth i j
    have hLQij : |(Lo a * Q) i j| ≤ 1 := abs_entry_le_one_of_orth hLQorth i j
    have hstep : A_ord (a :: τ) c s - (1 - ((a :: τ).map (fun b => (k b / 2) • Lo b)).sum) =
        (Q - (1 - H)) + (c a - 1) • Q - (s a - k a / 2) • (Lo a * Q) -
          (k a / 2) • (Lo a * (Q - 1)) := by
      simp only [A_ord, List.map_cons, List.prod_cons, List.sum_cons, Fo, Q, H]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.mul_one]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hca : |(c a - 1) * Q i j| ≤ k a ^ 2 / 8 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_cos_half_sub_one_le (k a)) hQij (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hsa : |(s a - k a / 2) * (Lo a * Q) i j| ≤ k a ^ 2 / 16 := by
      have h1 : |s a - k a / 2| ≤ |k a| ^ 3 / 16 := abs_sin_half_sub_le (k a)
      have h2 : |k a| ^ 3 ≤ k a ^ 2 := by
        rw [← sq_abs (k a)]
        have : |k a| ^ 3 = |k a| ^ 2 * |k a| := by ring
        rw [this]
        exact mul_le_of_le_one_right (sq_nonneg _) (hk a)
      rw [abs_mul]
      exact (mul_le_mul (h1.trans (div_le_div_of_nonneg_right h2 (by norm_num)))
        hLQij (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hsumτ : (τ.map (fun b => |k b|)).sum ≤ ∑ b : Fin 7, |k b| := by
      rw [← List.sum_toFinset (fun b => |k b|) hndτ]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
    have hLQ1 : |(Lo a * (Q - 1)) i j| ≤ ∑ b : Fin 7, |k b| := by
      rw [Matrix.mul_apply]
      calc |∑ r : Fin 8, Lo a i r * (Q - 1) r j|
          ≤ ∑ r : Fin 8, |Lo a i r * (Q - 1) r j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin 8, |Lo a i r| * |(Q - 1) r j| := by simp_rw [abs_mul]
        _ ≤ ∑ r : Fin 8, |Lo a i r| * (∑ b : Fin 7, |k b|) := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact mul_le_mul_of_nonneg_left
              ((A_ord_sub_one_le τ k hk r j).trans hsumτ) (abs_nonneg _)
        _ = (∑ r : Fin 8, |Lo a i r|) * (∑ b : Fin 7, |k b|) := (Finset.sum_mul _ _ _).symm
        _ = ∑ b : Fin 7, |k b| := by rw [Lo_row_abs_sum a i, one_mul]
    have hkQ1 : |(k a / 2) * (Lo a * (Q - 1)) i j| ≤ (|k a| / 2) * (∑ b : Fin 7, |k b|) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hLQ1 (by positivity)
    rw [hstep]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have htri1 := abs_sub (Q i j - ((1 : Matrix (Fin 8) (Fin 8) ℝ) i j - H i j) + (c a - 1) * Q i j - (s a - k a / 2) * (Lo a * Q) i j)
      ((k a / 2) * (Lo a * (Q - 1)) i j)
    have htri2 := abs_sub (Q i j - ((1 : Matrix (Fin 8) (Fin 8) ℝ) i j - H i j) + (c a - 1) * Q i j) ((s a - k a / 2) * (Lo a * Q) i j)
    have htri3 := abs_add_le (Q i j - ((1 : Matrix (Fin 8) (Fin 8) ℝ) i j - H i j)) ((c a - 1) * Q i j)
    have hih : |Q i j - ((1 : Matrix (Fin 8) (Fin 8) ℝ) i j - H i j)| ≤
        (τ.map (fun a => (3 / 16 : ℝ) * k a ^ 2 + |k a| / 2 * ∑ b : Fin 7, |k b|)).sum := by
      simpa [Q, H, Matrix.sub_apply] using ih hndτ i j
    simp only [List.map_cons, List.sum_cons]
    linarith [htri1, htri2, htri3, hih, hca, hsa, hkQ1]

/-- Order-independent small-momentum `O(‖k‖²)` entrywise bound for `A_σ(cos(k/2), sin(k/2))`:
for every permutation-list `σ : List (Fin 7)` (`σ.Nodup`, `σ.length = 7`) and `∀ a, |k a| ≤ 1`,
`|((A_σ - (1 - H₇(k))) i j)| ≤ 4 ∑ a, k_a²`. -/
theorem A_ord_small_k (σ : List (Fin 7)) (hnd : σ.Nodup) (hlen : σ.length = 7)
    (k : Fin 7 → ℝ) (hk : ∀ a, |k a| ≤ 1) (i j : Fin 8) :
    |(A_ord σ (fun a => Real.cos (k a / 2)) (fun a => Real.sin (k a / 2)) -
        (1 - H7 k)) i j| ≤
      4 * ∑ a : Fin 7, k a ^ 2 := by
  have huniv : σ.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen]; simp)
  have hmap : (σ.map (fun a => (k a / 2) • Lo a)).sum = H7 k := by
    rw [← List.sum_toFinset (fun a => (k a / 2) • Lo a) hnd, huniv]
    rfl
  rw [← hmap]
  have h1 := A_ord_list_small_k_aux σ hnd k hk i j
  have h2 : (σ.map (fun a => (3 / 16 : ℝ) * k a ^ 2 + (|k a| / 2) * (∑ b : Fin 7, |k b|))).sum ≤
      ∑ a : Fin 7, ((3 / 16 : ℝ) * k a ^ 2 + (|k a| / 2) * (∑ b : Fin 7, |k b|)) := by
    rw [← List.sum_toFinset _ hnd]
    exact Finset.sum_le_univ_sum_of_nonneg fun a => by positivity
  have hcs : (∑ b : Fin 7, |k b|) ^ 2 ≤ 7 * ∑ b : Fin 7, k b ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 7))) (f := fun b => |k b|)
    simpa [sq_abs] using hsq
  have hcalc : (∑ a : Fin 7, ((3 / 16 : ℝ) * k a ^ 2 + (|k a| / 2) * (∑ b : Fin 7, |k b|))) =
      (3 / 16 : ℝ) * (∑ a : Fin 7, k a ^ 2) + (1 / 2 : ℝ) * (∑ b : Fin 7, |k b|) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    calc (∑ a : Fin 7, (|k a| / 2) * (∑ b : Fin 7, |k b|))
        = (∑ a : Fin 7, |k a| / 2) * (∑ b : Fin 7, |k b|) := (Finset.sum_mul _ _ _).symm
      _ = ((1 / 2 : ℝ) * ∑ a : Fin 7, |k a|) * (∑ b : Fin 7, |k b|) := by
          rw [← Finset.sum_div, div_eq_mul_one_div, mul_comm _ (1 / 2 : ℝ)]
      _ = (1 / 2 : ℝ) * (∑ b : Fin 7, |k b|) ^ 2 := by ring
  have hSnonneg : 0 ≤ ∑ a : Fin 7, k a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  linarith

theorem B_ord_small_k (σ : List (Fin 7)) (hnd : σ.Nodup) (hlen : σ.length = 7)
    (k : Fin 7 → ℝ) (hk : ∀ a, |k a| ≤ 1) (i j : Fin 8) :
    |(B_ord σ (fun a => Real.cos (k a / 2)) (fun a => Real.sin (k a / 2)) -
        (1 - H7 k)) i j| ≤
      4 * ∑ a : Fin 7, k a ^ 2 := by
  exact A_ord_small_k σ.reverse (List.nodup_reverse.mpr hnd) (by simpa using hlen) k hk i j

/-- Order-independent linearized `n = 8` small-momentum `16 × 16` step:
`V8_lin k = Rev₈ S₁₆ - ∑ a, (k_a / 2) Rev₈ diag(L_a, L_a) S₁₆`. -/
def V8_lin (k : Fin 7 → ℝ) : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  Rev 8 * S2m 8 - ∑ a : Fin 7, (k a / 2) • (Rev 8 * D2 (Lo a) (Lo a) * S2m 8)

theorem V8_zero_sq : (Rev 8 * S2m 8) * (Rev 8 * S2m 8) = 1 := by
  have hS : S2m 8 * (Rev 8 * S2m 8) = Rev 8 := by
    have hcomm : J2m 8 * Rev 8 = J2m 8 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [J2m, Rev, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
    have hcomm2 : Rev 8 * J2m 8 = J2m 8 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [J2m, Rev, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]
    calc S2m 8 * (Rev 8 * S2m 8)
        = (Rev 8 * S2m 8) * S2m 8 := by
          simp only [S2m, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hcomm, hcomm2]
      _ = Rev 8 * (S2m 8 * S2m 8) := Matrix.mul_assoc _ _ _
      _ = Rev 8 := by rw [S2m_sq, Matrix.mul_one]
  calc (Rev 8 * S2m 8) * (Rev 8 * S2m 8)
      = Rev 8 * (S2m 8 * (Rev 8 * S2m 8)) := Matrix.mul_assoc _ _ _
    _ = Rev 8 * Rev 8 := by rw [hS]
    _ = 1 := Rev_sq 8

private lemma sum_S2m8_col_abs (j : Fin 8 ⊕ Fin 8) :
    ∑ r : Fin 8 ⊕ Fin 8, |S2m 8 r j| ≤ 3 := by
  have h1 : ∀ r : Fin 8 ⊕ Fin 8, |S2m 8 r j| ≤ (1 / 8 : ℝ) + (if r = j then 1 else 0) := by
    intro r
    simp only [S2m, J2m, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.one_apply]
    by_cases hrj : r = j
    · subst hrj; simp; norm_num
    · simp [hrj]
  calc ∑ r : Fin 8 ⊕ Fin 8, |S2m 8 r j|
      ≤ ∑ r : Fin 8 ⊕ Fin 8, ((1 / 8 : ℝ) + (if r = j then 1 else 0)) :=
        Finset.sum_le_sum fun r _ => h1 r
    _ ≤ 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
        simp [Fintype.card_sum]
        norm_num

private lemma D2_Rev_entry_bound {EA EB : Matrix (Fin 8) (Fin 8) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hEA : ∀ i j, |EA i j| ≤ M) (hEB : ∀ i j, |EB i j| ≤ M) (i j : Fin 8 ⊕ Fin 8) :
    |(Rev 8 * D2 EA EB) i j| ≤ M := by
  rcases i with i | i <;> rcases j with j | j <;>
  · simp [Rev, D2, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    first | exact hM | exact hEB i j | exact hEA i j

/-- For EVERY move ordering `σ` (`σ.Nodup`, `σ.length = 7`), `V₈(σ, cos(k/2), sin(k/2))`
agrees with the order-independent linear step `V8_lin k` to `O(∑ k_a²)`:
`|((V8 σ - V8_lin k) i j)| ≤ 12 * ∑ a, k_a²` for all `|k a| ≤ 1`. -/
theorem V8_small_k (σ : List (Fin 7)) (hnd : σ.Nodup) (hlen : σ.length = 7)
    (k : Fin 7 → ℝ) (hk : ∀ a, |k a| ≤ 1) (i j : Fin 8 ⊕ Fin 8) :
    |(V8 σ (fun a => Real.cos (k a / 2)) (fun a => Real.sin (k a / 2)) - V8_lin k) i j| ≤
      12 * ∑ a : Fin 7, k a ^ 2 := by
  let c : Fin 7 → ℝ := fun a => Real.cos (k a / 2)
  let s : Fin 7 → ℝ := fun a => Real.sin (k a / 2)
  let EA := A_ord σ c s - (1 - H7 k)
  let EB := B_ord σ c s - (1 - H7 k)
  let M : ℝ := 4 * ∑ a : Fin 7, k a ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hEA : ∀ p q, |EA p q| ≤ M := fun p q => A_ord_small_k σ hnd hlen k hk p q
  have hEB : ∀ p q, |EB p q| ≤ M := fun p q => B_ord_small_k σ hnd hlen k hk p q
  have hD2sum : ∀ k' : Fin 7 → ℝ,
      D2 (1 - H7 k') (1 - H7 k') =
        1 - ∑ a : Fin 7, (k' a / 2) • D2 (Lo a) (Lo a) := by
    intro k'
    ext p q
    rcases p with p | p <;> rcases q with q | q <;>
      simp [D2, H7, Matrix.fromBlocks, Matrix.one_apply, Matrix.sum_apply]
  have hdiff : V8 σ c s - V8_lin k = (Rev 8 * D2 EA EB) * S2m 8 := by
    have hVlin : V8_lin k = Rev 8 * (1 - ∑ a : Fin 7, (k a / 2) • D2 (Lo a) (Lo a)) * S2m 8 := by
      unfold V8_lin
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hVlin, ← hD2sum k]
    unfold V8
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1
    ext p q
    rcases p with p | p <;> rcases q with q | q <;>
      simp [D2, EA, EB, Matrix.fromBlocks]
  rw [hdiff, Matrix.mul_apply]
  calc |∑ r : Fin 8 ⊕ Fin 8, (Rev 8 * D2 EA EB) i r * S2m 8 r j|
      ≤ ∑ r : Fin 8 ⊕ Fin 8, |(Rev 8 * D2 EA EB) i r * S2m 8 r j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin 8 ⊕ Fin 8, |(Rev 8 * D2 EA EB) i r| * |S2m 8 r j| := by simp_rw [abs_mul]
    _ ≤ ∑ r : Fin 8 ⊕ Fin 8, M * |S2m 8 r j| := by
        refine Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_right (D2_Rev_entry_bound hM hEA hEB i r) (abs_nonneg _)
    _ = M * ∑ r : Fin 8 ⊕ Fin 8, |S2m 8 r j| := (Finset.mul_sum _ _ _).symm
    _ ≤ M * 3 := mul_le_mul_of_nonneg_left (sum_S2m8_col_abs j) hM
    _ = 12 * ∑ a : Fin 7, k a ^ 2 := by dsimp [M]; ring

/-! ## §4 Where non-associativity enters for `n = 8` -/

/-- Integer octonion multiplication `(x, y) ↦ x * y` on `ℤ⁸` (`0 ↦ 1`, `a+1 ↦ e_{a+1}`). -/
def octMulInt (x y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  (x 0 • (1 : Matrix (Fin 8) (Fin 8) ℤ) +
    ∑ a : Fin 7, x ⟨a.val + 1, by omega⟩ • octLInt a) *ᵥ y

/-- Real octonion multiplication `(x, y) ↦ x * y` on `ℝ⁸`. -/
def octMul (x y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  (x 0 • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
    ∑ a : Fin 7, x ⟨a.val + 1, by omega⟩ • Lo a) *ᵥ y

private theorem octMulInt_not_assoc_witness :
    octMulInt (octMulInt (Pi.single 1 1) (Pi.single 2 1)) (Pi.single 4 1) 7 ≠
    octMulInt (Pi.single 1 1) (octMulInt (Pi.single 2 1) (Pi.single 4 1)) 7 := by
  decide +kernel

/-- Real octonion non-associativity witness: `(e₁ * e₂) * e₄ = +e₇ ≠ -e₇ = e₁ * (e₂ * e₄)`. -/
theorem octMul_not_assoc :
    octMul (octMul (Pi.single 1 1) (Pi.single 2 1)) (Pi.single 4 1) ≠
    octMul (Pi.single 1 1) (octMul (Pi.single 2 1) (Pi.single 4 1)) := by
  intro h
  have h7 := congrArg (fun f : Fin 8 → ℝ => f 7) h
  have hcast : ∀ x y : Fin 8 → ℤ,
      octMul (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = fun i => (octMulInt x y i : ℝ) := by
    intro x y; ext i
    simp only [octMul, octMulInt, Lo, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul]
    push_cast
    rfl
  have hs1 : (Pi.single 1 1 : Fin 8 → ℝ) = fun i => ((Pi.single 1 (1 : ℤ) : Fin 8 → ℤ) i : ℝ) := by
    ext i; by_cases hi : i = 1 <;> simp [hi]
  have hs2 : (Pi.single 2 1 : Fin 8 → ℝ) = fun i => ((Pi.single 2 (1 : ℤ) : Fin 8 → ℤ) i : ℝ) := by
    ext i; by_cases hi : i = 2 <;> simp [hi]
  have hs4 : (Pi.single 4 1 : Fin 8 → ℝ) = fun i => ((Pi.single 4 (1 : ℤ) : Fin 8 → ℤ) i : ℝ) := by
    ext i; by_cases hi : i = 4 <;> simp [hi]
  rw [hs1, hs2, hs4, hcast, hcast, hcast, hcast] at h7
  exact octMulInt_not_assoc_witness (Int.cast_injective h7)

private theorem octLInt_not_closed :
    ∀ a b c : Fin 7, a ≠ b →
      octLInt a * octLInt b ≠ octLInt c ∧ octLInt a * octLInt b ≠ -octLInt c := by
  decide +kernel

private lemma int_matrix_map_inj {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : A.map (Int.castRingHom ℝ) = B.map (Int.castRingHom ℝ)) : A = B := by
  ext i j
  exact Int.cast_injective (congrArg (fun M => M i j) h)

/-- Failure of multiplicative closure of left turns at `n = 8`: unlike `ℂ` (`n = 2`) and `ℍ`
(`n = 4`), for EVERY `a ≠ b` and `c : Fin 7`, `L_a L_b ≠ ± L_c`. -/
theorem Lo_not_closed (a b c : Fin 7) (hab : a ≠ b) :
    Lo a * Lo b ≠ Lo c ∧ Lo a * Lo b ≠ -Lo c := by
  have h := octLInt_not_closed a b c hab
  refine ⟨fun heq => h.1 (int_matrix_map_inj ?_), fun heq => h.2 (int_matrix_map_inj ?_)⟩
  · simpa only [Lo, ← Matrix.map_mul] using heq
  · simpa only [Lo, ← Matrix.map_mul, ← intMap_neg] using heq

/-- Octonion right multiplication by `e_{b+1}` on `ℤ⁸` and `ℝ⁸`. -/
def RoInt (b : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => octMulInt (Pi.single j 1) (Pi.single ⟨b.val + 1, by omega⟩ 1) i

def Ro (b : Fin 7) : Matrix (Fin 8) (Fin 8) ℝ :=
  (RoInt b).map (Int.castRingHom ℝ)

private theorem octLInt_RoInt_not_comm_03 :
    octLInt 0 * RoInt 3 ≠ RoInt 3 * octLInt 0 := by
  decide +kernel

/-- Unlike `ℍ` (where `[L_a, R_b] = 0` holds identically), octonion left turns fail to commute
with right turns: `L₀ R₃ ≠ R₃ L₀`. -/
theorem Lo_Ro_not_comm : Lo 0 * Ro 3 ≠ Ro 3 * Lo 0 := by
  intro heq
  apply octLInt_RoInt_not_comm_03
  apply int_matrix_map_inj
  simpa only [Lo, Ro, ← Matrix.map_mul] using heq

/-- Quadratic commutator of directional turns:
`[F_a(c₁, s₁), F_b(c₂, s₂)] = (2 s₁ s₂) • (L_a L_b)` enters `A_σ` at `O(k²)`. -/
theorem Fo_commutator {a b : Fin 7} (hab : a ≠ b) (c₁ s₁ c₂ s₂ : ℝ) :
    Fo a c₁ s₁ * Fo b c₂ s₂ - Fo b c₂ s₂ * Fo a c₁ s₁ = (2 * s₁ * s₂) • (Lo a * Lo b) := by
  simp only [Fo, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Lo_anti hab, smul_neg]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.neg_apply, Matrix.one_apply]
  ring

/-- Sum of all entries of an `8 × 8` matrix, appearing in `tr(V₈) = (1/8) (∑ A + ∑ B)`. -/
def sumEntries (M : Matrix (Fin 8) (Fin 8) ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, M i j

theorem sumEntries_skew_zero {M : Matrix (Fin 8) (Fin 8) ℝ} (hM : Mᵀ = -M) :
    sumEntries M = 0 := by
  have h1 : sumEntries M = ∑ j : Fin 8, ∑ i : Fin 8, M i j := by
    unfold sumEntries; exact Finset.sum_comm
  have h2 : (∑ j : Fin 8, ∑ i : Fin 8, M i j) = -sumEntries M := by
    unfold sumEntries
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij := congrArg (fun X : Matrix (Fin 8) (Fin 8) ℝ => X j i) hM
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    linarith
  linarith

theorem sumEntries_transpose (M : Matrix (Fin 8) (Fin 8) ℝ) :
    sumEntries Mᵀ = sumEntries M := by
  unfold sumEntries
  change (∑ i : Fin 8, ∑ j : Fin 8, M j i) = ∑ i : Fin 8, ∑ j : Fin 8, M i j
  exact Finset.sum_comm

theorem trace_V8 (σ : List (Fin 7)) (c s : Fin 7 → ℝ) :
    Matrix.trace (V8 σ c s) = (1 / 8 : ℝ) * (sumEntries (A_ord σ c s) + sumEntries (B_ord σ c s)) := by
  let A := A_ord σ c s
  let B := B_ord σ c s
  let J8 : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun _ _ => 1
  have hRD : Rev 8 * D2 A B = Matrix.fromBlocks 0 B A 0 := by
    simp [Rev, D2, Matrix.fromBlocks_multiply]
  have hS : S2m 8 = Matrix.fromBlocks ((1 / 8 : ℝ) • J8 - 1) ((1 / 8 : ℝ) • J8)
      ((1 / 8 : ℝ) • J8) ((1 / 8 : ℝ) • J8 - 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [S2m, J2m, J8, Matrix.fromBlocks, Matrix.one_apply]
  have hV : V8 σ c s = Matrix.fromBlocks (B * ((1 / 8 : ℝ) • J8)) (B * ((1 / 8 : ℝ) • J8 - 1))
      (A * ((1 / 8 : ℝ) • J8 - 1)) (A * ((1 / 8 : ℝ) • J8)) := by
    unfold V8
    change (Rev 8 * D2 A B) * S2m 8 = _
    rw [hRD, hS, Matrix.fromBlocks_multiply]
    simp
  have htr : Matrix.trace (V8 σ c s) =
      Matrix.trace (B * ((1 / 8 : ℝ) • J8)) + Matrix.trace (A * ((1 / 8 : ℝ) • J8)) := by
    rw [hV]
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks]
  have hMJ : ∀ M : Matrix (Fin 8) (Fin 8) ℝ,
      Matrix.trace (M * ((1 / 8 : ℝ) • J8)) = (1 / 8 : ℝ) * sumEntries M := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      J8, Matrix.of_apply, mul_one, sumEntries]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [htr, hMJ B, hMJ A]
  ring

/-- For ANY `3` distinct moves `[a, b, c]`, quadratic non-commutativity cancels in the trace of
`V₈`: `tr(V₈ [a, b, c]) = 2 c_a c_b c_c`, independent of move ordering. -/
theorem three_move_trace_order_independent {a b c : Fin 7} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (cf sf : Fin 7 → ℝ) :
    Matrix.trace (V8 [a, b, c] cf sf) = 2 * cf a * cf b * cf c := by
  rw [trace_V8, B_ord_eq_A_ord_neg_transpose, sumEntries_transpose]
  have hsumAdd : sumEntries (A_ord [a, b, c] cf sf) + sumEntries (A_ord [a, b, c] cf (-sf)) =
      sumEntries (A_ord [a, b, c] cf sf + A_ord [a, b, c] cf (-sf)) := by
    unfold sumEntries
    simp only [Matrix.add_apply]
    simp_rw [Finset.sum_add_distrib]
  rw [hsumAdd]
  have hAexp : A_ord [a, b, c] cf sf + A_ord [a, b, c] cf (-sf) =
      (2 * cf a * cf b * cf c) • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
      (2 * cf a * sf b * sf c) • (Lo b * Lo c) +
      (2 * sf a * cf b * sf c) • (Lo a * Lo c) +
      (2 * sf a * sf b * cf c) • (Lo a * Lo b) := by
    simp only [A_ord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Fo,
      Matrix.mul_one, Pi.neg_apply]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    ring
  rw [hAexp]
  have hsplit : ∀ W X Y Z : Matrix (Fin 8) (Fin 8) ℝ,
      sumEntries (W + X + Y + Z) = sumEntries W + sumEntries X + sumEntries Y + sumEntries Z := by
    intro W X Y Z
    unfold sumEntries
    simp only [Matrix.add_apply]
    simp_rw [Finset.sum_add_distrib]
  rw [hsplit]
  have hskew : ∀ u v : Fin 7, u ≠ v → (Lo u * Lo v)ᵀ = -(Lo u * Lo v) := by
    intro u v huv
    rw [Matrix.transpose_mul, Lo_transpose, Lo_transpose, neg_mul_neg, Lo_anti huv.symm]
  have hzero : ∀ (k : ℝ) {u v : Fin 7}, u ≠ v → sumEntries (k • (Lo u * Lo v)) = 0 := by
    intro k u v huv
    have hz : sumEntries (k • (Lo u * Lo v)) = k * sumEntries (Lo u * Lo v) := by
      unfold sumEntries; simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hz, sumEntries_skew_zero (hskew u v huv), mul_zero]
  rw [hzero _ hbc, hzero _ hac, hzero _ hab, add_zero, add_zero, add_zero]
  have hone : sumEntries (1 : Matrix (Fin 8) (Fin 8) ℝ) = 8 := by
    unfold sumEntries
    simp [Matrix.one_apply]
  have hsmul : sumEntries ((2 * cf a * cf b * cf c) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) =
      (2 * cf a * cf b * cf c) * 8 := by
    unfold sumEntries
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show (∑ i : Fin 8, ∑ j : Fin 8, (1 : Matrix (Fin 8) (Fin 8) ℝ) i j) = 8 from hone]
  rw [hsmul]
  ring

private theorem fano_comp_int_zero :
    (∑ i : Fin 8, ∑ j : Fin 8, (octLInt 3 * octLInt 4 * octLInt 5 * octLInt 6) i j) = 0 := by
  decide +kernel

private theorem nonfano_quad_int_nonzero :
    (∑ i : Fin 8, ∑ j : Fin 8, (octLInt 0 * octLInt 1 * octLInt 2 * octLInt 3) i j) = -4 := by
  decide +kernel

/-- On the complement `{3, 4, 5, 6}` of the Fano line `{0, 1, 2}` (`(1, 2, 3)`), the quartic
product has zero entry sum, whereas on the non-Fano-complement 4-tuple `{0, 1, 2, 3}` it equals `-4`. -/
theorem fano_complement_quartic_vanishes :
    sumEntries (Lo 3 * Lo 4 * Lo 5 * Lo 6) = 0 ∧
    sumEntries (Lo 0 * Lo 1 * Lo 2 * Lo 3) = -4 := by
  refine ⟨?_, ?_⟩
  · have hm : Lo 3 * Lo 4 * Lo 5 * Lo 6 =
        (octLInt 3 * octLInt 4 * octLInt 5 * octLInt 6).map (Int.castRingHom ℝ) := by
      simp only [Lo, ← Matrix.map_mul]
    rw [hm]
    have h := congrArg (Int.cast (R := ℝ)) fano_comp_int_zero
    simpa [sumEntries, Matrix.map_apply, Int.cast_sum] using h
  · have hm : Lo 0 * Lo 1 * Lo 2 * Lo 3 =
        (octLInt 0 * octLInt 1 * octLInt 2 * octLInt 3).map (Int.castRingHom ℝ) := by
      simp only [Lo, ← Matrix.map_mul]
    rw [hm]
    have h := congrArg (Int.cast (R := ℝ)) nonfano_quad_int_nonzero
    simpa [sumEntries, Matrix.map_apply, Int.cast_sum] using h

private def FoInt (a : Fin 7) (c s : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  c • 1 - s • octLInt a

private theorem FoInt_pair_sums :
    (∑ i : Fin 8, ∑ j : Fin 8,
      (FoInt 0 3 4 * FoInt 1 3 4 * FoInt 2 3 4 * FoInt 3 3 4 +
       FoInt 0 3 (-4) * FoInt 1 3 (-4) * FoInt 2 3 (-4) * FoInt 3 3 (-4)) i j) = -752 ∧
    (∑ i : Fin 8, ∑ j : Fin 8,
      (FoInt 3 3 4 * FoInt 1 3 4 * FoInt 2 3 4 * FoInt 0 3 4 +
       FoInt 3 3 (-4) * FoInt 1 3 (-4) * FoInt 2 3 (-4) * FoInt 0 3 (-4)) i j) = 3344 := by
  decide +kernel

/-- Quartic `O(k⁴)` order dependence of the `n = 8` walk trace (impossible for `n = 2` and `n = 4`):
moving directions `{0, 1, 2, 3}` with rational cosines `3/5` and sines `4/5` along `[0,1,2,3,4,5,6]`
vs `[3,1,2,0,4,5,6]` yields traces `-94 / 625` and `+418 / 625` respectively. -/
theorem V8_trace_order_dependent :
    let cEx : Fin 7 → ℝ := ![3 / 5, 3 / 5, 3 / 5, 3 / 5, 1, 1, 1]
    let sEx : Fin 7 → ℝ := ![4 / 5, 4 / 5, 4 / 5, 4 / 5, 0, 0, 0]
    Matrix.trace (V8 [0, 1, 2, 3, 4, 5, 6] cEx sEx) = -(94 / 625 : ℝ) ∧
    Matrix.trace (V8 [3, 1, 2, 0, 4, 5, 6] cEx sEx) = (418 / 625 : ℝ) ∧
    Matrix.trace (V8 [0, 1, 2, 3, 4, 5, 6] cEx sEx) ≠
      Matrix.trace (V8 [3, 1, 2, 0, 4, 5, 6] cEx sEx) := by
  intro cEx sEx
  have hFo456 : ∀ (sf : Fin 7 → ℝ), sf 4 = 0 → sf 5 = 0 → sf 6 = 0 →
      Fo 4 (cEx 4) (sf 4) = 1 ∧ Fo 5 (cEx 5) (sf 5) = 1 ∧ Fo 6 (cEx 6) (sf 6) = 1 := by
    intro sf h4 h5 h6
    have hc4 : cEx 4 = 1 := by norm_num [cEx]
    have hc5 : cEx 5 = 1 := by norm_num [cEx]
    have hc6 : cEx 6 = 1 := by norm_num [cEx]
    simp [Fo, h4, h5, h6, hc4, hc5, hc6]
  have hcastPos : ∀ a : Fin 7, cEx a = 3 / 5 → sEx a = 4 / 5 →
      Fo a (cEx a) (sEx a) = (1 / 5 : ℝ) • (FoInt a 3 4).map (Int.castRingHom ℝ) := by
    intro a hc hs
    rw [hc, hs]
    ext i j
    simp only [Fo, FoInt, Lo, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul]
    split_ifs <;> norm_num <;> ring
  have hcastNeg : ∀ a : Fin 7, cEx a = 3 / 5 → (-sEx) a = -(4 / 5) →
      Fo a (cEx a) ((-sEx) a) = (1 / 5 : ℝ) • (FoInt a 3 (-4)).map (Int.castRingHom ℝ) := by
    intro a hc hs
    rw [hc, hs]
    ext i j
    simp only [Fo, FoInt, Lo, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul]
    split_ifs <;> norm_num <;> ring
  have hsumAdd : ∀ (Z1 Z2 : Matrix (Fin 8) (Fin 8) ℤ) (k : ℤ),
      (∑ i : Fin 8, ∑ j : Fin 8, (Z1 + Z2) i j) = k →
      sumEntries ((1 / 625 : ℝ) • Z1.map (Int.castRingHom ℝ)) +
        sumEntries ((1 / 625 : ℝ) • Z2.map (Int.castRingHom ℝ)) = (k : ℝ) / 625 := by
    intro Z1 Z2 k hk
    have hZ : sumEntries (Z1.map (Int.castRingHom ℝ)) + sumEntries (Z2.map (Int.castRingHom ℝ)) =
        (k : ℝ) := by
      unfold sumEntries
      have hkR : (∑ i : Fin 8, ∑ j : Fin 8, ((Z1 i j : ℝ) + (Z2 i j : ℝ))) = (k : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hk
        simpa only [Matrix.add_apply, Int.cast_sum, Int.cast_add] using h
      have hsum1 : (∑ i : Fin 8, ∑ j : Fin 8, ((Z1 i j : ℝ) + (Z2 i j : ℝ))) =
          (∑ i : Fin 8, ∑ j : Fin 8, (Z1 i j : ℝ)) +
          (∑ i : Fin 8, ∑ j : Fin 8, (Z2 i j : ℝ)) := by
        simp only [Finset.sum_add_distrib]
      simpa only [Matrix.map_apply, eq_intCast] using hsum1.symm.trans hkR
    have hs : ∀ W : Matrix (Fin 8) (Fin 8) ℝ,
        sumEntries ((1 / 625 : ℝ) • W) = (1 / 625 : ℝ) * sumEntries W := by
      intro W; unfold sumEntries; simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hs, hs, ← mul_add, hZ]
    ring
  have h4p := hFo456 sEx (by norm_num [sEx]) (by norm_num [sEx]) (by norm_num [sEx])
  have h4n := hFo456 (-sEx) (by norm_num [sEx]) (by norm_num [sEx]) (by norm_num [sEx])
  have hA1 : A_ord [0, 1, 2, 3, 4, 5, 6] cEx sEx =
      (1 / 625 : ℝ) • (FoInt 0 3 4 * FoInt 1 3 4 * FoInt 2 3 4 * FoInt 3 3 4).map (Int.castRingHom ℝ) := by
    simp only [A_ord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      h4p.1, h4p.2.1, h4p.2.2]
    rw [hcastPos 0 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastPos 1 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastPos 2 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastPos 3 (by norm_num [cEx]) (by norm_num [sEx])]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, Matrix.mul_assoc]
    congr 1; norm_num
  have hB1 : A_ord [0, 1, 2, 3, 4, 5, 6] cEx (-sEx) =
      (1 / 625 : ℝ) • (FoInt 0 3 (-4) * FoInt 1 3 (-4) * FoInt 2 3 (-4) * FoInt 3 3 (-4)).map (Int.castRingHom ℝ) := by
    simp only [A_ord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      h4n.1, h4n.2.1, h4n.2.2]
    rw [hcastNeg 0 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastNeg 1 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastNeg 2 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastNeg 3 (by norm_num [cEx]) (by norm_num [sEx])]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, Matrix.mul_assoc]
    congr 1; norm_num
  have hA2 : A_ord [3, 1, 2, 0, 4, 5, 6] cEx sEx =
      (1 / 625 : ℝ) • (FoInt 3 3 4 * FoInt 1 3 4 * FoInt 2 3 4 * FoInt 0 3 4).map (Int.castRingHom ℝ) := by
    simp only [A_ord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      h4p.1, h4p.2.1, h4p.2.2]
    rw [hcastPos 3 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastPos 1 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastPos 2 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastPos 0 (by norm_num [cEx]) (by norm_num [sEx])]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, Matrix.mul_assoc]
    congr 1; norm_num
  have hB2 : A_ord [3, 1, 2, 0, 4, 5, 6] cEx (-sEx) =
      (1 / 625 : ℝ) • (FoInt 3 3 (-4) * FoInt 1 3 (-4) * FoInt 2 3 (-4) * FoInt 0 3 (-4)).map (Int.castRingHom ℝ) := by
    simp only [A_ord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      h4n.1, h4n.2.1, h4n.2.2]
    rw [hcastNeg 3 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastNeg 1 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastNeg 2 (by norm_num [cEx]) (by norm_num [sEx]),
      hcastNeg 0 (by norm_num [cEx]) (by norm_num [sEx])]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, Matrix.mul_assoc]
    congr 1; norm_num
  have ht1 : Matrix.trace (V8 [0, 1, 2, 3, 4, 5, 6] cEx sEx) = -(94 / 625 : ℝ) := by
    rw [trace_V8, B_ord_eq_A_ord_neg_transpose, sumEntries_transpose, hA1, hB1,
      hsumAdd _ _ _ FoInt_pair_sums.1]
    norm_num
  have ht2 : Matrix.trace (V8 [3, 1, 2, 0, 4, 5, 6] cEx sEx) = (418 / 625 : ℝ) := by
    rw [trace_V8, B_ord_eq_A_ord_neg_transpose, sumEntries_transpose, hA2, hB2,
      hsumAdd _ _ _ FoInt_pair_sums.2]
    norm_num
  refine ⟨ht1, ht2, ?_⟩
  rw [ht1, ht2]
  norm_num

end

end Physics.SpaceTime.RadonHurwitzWalks
