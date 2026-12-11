import Mathlib
import Physics.Stack.TurnHoldsOneHop

/-!
# The quarter turn of time: finite-dimensional polar theorem and the E8 tick

**Records:** CRY-874
**Shows:**
- **Shown (exact linear algebra and functional calculus; integer matrix identities by `decide +kernel`; no `sorry`, no axiom, no `native_decide`).**
- §0 Small helpers: `eq_zero_of_transpose_mul_self_eq_zero`, `contOn_spec`, `mul_transpose_of_orth`, `commute_transpose_of_commute`, `dotProduct_self_pos_of_ne_zero`.
- §1 General finite-dimensional polar construction (`Vᵀ * V = 1`, no eigenvalue restriction yet): with `A = (1/2 : ℝ) • (V - Vᵀ)` (`skewPart V`), `C = (1/2 : ℝ) • (V + Vᵀ)` (`symmPart V`), `S2 = -(A * A)` (`negSkewSq V`), `P = turningProj V` (orthogonal projector onto `(ker(V - Vᵀ))⊥`), `invSqrtNegSkewSq V`.
- `symmPart_sq_add_negSkewSq`: `C * C + S2 = 1`, `S2.PosSemidef`, spectrum of `S2` is `≥ 0`, spectrum of `C` lies in `[-1, 1]`.
- `turningProj_idem`, `turningProj_transpose`, `one_sub_turningProj_mul_skew`: `P^2 = P`, `Pᵀ = P`, `P * A = A = A * P`.
**Does not show:**
- The real orthogonal step `V` (`Vᵀ * V = 1`) on a finite index space `ι → ℝ` (including `Fin n → ℝ`), and the E8 tick matrix `Wm` from `TurnHoldsOneHop` embedded into orthonormal `ℝ⁸` via the Bourbaki simple-root matrix `B = (1/2) B2`.
- The discrete Hilbert transform series `(2/π) ∑ (V^n - V^{-n})/n` and the cotangent sum `(1/15) ∑ cot(nπ/30) W^n` (analytic convergence / character sums).
- The walk step `V*` on the eight links and the light-band qubit (queue item E3).
- Any identification of the E8 tick's quarter turn with the walk's quarter turn (queue item I1).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.QuarterTurnOfTime

open Matrix

/-! ## §0 Small helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

/-- For a real matrix `M`, `Mᵀ * M = 0` forces `M = 0`. -/
theorem eq_zero_of_transpose_mul_self_eq_zero {M : Matrix ι ι ℝ} (h : Mᵀ * M = 0) : M = 0 := by
  ext i j
  have hdiag : (Mᵀ * M) j j = 0 := by simp [h]
  have hsum : ∑ k : ι, M k j * M k j = 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hdiag
  have hterm : M i j * M i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (M k j)).mp hsum i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

/-- A nonzero real vector has strictly positive squared norm `v ⬝ᵥ v > 0`. -/
theorem dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun k _ => mul_self_nonneg (v k)) ⟨i, Finset.mem_univ i, ?_⟩
  exact mul_self_pos.mpr hi

variable [DecidableEq ι]

/-- Every real function is continuous on the finite (hence discrete) spectrum of a real matrix. -/
private lemma contOn_spec (f : ℝ → ℝ) (M : Matrix ι ι ℝ) :
    ContinuousOn f (spectrum ℝ M) :=
  continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology

/-- If `Vᵀ * V = 1` for a square real matrix, then `V * Vᵀ = 1`. -/
theorem mul_transpose_of_orth {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) : V * Vᵀ = 1 :=
  _root_.mul_eq_one_comm.mpr hV

/-- If `V` is orthogonal and `B` commutes with `V`, then `B` commutes with `Vᵀ`. -/
theorem commute_transpose_of_commute {V B : Matrix ι ι ℝ} (hV : Vᵀ * V = 1)
    (hBV : B * V = V * B) : B * Vᵀ = Vᵀ * B := by
  have hVT : V * Vᵀ = 1 := mul_transpose_of_orth hV
  symm
  calc Vᵀ * B = Vᵀ * B * (V * Vᵀ) := by rw [hVT, Matrix.mul_one]
    _ = Vᵀ * (B * V) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = Vᵀ * (V * B) * Vᵀ := by rw [hBV]
    _ = (Vᵀ * V) * B * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = B * Vᵀ := by rw [hV, Matrix.one_mul]

end Helpers

/-! ## §1 General polar / quarter-turn construction for any real orthogonal matrix -/

section PolarGeneral

variable {ι : Type*}

/-- Skew-symmetric part `A = (1/2) (V - Vᵀ)`. -/
noncomputable def skewPart (V : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (V - Vᵀ)

/-- Symmetric part `C = (1/2) (V + Vᵀ)`. -/
noncomputable def symmPart (V : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (V + Vᵀ)

theorem skewPart_transpose (V : Matrix ι ι ℝ) : (skewPart V)ᵀ = -skewPart V := by
  ext i j
  simp [skewPart]
  ring

theorem symmPart_transpose (V : Matrix ι ι ℝ) : (symmPart V)ᵀ = symmPart V := by
  simp only [symmPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose]
  rw [add_comm]

theorem symmPart_isHermitian (V : Matrix ι ι ℝ) : (symmPart V).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (symmPart_transpose V)

theorem symmPart_isSelfAdjoint (V : Matrix ι ι ℝ) : IsSelfAdjoint (symmPart V) :=
  (symmPart_isHermitian V).isSelfAdjoint

theorem symmPart_add_skewPart (V : Matrix ι ι ℝ) : symmPart V + skewPart V = V := by
  ext i j
  simp [symmPart, skewPart]
  ring

theorem symmPart_sub_skewPart (V : Matrix ι ι ℝ) : symmPart V - skewPart V = Vᵀ := by
  ext i j
  simp [symmPart, skewPart]
  ring

variable [Fintype ι]

/-- Positive semidefinite operator `-A^2` (`= Aᵀ * A`). -/
noncomputable def negSkewSq (V : Matrix ι ι ℝ) : Matrix ι ι ℝ := -(skewPart V * skewPart V)

theorem negSkewSq_eq_transpose_mul_self (V : Matrix ι ι ℝ) :
    negSkewSq V = (skewPart V)ᵀ * skewPart V := by
  rw [skewPart_transpose, Matrix.neg_mul, negSkewSq]

theorem negSkewSq_posSemidef (V : Matrix ι ι ℝ) : (negSkewSq V).PosSemidef := by
  rw [negSkewSq_eq_transpose_mul_self]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (skewPart V)

theorem negSkewSq_isHermitian (V : Matrix ι ι ℝ) : (negSkewSq V).IsHermitian :=
  (negSkewSq_posSemidef V).isHermitian

theorem negSkewSq_isSelfAdjoint (V : Matrix ι ι ℝ) : IsSelfAdjoint (negSkewSq V) :=
  (negSkewSq_isHermitian V).isSelfAdjoint

theorem negSkewSq_transpose (V : Matrix ι ι ℝ) : (negSkewSq V)ᵀ = negSkewSq V :=
  (negSkewSq_isHermitian V).isSymm.eq

theorem commute_skewPart_negSkewSq (V : Matrix ι ι ℝ) : Commute (skewPart V) (negSkewSq V) := by
  show skewPart V * -(skewPart V * skewPart V) = -(skewPart V * skewPart V) * skewPart V
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

variable [DecidableEq ι]

/-- Orthogonal projector `P` onto `(ker (V - Vᵀ))⊥ = im (-A^2)`. -/
noncomputable def turningProj (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) (negSkewSq V)

/-- Pseudoinverse square root `(-A^2)^{-1/2}` on `im P`, zero on `ker A`. -/
noncomputable def invSqrtNegSkewSq (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else (Real.sqrt t)⁻¹) (negSkewSq V)

/-- Canonical quarter turn `J = A * (-A^2)^{-1/2}` (acting on `im P`, zero on `ker(V - Vᵀ)`). -/
noncomputable def quarterTurn (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  skewPart V * invSqrtNegSkewSq V

/-- Positive semidefinite sine part `|S| = (-A^2)^{1/2}`. -/
noncomputable def absSinPart (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc Real.sqrt (negSkewSq V)

/-- Angle matrix `Θ = arccos(C)`. -/
noncomputable def angleMatrix (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc Real.arccos (symmPart V)

theorem negSkewSq_spectrum_nonneg (V : Matrix ι ι ℝ) :
    ∀ t ∈ spectrum ℝ (negSkewSq V), 0 ≤ t := by
  intro t ht
  rw [(negSkewSq_isHermitian V).spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  exact (negSkewSq_posSemidef V).eigenvalues_nonneg i

theorem commute_V_transpose {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) : Commute V Vᵀ := by
  show V * Vᵀ = Vᵀ * V
  rw [hV, mul_transpose_of_orth hV]

theorem commute_skewPart_self {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) : Commute V (skewPart V) := by
  have hc := commute_V_transpose hV
  show V * ((1 / 2 : ℝ) • (V - Vᵀ)) = (1 / 2 : ℝ) • (V - Vᵀ) * V
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hc.eq]

theorem commute_symmPart_skewPart {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    Commute (symmPart V) (skewPart V) := by
  have hc := commute_V_transpose hV
  show (1 / 2 : ℝ) • (V + Vᵀ) * ((1 / 2 : ℝ) • (V - Vᵀ)) =
    (1 / 2 : ℝ) • (V - Vᵀ) * ((1 / 2 : ℝ) • (V + Vᵀ))
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hc.eq]
  abel

theorem commute_V_negSkewSq {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) : Commute V (negSkewSq V) :=
  (commute_skewPart_self hV).neg_right |> fun h => by
    have hs := commute_skewPart_self hV
    show V * -(skewPart V * skewPart V) = -(skewPart V * skewPart V) * V
    rw [Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    exact (hs.mul_right hs).eq

/-- Basic trigonometric identity `C^2 + (-A^2) = 1` for orthogonal `V`. -/
theorem symmPart_sq_add_negSkewSq {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    symmPart V * symmPart V + negSkewSq V = 1 := by
  have hVT : V * Vᵀ = 1 := mul_transpose_of_orth hV
  have hdiff : (V + Vᵀ) * (V + Vᵀ) - (V - Vᵀ) * (V - Vᵀ) = (4 : ℝ) • (1 : Matrix ι ι ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hV, hVT]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc symmPart V * symmPart V + negSkewSq V
      = symmPart V * symmPart V - skewPart V * skewPart V := by
          rw [negSkewSq, sub_eq_add_neg]
    _ = (1 / 2 : ℝ) • (V + Vᵀ) * ((1 / 2 : ℝ) • (V + Vᵀ)) -
          (1 / 2 : ℝ) • (V - Vᵀ) * ((1 / 2 : ℝ) • (V - Vᵀ)) := rfl
    _ = (1 / 4 : ℝ) • ((V + Vᵀ) * (V + Vᵀ)) - (1 / 4 : ℝ) • ((V - Vᵀ) * (V - Vᵀ)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          norm_num
    _ = (1 / 4 : ℝ) • ((V + Vᵀ) * (V + Vᵀ) - (V - Vᵀ) * (V - Vᵀ)) := by
          rw [← smul_sub]
    _ = (1 / 4 : ℝ) • ((4 : ℝ) • (1 : Matrix ι ι ℝ)) := by rw [hdiff]
    _ = 1 := by rw [smul_smul]; norm_num

/-- Every eigenvalue of `C = (V + Vᵀ)/2` lies in `[-1, 1]`. -/
theorem symmPart_spectrum_bounds {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    ∀ c ∈ spectrum ℝ (symmPart V), -1 ≤ c ∧ c ≤ 1 := by
  have hC := symmPart_isHermitian V
  intro c hc
  rw [hC.spectrum_real_eq_range_eigenvalues] at hc
  obtain ⟨i, rfl⟩ := hc
  set v : ι → ℝ := ⇑(hC.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hC.eigenvectorBasis.orthonormal.ne_zero i
    exact PiLp.ext fun j => congrFun hv0 j
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
  have hCv : symmPart V *ᵥ v = (hC.eigenvalues i) • v := hC.mulVec_eigenvectorBasis i
  have hCCv : (symmPart V * symmPart V) *ᵥ v = (hC.eigenvalues i ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, hCv, Matrix.mulVec_smul, hCv, smul_smul, sq]
  have hS2v : 0 ≤ v ⬝ᵥ (negSkewSq V *ᵥ v) := by
    rw [negSkewSq_eq_transpose_mul_self, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hsum : (1 : Matrix ι ι ℝ) *ᵥ v = (symmPart V * symmPart V + negSkewSq V) *ᵥ v := by
    rw [symmPart_sq_add_negSkewSq hV]
  have hid : v ⬝ᵥ v = hC.eigenvalues i ^ 2 * (v ⬝ᵥ v) + v ⬝ᵥ (negSkewSq V *ᵥ v) := by
    calc v ⬝ᵥ v = v ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ v) := by rw [Matrix.one_mulVec]
      _ = v ⬝ᵥ ((symmPart V * symmPart V + negSkewSq V) *ᵥ v) := by rw [← hsum]
      _ = v ⬝ᵥ ((symmPart V * symmPart V) *ᵥ v) + v ⬝ᵥ (negSkewSq V *ᵥ v) := by
            rw [Matrix.add_mulVec, dotProduct_add]
      _ = hC.eigenvalues i ^ 2 * (v ⬝ᵥ v) + v ⬝ᵥ (negSkewSq V *ᵥ v) := by
            rw [hCCv, dotProduct_smul, smul_eq_mul]
  have hmul : (1 - hC.eigenvalues i ^ 2) * (v ⬝ᵥ v) ≥ 0 := by nlinarith
  have hsq : hC.eigenvalues i ^ 2 ≤ 1 := by
    have : 0 ≤ 1 - hC.eigenvalues i ^ 2 := nonneg_of_mul_nonneg_left hmul hv_pos
    linarith
  exact abs_le.mp (sq_le_one_iff_abs_le_one (hC.eigenvalues i) |>.mp hsq)

/-- `turningProj V` is idempotent: `P^2 = P`. -/
theorem turningProj_idem (V : Matrix ι ι ℝ) : turningProj V * turningProj V = turningProj V := by
  rw [turningProj, ← cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _)]
  refine cfc_congr fun t _ => ?_
  by_cases ht : t = 0 <;> simp [ht]

/-- `turningProj V` is symmetric: `Pᵀ = P`. -/
theorem turningProj_transpose (V : Matrix ι ι ℝ) : (turningProj V)ᵀ = turningProj V :=
  (cfc_predicate (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) (negSkewSq V)).isHermitian.isSymm.eq

/-- `invSqrtNegSkewSq V` is symmetric. -/
theorem invSqrtNegSkewSq_transpose (V : Matrix ι ι ℝ) :
    (invSqrtNegSkewSq V)ᵀ = invSqrtNegSkewSq V :=
  (cfc_predicate (fun t : ℝ => if t = 0 then (0 : ℝ) else (Real.sqrt t)⁻¹)
    (negSkewSq V)).isHermitian.isSymm.eq

/-- `absSinPart V` is symmetric. -/
theorem absSinPart_transpose (V : Matrix ι ι ℝ) : (absSinPart V)ᵀ = absSinPart V :=
  (cfc_predicate Real.sqrt (negSkewSq V)).isHermitian.isSymm.eq

/-- `skewPart V` commutes with `cfc f (negSkewSq V)` for any `f`. -/
theorem commute_skewPart_cfc (V : Matrix ι ι ℝ) (f : ℝ → ℝ) :
    Commute (skewPart V) (cfc f (negSkewSq V)) :=
  ((commute_skewPart_negSkewSq V).symm.cfc_real f).symm

/-- `(1 - P) * S2 = 0`. -/
theorem one_sub_turningProj_mul_negSkewSq (V : Matrix ι ι ℝ) :
    (1 - turningProj V) * negSkewSq V = 0 := by
  have hSA := negSkewSq_isSelfAdjoint V
  have h1 : (1 - turningProj V) =
      cfc (fun t : ℝ => 1 - (if t = 0 then (0 : ℝ) else 1)) (negSkewSq V) := by
    rw [turningProj, ← cfc_const_one ℝ (negSkewSq V) hSA,
      ← cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => if t = 0 then (0 : ℝ) else 1)
        (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _)]
  rw [h1]
  nth_rw 2 [← cfc_id ℝ (negSkewSq V) hSA]
  rw [← cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _),
    ← cfc_zero ℝ (negSkewSq V)]
  refine cfc_congr fun t _ => ?_
  by_cases ht : t = 0 <;> simp [ht]

/-- `(1 - P) * A = 0`, so `P * A = A` and `A * P = A`. -/
theorem one_sub_turningProj_mul_skew (V : Matrix ι ι ℝ) :
    (1 - turningProj V) * skewPart V = 0 := by
  apply eq_zero_of_transpose_mul_self_eq_zero
  have hP_sym : (1 - turningProj V)ᵀ = 1 - turningProj V := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, turningProj_transpose]
  have hP_idem : (1 - turningProj V) * (1 - turningProj V) = 1 - turningProj V := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, turningProj_idem]
    abel
  have hcomm : Commute (skewPart V) (1 - turningProj V) :=
    (Commute.one_right _).sub_right (commute_skewPart_cfc V _)
  calc ((1 - turningProj V) * skewPart V)ᵀ * ((1 - turningProj V) * skewPart V)
      = (skewPart V)ᵀ * (1 - turningProj V)ᵀ * ((1 - turningProj V) * skewPart V) := by
          rw [Matrix.transpose_mul]
    _ = (-skewPart V) * (1 - turningProj V) * ((1 - turningProj V) * skewPart V) := by
          rw [skewPart_transpose, hP_sym]
    _ = (-skewPart V) * ((1 - turningProj V) * (1 - turningProj V)) * skewPart V := by
          simp only [Matrix.mul_assoc]
    _ = (-skewPart V) * (1 - turningProj V) * skewPart V := by rw [hP_idem]
    _ = (1 - turningProj V) * (-skewPart V) * skewPart V := by
          rw [← (hcomm.neg_left).eq]
    _ = (1 - turningProj V) * negSkewSq V := by
          simp only [negSkewSq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = 0 := one_sub_turningProj_mul_negSkewSq V

theorem turningProj_mul_skew (V : Matrix ι ι ℝ) : turningProj V * skewPart V = skewPart V := by
  have h := one_sub_turningProj_mul_skew V
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  exact h.symm

theorem skew_mul_turningProj (V : Matrix ι ι ℝ) : skewPart V * turningProj V = skewPart V := by
  have hc : skewPart V * turningProj V = turningProj V * skewPart V :=
    (commute_skewPart_cfc V (fun t : ℝ => if t = 0 then (0 : ℝ) else 1)).eq
  rw [hc, turningProj_mul_skew]

theorem invSqrtNegSkewSq_mul_turningProj (V : Matrix ι ι ℝ) :
    invSqrtNegSkewSq V * turningProj V = invSqrtNegSkewSq V := by
  rw [invSqrtNegSkewSq, turningProj,
    ← cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _)]
  refine cfc_congr fun t _ => ?_
  by_cases ht : t = 0 <;> simp [ht]

theorem negSkewSq_mul_invSqrt_sq (V : Matrix ι ι ℝ) :
    negSkewSq V * (invSqrtNegSkewSq V * invSqrtNegSkewSq V) = turningProj V := by
  have hSA := negSkewSq_isSelfAdjoint V
  have h1 : invSqrtNegSkewSq V * invSqrtNegSkewSq V =
      cfc (fun t : ℝ => (if t = 0 then (0 : ℝ) else (Real.sqrt t)⁻¹) *
        (if t = 0 then (0 : ℝ) else (Real.sqrt t)⁻¹)) (negSkewSq V) :=
    (cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _)).symm
  rw [h1]
  nth_rw 1 [← cfc_id ℝ (negSkewSq V) hSA]
  rw [← cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _), turningProj]
  refine cfc_congr fun t ht => ?_
  have ht0 : 0 ≤ t := negSkewSq_spectrum_nonneg V t ht
  by_cases h0 : t = 0
  · simp [h0]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    have hsq : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr htpos
    simp only [h0, ↓reduceIte, id_eq]
    field_simp [hsq]
    exact (Real.sq_sqrt ht0).symm

/-- `J^2 = -P` for any real orthogonal (or arbitrary) matrix `V`. -/
theorem quarterTurn_sq (V : Matrix ι ι ℝ) :
    quarterTurn V * quarterTurn V = -turningProj V := by
  have hcomm : Commute (skewPart V) (invSqrtNegSkewSq V) := commute_skewPart_cfc V _
  calc quarterTurn V * quarterTurn V
      = skewPart V * (invSqrtNegSkewSq V * skewPart V) * invSqrtNegSkewSq V := by
          simp only [quarterTurn, Matrix.mul_assoc]
    _ = skewPart V * (skewPart V * invSqrtNegSkewSq V) * invSqrtNegSkewSq V := by
          rw [← hcomm.eq]
    _ = (skewPart V * skewPart V) * (invSqrtNegSkewSq V * invSqrtNegSkewSq V) := by
          simp only [Matrix.mul_assoc]
    _ = -(negSkewSq V * (invSqrtNegSkewSq V * invSqrtNegSkewSq V)) := by
          simp [negSkewSq]
    _ = -turningProj V := by rw [negSkewSq_mul_invSqrt_sq]

theorem quarterTurn_mul_turningProj (V : Matrix ι ι ℝ) :
    quarterTurn V * turningProj V = quarterTurn V := by
  rw [quarterTurn, Matrix.mul_assoc, invSqrtNegSkewSq_mul_turningProj]

theorem turningProj_mul_quarterTurn (V : Matrix ι ι ℝ) :
    turningProj V * quarterTurn V = quarterTurn V := by
  rw [quarterTurn, ← Matrix.mul_assoc, turningProj_mul_skew]

theorem quarterTurn_cube (V : Matrix ι ι ℝ) :
    quarterTurn V * quarterTurn V * quarterTurn V = -quarterTurn V := by
  rw [quarterTurn_sq, Matrix.neg_mul, turningProj_mul_quarterTurn]

/-- `J^4 = P` (so `J^4 = 1` on `im P`). -/
theorem quarterTurn_pow_four (V : Matrix ι ι ℝ) : quarterTurn V ^ 4 = turningProj V := by
  have h4 : quarterTurn V ^ 4 = (quarterTurn V * quarterTurn V) * (quarterTurn V * quarterTurn V) := by
    simp [pow_succ, Matrix.mul_assoc]
  rw [h4, quarterTurn_sq, Matrix.neg_mul, Matrix.mul_neg, neg_neg, turningProj_idem]

/-- `Jᵀ = -J`. -/
theorem quarterTurn_transpose (V : Matrix ι ι ℝ) : (quarterTurn V)ᵀ = -quarterTurn V := by
  have hcomm : skewPart V * invSqrtNegSkewSq V = invSqrtNegSkewSq V * skewPart V :=
    (commute_skewPart_cfc V (fun t : ℝ => if t = 0 then (0 : ℝ) else (Real.sqrt t)⁻¹)).eq
  rw [quarterTurn, Matrix.transpose_mul, invSqrtNegSkewSq_transpose, skewPart_transpose,
    Matrix.mul_neg, hcomm]

/-- Every real matrix commuting with `V` commutes with `J`. -/
theorem commute_quarterTurn_of_commute {V B : Matrix ι ι ℝ} (hV : Vᵀ * V = 1)
    (hBV : B * V = V * B) : B * quarterTurn V = quarterTurn V * B := by
  have hBVt : B * Vᵀ = Vᵀ * B := commute_transpose_of_commute hV hBV
  have hBA : Commute (skewPart V) B := by
    show (1 / 2 : ℝ) • (V - Vᵀ) * B = B * ((1 / 2 : ℝ) • (V - Vᵀ))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hBV, hBVt]
  have hBS2 : Commute (negSkewSq V) B := by
    show -(skewPart V * skewPart V) * B = B * -(skewPart V * skewPart V)
    calc -(skewPart V * skewPart V) * B
        = -(skewPart V * (skewPart V * B)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(skewPart V * (B * skewPart V)) := by rw [hBA.eq]
      _ = -((skewPart V * B) * skewPart V) := by rw [← Matrix.mul_assoc]
      _ = -((B * skewPart V) * skewPart V) := by rw [hBA.eq]
      _ = B * -(skewPart V * skewPart V) := by rw [Matrix.mul_assoc, Matrix.mul_neg]
  have hBinv : Commute (invSqrtNegSkewSq V) B := hBS2.cfc_real _
  show B * (skewPart V * invSqrtNegSkewSq V) = (skewPart V * invSqrtNegSkewSq V) * B
  calc B * (skewPart V * invSqrtNegSkewSq V)
      = (B * skewPart V) * invSqrtNegSkewSq V := (Matrix.mul_assoc _ _ _).symm
    _ = (skewPart V * B) * invSqrtNegSkewSq V := by rw [hBA.eq]
    _ = skewPart V * (B * invSqrtNegSkewSq V) := Matrix.mul_assoc _ _ _
    _ = skewPart V * (invSqrtNegSkewSq V * B) := by rw [hBinv.eq]
    _ = (skewPart V * invSqrtNegSkewSq V) * B := (Matrix.mul_assoc _ _ _).symm

/-- `J * V = V * J`. -/
theorem quarterTurn_comm_self {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    quarterTurn V * V = V * quarterTurn V :=
  (commute_quarterTurn_of_commute hV rfl).symm

/-- `J * |S| = A` (`quarterTurn V * absSinPart V = skewPart V`). -/
theorem quarterTurn_mul_absSinPart (V : Matrix ι ι ℝ) :
    quarterTurn V * absSinPart V = skewPart V := by
  have hprod : invSqrtNegSkewSq V * absSinPart V = turningProj V := by
    rw [invSqrtNegSkewSq, absSinPart,
      ← cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _), turningProj]
    refine cfc_congr fun t ht => ?_
    have ht0 : 0 ≤ t := negSkewSq_spectrum_nonneg V t ht
    by_cases h0 : t = 0
    · simp [h0]
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
      have hsq : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr htpos
      simp [h0, hsq]
  rw [quarterTurn, Matrix.mul_assoc, hprod, skew_mul_turningProj]

/-- Polar decomposition `V = C + J * |S|`. -/
theorem polar_absSin_decomp (V : Matrix ι ι ℝ) :
    V = symmPart V + quarterTurn V * absSinPart V := by
  rw [quarterTurn_mul_absSinPart, symmPart_add_skewPart]

theorem angleMatrix_cos {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    cfc Real.cos (angleMatrix V) = symmPart V := by
  have hSA := symmPart_isSelfAdjoint V
  rw [angleMatrix, ← cfc_comp Real.cos Real.arccos (symmPart V) hSA
    Real.continuous_cos.continuousOn (contOn_spec _ _)]
  nth_rw 2 [← cfc_id ℝ (symmPart V) hSA]
  refine cfc_congr fun c hc => ?_
  obtain ⟨hc1, hc2⟩ := symmPart_spectrum_bounds hV c hc
  exact Real.cos_arccos hc1 hc2

theorem angleMatrix_sin {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    cfc Real.sin (angleMatrix V) = absSinPart V := by
  have hSA := symmPart_isSelfAdjoint V
  have h1 : cfc Real.sin (angleMatrix V) =
      cfc (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (symmPart V) := by
    rw [angleMatrix, ← cfc_comp Real.sin Real.arccos (symmPart V) hSA
      Real.continuous_sin.continuousOn (contOn_spec _ _)]
    refine cfc_congr fun c _ => ?_
    exact Real.sin_arccos c
  have h2 : cfc (fun x : ℝ => 1 - x ^ 2) (symmPart V) = negSkewSq V := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x ^ 2) (symmPart V)
        (contOn_spec _ _) (contOn_spec _ _),
      cfc_const_one ℝ (symmPart V) hSA, cfc_pow_id (symmPart V) 2 hSA]
    have hsq := symmPart_sq_add_negSkewSq hV
    rw [sq]
    calc 1 - symmPart V * symmPart V
        = (symmPart V * symmPart V + negSkewSq V) - symmPart V * symmPart V := by rw [hsq]
      _ = negSkewSq V := by abel
  rw [h1]
  change cfc (Real.sqrt ∘ (fun x : ℝ => 1 - x ^ 2)) (symmPart V) = absSinPart V
  rw [cfc_comp Real.sqrt (fun x : ℝ => 1 - x ^ 2) (symmPart V) hSA
    Real.continuous_sqrt.continuousOn (contOn_spec _ _), h2, absSinPart]

/-- Spectral trigonometric form `V = cos Θ + J sin Θ`. -/
theorem polar_trig_decomp {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    V = cfc Real.cos (angleMatrix V) + quarterTurn V * cfc Real.sin (angleMatrix V) := by
  rw [angleMatrix_cos hV, angleMatrix_sin hV, ← polar_absSin_decomp V]

/-- `J` commutes with `Θ = arccos C` (and hence with `cos Θ` and `sin Θ`). -/
theorem angleMatrix_comm_quarterTurn {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    Commute (angleMatrix V) (quarterTurn V) := by
  have hCJ : Commute (symmPart V) (quarterTurn V) := by
    show symmPart V * quarterTurn V = quarterTurn V * symmPart V
    have hVtJ : Vᵀ * quarterTurn V = quarterTurn V * Vᵀ :=
      commute_quarterTurn_of_commute hV (commute_V_transpose hV).eq.symm
    have hVJ : V * quarterTurn V = quarterTurn V * V := (quarterTurn_comm_self hV).symm
    simp only [symmPart, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hVJ, hVtJ]
  exact hCJ.cfc_real Real.arccos

/-- Every eigenvalue of `Θ` lies in `[0, π]`. -/
theorem angleMatrix_spectrum_bounds (V : Matrix ι ι ℝ) :
    ∀ θ ∈ spectrum ℝ (angleMatrix V), 0 ≤ θ ∧ θ ≤ Real.pi := by
  intro θ hθ
  rw [angleMatrix, cfc_map_spectrum (ha := symmPart_isSelfAdjoint V) (hf := contOn_spec _ _)] at hθ
  obtain ⟨c, _, rfl⟩ := hθ
  exact ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩

end PolarGeneral

/-! ## §2 Eigenvalues avoiding `±1` (`V - Vᵀ` invertible) -/

section Invertible

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For orthogonal `V`, `(V - Vᵀ) *ᵥ x = 0 ↔ (V * V - 1) *ᵥ x = 0`. -/
theorem orthogonal_sub_transpose_mulVec_eq_zero_iff {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1)
    (x : ι → ℝ) : (V - Vᵀ) *ᵥ x = 0 ↔ (V * V - 1) *ᵥ x = 0 := by
  have hVT : V * Vᵀ = 1 := mul_transpose_of_orth hV
  constructor
  · intro hx
    rw [Matrix.sub_mulVec, sub_eq_zero] at hx
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_mulVec,
      hVT, Matrix.one_mulVec, sub_self]
  · intro hx
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at hx
    have h1 : Vᵀ *ᵥ (V *ᵥ (V *ᵥ x)) = Vᵀ *ᵥ x := congrArg (fun y => Vᵀ *ᵥ y) hx
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] at h1
    rw [Matrix.sub_mulVec, h1, sub_self]

/-- For orthogonal `V`, `IsUnit (V - Vᵀ)` iff `V` has no nonzero `+1` or `-1` eigenvector. -/
theorem isUnit_sub_transpose_iff_no_pm_one_eigenvec {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) :
    IsUnit (V - Vᵀ) ↔ ∀ x : ι → ℝ, x ≠ 0 → V *ᵥ x ≠ x ∧ V *ᵥ x ≠ -x := by
  constructor
  · rintro ⟨u, hu⟩ x hx
    have hu_inj : ∀ y : ι → ℝ, (V - Vᵀ) *ᵥ y = 0 → y = 0 := by
      intro y hy
      calc y = (↑u⁻¹ * ↑u) *ᵥ y := by rw [u.inv_mul, Matrix.one_mulVec]
        _ = ↑u⁻¹ *ᵥ ((V - Vᵀ) *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hu]
        _ = 0 := by rw [hy, Matrix.mulVec_zero]
    constructor
    · intro h1
      apply hx
      apply hu_inj
      rw [orthogonal_sub_transpose_mulVec_eq_zero_iff hV, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, h1, h1, sub_self]
    · intro hneg1
      apply hx
      apply hu_inj
      rw [orthogonal_sub_transpose_mulVec_eq_zero_iff hV, Matrix.sub_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hneg1, Matrix.mulVec_neg, hneg1, neg_neg, sub_self]
  · intro hno
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨x, hx0, hxk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [orthogonal_sub_transpose_mulVec_eq_zero_iff hV, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero, ← Matrix.mulVec_mulVec] at hxk
    by_cases hplus : V *ᵥ x + x = 0
    · have hneg1 : V *ᵥ x = -x := eq_neg_of_add_eq_zero_left hplus
      exact (hno x hx0).2 hneg1
    · have h1 : V *ᵥ (V *ᵥ x + x) = V *ᵥ x + x := by
        rw [Matrix.mulVec_add, hxk, add_comm]
      exact (hno (V *ᵥ x + x) hplus).1 h1

theorem isUnit_negSkewSq_of_isUnit_sub_transpose {V : Matrix ι ι ℝ}
    (hU : IsUnit (V - Vᵀ)) : IsUnit (negSkewSq V) := by
  obtain ⟨u, hu⟩ := hU
  let uv : Matrix ι ι ℝ := ↑u
  let ui : Matrix ι ι ℝ := ↑u⁻¹
  have heq : negSkewSq V = (-1 / 4 : ℝ) • (uv * uv) := by
    rw [negSkewSq, skewPart, ← hu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← neg_smul]
    congr 1
    norm_num
  rw [heq]
  refine ⟨⟨(-1 / 4 : ℝ) • (uv * uv), (-4 : ℝ) • (ui * ui), ?_, ?_⟩, rfl⟩
  · calc ((-1 / 4 : ℝ) • (uv * uv)) * ((-4 : ℝ) • (ui * ui))
        = ((-1 / 4 : ℝ) * (-4 : ℝ)) • (uv * (uv * ui) * ui) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [show uv * ui = 1 from u.mul_inv, Matrix.mul_one,
            show uv * ui = 1 from u.mul_inv]; norm_num
  · calc ((-4 : ℝ) • (ui * ui)) * ((-1 / 4 : ℝ) • (uv * uv))
        = ((-4 : ℝ) * (-1 / 4 : ℝ)) • (ui * (ui * uv) * uv) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [show ui * uv = 1 from u.inv_mul, Matrix.mul_one,
            show ui * uv = 1 from u.inv_mul]; norm_num

theorem negSkewSq_posDef {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    (negSkewSq V).PosDef :=
  (negSkewSq_posSemidef V).posDef_iff_isUnit.mpr (isUnit_negSkewSq_of_isUnit_sub_transpose hU)

theorem absSinPart_posSemidef (V : Matrix ι ι ℝ) : (absSinPart V).PosSemidef := by
  let Q4 := cfc (fun t : ℝ => Real.sqrt (Real.sqrt t)) (negSkewSq V)
  have hQ4_sym : Q4ᵀ = Q4 :=
    (cfc_predicate (fun t : ℝ => Real.sqrt (Real.sqrt t)) (negSkewSq V)).isHermitian.isSymm.eq
  have hQ4_sq : Q4 * Q4 = absSinPart V := by
    rw [← cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _), absSinPart]
    refine cfc_congr fun t _ => Real.mul_self_sqrt (Real.sqrt_nonneg t)
  rw [← hQ4_sq]
  nth_rw 1 [← hQ4_sym]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Q4

theorem absSinPart_isUnit {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    IsUnit (absSinPart V) := by
  have hS2U := isUnit_negSkewSq_of_isUnit_sub_transpose hU
  have h0 : (0 : ℝ) ∉ spectrum ℝ (negSkewSq V) := spectrum.zero_notMem ℝ hS2U
  rw [absSinPart, isUnit_cfc_iff _ _ (contOn_spec _ _) (negSkewSq_isSelfAdjoint V)]
  intro x hx
  have hxpos : 0 < x := lt_of_le_of_ne (negSkewSq_spectrum_nonneg V x hx) (fun h => h0 (h ▸ hx))
  exact Real.sqrt_ne_zero'.mpr hxpos

theorem absSinPart_posDef {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    (absSinPart V).PosDef :=
  (absSinPart_posSemidef V).posDef_iff_isUnit.mpr (absSinPart_isUnit hU)

/-- When `V - Vᵀ` is invertible, `invSqrtNegSkewSq V = (absSinPart V)⁻¹` (`(-A^2)^{-1/2}`). -/
theorem invSqrtNegSkewSq_eq_inv_sqrt {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    invSqrtNegSkewSq V = (absSinPart V)⁻¹ := by
  have hS2U := isUnit_negSkewSq_of_isUnit_sub_transpose hU
  have h0 : (0 : ℝ) ∉ spectrum ℝ (negSkewSq V) := spectrum.zero_notMem ℝ hS2U
  have hinv_eq : invSqrtNegSkewSq V =
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (negSkewSq V) := by
    refine cfc_congr fun t ht => ?_
    have hne : t ≠ 0 := fun h => h0 (h ▸ ht)
    simp [hne]
  rw [hinv_eq, cfc_inv Real.sqrt (negSkewSq V) (fun x hx => by
    have hxpos : 0 < x := lt_of_le_of_ne (negSkewSq_spectrum_nonneg V x hx) (fun h => h0 (h ▸ hx))
    exact Real.sqrt_ne_zero'.mpr hxpos) (contOn_spec _ _) (negSkewSq_isSelfAdjoint V)]
  obtain ⟨u, hu⟩ := absSinPart_isUnit hU
  rw [← absSinPart, ← hu, Ring.inverse_unit]
  exact (Matrix.inv_eq_left_inv u.inv_mul).symm

/-- When `V - Vᵀ` is invertible, `turningProj V = 1`. -/
theorem turningProj_eq_one {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    turningProj V = 1 := by
  have hS2U := isUnit_negSkewSq_of_isUnit_sub_transpose hU
  have h0 : (0 : ℝ) ∉ spectrum ℝ (negSkewSq V) := spectrum.zero_notMem ℝ hS2U
  rw [turningProj, ← cfc_one ℝ (negSkewSq V) (negSkewSq_isSelfAdjoint V)]
  refine cfc_congr fun t ht => ?_
  have hne : t ≠ 0 := fun h => h0 (h ▸ ht)
  simp [hne]

/-- `J^2 = -1` when `V - Vᵀ` is invertible. -/
theorem quarterTurn_sq_eq_neg_one {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    quarterTurn V * quarterTurn V = -1 := by
  rw [quarterTurn_sq, turningProj_eq_one hU]

/-- `J^4 = 1` when `V - Vᵀ` is invertible. -/
theorem quarterTurn_pow_four_eq_one {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    quarterTurn V ^ 4 = 1 := by
  rw [quarterTurn_pow_four, turningProj_eq_one hU]

/-- `J` is orthogonal (`J * Jᵀ = 1 ∧ Jᵀ * J = 1`) when `V - Vᵀ` is invertible. -/
theorem quarterTurn_orthogonal {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ)) :
    quarterTurn V * (quarterTurn V)ᵀ = 1 ∧ (quarterTurn V)ᵀ * quarterTurn V = 1 := by
  rw [quarterTurn_transpose, Matrix.mul_neg, Matrix.neg_mul, quarterTurn_sq_eq_neg_one hU, neg_neg]
  exact ⟨rfl, rfl⟩

/-- Every eigenvalue of `Θ = arccos C` lies strictly in `(0, π)` when `V - Vᵀ` is invertible. -/
theorem angleMatrix_spectrum_strict {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) (hU : IsUnit (V - Vᵀ)) :
    ∀ θ ∈ spectrum ℝ (angleMatrix V), 0 < θ ∧ θ < Real.pi := by
  have hC := symmPart_isHermitian V
  have hS2U := isUnit_negSkewSq_of_isUnit_sub_transpose hU
  obtain ⟨u, hu⟩ := hS2U
  have h_strict_c : ∀ c ∈ spectrum ℝ (symmPart V), -1 < c ∧ c < 1 := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := symmPart_spectrum_bounds hV c hc
    rw [hC.spectrum_real_eq_range_eigenvalues] at hc
    obtain ⟨i, rfl⟩ := hc
    set v : ι → ℝ := ⇑(hC.eigenvectorBasis i)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hC.eigenvectorBasis.orthonormal.ne_zero i
      exact PiLp.ext fun j => congrFun hv0 j
    have hCv : symmPart V *ᵥ v = (hC.eigenvalues i) • v := hC.mulVec_eigenvectorBasis i
    have hS2v : negSkewSq V *ᵥ v = (1 - hC.eigenvalues i ^ 2) • v := by
      have hsub : negSkewSq V = 1 - symmPart V * symmPart V := by
        have h := symmPart_sq_add_negSkewSq hV
        calc negSkewSq V = (symmPart V * symmPart V + negSkewSq V) - symmPart V * symmPart V := by
              abel
          _ = 1 - symmPart V * symmPart V := by rw [h]
      rw [hsub, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hCv,
        Matrix.mulVec_smul, hCv, smul_smul, ← sq]
      nth_rw 1 [← one_smul ℝ v]
      rw [← sub_smul]
    have hne : 1 - hC.eigenvalues i ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hS2v
      apply hv_ne
      calc v = (↑u⁻¹ * ↑u) *ᵥ v := by rw [u.inv_mul, Matrix.one_mulVec]
        _ = ↑u⁻¹ *ᵥ (negSkewSq V *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hu]
        _ = 0 := by rw [hS2v, Matrix.mulVec_zero]
    have hsq_lt : hC.eigenvalues i ^ 2 < 1 := by
      have hle : hC.eigenvalues i ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.mpr (abs_le.mpr ⟨hc1, hc2⟩)
      exact lt_of_le_of_ne hle (fun h => hne (by linarith))
    exact abs_lt.mp (by nlinarith [sq_abs (hC.eigenvalues i)])
  intro θ hθ
  rw [angleMatrix, cfc_map_spectrum (ha := symmPart_isSelfAdjoint V) (hf := contOn_spec _ _)] at hθ
  obtain ⟨c, hc, rfl⟩ := hθ
  obtain ⟨hc1, hc2⟩ := h_strict_c c hc
  exact ⟨Real.arccos_pos.mpr hc2, Real.arccos_lt_pi.mpr hc1⟩

/-- No quaternionic unit exists for `J`: no real matrix `B` commutes with `V`, squares to `-1`,
and anticommutes with `J` (on any nonempty finite dimension). -/
theorem no_quaternionic_unit [Nonempty ι] {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1)
    (hU : IsUnit (V - Vᵀ)) (B : Matrix ι ι ℝ) (hBV : B * V = V * B) (hB2 : B * B = -1)
    (hanti : B * quarterTurn V = -(quarterTurn V * B)) : False := by
  have hcomm : B * quarterTurn V = quarterTurn V * B := commute_quarterTurn_of_commute hV hBV
  have hJB0 : quarterTurn V * B = 0 := by
    have h2 : (2 : ℝ) • (quarterTurn V * B) = 0 := by
      have h := hcomm.symm.trans hanti
      have h' : quarterTurn V * B + quarterTurn V * B = 0 := by
        calc quarterTurn V * B + quarterTurn V * B
            = -(quarterTurn V * B) + quarterTurn V * B := by nth_rw 1 [← h]
          _ = 0 := neg_add_cancel _
      simpa [two_smul] using h'
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hJ0 : quarterTurn V = 0 := by
    calc quarterTurn V = quarterTurn V * (-(B * B)) := by rw [hB2, neg_neg, Matrix.mul_one]
      _ = -((quarterTurn V * B) * B) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hJB0, Matrix.zero_mul, neg_zero]
  have hneg1 : (-1 : Matrix ι ι ℝ) = 0 := by
    rw [← quarterTurn_sq_eq_neg_one hU, hJ0, Matrix.zero_mul]
  have h10 : (-1 : ℝ) = 0 := by
    have := congrArg (fun M : Matrix ι ι ℝ => M (Classical.arbitrary ι) (Classical.arbitrary ι)) hneg1
    simp at this
  norm_num at h10

/-- Uniqueness of the quarter turn: if `J'` is skew-symmetric, squares to `-1`, commutes with a
positive-definite symmetric `S_pos` such that `V - C = J' * S_pos`, then `J' = quarterTurn V`. -/
theorem quarterTurn_unique {V : Matrix ι ι ℝ} (hU : IsUnit (V - Vᵀ))
    (J' S_pos : Matrix ι ι ℝ) (hJ'2 : J' * J' = -1)
    (hS_pos : S_pos.PosDef) (hJS : Commute J' S_pos)
    (hV_eq : V - symmPart V = J' * S_pos) :
    J' = quarterTurn V := by
  have hA_eq : skewPart V = J' * S_pos := by
    have : skewPart V = V - symmPart V := by
      ext i j; simp [skewPart, symmPart]; ring
    rw [this, hV_eq]
  have hS2_eq : negSkewSq V = S_pos * S_pos := by
    rw [negSkewSq, hA_eq]
    calc -((J' * S_pos) * (J' * S_pos))
        = -(J' * (S_pos * J') * S_pos) := by simp only [Matrix.mul_assoc]
      _ = -(J' * (J' * S_pos) * S_pos) := by rw [hJS.eq]
      _ = -((J' * J') * (S_pos * S_pos)) := by simp only [Matrix.mul_assoc]
      _ = S_pos * S_pos := by rw [hJ'2, Matrix.neg_mul, neg_neg, Matrix.one_mul]
  have hS_eq_abs : S_pos = absSinPart V := by
    have hSA : IsSelfAdjoint S_pos := hS_pos.isHermitian.isSelfAdjoint
    have h1 : cfc (fun x : ℝ => x ^ 2) S_pos = S_pos * S_pos := by
      rw [cfc_pow_id (R := ℝ) S_pos 2 hSA, sq]
    have h2 : cfc (Real.sqrt ∘ (fun x : ℝ => x ^ 2)) S_pos =
        cfc Real.sqrt (cfc (fun x : ℝ => x ^ 2) S_pos) :=
      cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) S_pos hSA
        Real.continuous_sqrt.continuousOn (contOn_spec _ _)
    have h3 : cfc (id : ℝ → ℝ) S_pos = cfc (Real.sqrt ∘ (fun x : ℝ => x ^ 2)) S_pos := by
      refine cfc_congr fun x hx => ?_
      rw [hS_pos.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (Real.sqrt_sq (le_of_lt (hS_pos.eigenvalues_pos i))).symm
    rw [absSinPart, hS2_eq, ← h1, ← h2, ← h3, cfc_id ℝ S_pos hSA]
  have hJ'_abs : J' * absSinPart V = quarterTurn V * absSinPart V := by
    calc J' * absSinPart V = J' * S_pos := by rw [hS_eq_abs]
      _ = skewPart V := hA_eq.symm
      _ = quarterTurn V * absSinPart V := (quarterTurn_mul_absSinPart V).symm
  obtain ⟨u, hu⟩ := absSinPart_isUnit hU
  calc J' = J' * (↑u * ↑u⁻¹) := by rw [u.mul_inv, Matrix.mul_one]
    _ = (J' * absSinPart V) * ↑u⁻¹ := by rw [hu, Matrix.mul_assoc]
    _ = (quarterTurn V * absSinPart V) * ↑u⁻¹ := by rw [hJ'_abs]
    _ = quarterTurn V * (↑u * ↑u⁻¹) := by rw [hu, Matrix.mul_assoc]
    _ = quarterTurn V := by rw [u.mul_inv, Matrix.mul_one]

end Invertible

/-! ## §3 Addition to E2: the `±1` eigenspaces and the orthogonal complement -/

section AdditionToE2

/-- No real quarter turn `f` with `f(f v) = -v` exists on a 1-dimensional subspace `ℝ ∙ v`. -/
theorem no_one_dim_complex_structure {ι : Type*} {v : ι → ℝ} (hv : v ≠ 0) (μ : ℝ)
    (hμ : μ • (μ • v) = -v) : False := by
  have h0 : (μ * μ + 1) • v = 0 := by
    rw [add_smul, mul_smul, hμ, one_smul, neg_add_cancel]
  rcases smul_eq_zero.mp h0 with h | h
  · nlinarith [mul_self_nonneg μ]
  · exact hv h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the `+1` eigenspace of orthogonal `V`, `A = 0`, `J = 0`, `P = 0`, `(1 - P) x = x`, and
`V x = +1 x` (`J^0`). -/
theorem on_plus_one_eigenspace {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) {x : ι → ℝ}
    (hx : V *ᵥ x = x) :
    Vᵀ *ᵥ x = x ∧
    skewPart V *ᵥ x = 0 ∧
    negSkewSq V *ᵥ x = 0 ∧
    turningProj V *ᵥ x = 0 ∧
    (1 - turningProj V) *ᵥ x = x ∧
    quarterTurn V *ᵥ x = 0 ∧
    V *ᵥ x = (1 : Matrix ι ι ℝ) *ᵥ x := by
  have hVtx : Vᵀ *ᵥ x = x := by
    calc Vᵀ *ᵥ x = Vᵀ *ᵥ (V *ᵥ x) := by rw [hx]
      _ = (Vᵀ * V) *ᵥ x := Matrix.mulVec_mulVec _ _ _
      _ = x := by rw [hV, Matrix.one_mulVec]
  have hAx : skewPart V *ᵥ x = 0 := by
    simp [skewPart, Matrix.smul_mulVec, Matrix.sub_mulVec, hx, hVtx]
  have hS2x : negSkewSq V *ᵥ x = 0 := by
    rw [negSkewSq, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, neg_zero]
  have hcomm : Commute (invSqrtNegSkewSq V) (skewPart V) :=
    (commute_skewPart_cfc V _).symm
  have hJx : quarterTurn V *ᵥ x = 0 := by
    rw [quarterTurn, ← hcomm.eq, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero]
  have hPx : turningProj V *ᵥ x = 0 := by
    have h := congrArg (fun y => -y) (show (-turningProj V) *ᵥ x = 0 by
      rw [← quarterTurn_sq, ← Matrix.mulVec_mulVec, hJx, Matrix.mulVec_zero])
    simpa [Matrix.neg_mulVec] using h
  refine ⟨hVtx, hAx, hS2x, hPx, ?_, hJx, by rw [hx, Matrix.one_mulVec]⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPx, sub_zero]

/-- On the `-1` eigenspace of orthogonal `V`, `A = 0`, `J = 0`, `P = 0`, `(1 - P) x = x`, and
`V x = -x` (acting as `-1`, matching `J^2` on the turning space). -/
theorem on_minus_one_eigenspace {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) {x : ι → ℝ}
    (hx : V *ᵥ x = -x) :
    Vᵀ *ᵥ x = -x ∧
    skewPart V *ᵥ x = 0 ∧
    negSkewSq V *ᵥ x = 0 ∧
    turningProj V *ᵥ x = 0 ∧
    (1 - turningProj V) *ᵥ x = x ∧
    quarterTurn V *ᵥ x = 0 ∧
    V *ᵥ x = (-1 : Matrix ι ι ℝ) *ᵥ x := by
  have hVtx : Vᵀ *ᵥ x = -x := by
    calc Vᵀ *ᵥ x = -(Vᵀ *ᵥ (-x)) := by rw [Matrix.mulVec_neg, neg_neg]
      _ = -(Vᵀ *ᵥ (V *ᵥ x)) := by rw [hx]
      _ = -x := by rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hAx : skewPart V *ᵥ x = 0 := by
    simp [skewPart, Matrix.smul_mulVec, Matrix.sub_mulVec, hx, hVtx]
  have hS2x : negSkewSq V *ᵥ x = 0 := by
    rw [negSkewSq, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero, neg_zero]
  have hcomm : Commute (invSqrtNegSkewSq V) (skewPart V) :=
    (commute_skewPart_cfc V _).symm
  have hJx : quarterTurn V *ᵥ x = 0 := by
    rw [quarterTurn, ← hcomm.eq, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_zero]
  have hPx : turningProj V *ᵥ x = 0 := by
    have h : (-turningProj V) *ᵥ x = 0 := by
      rw [← quarterTurn_sq, ← Matrix.mulVec_mulVec, hJx, Matrix.mulVec_zero]
    have h' := congrArg (fun y => -y) h
    simpa [Matrix.neg_mulVec] using h'
  refine ⟨hVtx, hAx, hS2x, hPx, ?_, hJx, by rw [hx, Matrix.neg_mulVec, Matrix.one_mulVec]⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPx, sub_zero]

/-- Every vector in `ker(V - Vᵀ)` splits orthogonally into a `+1` eigenvector and a `-1`
eigenvector of `V`. -/
theorem ker_sub_transpose_split {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) {y : ι → ℝ}
    (hy : (V - Vᵀ) *ᵥ y = 0) :
    let yPlus : ι → ℝ := (1 / 2 : ℝ) • (y + V *ᵥ y)
    let yMinus : ι → ℝ := (1 / 2 : ℝ) • (y - V *ᵥ y)
    y = yPlus + yMinus ∧
    V *ᵥ yPlus = yPlus ∧
    V *ᵥ yMinus = -yMinus ∧
    yPlus ⬝ᵥ yMinus = 0 := by
  intro yPlus yMinus
  have hVVy : V *ᵥ (V *ᵥ y) = y := by
    rw [orthogonal_sub_transpose_mulVec_eq_zero_iff hV, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero, ← Matrix.mulVec_mulVec] at hy
    exact hy
  have hnorm : (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp [yPlus, yMinus]; ring
  · simp only [yPlus, Matrix.mulVec_smul, Matrix.mulVec_add, hVVy, add_comm]
  · ext i; simp [yMinus, Matrix.mulVec_smul, Matrix.mulVec_sub, hVVy]; ring
  · simp only [yPlus, yMinus, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, hnorm, dotProduct_comm (V *ᵥ y) y]
    ring

/-- Orthogonal decomposition into turning part `im P` (where `J^4 = 1`) and `±1` part
`ker(V - Vᵀ)` (where `A = 0` and `J = 0`). -/
theorem orthogonal_complement_split {V : Matrix ι ι ℝ} (_hV : Vᵀ * V = 1) (x : ι → ℝ) :
    let xTurn := turningProj V *ᵥ x
    let xStatic := (1 - turningProj V) *ᵥ x
    x = xTurn + xStatic ∧
    xTurn ⬝ᵥ xStatic = 0 ∧
    (V - Vᵀ) *ᵥ xStatic = 0 ∧
    (quarterTurn V * quarterTurn V) *ᵥ xTurn = -xTurn ∧
    (quarterTurn V ^ 4) *ᵥ xTurn = xTurn := by
  intro xTurn xStatic
  have hP_sym : (turningProj V)ᵀ = turningProj V := turningProj_transpose V
  have hP_idem : turningProj V * turningProj V = turningProj V := turningProj_idem V
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [xTurn, xStatic, Matrix.sub_mulVec, Matrix.one_mulVec]
  · calc xTurn ⬝ᵥ xStatic
        = ((1 - turningProj V) *ᵥ x) ⬝ᵥ (turningProj V *ᵥ x) := dotProduct_comm _ _
      _ = x ⬝ᵥ ((turningProj V)ᵀ *ᵥ ((1 - turningProj V) *ᵥ x)) :=
            (Matrix.dotProduct_transpose_mulVec (turningProj V) x _).symm
      _ = x ⬝ᵥ ((turningProj V * (1 - turningProj V)) *ᵥ x) := by
            rw [hP_sym, Matrix.mulVec_mulVec]
      _ = 0 := by
            have hz : turningProj V * (1 - turningProj V) = 0 := by
              rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
            rw [hz, Matrix.zero_mulVec, dotProduct_zero]
  · have hA : skewPart V * (1 - turningProj V) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, skew_mul_turningProj, sub_self]
    have hVsub : V - Vᵀ = (2 : ℝ) • skewPart V := by
      ext i j; simp [skewPart]
    dsimp only [xStatic]
    rw [Matrix.mulVec_mulVec, hVsub, Matrix.smul_mul, hA, smul_zero, Matrix.zero_mulVec]
  · dsimp only [xTurn]
    rw [quarterTurn_sq, Matrix.neg_mulVec, Matrix.mulVec_mulVec, hP_idem]
  · dsimp only [xTurn]
    rw [quarterTurn_pow_four, Matrix.mulVec_mulVec, hP_idem]

/-- On `im P`, `V - Vᵀ` has explicit inverse `-(1/2) (invSqrt^2 * A)`:
`(-(1/2) • (invSqrt^2 * A)) * (V - Vᵀ) = P` and `(V - Vᵀ) * (-(1/2) • (invSqrt^2 * A)) = P`. -/
theorem sub_transpose_inv_on_turning (V : Matrix ι ι ℝ) :
    let invV : Matrix ι ι ℝ :=
      (-1 / 2 : ℝ) • (invSqrtNegSkewSq V * invSqrtNegSkewSq V * skewPart V)
    invV * (V - Vᵀ) = turningProj V ∧ (V - Vᵀ) * invV = turningProj V := by
  intro invV
  have hVsub : V - Vᵀ = (2 : ℝ) • skewPart V := by
    ext i j; simp [skewPart]
  have hcomm : Commute (skewPart V) (invSqrtNegSkewSq V) := commute_skewPart_cfc V _
  have h_inv_sq : invSqrtNegSkewSq V * invSqrtNegSkewSq V * negSkewSq V = turningProj V := by
    have hS2_comm : Commute (negSkewSq V) (invSqrtNegSkewSq V * invSqrtNegSkewSq V) := by
      have h := cfc_commute_cfc id
        (fun t : ℝ => (if t = 0 then (0 : ℝ) else (Real.sqrt t)⁻¹) *
          (if t = 0 then (0 : ℝ) else (Real.sqrt t)⁻¹)) (negSkewSq V)
      rw [cfc_id ℝ (negSkewSq V) (negSkewSq_isSelfAdjoint V),
        cfc_mul _ _ (negSkewSq V) (contOn_spec _ _) (contOn_spec _ _)] at h
      exact h
    rw [← negSkewSq_mul_invSqrt_sq V, ← hS2_comm.eq]
  have h_left : invV * (V - Vᵀ) = turningProj V := by
    rw [hVsub]
    calc (-1 / 2 : ℝ) • (invSqrtNegSkewSq V * invSqrtNegSkewSq V * skewPart V) *
          ((2 : ℝ) • skewPart V)
        = ((-1 / 2 : ℝ) * 2) •
            (invSqrtNegSkewSq V * invSqrtNegSkewSq V * (skewPart V * skewPart V)) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = invSqrtNegSkewSq V * invSqrtNegSkewSq V * negSkewSq V := by
            simp [negSkewSq]
      _ = turningProj V := h_inv_sq
  have hcomm_invV : Commute (skewPart V) invV := by
    show skewPart V * ((-1 / 2 : ℝ) • (invSqrtNegSkewSq V * invSqrtNegSkewSq V * skewPart V)) =
      ((-1 / 2 : ℝ) • (invSqrtNegSkewSq V * invSqrtNegSkewSq V * skewPart V)) * skewPart V
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc skewPart V * (invSqrtNegSkewSq V * invSqrtNegSkewSq V * skewPart V)
        = (skewPart V * invSqrtNegSkewSq V) * invSqrtNegSkewSq V * skewPart V := by
            simp only [Matrix.mul_assoc]
      _ = (invSqrtNegSkewSq V * skewPart V) * invSqrtNegSkewSq V * skewPart V := by
            rw [hcomm.eq]
      _ = invSqrtNegSkewSq V * (skewPart V * invSqrtNegSkewSq V) * skewPart V := by
            simp only [Matrix.mul_assoc]
      _ = invSqrtNegSkewSq V * (invSqrtNegSkewSq V * skewPart V) * skewPart V := by
            rw [hcomm.eq]
      _ = invSqrtNegSkewSq V * invSqrtNegSkewSq V * skewPart V * skewPart V := by
            simp only [Matrix.mul_assoc]
  refine ⟨h_left, ?_⟩
  rw [hVsub, Matrix.smul_mul, hcomm_invV.eq, ← Matrix.mul_smul, ← hVsub]
  exact h_left

end AdditionToE2

/-! ## §4 Addition to E2 for the E8 tick `W` (`TurnHoldsOneHop.Wm`) -/

section E8Tick

open Physics.Stack.TurnHoldsOneHop
open Physics.Tick.DayClosedForm
open Physics.Tick.ThreeSixtyFours (pairD E8_eq)

/-- Explicit `-1` eigenvector of the E8 tick `Wm` (the positive root in `DayClosedForm.restA`). -/
def minusOneVec : Physics.Tick.ThreeSixtyFours.V := ![1, 2, 2, 3, 2, 2, 1, 1]

theorem minusOneVec_in_restA : minusOneVec ∈ restA := by decide +kernel

/-- The day vector `Tvec` is fixed (`+1` eigenvector) by `Wm`. -/
theorem W_plus_one_Tvec : Wm *ᵥ Tvec = Tvec := W_keeps_T.1

/-- `minusOneVec` is a `-1` eigenvector of `Wm`. -/
theorem W_minus_one_vec : Wm *ᵥ minusOneVec = -minusOneVec := by decide +kernel

/-- `Tvec` and `minusOneVec` are E8-orthogonal, with squared norms `30` and `2`. -/
theorem Tvec_minusOneVec_pairings :
    pairD Tvec minusOneVec = 0 ∧
    pairD Tvec Tvec = 30 ∧
    pairD minusOneVec minusOneVec = 2 := by
  decide +kernel

/-! ### Exact integer RREF certificates for `ker(Wm - 1)`, `ker(Wm + 1)`, `ker(Wm^2 - 1)` -/

private def L1_2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 2, 2, -4, 0, 0, 0, 6;
     0, -1, 0, 0, -1, -1, -1, 11;
     0, 1, 0, -2, -1, -1, -1, 15;
     0, 0, 0, -2, -2, -2, -2, 28;
     0, 0, 0, 0, -2, -2, -2, 18;
     0, 0, 0, 0, 0, -2, -2, 10;
     0, 0, 0, 0, 0, 0, -2, 4;
     2, 3, 2, -6, 1, 1, 1, 1]

private def R1_2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, -6;
     0, 2, 0, 0, 0, 0, 0, -12;
     0, 0, 2, 0, 0, 0, 0, -16;
     0, 0, 0, 2, 0, 0, 0, -30;
     0, 0, 0, 0, 2, 0, 0, -20;
     0, 0, 0, 0, 0, 2, 0, -12;
     0, 0, 0, 0, 0, 0, 2, -6;
     0, 0, 0, 0, 0, 0, 0, 0]

private def L2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, -1, 1, -1, 0;
     1, 0, -1, 1, -1, 1, -1, -1;
     -1, 0, 1, 0, 0, 0, 0, -2;
     0, 0, 0, 1, -1, 1, -1, -2;
     0, 0, 0, 0, 1, -1, 1, -3;
     0, 0, 0, 0, 0, 1, -1, -1;
     0, 0, 0, 0, 0, 0, 1, -2;
     0, 1, 0, 0, -1, 1, -1, 1]

private def R2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, -1;
     0, 1, 0, 0, 0, 0, 0, -2;
     0, 0, 1, 0, 0, 0, 0, -2;
     0, 0, 0, 1, 0, 0, 0, -3;
     0, 0, 0, 0, 1, 0, 0, -2;
     0, 0, 0, 0, 0, 1, 0, -2;
     0, 0, 0, 0, 0, 0, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 0]

private def L12 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, -1, 1, -1, 2, -1;
     0, 0, 1, -2, 1, -1, 3, -1;
     0, 0, -1, 1, -1, 0, 2, -1;
     0, 0, 0, -1, 0, -1, 6, -4;
     0, 0, 0, 0, -1, 0, 3, -2;
     0, 0, 0, 0, 0, -1, 2, -1;
     1, 0, 1, -3, 2, -1, 2, -1;
     0, 1, 0, 0, -1, 1, -1, 1]

private def R12 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, -1, 0;
     0, 1, 0, 0, 0, 0, -2, 0;
     0, 0, 1, 0, 0, 0, -3, 1;
     0, 0, 0, 1, 0, 0, -6, 3;
     0, 0, 0, 0, 1, 0, -4, 2;
     0, 0, 0, 0, 0, 1, -2, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

private theorem cert_L1 : L1_2 * (Wm - 1) = R1_2 := by decide +kernel
private theorem cert_L2 : L2 * (Wm + 1) = R2 := by decide +kernel
private theorem cert_L12 : L12 * (Wm * Wm - 1) = R12 := by decide +kernel

/-- Real E8 tick matrix. -/
noncomputable def WmR : Matrix (Fin 8) (Fin 8) ℝ := Wm.map (Int.castRingHom ℝ)

/-- Real day vector `b` (`Tvec`). -/
noncomputable def TvecR : Fin 8 → ℝ := fun i => (Tvec i : ℝ)

/-- Real `-1` eigenvector of `WmR`. -/
noncomputable def minusOneVecR : Fin 8 → ℝ := fun i => (minusOneVec i : ℝ)

private lemma cast_mulVec (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    M.map (Int.castRingHom ℝ) *ᵥ (fun i => (v i : ℝ)) = fun i => ((M *ᵥ v) i : ℝ) := by
  ext i
  change (M.map (Int.castRingHom ℝ) *ᵥ (Int.castRingHom ℝ ∘ v)) i = Int.castRingHom ℝ ((M *ᵥ v) i)
  rw [RingHom.map_mulVec]

private lemma map_smul_int (c : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    (c • M).map (Int.castRingHom ℝ) = (c : ℝ) • M.map (Int.castRingHom ℝ) := by
  ext i j
  dsimp only [Matrix.map_apply, Matrix.smul_apply]
  simp only [Int.coe_castRingHom, smul_eq_mul, Int.cast_mul]

private lemma map_one_int :
    (1 : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_sub_int (M N : Matrix (Fin 8) (Fin 8) ℤ) :
    (M - N).map (Int.castRingHom ℝ) = M.map (Int.castRingHom ℝ) - N.map (Int.castRingHom ℝ) := by
  ext i j; simp

private lemma map_add_int (M N : Matrix (Fin 8) (Fin 8) ℤ) :
    (M + N).map (Int.castRingHom ℝ) = M.map (Int.castRingHom ℝ) + N.map (Int.castRingHom ℝ) := by
  ext i j; simp

theorem WmR_TvecR : WmR *ᵥ TvecR = TvecR := by
  unfold WmR TvecR
  rw [cast_mulVec, W_plus_one_Tvec]

theorem WmR_minusOneVecR : WmR *ᵥ minusOneVecR = -minusOneVecR := by
  unfold WmR minusOneVecR
  rw [cast_mulVec, W_minus_one_vec]
  ext i; simp

/-- The `+1` eigenspace of `WmR` in `ℝ⁸` is exactly the 1-dimensional line spanned by `TvecR`. -/
theorem WmR_plus_one_eigenspace (v : Fin 8 → ℝ) :
    WmR *ᵥ v = v ↔ ∃ c : ℝ, v = c • TvecR := by
  constructor
  · intro hv
    have h0 : (WmR - 1) *ᵥ v = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]
    have hcert : L1_2.map (Int.castRingHom ℝ) * (WmR - 1) = R1_2.map (Int.castRingHom ℝ) := by
      have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) cert_L1
      rw [Matrix.map_mul, map_sub_int, map_one_int] at h
      exact h
    have hR : R1_2.map (Int.castRingHom ℝ) *ᵥ v = 0 := by
      rw [← hcert, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    refine ⟨v 7, ?_⟩
    ext i
    have hi := fun j : Fin 8 => congrFun hR j
    fin_cases i
    · have := hi 0; simp [R1_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec]; linarith
    · have := hi 1; simp [R1_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec]; linarith
    · have := hi 2; simp [R1_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec]; linarith
    · have := hi 3; simp [R1_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec]; linarith
    · have := hi 4; simp [R1_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec]; linarith
    · have := hi 5; simp [R1_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec]; linarith
    · have := hi 6; simp [R1_2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec]; linarith
    · simp [TvecR, Tvec]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, WmR_TvecR]

/-- The `-1` eigenspace of `WmR` in `ℝ⁸` is exactly the 1-dimensional line spanned by
`minusOneVecR`. -/
theorem WmR_minus_one_eigenspace (v : Fin 8 → ℝ) :
    WmR *ᵥ v = -v ↔ ∃ c : ℝ, v = c • minusOneVecR := by
  constructor
  · intro hv
    have h0 : (WmR + 1) *ᵥ v = 0 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hv, neg_add_cancel]
    have hcert : L2.map (Int.castRingHom ℝ) * (WmR + 1) = R2.map (Int.castRingHom ℝ) := by
      have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) cert_L2
      rw [Matrix.map_mul, map_add_int, map_one_int] at h
      exact h
    have hR : R2.map (Int.castRingHom ℝ) *ᵥ v = 0 := by
      rw [← hcert, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    refine ⟨v 7, ?_⟩
    ext i
    have hi := fun j : Fin 8 => congrFun hR j
    fin_cases i
    · have := hi 0; simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [minusOneVecR, minusOneVec]; linarith
    · have := hi 1; simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [minusOneVecR, minusOneVec]; linarith
    · have := hi 2; simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [minusOneVecR, minusOneVec]; linarith
    · have := hi 3; simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [minusOneVecR, minusOneVec]; linarith
    · have := hi 4; simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [minusOneVecR, minusOneVec]; linarith
    · have := hi 5; simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [minusOneVecR, minusOneVec]; linarith
    · have := hi 6; simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [minusOneVecR, minusOneVec]; linarith
    · simp [minusOneVecR, minusOneVec]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, WmR_minusOneVecR, smul_neg]

/-- `ker(WmR^2 - 1)` is the 2-dimensional plane spanned by `TvecR` (`b`) and `minusOneVecR`. -/
theorem WmR_sq_fixed_space (v : Fin 8 → ℝ) :
    (WmR * WmR) *ᵥ v = v ↔ ∃ a b : ℝ, v = a • TvecR + b • minusOneVecR := by
  constructor
  · intro hv
    have h0 : (WmR * WmR - 1) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]
    have hcert : L12.map (Int.castRingHom ℝ) * (WmR * WmR - 1) =
        R12.map (Int.castRingHom ℝ) := by
      have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) cert_L12
      rw [Matrix.map_mul, map_sub_int, Matrix.map_mul, map_one_int] at h
      exact h
    have hR : R12.map (Int.castRingHom ℝ) *ᵥ v = 0 := by
      rw [← hcert, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    refine ⟨(v 6 - v 7) / 2, (3 * v 7 - v 6) / 2, ?_⟩
    ext i
    have hi := fun j : Fin 8 => congrFun hR j
    fin_cases i
    · have := hi 0; simp [R12, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec, minusOneVecR, minusOneVec]; linarith
    · have := hi 1; simp [R12, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec, minusOneVecR, minusOneVec]; linarith
    · have := hi 2; simp [R12, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec, minusOneVecR, minusOneVec]; linarith
    · have := hi 3; simp [R12, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec, minusOneVecR, minusOneVec]; linarith
    · have := hi 4; simp [R12, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec, minusOneVecR, minusOneVec]; linarith
    · have := hi 5; simp [R12, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] at this
      simp [TvecR, Tvec, minusOneVecR, minusOneVec]; linarith
    · simp [TvecR, Tvec, minusOneVecR, minusOneVec]; ring
    · simp [TvecR, Tvec, minusOneVecR, minusOneVec]; ring
  · rintro ⟨a, b, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, WmR_TvecR, WmR_TvecR, WmR_minusOneVecR, Matrix.mulVec_neg,
      WmR_minusOneVecR, neg_neg]

/-! ### Orthonormal realization of the E8 tick `W` and its quarter turn `J(W)` -/

/-- Twice the Bourbaki simple-root matrix `2 * B` embedding the simple-root coordinates into
orthonormal `ℝ⁸` (`Bᵀ * B = E8`). -/
private def B2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  2, -2,  0,  0,  0,  0,  0;
     -1,  2,  2, -2,  0,  0,  0,  0;
     -1,  0,  0,  2, -2,  0,  0,  0;
     -1,  0,  0,  0,  2, -2,  0,  0;
     -1,  0,  0,  0,  0,  2, -2,  0;
     -1,  0,  0,  0,  0,  0,  2, -2;
     -1,  0,  0,  0,  0,  0,  0,  2;
      1,  0,  0,  0,  0,  0,  0,  0]

private def Binv2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0, 0, 0, 0, 0, 0, 0,  4;
      1, 1, 1, 1, 1, 1, 1,  5;
     -1, 1, 1, 1, 1, 1, 1,  7;
      0, 0, 2, 2, 2, 2, 2, 10;
      0, 0, 0, 2, 2, 2, 2,  8;
      0, 0, 0, 0, 2, 2, 2,  6;
      0, 0, 0, 0, 0, 2, 2,  4;
      0, 0, 0, 0, 0, 0, 2,  2]

private def VW4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-3,  1, -1,  1,  1,  1,  1, -1;
     -1, -1, -3, -1, -1, -1, -1,  1;
     -1, -1,  1,  3, -1, -1, -1,  1;
     -1, -1,  1, -1,  3, -1, -1,  1;
     -1, -1,  1, -1, -1,  3, -1,  1;
     -1, -1,  1, -1, -1, -1,  3,  1;
     -1, -1,  1, -1, -1, -1, -1, -3;
      1, -3, -1,  1,  1,  1,  1, -1]

private theorem B2_gram : B2ᵀ * B2 = (4 : ℤ) • Physics.E8.Storeys.E8 := by
  rw [E8_eq]
  decide +kernel

private theorem B2_Binv2 : B2 * Binv2 = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

private theorem Binv2_B2 : Binv2 * B2 = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

private theorem VW4_orth : VW4ᵀ * VW4 = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

private theorem VW4_conj : VW4 * B2 = (4 : ℤ) • (B2 * Wm) := by
  decide +kernel

/-- The E8 tick `W` in the orthonormal Bourbaki frame (`V_W = B Wm B⁻¹`). -/
noncomputable def VW : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 4 : ℝ) • VW4.map (Int.castRingHom ℝ)

/-- Orthonormal basis change `B = (1/2) B2` from simple-root coordinates to `ℝ⁸`. -/
noncomputable def Borth : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) • B2.map (Int.castRingHom ℝ)

noncomputable def BorthInv : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) • Binv2.map (Int.castRingHom ℝ)

/-- Day vector `b` in the orthonormal Bourbaki frame: `(-1/2, -5/2, 7/2, 5/2, 3/2, 1/2, -1/2, 3/2)`. -/
noncomputable def bOrth : Fin 8 → ℝ :=
  ![-(1 / 2), -(5 / 2), 7 / 2, 5 / 2, 3 / 2, 1 / 2, -(1 / 2), 3 / 2]

/-- `-1` eigenvector of `W` in the orthonormal Bourbaki frame: `(1/2, 1/2, 1/2, -1/2, 1/2, -1/2, 1/2, 1/2)`. -/
noncomputable def mOrth : Fin 8 → ℝ :=
  ![1 / 2, 1 / 2, 1 / 2, -(1 / 2), 1 / 2, -(1 / 2), 1 / 2, 1 / 2]

theorem Borth_mul_inv : Borth * BorthInv = 1 ∧ BorthInv * Borth = 1 := by
  have h1 := congrArg (Matrix.map · (Int.castRingHom ℝ)) B2_Binv2
  have h2 := congrArg (Matrix.map · (Int.castRingHom ℝ)) Binv2_B2
  rw [Matrix.map_mul, map_smul_int, map_one_int] at h1 h2
  constructor
  · calc Borth * BorthInv
        = (1 / 4 : ℝ) • (B2.map (Int.castRingHom ℝ) * Binv2.map (Int.castRingHom ℝ)) := by
            rw [Borth, BorthInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = (1 / 4 : ℝ) • (((4 : ℤ) : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) := by rw [h1]
      _ = 1 := by rw [smul_smul]; norm_num
  · calc BorthInv * Borth
        = (1 / 4 : ℝ) • (Binv2.map (Int.castRingHom ℝ) * B2.map (Int.castRingHom ℝ)) := by
            rw [Borth, BorthInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = (1 / 4 : ℝ) • (((4 : ℤ) : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) := by rw [h2]
      _ = 1 := by rw [smul_smul]; norm_num

theorem VW_orthogonal : VWᵀ * VW = 1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) VW4_orth
  have hT : (VW4.map (Int.castRingHom ℝ))ᵀ = (VW4ᵀ).map (Int.castRingHom ℝ) := by ext i j; rfl
  rw [Matrix.map_mul, map_smul_int, map_one_int, ← hT] at h
  calc VWᵀ * VW
      = (1 / 16 : ℝ) • ((VW4.map (Int.castRingHom ℝ))ᵀ * VW4.map (Int.castRingHom ℝ)) := by
          rw [VW, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    _ = (1 / 16 : ℝ) • (((16 : ℤ) : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) := by rw [h]
    _ = 1 := by rw [smul_smul]; norm_num

theorem VW_conj_Borth : VW * Borth = Borth * WmR := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) VW4_conj
  rw [Matrix.map_mul, map_smul_int, Matrix.map_mul] at h
  calc VW * Borth
      = (1 / 8 : ℝ) • (VW4.map (Int.castRingHom ℝ) * B2.map (Int.castRingHom ℝ)) := by
          rw [VW, Borth, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    _ = (1 / 8 : ℝ) • (((4 : ℤ) : ℝ) • (B2.map (Int.castRingHom ℝ) * WmR)) := by rw [h]; rfl
    _ = (1 / 2 : ℝ) • (B2.map (Int.castRingHom ℝ) * WmR) := by rw [smul_smul]; norm_num
    _ = Borth * WmR := by rw [Borth, Matrix.smul_mul]

theorem bOrth_eq : bOrth = Borth *ᵥ TvecR := by
  ext i
  fin_cases i <;>
    simp [bOrth, Borth, B2, TvecR, Tvec, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;>
    norm_num

theorem mOrth_eq : mOrth = Borth *ᵥ minusOneVecR := by
  ext i
  fin_cases i <;>
    simp [mOrth, Borth, B2, minusOneVecR, minusOneVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_eight] <;>
    norm_num

theorem bOrth_mOrth_dot :
    bOrth ⬝ᵥ mOrth = 0 ∧ bOrth ⬝ᵥ bOrth = 30 ∧ mOrth ⬝ᵥ mOrth = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [bOrth, mOrth, dotProduct, Fin.sum_univ_eight] <;>
    norm_num

theorem VW_bOrth : VW *ᵥ bOrth = bOrth := by
  rw [bOrth_eq, Matrix.mulVec_mulVec, VW_conj_Borth, ← Matrix.mulVec_mulVec, WmR_TvecR]

theorem VW_mOrth : VW *ᵥ mOrth = -mOrth := by
  rw [mOrth_eq, Matrix.mulVec_mulVec, VW_conj_Borth, ← Matrix.mulVec_mulVec, WmR_minusOneVecR,
    Matrix.mulVec_neg]

theorem VW_plus_one_eigenspace (v : Fin 8 → ℝ) :
    VW *ᵥ v = v ↔ ∃ c : ℝ, v = c • bOrth := by
  have hconj : WmR *ᵥ (BorthInv *ᵥ v) = BorthInv *ᵥ (VW *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc WmR * BorthInv
        = (BorthInv * Borth) * WmR * BorthInv := by rw [Borth_mul_inv.2, Matrix.one_mul]
      _ = BorthInv * (Borth * WmR) * BorthInv := by simp only [Matrix.mul_assoc]
      _ = BorthInv * (VW * Borth) * BorthInv := by rw [← VW_conj_Borth]
      _ = BorthInv * VW := by simp only [Matrix.mul_assoc, Borth_mul_inv.1, Matrix.mul_one]
  constructor
  · intro hv
    have hw : WmR *ᵥ (BorthInv *ᵥ v) = BorthInv *ᵥ v := by rw [hconj, hv]
    obtain ⟨c, hc⟩ := (WmR_plus_one_eigenspace _).mp hw
    refine ⟨c, ?_⟩
    calc v = Borth *ᵥ (BorthInv *ᵥ v) := by rw [Matrix.mulVec_mulVec, Borth_mul_inv.1, Matrix.one_mulVec]
      _ = Borth *ᵥ (c • TvecR) := by rw [hc]
      _ = c • bOrth := by rw [Matrix.mulVec_smul, ← bOrth_eq]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, VW_bOrth]

theorem VW_minus_one_eigenspace (v : Fin 8 → ℝ) :
    VW *ᵥ v = -v ↔ ∃ c : ℝ, v = c • mOrth := by
  have hconj : WmR *ᵥ (BorthInv *ᵥ v) = BorthInv *ᵥ (VW *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc WmR * BorthInv
        = (BorthInv * Borth) * WmR * BorthInv := by rw [Borth_mul_inv.2, Matrix.one_mul]
      _ = BorthInv * (Borth * WmR) * BorthInv := by simp only [Matrix.mul_assoc]
      _ = BorthInv * (VW * Borth) * BorthInv := by rw [← VW_conj_Borth]
      _ = BorthInv * VW := by simp only [Matrix.mul_assoc, Borth_mul_inv.1, Matrix.mul_one]
  constructor
  · intro hv
    have hw : WmR *ᵥ (BorthInv *ᵥ v) = -(BorthInv *ᵥ v) := by
      rw [hconj, hv, Matrix.mulVec_neg]
    obtain ⟨c, hc⟩ := (WmR_minus_one_eigenspace _).mp hw
    refine ⟨c, ?_⟩
    calc v = Borth *ᵥ (BorthInv *ᵥ v) := by rw [Matrix.mulVec_mulVec, Borth_mul_inv.1, Matrix.one_mulVec]
      _ = Borth *ᵥ (c • minusOneVecR) := by rw [hc]
      _ = c • mOrth := by rw [Matrix.mulVec_smul, ← mOrth_eq]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, VW_mOrth, smul_neg]

/-- `ker(VW - VWᵀ)` is exactly the 2-dimensional plane spanned by `bOrth` (`+1`) and `mOrth` (`-1`). -/
theorem VW_ker_sub_transpose (v : Fin 8 → ℝ) :
    (VW - VWᵀ) *ᵥ v = 0 ↔ ∃ a b : ℝ, v = a • bOrth + b • mOrth := by
  have hconj : (WmR * WmR) *ᵥ (BorthInv *ᵥ v) = BorthInv *ᵥ ((VW * VW) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    calc (WmR * WmR) * BorthInv
        = (BorthInv * Borth) * (WmR * WmR) * BorthInv := by rw [Borth_mul_inv.2, Matrix.one_mul]
      _ = BorthInv * ((Borth * WmR) * WmR * BorthInv) := by simp only [Matrix.mul_assoc]
      _ = BorthInv * ((VW * Borth) * WmR * BorthInv) := by rw [← VW_conj_Borth]
      _ = BorthInv * (VW * (Borth * WmR) * BorthInv) := by simp only [Matrix.mul_assoc]
      _ = BorthInv * (VW * (VW * Borth) * BorthInv) := by rw [← VW_conj_Borth]
      _ = BorthInv * (VW * VW) := by simp only [Matrix.mul_assoc, Borth_mul_inv.1, Matrix.mul_one]
  constructor
  · intro hv
    rw [orthogonal_sub_transpose_mulVec_eq_zero_iff VW_orthogonal, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    have hw : (WmR * WmR) *ᵥ (BorthInv *ᵥ v) = BorthInv *ᵥ v := by rw [hconj, hv]
    obtain ⟨a, b, hab⟩ := (WmR_sq_fixed_space _).mp hw
    refine ⟨a, b, ?_⟩
    calc v = Borth *ᵥ (BorthInv *ᵥ v) := by rw [Matrix.mulVec_mulVec, Borth_mul_inv.1, Matrix.one_mulVec]
      _ = Borth *ᵥ (a • TvecR + b • minusOneVecR) := by rw [hab]
      _ = a • bOrth + b • mOrth := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← bOrth_eq, ← mOrth_eq]
  · rintro ⟨a, b, rfl⟩
    have hb := (on_plus_one_eigenspace VW_orthogonal VW_bOrth).1
    have hm := (on_minus_one_eigenspace VW_orthogonal VW_mOrth).1
    rw [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, VW_bOrth, VW_mOrth, hb, hm,
      sub_self]

/-- On the 6-dimensional orthogonal complement of `span{bOrth, mOrth}`, `turningProj VW` acts as
the identity and `J(VW)^2 = -1`, `J(VW)^4 = 1`. -/
theorem VW_quarterTurn_on_complement {v : Fin 8 → ℝ}
    (hb : bOrth ⬝ᵥ v = 0) (hm : mOrth ⬝ᵥ v = 0) :
    turningProj VW *ᵥ v = v ∧
    (quarterTurn VW * quarterTurn VW) *ᵥ v = -v ∧
    (quarterTurn VW ^ 4) *ᵥ v = v := by
  have hsplit := orthogonal_complement_split VW_orthogonal v
  obtain ⟨_, _, hstat_ker, _, _⟩ := hsplit
  obtain ⟨a, b, hab⟩ := (VW_ker_sub_transpose _).mp hstat_ker
  have hPb : turningProj VW *ᵥ bOrth = 0 :=
    (on_plus_one_eigenspace VW_orthogonal VW_bOrth).2.2.2.1
  have hPm : turningProj VW *ᵥ mOrth = 0 :=
    (on_minus_one_eigenspace VW_orthogonal VW_mOrth).2.2.2.1
  have hPsym : (turningProj VW)ᵀ = turningProj VW := turningProj_transpose VW
  have hbd : bOrth ⬝ᵥ ((1 - turningProj VW) *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hb, zero_sub]
    have h1 : bOrth ⬝ᵥ (turningProj VW *ᵥ v) = (turningProj VW *ᵥ bOrth) ⬝ᵥ v := by
      nth_rw 1 [← hPsym]
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    rw [h1, hPb, zero_dotProduct, neg_zero]
  have hmd : mOrth ⬝ᵥ ((1 - turningProj VW) *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hm, zero_sub]
    have h1 : mOrth ⬝ᵥ (turningProj VW *ᵥ v) = (turningProj VW *ᵥ mOrth) ⬝ᵥ v := by
      nth_rw 1 [← hPsym]
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    rw [h1, hPm, zero_dotProduct, neg_zero]
  obtain ⟨hbm, hbb, hmm⟩ := bOrth_mOrth_dot
  have ha0 : a = 0 := by
    have := hbd
    rw [hab, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hbb, hbm, mul_zero, add_zero] at this
    linarith
  have hb0 : b = 0 := by
    have := hmd
    rw [hab, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm mOrth bOrth, hbm, hmm, mul_zero, zero_add] at this
    linarith
  have hstat0 : (1 - turningProj VW) *ᵥ v = 0 := by
    rw [hab, ha0, hb0, zero_smul, zero_smul, add_zero]
  have hPv : turningProj VW *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hstat0
    exact hstat0.symm
  refine ⟨hPv, ?_, ?_⟩
  · rw [quarterTurn_sq, Matrix.neg_mulVec, hPv]
  · rw [quarterTurn_pow_four, hPv]

/-- Explicit rank-6 formula for `turningProj VW`: projection orthogonal to `bOrth` and `mOrth`. -/
theorem VW_turningProj_eq :
    turningProj VW =
      1 - (1 / 30 : ℝ) • vecMulVec bOrth bOrth - (1 / 2 : ℝ) • vecMulVec mOrth mOrth := by
  set Pexpl : Matrix (Fin 8) (Fin 8) ℝ :=
    1 - (1 / 30 : ℝ) • vecMulVec bOrth bOrth - (1 / 2 : ℝ) • vecMulVec mOrth mOrth
  have hPb : turningProj VW *ᵥ bOrth = 0 :=
    (on_plus_one_eigenspace VW_orthogonal VW_bOrth).2.2.2.1
  have hPm : turningProj VW *ᵥ mOrth = 0 :=
    (on_minus_one_eigenspace VW_orthogonal VW_mOrth).2.2.2.1
  obtain ⟨hbm, hbb, hmm⟩ := bOrth_mOrth_dot
  have hmul : ∀ v : Fin 8 → ℝ, turningProj VW *ᵥ v = Pexpl *ᵥ v := by
    intro v
    set w : Fin 8 → ℝ := Pexpl *ᵥ v
    have hbw : bOrth ⬝ᵥ w = 0 := by
      simp only [w, Pexpl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hbb, hbm]
      ring
    have hmw : mOrth ⬝ᵥ w = 0 := by
      simp only [w, Pexpl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm mOrth bOrth, hbm, hmm]
      ring
    have hv_split : v = ((1 / 30 : ℝ) * (bOrth ⬝ᵥ v)) • bOrth +
        ((1 / 2 : ℝ) * (mOrth ⬝ᵥ v)) • mOrth + w := by
      ext i
      simp only [w, Pexpl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    calc turningProj VW *ᵥ v
        = turningProj VW *ᵥ (((1 / 30 : ℝ) * (bOrth ⬝ᵥ v)) • bOrth +
            ((1 / 2 : ℝ) * (mOrth ⬝ᵥ v)) • mOrth + w) := by nth_rw 1 [hv_split]
      _ = turningProj VW *ᵥ w := by
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hPb, hPm, smul_zero, smul_zero, add_zero, zero_add]
      _ = Pexpl *ᵥ v := (VW_quarterTurn_on_complement hbw hmw).1
  ext i j
  have hj := congrFun (hmul (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using hj

/-- `turningProj VW` has trace `6` (the 6-dimensional turning space of the E8 tick `W`). -/
theorem VW_turningProj_trace : Matrix.trace (turningProj VW) = 6 := by
  rw [VW_turningProj_eq]
  obtain ⟨_, hbb, hmm⟩ := bOrth_mOrth_dot
  have htr1 : Matrix.trace (1 : Matrix (Fin 8) (Fin 8) ℝ) = 8 := by simp [Matrix.trace]
  have htr_vv : ∀ x : Fin 8 → ℝ, Matrix.trace (vecMulVec x x) = x ⬝ᵥ x := by
    intro x; simp [Matrix.trace, vecMulVec_apply, dotProduct]
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htr1,
    htr_vv, htr_vv, hbb, hmm]
  norm_num

end E8Tick

end Physics.SpaceTime.QuarterTurnOfTime
