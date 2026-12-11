import Mathlib
import Physics.Stack.DayIsALightFrontBoost

/-!
# The 9-mirror day is a nilpotent null rotation `D = exp(X)`

**Records:** CRY-882
**Shows:**
- §1 `X_int`, `X`, `X_int_sq`, `X_int_cube`, `X_int_sq_ne_zero`, `X_sq`, `X_cube`, `X_sq_ne_zero`, `C10_X_int_skew`, `C10Q_X_skew`, `form_X_int_skew`.
- §2 `M_day30_eq_exp_X`, `day30_pow_eq_exp_X`, `day30_cast_eq_exp_X`, `expX`, `expX_zero`, `expX_one`, `expX_neg_one`, `expX_add`, `day_exp_inv`, `expX_nat_pow`, `day30_pow_mul_eq_exp_X`.
- §3 `Tday10`, `X_int_mulVec_ofWeb`, `X_int_mulVec_coords`, `X_int_mulVec_wedge`, `X2_int_mulVec_ofWeb`, `X2_int_mulVec`, `X2_int_mulVec_deltaV`, `half_X_sq_mulVec`, `day9_term_by_term`, `expX_mulVec_shiftBy`, `hl14_2_day_null_rotation`.
**Does not show:**
- The four conjugated days in `E12`, their free-group relations on pairs, and the loxodromic product `P = D_4 D_3 D_2 D_1` of `CRY-559` (`HL-18.3`).
- Physical identification of `(x, L, f)` with `(p_⊥, p_+, p_-)` or `Tday` with boost velocity.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.DayNullRotation

open Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.Stack.DayIsALightFrontBoost

/-! ## §1 Exact nilpotent generator `X` (`X^3 = 0`, `X^2 ≠ 0`) and `so(C10)` skew-adjointness -/

/-- Exact integer nilpotent generator of the 9-mirror day in the `Fin 10` simple-root basis:
`X_int = (M_day30 - 1) - (1/2) (M_day30 - 1)^2` has integer entries everywhere. -/
def X_int : Matrix (Fin 10) (Fin 10) ℤ :=
  !![4, -6, -8, 12, -10, 8, -6, 4, -2, 1;
     6, -9, -12, 18, -15, 12, -9, 6, -3, 0;
     8, -12, -16, 24, -20, 16, -12, 8, -4, 0;
     12, -18, -24, 36, -30, 24, -18, 12, -6, 3;
     10, -15, -20, 30, -25, 20, -15, 10, -5, 0;
     8, -12, -16, 24, -20, 16, -12, 8, -4, 2;
     6, -9, -12, 18, -15, 12, -9, 6, -3, 0;
     4, -6, -8, 12, -10, 8, -6, 4, -2, 1;
     2, -3, -4, 6, -5, 4, -3, 2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Explicit matrix for `X_int ^ 2` (column 9 is `30 • deltaV`, all other columns vanish). -/
private def X2_int : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 60;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 90;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 120;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 180;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 150;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 120;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 90;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 60;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 30;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private abbrev toQ (A : Matrix (Fin 10) (Fin 10) ℤ) : Matrix (Fin 10) (Fin 10) ℚ :=
  A.map (Int.cast : ℤ → ℚ)

/-- Exact nilpotent `10 × 10` generator `X` over `ℚ` satisfying `M_dayStep^30 = exp(X)`. -/
def X : Matrix (Fin 10) (Fin 10) ℚ := toQ X_int

/-- `M_dayStep` cast from `ℤ` to `ℚ`. -/
abbrev M_dayStepQ : Matrix (Fin 10) (Fin 10) ℚ := M_dayStep.map (Int.cast : ℤ → ℚ)

/-- `C10` cast from `ℤ` to `ℚ`. -/
abbrev C10Q : Matrix (Fin 10) (Fin 10) ℚ := C10.map (Int.cast : ℤ → ℚ)

private theorem toQ_zero : toQ 0 = 0 := by
  ext i j; simp [toQ]

private theorem toQ_one : toQ 1 = 1 := by
  ext i j
  simp only [toQ, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem toQ_add (A B : Matrix (Fin 10) (Fin 10) ℤ) : toQ (A + B) = toQ A + toQ B := by
  ext i j; simp [toQ]

private theorem toQ_transpose (A : Matrix (Fin 10) (Fin 10) ℤ) : toQ Aᵀ = (toQ A)ᵀ := by
  ext i j; simp [toQ]

private theorem toQ_mul (A B : Matrix (Fin 10) (Fin 10) ℤ) : toQ (A * B) = toQ A * toQ B := by
  ext i j; simp [toQ, Matrix.mul_apply]

private theorem toQ_pow (A : Matrix (Fin 10) (Fin 10) ℤ) (n : ℕ) :
    toQ (A ^ n) = (toQ A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, toQ_mul, ih]

private theorem toQ_mulVec (A : Matrix (Fin 10) (Fin 10) ℤ) (v : Fin 10 → ℤ) :
    toQ A *ᵥ (fun i => (v i : ℚ)) = fun i => ((A *ᵥ v) i : ℚ) := by
  ext i; simp [toQ, Matrix.mulVec, dotProduct]

theorem X_int_sq : X_int ^ 2 = X2_int := by
  rw [sq]
  decide +kernel

theorem X_int_cube : X_int ^ 3 = 0 := by
  rw [pow_succ, X_int_sq]
  decide +kernel

theorem X_int_sq_ne_zero : X_int ^ 2 ≠ 0 := by
  intro h
  have h09 : (X_int ^ 2) 0 9 = 0 := by rw [h]; rfl
  rw [X_int_sq] at h09
  exact absurd h09 (by decide)

theorem X_sq : X ^ 2 = toQ X2_int := by
  rw [show X = toQ X_int from rfl, ← toQ_pow, X_int_sq]

/-- Exact nilpotency `X ^ 3 = 0` over `ℚ`. -/
theorem X_cube : X ^ 3 = 0 := by
  rw [show X = toQ X_int from rfl, ← toQ_pow, X_int_cube, toQ_zero]

/-- Exact non-vanishing `X ^ 2 ≠ 0` over `ℚ` (nilpotency index is exactly `3`). -/
theorem X_sq_ne_zero : X ^ 2 ≠ 0 := by
  intro h
  have h09 : (X ^ 2) 0 9 = 0 := by rw [h]; rfl
  rw [X_sq] at h09
  have hval : X2_int 0 9 = 60 := by decide
  simp only [toQ, Matrix.map_apply, hval] at h09
  norm_num at h09

/-- `X_int` is skew-adjoint with respect to `C10`: an infinitesimal `so(C10)` null rotation. -/
theorem C10_X_int_skew : C10 * X_int + X_intᵀ * C10 = 0 := by
  decide +kernel

/-- Over `ℚ`, `X` is skew-adjoint with respect to `C10Q`. -/
theorem C10Q_X_skew : C10Q * X + Xᵀ * C10Q = 0 := by
  have h := congrArg toQ C10_X_int_skew
  rw [toQ_add, toQ_mul, toQ_mul, toQ_transpose, toQ_zero] at h
  exact h

/-- Bilinear skew-symmetry of `X_int` under `Ten.form`:
`form (X_int *ᵥ v) w + form v (X_int *ᵥ w) = 0`. -/
theorem form_X_int_skew (v w : Fin 10 → ℤ) :
    form (X_int *ᵥ v) w + form v (X_int *ᵥ w) = 0 := by
  have h : v ⬝ᵥ ((C10 * X_int + X_intᵀ * C10) *ᵥ w) = 0 := by
    rw [C10_X_int_skew, Matrix.zero_mulVec, dotProduct_zero]
  have h1 : (X_int *ᵥ v) ⬝ᵥ (C10 *ᵥ w) = v ⬝ᵥ (X_intᵀ *ᵥ (C10 *ᵥ w)) := by
    calc (X_int *ᵥ v) ⬝ᵥ (C10 *ᵥ w)
        = (C10 *ᵥ w) ⬝ᵥ (X_int *ᵥ v) := dotProduct_comm _ _
      _ = ((C10 *ᵥ w) ᵥ* X_int) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = (X_intᵀ *ᵥ (C10 *ᵥ w)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (X_intᵀ *ᵥ (C10 *ᵥ w)) := dotProduct_comm _ _
  have h1' : (X_int *ᵥ v) ⬝ᵥ (C10 *ᵥ w) = v ⬝ᵥ ((X_intᵀ * C10) *ᵥ w) := by
    rw [h1, Matrix.mulVec_mulVec]
  have h2 : v ⬝ᵥ (C10 *ᵥ (X_int *ᵥ w)) = v ⬝ᵥ ((C10 * X_int) *ᵥ w) := by
    rw [Matrix.mulVec_mulVec]
  unfold form
  rw [h1', h2, ← dotProduct_add, ← Matrix.add_mulVec, add_comm]
  exact h

/-! ## §2 Day matrix `M_dayStep ^ 30 = exp(X)` and exponential group law over `ℚ` -/

/-- `M_day30` cast to `ℚ` equals `1 + X + (1 / 2) • X^2`. -/
theorem M_day30_eq_exp_X :
    M_day30.map (Int.cast : ℤ → ℚ) = 1 + X + (1 / 2 : ℚ) • X ^ 2 := by
  have h2Z : M_day30 + M_day30 = (1 : Matrix (Fin 10) (Fin 10) ℤ) + 1 + X_int + X_int + X2_int := by
    decide +kernel
  have h2Q : toQ M_day30 + toQ M_day30 = 1 + 1 + X + X + X ^ 2 := by
    have h := congrArg toQ h2Z
    simp only [toQ_add, toQ_one, ← X_sq] at h
    exact h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℚ => M i j) h2Q
  simp only [toQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linarith

/-- `(M_dayStep.map (Int.cast : ℤ → ℚ)) ^ 30 = 1 + X + (1 / 2 : ℚ) • X ^ 2`. -/
theorem day30_pow_eq_exp_X :
    (M_dayStep.map (Int.cast : ℤ → ℚ)) ^ 30 = 1 + X + (1 / 2 : ℚ) • X ^ 2 := by
  rw [← toQ_pow M_dayStep 30, M_dayStep_pow30]
  exact M_day30_eq_exp_X

/-- `(M_dayStep ^ 30).map (Int.cast : ℤ → ℚ) = 1 + X + (1 / 2 : ℚ) • X ^ 2`. -/
theorem day30_cast_eq_exp_X :
    (M_dayStep ^ 30).map (Int.cast : ℤ → ℚ) = 1 + X + (1 / 2 : ℚ) • X ^ 2 := by
  rw [M_dayStep_pow30]
  exact M_day30_eq_exp_X

/-- Terminating exponential `exp(t • X) = 1 + t • X + (t^2 / 2) • X^2` for `X^3 = 0`. -/
def expX (t : ℚ) : Matrix (Fin 10) (Fin 10) ℚ :=
  1 + t • X + (t ^ 2 / 2) • X ^ 2

theorem expX_zero : expX 0 = 1 := by
  simp [expX]

theorem expX_one : expX 1 = 1 + X + (1 / 2 : ℚ) • X ^ 2 := by
  norm_num [expX]

theorem expX_neg_one : expX (-1) = 1 - X + (1 / 2 : ℚ) • X ^ 2 := by
  ext i j
  simp only [expX, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- One-parameter exponential group law `exp(a • X) * exp(b • X) = exp((a + b) • X)` from `X^3 = 0`. -/
theorem expX_add (a b : ℚ) : expX a * expX b = expX (a + b) := by
  have hXX : X * X = X ^ 2 := (sq X).symm
  have hX21 : X ^ 2 * X = 0 := by
    calc X ^ 2 * X = X ^ 2 * X ^ 1 := by rw [pow_one]
      _ = X ^ (2 + 1) := (pow_add X 2 1).symm
      _ = 0 := X_cube
  have hX12 : X * X ^ 2 = 0 := by
    calc X * X ^ 2 = X ^ 1 * X ^ 2 := by rw [pow_one]
      _ = X ^ (1 + 2) := (pow_add X 1 2).symm
      _ = 0 := X_cube
  have hX22 : X ^ 2 * X ^ 2 = 0 := by
    calc X ^ 2 * X ^ 2 = X ^ (2 + 2) := (pow_add X 2 2).symm
      _ = X ^ (3 + 1) := rfl
      _ = X ^ 3 * X ^ 1 := pow_add X 3 1
      _ = X ^ 3 * X := by rw [pow_one]
      _ = 0 := by rw [X_cube, zero_mul]
  simp only [expX, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    hXX, hX21, hX12, hX22, smul_zero, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact inverse `D * exp(-X) = 1` and `exp(-X) * D = 1`:
`(1 + X + (1 / 2 : ℚ) • X ^ 2) * (1 - X + (1 / 2 : ℚ) • X ^ 2) = 1`. -/
theorem day_exp_inv :
    (1 + X + (1 / 2 : ℚ) • X ^ 2) * (1 - X + (1 / 2 : ℚ) • X ^ 2) = 1 ∧
    (1 - X + (1 / 2 : ℚ) • X ^ 2) * (1 + X + (1 / 2 : ℚ) • X ^ 2) = 1 := by
  rw [← expX_one, ← expX_neg_one]
  refine ⟨?_, ?_⟩
  · rw [expX_add, show (1 : ℚ) + (-1 : ℚ) = 0 by norm_num, expX_zero]
  · rw [expX_add, show (-1 : ℚ) + (1 : ℚ) = 0 by norm_num, expX_zero]

theorem expX_nat_pow (n : ℕ) : (expX 1) ^ n = expX (n : ℚ) := by
  induction n with
  | zero => simp [expX_zero]
  | succ n ih =>
    rw [pow_succ, ih, expX_add, Nat.cast_add, Nat.cast_one]

/-- `k` iterated 9-mirror days over `ℚ`: `(M_dayStepQ ^ (30 * k)) = expX (k : ℚ)`. -/
theorem day30_pow_mul_eq_exp_X (k : ℕ) :
    (M_dayStep.map (Int.cast : ℤ → ℚ)) ^ (30 * k) = expX (k : ℚ) := by
  rw [pow_mul, day30_pow_eq_exp_X, ← expX_one, expX_nat_pow]

theorem day30_cast_pow_mul_eq_exp_X (k : ℕ) :
    (M_dayStep ^ (30 * k)).map (Int.cast : ℤ → ℚ) = expX (k : ℚ) := by
  show toQ (M_dayStep ^ (30 * k)) = expX (k : ℚ)
  rw [toQ_pow]
  exact day30_pow_mul_eq_exp_X k

/-! ## §3 Term-by-term coordinate action and tie to `DayIsALightFrontBoost` -/

/-- The E8 day vector `Tday` embedded at level `0`, frame `0` in `Fin 10 → ℤ`. -/
def Tday10 : Fin 10 → ℤ := ofWeb Tday 0 0

theorem Tday10_coords : xpart Tday10 = Tday ∧ level Tday10 = 0 ∧ frame Tday10 = 0 :=
  ⟨xpart_ofWeb Tday 0 0, level_ofWeb Tday 0 0, frame_ofWeb Tday 0 0⟩

theorem deltaV_eq_ofWeb : deltaV = ofWeb 0 0 1 := by
  decide +kernel

theorem form_Tday10 (v : Fin 10 → ℤ) : form Tday10 v = pair8 (xpart v) Tday := by
  unfold Tday10
  rw [form_bilin, xpart_ofWeb, level_ofWeb, frame_ofWeb]
  simp [pair8_symm]

theorem form_deltaV (v : Fin 10 → ℤ) : form deltaV v = -level v := by
  simp [form, deltaV, level, C10, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem nrm_Tday10 : nrm Tday10 = 30 := by
  rw [form_eq, Tday10_coords.1, Tday10_coords.2.1, Tday10_coords.2.2, q8_Tday]
  ring

theorem form_deltaV_Tday10 : form deltaV Tday10 = 0 := by
  rw [form_deltaV, Tday10_coords.2.1]
  ring

/-- `X_int` in `(x, L, f)` coordinates: `(x, L, f) ↦ (L • Tday, 0, pair8 x Tday)`. -/
theorem X_int_mulVec_ofWeb (x : Fin 8 → ℤ) (L f : ℤ) :
    X_int *ᵥ ofWeb x L f = ofWeb (L • Tday) 0 (pair8 x Tday) := by
  ext i
  fin_cases i <;>
    simp [X_int, ofWeb, Tday, pair8, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

theorem X_int_mulVec_coords (v : Fin 10 → ℤ) :
    xpart (X_int *ᵥ v) = level v • Tday ∧
    level (X_int *ᵥ v) = 0 ∧
    frame (X_int *ᵥ v) = pair8 (xpart v) Tday := by
  have h : X_int *ᵥ v = ofWeb (level v • Tday) 0 (pair8 (xpart v) Tday) := by
    conv_lhs => rw [← ofWeb_inv v]
    exact X_int_mulVec_ofWeb (xpart v) (level v) (frame v)
  rw [h]
  exact ⟨xpart_ofWeb _ _ _, level_ofWeb _ _ _, frame_ofWeb _ _ _⟩

/-- Rank-2 bivector / null-rotation formula:
`X_int *ᵥ v = form Tday10 v • deltaV - form deltaV v • Tday10`
(`= pair8 (xpart v) Tday • deltaV + level v • Tday10`). -/
theorem X_int_mulVec_wedge (v : Fin 10 → ℤ) :
    X_int *ᵥ v = form Tday10 v • deltaV - form deltaV v • Tday10 := by
  ext i
  fin_cases i <;>
    simp [X_int, Tday10, ofWeb, Tday, deltaV, form, C10, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;>
    ring

/-- `X_int ^ 2` in `(x, L, f)` coordinates: `(x, L, f) ↦ (0, 0, q8 Tday * L)` (`q8 Tday = 30`). -/
theorem X2_int_mulVec_ofWeb (x : Fin 8 → ℤ) (L f : ℤ) :
    (X_int ^ 2) *ᵥ ofWeb x L f = ofWeb 0 0 (q8 Tday * L) := by
  rw [X_int_sq, q8_Tday]
  ext i
  fin_cases i <;>
    simp [X2_int, ofWeb, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

theorem X2_int_mulVec (v : Fin 10 → ℤ) :
    (X_int ^ 2) *ᵥ v = ofWeb 0 0 (q8 Tday * level v) := by
  conv_lhs => rw [← ofWeb_inv v]
  exact X2_int_mulVec_ofWeb (xpart v) (level v) (frame v)

theorem X2_int_mulVec_deltaV (v : Fin 10 → ℤ) :
    (X_int ^ 2) *ᵥ v = (q8 Tday * level v) • deltaV := by
  rw [X2_int_mulVec, deltaV_eq_ofWeb]
  ext i
  fin_cases i <;> simp [ofWeb]

/-- Over `ℚ`, `(1 / 2 : ℚ) • X ^ 2` adds `(0, 0, (q8 Tday / 2) * L)` (`= (0, 0, 15 * L)`). -/
theorem half_X_sq_mulVec (v : Fin 10 → ℤ) :
    (1 / 2 : ℚ) • ((X ^ 2) *ᵥ (fun i => (v i : ℚ))) =
      fun i => (ofWeb 0 0 (((q8 Tday : ℤ) / 2) * level v) i : ℚ) := by
  rw [X_sq, ← X_int_sq, toQ_mulVec, X2_int_mulVec, Tday_norm_half.2, Tday_norm_half.1]
  ext i
  fin_cases i <;> simp [ofWeb] <;> ring

/-- Term-by-term identification of `day9 v = (M_dayStep ^ 30) *ᵥ v` with
`(1 + X + (1 / 2) • X^2) *ᵥ v` in `(xpart, level, frame)` coordinates. -/
theorem day9_term_by_term (v : Fin 10 → ℤ) :
    (fun i => (day9 v i : ℚ)) = (1 + X + (1 / 2 : ℚ) • X ^ 2) *ᵥ (fun i => (v i : ℚ)) ∧
    (1 : Matrix (Fin 10) (Fin 10) ℚ) *ᵥ (fun i => (v i : ℚ)) =
      (fun i => (ofWeb (xpart v) (level v) (frame v) i : ℚ)) ∧
    X *ᵥ (fun i => (v i : ℚ)) =
      (fun i => (ofWeb (level v • Tday) 0 (pair8 (xpart v) Tday) i : ℚ)) ∧
    (1 / 2 : ℚ) • ((X ^ 2) *ᵥ (fun i => (v i : ℚ))) =
      fun i => (ofWeb 0 0 (((q8 Tday : ℤ) / 2) * level v) i : ℚ) := by
  refine ⟨?_, ?_, ?_, half_X_sq_mulVec v⟩
  · unfold day9
    have hd : toQ (M_dayStep ^ 30) = 1 + X + (1 / 2 : ℚ) • X ^ 2 := day30_cast_eq_exp_X
    rw [← toQ_mulVec (M_dayStep ^ 30) v, hd]
  · rw [Matrix.one_mulVec, ofWeb_inv v]
  · rw [show X = toQ X_int from rfl, toQ_mulVec]
    have hc := X_int_mulVec_coords v
    have h1 : X_int *ᵥ v = ofWeb (level v • Tday) 0 (pair8 (xpart v) Tday) := by
      rw [← ofWeb_inv (X_int *ᵥ v), hc.1, hc.2.1, hc.2.2]
    rw [h1]

/-- For every `k : ℤ`, `exp(k • X)` acts on `Fin 10 → ℚ` identically as `shiftBy (k • Tday)`. -/
theorem expX_mulVec_shiftBy (k : ℤ) (v : Fin 10 → ℤ) :
    expX (k : ℚ) *ᵥ (fun i => (v i : ℚ)) = fun i => (shiftBy (k • Tday) v i : ℚ) := by
  have hs := shiftBy_Tday_mul_coords k v
  have hshift : shiftBy (k • Tday) v =
      ofWeb (xpart v + (k * level v) • Tday) (level v)
        (frame v + k * pair8 (xpart v) Tday + 15 * k ^ 2 * level v) := by
    rw [← ofWeb_inv (shiftBy (k • Tday) v), hs.1, hs.2.1, hs.2.2.1]
  have hXv : X *ᵥ (fun i => (v i : ℚ)) =
      fun i => (ofWeb (level v • Tday) 0 (pair8 (xpart v) Tday) i : ℚ) := by
    rw [show X = toQ X_int from rfl, toQ_mulVec]
    have hc := X_int_mulVec_coords v
    have h1 : X_int *ᵥ v = ofWeb (level v • Tday) 0 (pair8 (xpart v) Tday) := by
      rw [← ofWeb_inv (X_int *ᵥ v), hc.1, hc.2.1, hc.2.2]
    rw [h1]
  have hX2v : (X ^ 2) *ᵥ (fun i => (v i : ℚ)) =
      fun i => (ofWeb 0 0 (30 * level v) i : ℚ) := by
    rw [X_sq, ← X_int_sq, toQ_mulVec, X2_int_mulVec, Tday_norm_half.1]
  calc expX (k : ℚ) *ᵥ (fun i => (v i : ℚ))
      = (fun i => (v i : ℚ)) + (k : ℚ) • (X *ᵥ (fun i => (v i : ℚ))) +
          ((k : ℚ) ^ 2 / 2) • ((X ^ 2) *ᵥ (fun i => (v i : ℚ))) := by
        simp only [expX, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    _ = (fun i => (ofWeb (xpart v) (level v) (frame v) i : ℚ)) +
          (k : ℚ) • (fun i => (ofWeb (level v • Tday) 0 (pair8 (xpart v) Tday) i : ℚ)) +
          ((k : ℚ) ^ 2 / 2) • (fun i => (ofWeb 0 0 (30 * level v) i : ℚ)) := by
        rw [hXv, hX2v]
        simp only [ofWeb_inv]
    _ = fun i => (ofWeb (xpart v + (k * level v) • Tday) (level v)
          (frame v + k * pair8 (xpart v) Tday + 15 * k ^ 2 * level v) i : ℚ) := by
        ext i
        fin_cases i <;> simp [ofWeb] <;> ring
    _ = fun i => (shiftBy (k • Tday) v i : ℚ) := by
        rw [← hshift]

/-! ## §4 Collecting theorem (`HL-14.2`, `CRY-831`, `CRY-559` delta) -/

/-- **Collecting theorem (`HL-14.2`, `CRY-831`, `CRY-559` delta):**
1. Exact nilpotency index `3`: `X ^ 3 = 0` and `X ^ 2 ≠ 0` over `ℚ`.
2. Infinitesimal `so(C10)` null rotation: `C10Q * X + Xᵀ * C10Q = 0` and
   `form (X_int *ᵥ v) w + form v (X_int *ᵥ w) = 0`.
3. Terminating exponential day matrix:
   `(M_dayStep.map (Int.cast : ℤ → ℚ)) ^ 30 = 1 + X + (1 / 2 : ℚ) • X ^ 2` and
   `(M_dayStep ^ 30).map (Int.cast : ℤ → ℚ) = 1 + X + (1 / 2 : ℚ) • X ^ 2`,
   with `(1 + X + (1 / 2 : ℚ) • X ^ 2) * (1 - X + (1 / 2 : ℚ) • X ^ 2) = 1`,
   `expX 0 = 1`, `expX a * expX b = expX (a + b)`, and
   `(M_dayStep.map (Int.cast : ℤ → ℚ)) ^ (30 * k) = expX (k : ℚ)`.
4. Direct tie to `DayIsALightFrontBoost`: `q8 Tday = 30`, `(q8 Tday : ℤ) / 2 = 15`,
   term-by-term `(x, L, f)` action of `1`, `X`, `(1 / 2) • X^2` on `day9 v`, invariance of
   `q8 x - 2 * L * f` and `form`, and `expX (k : ℚ) *ᵥ v = shiftBy (k • Tday) v` for all `k : ℤ`. -/
theorem hl14_2_day_null_rotation :
    (X ^ 3 = 0 ∧ X ^ 2 ≠ 0) ∧
    (C10Q * X + Xᵀ * C10Q = 0 ∧
      ∀ v w : Fin 10 → ℤ, form (X_int *ᵥ v) w + form v (X_int *ᵥ w) = 0) ∧
    ((M_dayStep.map (Int.cast : ℤ → ℚ)) ^ 30 = 1 + X + (1 / 2 : ℚ) • X ^ 2 ∧
      (M_dayStep ^ 30).map (Int.cast : ℤ → ℚ) = 1 + X + (1 / 2 : ℚ) • X ^ 2 ∧
      (1 + X + (1 / 2 : ℚ) • X ^ 2) * (1 - X + (1 / 2 : ℚ) • X ^ 2) = 1 ∧
      (1 - X + (1 / 2 : ℚ) • X ^ 2) * (1 + X + (1 / 2 : ℚ) • X ^ 2) = 1) ∧
    (expX 0 = 1 ∧ (∀ a b : ℚ, expX a * expX b = expX (a + b)) ∧
      ∀ k : ℕ, (M_dayStep.map (Int.cast : ℤ → ℚ)) ^ (30 * k) = expX (k : ℚ)) ∧
    (q8 Tday = 30 ∧ ((q8 Tday : ℤ) / 2) = 15) ∧
    (∀ v : Fin 10 → ℤ,
      (fun i => (day9 v i : ℚ)) = (1 + X + (1 / 2 : ℚ) • X ^ 2) *ᵥ (fun i => (v i : ℚ)) ∧
      X *ᵥ (fun i => (v i : ℚ)) =
        (fun i => (ofWeb (level v • Tday) 0 (pair8 (xpart v) Tday) i : ℚ)) ∧
      (1 / 2 : ℚ) • ((X ^ 2) *ᵥ (fun i => (v i : ℚ))) =
        (fun i => (ofWeb 0 0 (((q8 Tday : ℤ) / 2) * level v) i : ℚ)) ∧
      (xpart (day9 v), level (day9 v), frame (day9 v)) =
        (xpart v + level v • Tday, level v,
          frame v + pair8 (xpart v) Tday + (q8 Tday / 2) * level v) ∧
      q8 (xpart (day9 v)) - 2 * level (day9 v) * frame (day9 v) =
        q8 (xpart v) - 2 * level v * frame v) ∧
    (∀ (k : ℤ) (v : Fin 10 → ℤ),
      expX (k : ℚ) *ᵥ (fun i => (v i : ℚ)) = fun i => (shiftBy (k • Tday) v i : ℚ)) := by
  refine ⟨⟨X_cube, X_sq_ne_zero⟩, ⟨C10Q_X_skew, form_X_int_skew⟩,
    ⟨day30_pow_eq_exp_X, day30_cast_eq_exp_X, day_exp_inv.1, day_exp_inv.2⟩,
    ⟨expX_zero, expX_add, day30_pow_mul_eq_exp_X⟩, Tday_norm_half, ?_, expX_mulVec_shiftBy⟩
  intro v
  have htb := day9_term_by_term v
  have hlf := day9_light_front_coords v
  have hinv := day9_preserves_web_form v
  exact ⟨htb.1, htb.2.2.1, htb.2.2.2, hlf, hinv.1⟩

#print axioms hl14_2_day_null_rotation

end Physics.Stack.DayNullRotation
