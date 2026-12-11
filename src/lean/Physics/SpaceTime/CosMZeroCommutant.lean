import Mathlib
import Physics.SpaceTime.AntimatterOnePair

/-!
# Full `cos m = 0` commutant (`ℍ × ℍ`) and skew square-root locus `S² × S²`

**Records:** CRY-926
**Shows:**
- **Shown (`#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no `axiom`, no `native_decide`).**
- `M4_comm_L_iff_Rquat`: a 4×4 real matrix commutes with `Lx, Ly, Lz` if and only if it is `Rquat a b c d = a•1 + b•Rx + c•Ry + d•Rz`.
- `pair_commutant_cos_zero` and `pair_commutant_cos_zero_iff`: when `Real.cos m = 0`, a 16×16 real matrix `Q` commutes with `WtickAt m k` across all momenta `k` (already fixed by 5 explicit momenta `k0`, `(π,0,0)`, `(0,π,0)`, `(0,0,π)`, `(π,π,0)`) if and only if `Q = M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2)`.
- `M_cos0_mul`, `M_cos0_transpose`, `M_cos0_one`, `M_cos0_eq_zero_iff`: `M_cos0` is an injective `*-algebra` homomorphism `(M4 × M4) → Matrix P16 P16 ℝ`.
- `M_cos0_skew_sq_iff`: inside this 8D commutant, `Qᵀ = -Q ∧ Q * Q = -1` holds if and only if `a1 = 0 ∧ a2 = 0 ∧ b1^2 + c1^2 + d1^2 = 1 ∧ b2^2 + c2^2 + d2^2 = 1` (`S² × S²`).
**Does not show:**
- The 16×16 tick matrix `Wtick` / `WtickAt`, the right-turn quaternion basis `Rx, Ry, Rz`, `Rquat`, and the 8-dimensional `M_cos0 Q1 Q2` family from `Reached.AntimatterOnePair` (`CRY-819`).
- Explicit spectral bands or degeneracy multiplicities beyond the commutant algebra itself.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.CosMZeroCommutant

open Matrix
open Physics.SpaceTime.CombinedTick
open Physics.Matter.RightHandIsBackward
open Physics.Matter.RealMeeting
open Physics.SpaceTime.DiracOnThePair
open Physics.SpaceTime.AntimatterOnePair

/-! ## §1 Auxiliary identities on `S8`, `Rev`, `U0_8`, `Lx..Lz`, `Rx..Rz` -/

private lemma Lx_mul_Ly : Lx * Ly = Lz := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four]

private lemma Rx_mul_Ry : Rx * Ry = -Rz ∧ Ry * Rx = Rz := by
  refine ⟨?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Ry, Rz, Matrix.mul_apply, Fin.sum_univ_four])

private lemma Ry_mul_Rz : Ry * Rz = -Rx ∧ Rz * Ry = Rx := by
  refine ⟨?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Ry, Rz, Matrix.mul_apply, Fin.sum_univ_four])

private lemma Rz_mul_Rx : Rz * Rx = -Ry ∧ Rx * Rz = Ry := by
  refine ⟨?_, ?_⟩ <;>
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rx, Ry, Rz, Matrix.mul_apply, Fin.sum_univ_four])

private lemma J8_Rev : J8 * Rev = J8 ∧ Rev * J8 = J8 := by
  refine ⟨?_, ?_⟩
  · ext i j
    cases j with
    | inl v => fin_cases v <;> simp [J8, Rev, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
    | inr v => fin_cases v <;> simp [J8, Rev, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
  · ext i j
    cases i with
    | inl v => fin_cases v <;> simp [J8, Rev, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
    | inr v => fin_cases v <;> simp [J8, Rev, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]

private lemma S8_Rev_comm : S8 * Rev = Rev * S8 := by
  unfold S8
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, J8_Rev.1, J8_Rev.2]

private lemma U0_8_symm : U0_8ᵀ = U0_8 := by
  unfold U0_8
  rw [Matrix.transpose_mul, Rev_transpose, S8_symm, S8_Rev_comm]

private lemma U0_8_sq : U0_8 * U0_8 = 1 := by
  unfold U0_8
  calc (Rev * S8) * (Rev * S8)
      = Rev * (S8 * Rev) * S8 := by simp only [Matrix.mul_assoc]
    _ = Rev * (Rev * S8) * S8 := by rw [S8_Rev_comm]
    _ = (Rev * Rev) * (S8 * S8) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Rev_sq, S8_sq, Matrix.one_mul]

private lemma U0_8_orth' : U0_8 * U0_8ᵀ = 1 ∧ U0_8ᵀ * U0_8 = 1 := by
  rw [U0_8_symm]; exact ⟨U0_8_sq, U0_8_sq⟩

private lemma D2_one_one : D2 (1 : M4) (1 : M4) = 1 := by
  unfold D2; exact Matrix.fromBlocks_one

private lemma D2_neg_neg (X Y : M4) : D2 (-X) (-Y) = -D2 X Y := by
  unfold D2; ext i j; cases i <;> cases j <;> simp

private lemma Vs_p0_eq_U0_8 : Vs 1 0 1 0 1 0 = U0_8 := by
  have hF : Fx 1 0 = 1 ∧ Fy 1 0 = 1 ∧ Fz 1 0 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Fx, Fy, Fz]
  have hA : A 1 0 1 0 1 0 = 1 := by unfold A; rw [hF.1, hF.2.1, hF.2.2, Matrix.mul_one, Matrix.mul_one]
  have hB : B 1 0 1 0 1 0 = 1 := by unfold B; rw [hF.1, hF.2.1, hF.2.2, Matrix.mul_one, Matrix.mul_one]
  unfold Vs U0_8
  rw [hA, hB, D2_one_one, Matrix.mul_one]

private lemma A_B_px : A 0 1 1 0 1 0 = -Lx ∧ B 0 1 1 0 1 0 = -Lx := by
  have hx : Fx 0 1 = -Lx := by simp [Fx]
  have hy : Fy 1 0 = 1 := by simp [Fy]
  have hz : Fz 1 0 = 1 := by simp [Fz]
  exact ⟨by unfold A; rw [hx, hy, hz, Matrix.one_mul, Matrix.one_mul],
         by unfold B; rw [hx, hy, hz, Matrix.mul_one, Matrix.mul_one]⟩

private lemma A_B_py : A 1 0 0 1 1 0 = -Ly ∧ B 1 0 0 1 1 0 = -Ly := by
  have hx : Fx 1 0 = 1 := by simp [Fx]
  have hy : Fy 0 1 = -Ly := by simp [Fy]
  have hz : Fz 1 0 = 1 := by simp [Fz]
  exact ⟨by unfold A; rw [hx, hy, hz, Matrix.one_mul, Matrix.mul_one],
         by unfold B; rw [hx, hy, hz, Matrix.one_mul, Matrix.mul_one]⟩

private lemma A_B_pz : A 1 0 1 0 0 1 = -Lz ∧ B 1 0 1 0 0 1 = -Lz := by
  have hx : Fx 1 0 = 1 := by simp [Fx]
  have hy : Fy 1 0 = 1 := by simp [Fy]
  have hz : Fz 0 1 = -Lz := by simp [Fz]
  exact ⟨by unfold A; rw [hx, hy, hz, Matrix.mul_one, Matrix.mul_one],
         by unfold B; rw [hx, hy, hz, Matrix.one_mul, Matrix.one_mul]⟩

private lemma A_B_pxy : A 0 1 0 1 1 0 = -Lz ∧ B 0 1 0 1 1 0 = Lz := by
  have hx : Fx 0 1 = -Lx := by simp [Fx]
  have hy : Fy 0 1 = -Ly := by simp [Fy]
  have hz : Fz 1 0 = 1 := by simp [Fz]
  have hanti : Ly * Lx = -Lz := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_⟩
  · unfold A; rw [hx, hy, hz, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hanti]
  · unfold B; rw [hx, hy, hz, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Lx_mul_Ly]

/-! ## §2 `M4` commutant of `Lx, Ly, Lz` is `Rquat` -/

theorem M4_comm_L_iff_Rquat (Q : M4) :
    (Q * Lx = Lx * Q ∧ Q * Ly = Ly * Q ∧ Q * Lz = Lz * Q) ↔
      ∃ a b c d : ℝ, Q = Rquat a b c d := by
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hx00 := congrArg (fun M : M4 => M 0 0) hx
    have hx01 := congrArg (fun M : M4 => M 0 1) hx
    have hx02 := congrArg (fun M : M4 => M 0 2) hx
    have hx03 := congrArg (fun M : M4 => M 0 3) hx
    have hy00 := congrArg (fun M : M4 => M 0 0) hy
    have hy01 := congrArg (fun M : M4 => M 0 1) hy
    have hy02 := congrArg (fun M : M4 => M 0 2) hy
    have hy03 := congrArg (fun M : M4 => M 0 3) hy
    have hz00 := congrArg (fun M : M4 => M 0 0) hz
    have hz01 := congrArg (fun M : M4 => M 0 1) hz
    have hz02 := congrArg (fun M : M4 => M 0 2) hz
    have hz03 := congrArg (fun M : M4 => M 0 3) hz
    simp [Lx, Matrix.mul_apply, Fin.sum_univ_four] at hx00 hx01 hx02 hx03
    simp [Ly, Matrix.mul_apply, Fin.sum_univ_four] at hy00 hy01 hy02 hy03
    simp [Lz, Matrix.mul_apply, Fin.sum_univ_four] at hz00 hz01 hz02 hz03
    refine ⟨Q 0 0, -Q 0 1, -Q 0 2, -Q 0 3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rquat, Rx, Ry, Rz] <;>
      linarith [hx00, hx01, hx02, hx03, hy00, hy01, hy02, hy03, hz00, hz01, hz02, hz03]
  · rintro ⟨a, b, c, d, rfl⟩
    obtain ⟨⟨lxrx, lxry, lxrz⟩, ⟨lyrx, lyry, lyrz⟩, ⟨lzrx, lzry, lzrz⟩⟩ := L_R_comm
    refine ⟨?_, ?_, ?_⟩ <;>
    · unfold Rquat
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, lxrx, lxry, lxrz, lyrx, lyry, lyrz, lzrx, lzry, lzrz]

/-! ## §3 Full converse at `cos m = 0` -/

private lemma Wtick_cos0_blocks {m cx sx cy sy cz sz : ℝ} (hcos : Real.cos m = 0)
    (hx : cx ^ 2 + sx ^ 2 = 1) (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) :
    Wtick m cx sx cy sy cz sz =
      Real.sin m • Matrix.fromBlocks 0
        ((Vs cx sx cy sy cz sz)ᵀ * T1ᵀ) (-(T1 * Vs cx sx cy sy cz sz)) 0 := by
  obtain ⟨_, t2⟩ := T1_orth
  have hTR : T1ᵀ * VsR cx sx cy sy cz sz = (Vs cx sx cy sy cz sz)ᵀ * T1ᵀ := by
    have hV : T1ᵀ * VsR cx sx cy sy cz sz * T1 = (Vs cx sx cy sy cz sz)ᵀ := by
      have hn : (cx ^ 2 + sx ^ 2) * (cy ^ 2 + sy ^ 2) * (cz ^ 2 + sz ^ 2) = 1 := by
        rw [hx, hy, hz]; norm_num
      have h := congrArg Matrix.transpose (backward_Vs_one cx sx cy sy cz sz hn)
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h
      calc T1ᵀ * VsR cx sx cy sy cz sz * T1
          = T1ᵀ * (T1 * ((Vs cx sx cy sy cz sz)ᵀ * T1ᵀ)) * T1 := by rw [h]
        _ = (T1ᵀ * T1) * (Vs cx sx cy sy cz sz)ᵀ * (T1ᵀ * T1) := by simp only [Matrix.mul_assoc]
        _ = (Vs cx sx cy sy cz sz)ᵀ := by rw [t2, Matrix.one_mul, Matrix.mul_one]
    calc T1ᵀ * VsR cx sx cy sy cz sz
        = (T1ᵀ * VsR cx sx cy sy cz sz * T1) * T1ᵀ := by rw [Matrix.mul_assoc, T1_orth.1, Matrix.mul_one]
      _ = (Vs cx sx cy sy cz sz)ᵀ * T1ᵀ := by rw [hV]
  unfold Wtick Wt Kp pairK Utick pairU
  have h1 : (1 : Matrix P16 P16 ℝ) = Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
  rw [h1, hcos]
  simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_neg, sub_eq_add_neg,
    Matrix.fromBlocks_multiply, Matrix.mul_zero,
    smul_zero, zero_smul, neg_zero, add_zero, zero_add, neg_neg,
    Matrix.smul_mul, Matrix.neg_mul, smul_neg, hTR]
  simp only [Matrix.zero_mul]

private lemma sin_ne_zero_of_cos_eq_zero {m : ℝ} (hcos : Real.cos m = 0) : Real.sin m ≠ 0 := by
  intro hsin
  have h1 := Real.cos_sq_add_sin_sq m
  rw [hcos, hsin] at h1
  norm_num at h1

private lemma comm_cos0_offdiag_vanish
    {m : ℝ} (hcos : Real.cos m = 0) (Q11 Q12 Q21 Q22 : Matrix W8 W8 ℝ)
    (hcomm : ∀ cx sx cy sy cz sz : ℝ,
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      Matrix.fromBlocks Q11 Q12 Q21 Q22 * Wtick m cx sx cy sy cz sz =
        Wtick m cx sx cy sy cz sz * Matrix.fromBlocks Q11 Q12 Q21 Q22) :
    Q12 = 0 ∧ Q21 = 0 := by
  have hsin := sin_ne_zero_of_cos_eq_zero hcos
  obtain ⟨t1, t2⟩ := T1_orth
  have block11 : ∀ cx sx cy sy cz sz : ℝ,
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      (Q12 * T1) * Vs cx sx cy sy cz sz = -((Vs cx sx cy sy cz sz)ᵀ * (T1ᵀ * Q21)) := by
    intro cx sx cy sy cz sz hx hy hz
    have h := hcomm cx sx cy sy cz sz hx hy hz
    rw [Wtick_cos0_blocks hcos hx hy hz, Matrix.mul_smul, Matrix.smul_mul] at h
    have hW := smul_right_injective (Matrix P16 P16 ℝ) hsin h
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_neg] at hW
    have h11 := congrArg Matrix.toBlocks₁₁ hW
    simp only [Matrix.toBlocks_fromBlocks₁₁] at h11
    have h11' : -((Q12 * T1) * Vs cx sx cy sy cz sz) =
        (Vs cx sx cy sy cz sz)ᵀ * (T1ᵀ * Q21) := by
      simpa only [Matrix.mul_assoc] using h11
    have h11'' := congrArg Neg.neg h11'
    simpa only [neg_neg] using h11''
  set Q12t := Q12 * T1
  set Q21t := T1ᵀ * Q21
  have hp0 := block11 1 0 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  rw [Vs_p0_eq_U0_8, U0_8_symm] at hp0
  have hp0' : U0_8 * Q21t = -(Q12t * U0_8) := by
    simpa only [neg_neg] using congrArg Neg.neg hp0.symm
  have hQ21t : Q21t = -(U0_8 * Q12t * U0_8) := by
    calc Q21t = (U0_8 * U0_8) * Q21t := by rw [U0_8_sq, Matrix.one_mul]
      _ = U0_8 * (U0_8 * Q21t) := by simp only [Matrix.mul_assoc]
      _ = U0_8 * (-(Q12t * U0_8)) := by rw [hp0']
      _ = -(U0_8 * Q12t * U0_8) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  set X := Q12t * U0_8
  have hQ12t : Q12t = X * U0_8 := by
    calc Q12t = Q12t * (U0_8 * U0_8) := by rw [U0_8_sq, Matrix.mul_one]
      _ = X * U0_8 := by simp only [X, Matrix.mul_assoc]
  set K := S8 * X * S8
  have hK_eq : ∀ cx sx cy sy cz sz : ℝ,
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      K * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) =
        D2 ((A cx sx cy sy cz sz)ᵀ) ((B cx sx cy sy cz sz)ᵀ) * K := by
    intro cx sx cy sy cz sz hx hy hz
    have hp := block11 cx sx cy sy cz sz hx hy hz
    rw [hQ21t] at hp
    have hX : X * (U0_8 * Vs cx sx cy sy cz sz) =
        ((Vs cx sx cy sy cz sz)ᵀ * U0_8) * X := by
      simp only [Matrix.mul_neg, neg_neg] at hp
      calc X * (U0_8 * Vs cx sx cy sy cz sz)
          = (X * U0_8) * Vs cx sx cy sy cz sz := by simp only [Matrix.mul_assoc]
        _ = Q12t * Vs cx sx cy sy cz sz := by rw [← hQ12t]
        _ = (Vs cx sx cy sy cz sz)ᵀ * (U0_8 * Q12t * U0_8) := hp
        _ = ((Vs cx sx cy sy cz sz)ᵀ * U0_8) * (Q12t * U0_8) := by simp only [Matrix.mul_assoc]
        _ = ((Vs cx sx cy sy cz sz)ᵀ * U0_8) * X := rfl
    have hUV : U0_8 * Vs cx sx cy sy cz sz =
        S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
      unfold U0_8 Vs
      calc (Rev * S8) * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8)
          = (S8 * Rev) * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8) := by
            rw [S8_Rev_comm]
        _ = S8 * (Rev * Rev) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
            simp only [Matrix.mul_assoc]
        _ = S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
            rw [Rev_sq, Matrix.mul_one]
    have hVtU : (Vs cx sx cy sy cz sz)ᵀ * U0_8 =
        S8 * D2 ((A cx sx cy sy cz sz)ᵀ) ((B cx sx cy sy cz sz)ᵀ) * S8 := by
      have ht := congrArg Matrix.transpose hUV
      simp only [Matrix.transpose_mul, U0_8_symm, S8_symm, D2_transpose, Matrix.mul_assoc] at ht
      simpa only [Matrix.mul_assoc] using ht
    rw [hUV, hVtU] at hX
    calc K * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)
        = (S8 * X * S8) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (S8 * S8) := by
          rw [S8_sq, Matrix.mul_one]
      _ = S8 * (X * (S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8)) * S8 := by
          simp only [Matrix.mul_assoc]
      _ = S8 * ((S8 * D2 ((A cx sx cy sy cz sz)ᵀ) ((B cx sx cy sy cz sz)ᵀ) * S8) * X) * S8 := by
          rw [hX]
      _ = (S8 * S8) * D2 ((A cx sx cy sy cz sz)ᵀ) ((B cx sx cy sy cz sz)ᵀ) * (S8 * X * S8) := by
          simp only [Matrix.mul_assoc]
      _ = D2 ((A cx sx cy sy cz sz)ᵀ) ((B cx sx cy sy cz sz)ᵀ) * K := by
          rw [S8_sq, Matrix.one_mul]
  have hKx : K * D2 Lx Lx = -(D2 Lx Lx * K) := by
    have h := hK_eq 0 1 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
    rw [A_B_px.1, A_B_px.2, Matrix.transpose_neg, Lt.1, neg_neg, D2_neg_neg] at h
    simpa only [Matrix.mul_neg, neg_neg] using congrArg Neg.neg h
  have hKy : K * D2 Ly Ly = -(D2 Ly Ly * K) := by
    have h := hK_eq 1 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    rw [A_B_py.1, A_B_py.2, Matrix.transpose_neg, Lt.2.1, neg_neg, D2_neg_neg] at h
    simpa only [Matrix.mul_neg, neg_neg] using congrArg Neg.neg h
  have hKz : K * D2 Lz Lz = -(D2 Lz Lz * K) := by
    have h := hK_eq 1 0 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)
    rw [A_B_pz.1, A_B_pz.2, Matrix.transpose_neg, Lt.2.2, neg_neg, D2_neg_neg] at h
    simpa only [Matrix.mul_neg, neg_neg] using congrArg Neg.neg h
  have hKz_comm : K * D2 Lz Lz = D2 Lz Lz * K := by
    have hmul : D2 Lx Lx * D2 Ly Ly = D2 Lz Lz := by rw [D2_mul, Lx_mul_Ly]
    calc K * D2 Lz Lz
        = K * (D2 Lx Lx * D2 Ly Ly) := by rw [hmul]
      _ = (K * D2 Lx Lx) * D2 Ly Ly := by rw [← Matrix.mul_assoc]
      _ = (-(D2 Lx Lx * K)) * D2 Ly Ly := by rw [hKx]
      _ = -(D2 Lx Lx * (K * D2 Ly Ly)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(D2 Lx Lx * (-(D2 Ly Ly * K))) := by rw [hKy]
      _ = (D2 Lx Lx * D2 Ly Ly) * K := by simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = D2 Lz Lz * K := by rw [hmul]
  have hDK0 : D2 Lz Lz * K = 0 := by
    have h2 : D2 Lz Lz * K + D2 Lz Lz * K = 0 := by
      have := hKz_comm.symm.trans hKz
      exact add_eq_zero_iff_eq_neg.mpr this
    ext i j
    have hij := congrArg (fun M : Matrix W8 W8 ℝ => M i j) h2
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
    linarith
  have hDz_sq : D2 Lz Lz * D2 Lz Lz = -1 := by
    rw [D2_mul, L_sq.2.2, D2_neg_neg, D2_one_one]
  have hK0 : K = 0 := by
    calc K = -(-1 * K) := by simp only [Matrix.neg_mul, Matrix.one_mul, neg_neg]
      _ = -((D2 Lz Lz * D2 Lz Lz) * K) := by rw [hDz_sq]
      _ = -(D2 Lz Lz * (D2 Lz Lz * K)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hDK0, Matrix.mul_zero, neg_zero]
  have hX0 : X = 0 := by
    calc X = (S8 * S8) * X * (S8 * S8) := by rw [S8_sq, Matrix.one_mul, Matrix.mul_one]
      _ = S8 * K * S8 := by simp only [K, Matrix.mul_assoc]
      _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
  have hQ12t0 : Q12t = 0 := by rw [hQ12t, hX0, Matrix.zero_mul]
  have hQ120 : Q12 = 0 := by
    calc Q12 = Q12 * (T1 * T1ᵀ) := by rw [t1, Matrix.mul_one]
      _ = Q12t * T1ᵀ := by simp only [Q12t, Matrix.mul_assoc]
      _ = 0 := by rw [hQ12t0, Matrix.zero_mul]
  have hQ21t0 : Q21t = 0 := by rw [hQ21t, hQ12t0, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have hQ210 : Q21 = 0 := by
    calc Q21 = (T1 * T1ᵀ) * Q21 := by rw [t1, Matrix.one_mul]
      _ = T1 * Q21t := by simp only [Q21t, Matrix.mul_assoc]
      _ = 0 := by rw [hQ21t0, Matrix.mul_zero]
  exact ⟨hQ120, hQ210⟩

private lemma comm_cos0_diag_M_cos0
    {m : ℝ} (hcos : Real.cos m = 0) (Q11 Q22 : Matrix W8 W8 ℝ)
    (hcomm : ∀ cx sx cy sy cz sz : ℝ,
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      Matrix.fromBlocks Q11 0 0 Q22 * Wtick m cx sx cy sy cz sz =
        Wtick m cx sx cy sy cz sz * Matrix.fromBlocks Q11 0 0 Q22) :
    ∃ a1 b1 c1 d1 a2 b2 c2 d2 : ℝ,
      Matrix.fromBlocks Q11 0 0 Q22 = M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2) := by
  have hsin := sin_ne_zero_of_cos_eq_zero hcos
  obtain ⟨t1, t2⟩ := T1_orth
  have block21 : ∀ cx sx cy sy cz sz : ℝ,
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      (T1ᵀ * Q22 * T1) * Vs cx sx cy sy cz sz = Vs cx sx cy sy cz sz * Q11 := by
    intro cx sx cy sy cz sz hx hy hz
    have h := hcomm cx sx cy sy cz sz hx hy hz
    rw [Wtick_cos0_blocks hcos hx hy hz, Matrix.mul_smul, Matrix.smul_mul] at h
    have hW := smul_right_injective (Matrix P16 P16 ℝ) hsin h
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul] at hW
    have h21 := congrArg Matrix.toBlocks₂₁ hW
    simp only [Matrix.toBlocks_fromBlocks₂₁] at h21
    have h21' : Q22 * (T1 * Vs cx sx cy sy cz sz) = (T1 * Vs cx sx cy sy cz sz) * Q11 := by
      have := congrArg Neg.neg h21
      simpa only [neg_neg] using this
    calc (T1ᵀ * Q22 * T1) * Vs cx sx cy sy cz sz
        = T1ᵀ * (Q22 * (T1 * Vs cx sx cy sy cz sz)) := by simp only [Matrix.mul_assoc]
      _ = T1ᵀ * ((T1 * Vs cx sx cy sy cz sz) * Q11) := by rw [h21']
      _ = (T1ᵀ * T1) * (Vs cx sx cy sy cz sz * Q11) := by simp only [Matrix.mul_assoc]
      _ = Vs cx sx cy sy cz sz * Q11 := by rw [t2, Matrix.one_mul]
  have hp0 := block21 1 0 1 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  rw [Vs_p0_eq_U0_8] at hp0
  have hQ22_conj : T1ᵀ * Q22 * T1 = U0_8 * Q11 * U0_8ᵀ := by
    calc T1ᵀ * Q22 * T1
        = (T1ᵀ * Q22 * T1) * (U0_8 * U0_8) := by rw [U0_8_sq, Matrix.mul_one]
      _ = ((T1ᵀ * Q22 * T1) * U0_8) * U0_8ᵀ := by rw [U0_8_symm]; simp only [Matrix.mul_assoc]
      _ = U0_8 * Q11 * U0_8ᵀ := by rw [hp0]
  have hQ22 : Q22 = T1 * U0_8 * Q11 * U0_8ᵀ * T1ᵀ := by
    calc Q22 = (T1 * T1ᵀ) * Q22 * (T1 * T1ᵀ) := by rw [t1, Matrix.one_mul, Matrix.mul_one]
      _ = T1 * (T1ᵀ * Q22 * T1) * T1ᵀ := by simp only [Matrix.mul_assoc]
      _ = T1 * U0_8 * Q11 * U0_8ᵀ * T1ᵀ := by rw [hQ22_conj]; simp only [Matrix.mul_assoc]
  set D := S8 * Q11 * S8
  have hQ11_eq : Q11 = S8 * D * S8 := by
    calc Q11 = (S8 * S8) * Q11 * (S8 * S8) := by rw [S8_sq, Matrix.one_mul, Matrix.mul_one]
      _ = S8 * D * S8 := by simp only [D, Matrix.mul_assoc]
  have hD_comm : ∀ cx sx cy sy cz sz : ℝ,
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      D * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) =
        D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * D := by
    intro cx sx cy sy cz sz hx hy hz
    have hp := block21 cx sx cy sy cz sz hx hy hz
    rw [hQ22_conj, U0_8_symm] at hp
    have hUV : U0_8 * Vs cx sx cy sy cz sz =
        S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
      unfold U0_8 Vs
      calc (Rev * S8) * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8)
          = (S8 * Rev) * (Rev * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8) := by
            rw [S8_Rev_comm]
        _ = S8 * (Rev * Rev) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
            simp only [Matrix.mul_assoc]
        _ = S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8 := by
            rw [Rev_sq, Matrix.mul_one]
    have hS : Q11 * (U0_8 * Vs cx sx cy sy cz sz) = (U0_8 * Vs cx sx cy sy cz sz) * Q11 := by
      calc Q11 * (U0_8 * Vs cx sx cy sy cz sz)
          = (U0_8 * U0_8) * Q11 * U0_8 * Vs cx sx cy sy cz sz := by
            rw [U0_8_sq, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = U0_8 * ((U0_8 * Q11 * U0_8) * Vs cx sx cy sy cz sz) := by
            simp only [Matrix.mul_assoc]
        _ = U0_8 * (Vs cx sx cy sy cz sz * Q11) := by rw [hp]
        _ = (U0_8 * Vs cx sx cy sy cz sz) * Q11 := by simp only [Matrix.mul_assoc]
    rw [hUV] at hS
    calc D * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz)
        = (S8 * Q11 * S8) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (S8 * S8) := by
          rw [S8_sq, Matrix.mul_one]
      _ = S8 * (Q11 * (S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8)) * S8 := by
          simp only [Matrix.mul_assoc]
      _ = S8 * ((S8 * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * S8) * Q11) * S8 := by
          rw [hS]
      _ = (S8 * S8) * D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * (S8 * Q11 * S8) := by
          simp only [Matrix.mul_assoc]
      _ = D2 (A cx sx cy sy cz sz) (B cx sx cy sy cz sz) * D := by
          rw [S8_sq, Matrix.one_mul]
  let D11 := D.toBlocks₁₁
  let D12 := D.toBlocks₁₂
  let D21 := D.toBlocks₂₁
  let D22 := D.toBlocks₂₂
  have hD_blk : D = Matrix.fromBlocks D11 D12 D21 D22 := (Matrix.fromBlocks_toBlocks D).symm
  have stepD : ∀ X Y : M4, D * D2 X Y = D2 X Y * D →
      D11 * X = X * D11 ∧ D12 * Y = X * D12 ∧ D21 * X = Y * D21 ∧ D22 * Y = Y * D22 := by
    intro X Y h
    rw [hD_blk] at h
    unfold D2 at h
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h
    exact ⟨congrArg Matrix.toBlocks₁₁ h, congrArg Matrix.toBlocks₁₂ h,
           congrArg Matrix.toBlocks₂₁ h, congrArg Matrix.toBlocks₂₂ h⟩
  have hx := stepD (-Lx) (-Lx) (by
    simpa [A_B_px.1, A_B_px.2] using hD_comm 0 1 1 0 1 0 (by norm_num) (by norm_num) (by norm_num))
  have hy := stepD (-Ly) (-Ly) (by
    simpa [A_B_py.1, A_B_py.2] using hD_comm 1 0 0 1 1 0 (by norm_num) (by norm_num) (by norm_num))
  have hz := stepD (-Lz) (-Lz) (by
    simpa [A_B_pz.1, A_B_pz.2] using hD_comm 1 0 1 0 0 1 (by norm_num) (by norm_num) (by norm_num))
  have hxy := stepD (-Lz) Lz (by
    simpa [A_B_pxy.1, A_B_pxy.2] using hD_comm 0 1 0 1 1 0 (by norm_num) (by norm_num) (by norm_num))
  have strip_neg : ∀ (M L : M4), M * (-L) = -L * M → M * L = L * M := by
    intro M L h
    have h' := congrArg Neg.neg h
    simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_neg] using h'
  have h11 : D11 * Lx = Lx * D11 ∧ D11 * Ly = Ly * D11 ∧ D11 * Lz = Lz * D11 :=
    ⟨strip_neg _ _ hx.1, strip_neg _ _ hy.1, strip_neg _ _ hz.1⟩
  have h22 : D22 * Lx = Lx * D22 ∧ D22 * Ly = Ly * D22 ∧ D22 * Lz = Lz * D22 :=
    ⟨strip_neg _ _ hx.2.2.2, strip_neg _ _ hy.2.2.2, strip_neg _ _ hz.2.2.2⟩
  have h12_comm : D12 * Lz = Lz * D12 := strip_neg _ _ hz.2.1
  have h12_anti : D12 * Lz = -(Lz * D12) := by
    simpa only [Matrix.neg_mul] using hxy.2.1
  have h21_comm : D21 * Lz = Lz * D21 := strip_neg _ _ hz.2.2.1
  have h21_anti : D21 * Lz = -(Lz * D21) := by
    have h' := congrArg Neg.neg hxy.2.2.1
    simpa only [Matrix.mul_neg, neg_neg] using h'
  have vanish_of_comm_anti_Lz : ∀ M : M4, M * Lz = Lz * M → M * Lz = -(Lz * M) → M = 0 := by
    intro M hc ha
    have hLzM0 : Lz * M = 0 := by
      have h2 : Lz * M + Lz * M = 0 := add_eq_zero_iff_eq_neg.mpr (hc.symm.trans ha)
      ext i j
      have hij := congrArg (fun N : M4 => N i j) h2
      simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
      linarith
    calc M = -(-1 * M) := by simp only [Matrix.neg_mul, Matrix.one_mul, neg_neg]
      _ = -((Lz * Lz) * M) := by rw [L_sq.2.2]
      _ = -(Lz * (Lz * M)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hLzM0, Matrix.mul_zero, neg_zero]
  have hD120 : D12 = 0 := vanish_of_comm_anti_Lz D12 h12_comm h12_anti
  have hD210 : D21 = 0 := by
    have h21_a : D21 * Lz = -(Lz * D21) := by
      have := hxy.2.2.1
      calc D21 * Lz = -(-(D21 * Lz)) := (neg_neg _).symm
        _ = -(D21 * (-Lz)) := by rw [Matrix.mul_neg]
        _ = -(Lz * D21) := by rw [this]
    exact vanish_of_comm_anti_Lz D21 h21_comm h21_a
  obtain ⟨a1, b1, c1, d1, hD11⟩ := (M4_comm_L_iff_Rquat D11).1 h11
  obtain ⟨a2, b2, c2, d2, hD22⟩ := (M4_comm_L_iff_Rquat D22).1 h22
  refine ⟨a1, b1, c1, d1, a2, b2, c2, d2, ?_⟩
  have hD_eq : D = D2 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2) := by
    rw [hD_blk, hD11, hD120, hD210, hD22]; rfl
  rw [hQ22, hQ11_eq, hD_eq]
  rfl

/-- **Converse commutant at `cos m = 0` (`HL-24.3`, `CRY-819`):** any `16 × 16` real matrix `Q`
commuting with `WtickAt m` at all momenta is of the form `M_cos0 (Rquat ...) (Rquat ...)`. -/
theorem pair_commutant_cos_zero {m : ℝ} (hcos : Real.cos m = 0) (Q : Matrix P16 P16 ℝ)
    (hcomm : ∀ k : Fin 3 → ℝ, Q * WtickAt m k = WtickAt m k * Q) :
    ∃ a1 b1 c1 d1 a2 b2 c2 d2 : ℝ,
      Q = M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2) := by
  have hgen : ∀ cx sx cy sy cz sz : ℝ,
      cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      Q * Wtick m cx sx cy sy cz sz = Wtick m cx sx cy sy cz sz * Q := by
    intro cx sx cy sy cz sz hx hy hz
    have ex_ang : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∃ t : ℝ, Real.cos (t / 2) = c ∧ Real.sin (t / 2) = s := by
      intro c s hcs
      have hc_le : |c| ≤ 1 := by
        rw [← Real.sqrt_sq_eq_abs]
        have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
        calc √(c ^ 2) ≤ √1 := Real.sqrt_le_sqrt hc2
          _ = 1 := Real.sqrt_one
      obtain ⟨hc1, hc2⟩ := abs_le.1 hc_le
      have hsin_sq : Real.sin (Real.arccos c) ^ 2 = s ^ 2 := by
        have h := Real.cos_sq_add_sin_sq (Real.arccos c)
        rw [Real.cos_arccos hc1 hc2] at h
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_sq with hs | hs
      · refine ⟨2 * Real.arccos c, ?_, ?_⟩
        · rw [show 2 * Real.arccos c / 2 = Real.arccos c by ring, Real.cos_arccos hc1 hc2]
        · rw [show 2 * Real.arccos c / 2 = Real.arccos c by ring]; exact hs
      · refine ⟨-(2 * Real.arccos c), ?_, ?_⟩
        · rw [show -(2 * Real.arccos c) / 2 = -Real.arccos c by ring, Real.cos_neg,
            Real.cos_arccos hc1 hc2]
        · rw [show -(2 * Real.arccos c) / 2 = -Real.arccos c by ring, Real.sin_neg, hs, neg_neg]
    obtain ⟨tx, htx1, htx2⟩ := ex_ang cx sx hx
    obtain ⟨ty, hty1, hty2⟩ := ex_ang cy sy hy
    obtain ⟨tz, htz1, htz2⟩ := ex_ang cz sz hz
    have hW := hcomm ![tx, ty, tz]
    have hk0 : (![tx, ty, tz] : Fin 3 → ℝ) 0 = tx := rfl
    have hk1 : (![tx, ty, tz] : Fin 3 → ℝ) 1 = ty := rfl
    have hk2 : (![tx, ty, tz] : Fin 3 → ℝ) 2 = tz := rfl
    rw [WtickAt, hk0, hk1, hk2, htx1, htx2, hty1, hty2, htz1, htz2] at hW
    exact hW
  let Q11 := Q.toBlocks₁₁
  let Q12 := Q.toBlocks₁₂
  let Q21 := Q.toBlocks₂₁
  let Q22 := Q.toBlocks₂₂
  have hQ_blk : Q = Matrix.fromBlocks Q11 Q12 Q21 Q22 := (Matrix.fromBlocks_toBlocks Q).symm
  have hoff := comm_cos0_offdiag_vanish hcos Q11 Q12 Q21 Q22 (fun cx sx cy sy cz sz hx hy hz => by
    rw [← hQ_blk]; exact hgen cx sx cy sy cz sz hx hy hz)
  have hdiag := comm_cos0_diag_M_cos0 hcos Q11 Q22 (fun cx sx cy sy cz sz hx hy hz => by
    have h := hgen cx sx cy sy cz sz hx hy hz
    rw [hQ_blk, hoff.1, hoff.2] at h
    exact h)
  rw [hQ_blk, hoff.1, hoff.2]
  exact hdiag

/-- Exact `iff` characterization of the `cos m = 0` commutant (`ℍ × ℍ`). -/
theorem pair_commutant_cos_zero_iff {m : ℝ} (hcos : Real.cos m = 0) (Q : Matrix P16 P16 ℝ) :
    (∀ k : Fin 3 → ℝ, Q * WtickAt m k = WtickAt m k * Q) ↔
      ∃ a1 b1 c1 d1 a2 b2 c2 d2 : ℝ,
        Q = M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2) := by
  constructor
  · exact pair_commutant_cos_zero hcos Q
  · rintro ⟨a1, b1, c1, d1, a2, b2, c2, d2, rfl⟩ k
    exact M_cos0_comm_all hcos a1 b1 c1 d1 a2 b2 c2 d2 _ _ _ _ _ _
      (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _) (Real.cos_sq_add_sin_sq _)

/-! ## §4 `*-algebra` isomorphism `M4 × M4 → M_cos0` and skew square-root locus `S² × S²` -/

theorem M_cos0_one : M_cos0 (1 : M4) (1 : M4) = 1 := by
  obtain ⟨u1, _⟩ := U0_8_orth'
  obtain ⟨t1, _⟩ := T1_orth
  unfold M_cos0 pairU
  dsimp only
  have hA : S8 * D2 (1 : M4) (1 : M4) * S8 = 1 := by
    rw [D2_one_one, Matrix.mul_one, S8_sq]
  have hB : T1 * U0_8 * (1 : Matrix W8 W8 ℝ) * U0_8ᵀ * T1ᵀ = 1 := by
    rw [Matrix.mul_one, Matrix.mul_assoc T1, u1, Matrix.mul_one, t1]
  rw [hA, hB]
  exact Matrix.fromBlocks_one

theorem M_cos0_mul (Q1 Q2 P1 P2 : M4) :
    M_cos0 Q1 Q2 * M_cos0 P1 P2 = M_cos0 (Q1 * P1) (Q2 * P2) := by
  obtain ⟨_, u2⟩ := U0_8_orth'
  obtain ⟨_, t2⟩ := T1_orth
  have hA : (S8 * D2 Q1 Q2 * S8) * (S8 * D2 P1 P2 * S8) = S8 * D2 (Q1 * P1) (Q2 * P2) * S8 := by
    calc (S8 * D2 Q1 Q2 * S8) * (S8 * D2 P1 P2 * S8)
        = S8 * D2 Q1 Q2 * (S8 * S8) * D2 P1 P2 * S8 := by simp only [Matrix.mul_assoc]
      _ = S8 * (D2 Q1 Q2 * D2 P1 P2) * S8 := by
          rw [S8_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S8 * D2 (Q1 * P1) (Q2 * P2) * S8 := by rw [D2_mul]
  have hB :
      (T1 * U0_8 * (S8 * D2 Q1 Q2 * S8) * U0_8ᵀ * T1ᵀ) *
        (T1 * U0_8 * (S8 * D2 P1 P2 * S8) * U0_8ᵀ * T1ᵀ) =
      T1 * U0_8 * (S8 * D2 (Q1 * P1) (Q2 * P2) * S8) * U0_8ᵀ * T1ᵀ := by
    calc (T1 * U0_8 * (S8 * D2 Q1 Q2 * S8) * U0_8ᵀ * T1ᵀ) *
          (T1 * U0_8 * (S8 * D2 P1 P2 * S8) * U0_8ᵀ * T1ᵀ)
        = T1 * U0_8 * (S8 * D2 Q1 Q2 * S8) * U0_8ᵀ * (T1ᵀ * T1) * U0_8 *
            (S8 * D2 P1 P2 * S8) * U0_8ᵀ * T1ᵀ := by simp only [Matrix.mul_assoc]
      _ = T1 * U0_8 * (S8 * D2 Q1 Q2 * S8) * (U0_8ᵀ * U0_8) *
            (S8 * D2 P1 P2 * S8) * U0_8ᵀ * T1ᵀ := by
          rw [t2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = T1 * U0_8 * ((S8 * D2 Q1 Q2 * S8) * (S8 * D2 P1 P2 * S8)) * U0_8ᵀ * T1ᵀ := by
          rw [u2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = T1 * U0_8 * (S8 * D2 (Q1 * P1) (Q2 * P2) * S8) * U0_8ᵀ * T1ᵀ := by rw [hA]
  unfold M_cos0 pairU
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hA, hB]

theorem M_cos0_transpose (Q1 Q2 : M4) :
    (M_cos0 Q1 Q2)ᵀ = M_cos0 Q1ᵀ Q2ᵀ := by
  have hA : (S8 * D2 Q1 Q2 * S8)ᵀ = S8 * D2 Q1ᵀ Q2ᵀ * S8 := by
    simp only [Matrix.transpose_mul, S8_symm, D2_transpose, Matrix.mul_assoc]
  have hB :
      (T1 * U0_8 * (S8 * D2 Q1 Q2 * S8) * U0_8ᵀ * T1ᵀ)ᵀ =
      T1 * U0_8 * (S8 * D2 Q1ᵀ Q2ᵀ * S8) * U0_8ᵀ * T1ᵀ := by
    calc (T1 * U0_8 * (S8 * D2 Q1 Q2 * S8) * U0_8ᵀ * T1ᵀ)ᵀ
        = T1 * U0_8 * (S8 * D2 Q1 Q2 * S8)ᵀ * U0_8ᵀ * T1ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = T1 * U0_8 * (S8 * D2 Q1ᵀ Q2ᵀ * S8) * U0_8ᵀ * T1ᵀ := by rw [hA]
  unfold M_cos0 pairU
  simp only [Matrix.fromBlocks_transpose, transpose_zero, hA, hB]

private lemma M_cos0_inj (Q1 Q2 P1 P2 : M4) (h : M_cos0 Q1 Q2 = M_cos0 P1 P2) :
    Q1 = P1 ∧ Q2 = P2 := by
  have hA : S8 * D2 Q1 Q2 * S8 = S8 * D2 P1 P2 * S8 := by
    simpa [M_cos0, pairU] using congrArg Matrix.toBlocks₁₁ h
  have hD : D2 Q1 Q2 = D2 P1 P2 := by
    calc D2 Q1 Q2 = (S8 * S8) * D2 Q1 Q2 * (S8 * S8) := by
          rw [S8_sq, Matrix.one_mul, Matrix.mul_one]
      _ = S8 * (S8 * D2 Q1 Q2 * S8) * S8 := by simp only [Matrix.mul_assoc]
      _ = S8 * (S8 * D2 P1 P2 * S8) * S8 := by rw [hA]
      _ = (S8 * S8) * D2 P1 P2 * (S8 * S8) := by simp only [Matrix.mul_assoc]
      _ = D2 P1 P2 := by rw [S8_sq, Matrix.one_mul, Matrix.mul_one]
  exact ⟨congrArg Matrix.toBlocks₁₁ hD, congrArg Matrix.toBlocks₂₂ hD⟩

private lemma M_cos0_neg (Q1 Q2 : M4) : -(M_cos0 Q1 Q2) = M_cos0 (-Q1) (-Q2) := by
  unfold M_cos0 pairU
  dsimp only
  rw [Matrix.fromBlocks_neg, neg_zero, D2_neg_neg]
  simp only [Matrix.mul_neg, Matrix.neg_mul]

private lemma Rquat_transpose (a b c d : ℝ) :
    (Rquat a b c d)ᵀ = Rquat a (-b) (-c) (-d) := by
  unfold Rquat
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Rt.1, Rt.2.1, Rt.2.2, smul_neg]
  ext i j
  simp

private lemma Rquat_neg (a b c d : ℝ) :
    -(Rquat a b c d) = Rquat (-a) (-b) (-c) (-d) := by
  unfold Rquat
  ext i j
  simp
  ring

private lemma Rquat_eq_iff (a b c d a' b' c' d' : ℝ) :
    Rquat a b c d = Rquat a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    have h0 := congrArg (fun M : M4 => M 0 0) h
    have h1 := congrArg (fun M : M4 => M 0 1) h
    have h2 := congrArg (fun M : M4 => M 0 2) h
    have h3 := congrArg (fun M : M4 => M 0 3) h
    simp [Rquat, Rx, Ry, Rz] at h0 h1 h2 h3
    exact ⟨h0, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma Rquat_pure_sq (b c d : ℝ) :
    Rquat 0 b c d * Rquat 0 b c d = Rquat (-(b ^ 2 + c ^ 2 + d ^ 2)) 0 0 0 := by
  unfold Rquat
  simp only [zero_smul, zero_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    R_sq.1, R_sq.2.1, R_sq.2.2, Rx_mul_Ry.1, Rx_mul_Ry.2, Ry_mul_Rz.1, Ry_mul_Rz.2,
    Rz_mul_Rx.1, Rz_mul_Rx.2, smul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rx, Ry, Rz] <;> ring

/-- Inside the 8D `cos m = 0` commutant, the skew-symmetric square roots of `-1` form `S² × S²`
(`a1 = a2 = 0` and unit imaginary quaternions `(b1,c1,d1), (b2,c2,d2)`). -/
theorem M_cos0_skew_sq_iff (a1 b1 c1 d1 a2 b2 c2 d2 : ℝ) :
    let Q := M_cos0 (Rquat a1 b1 c1 d1) (Rquat a2 b2 c2 d2)
    (Qᵀ = -Q ∧ Q * Q = -1) ↔
      (a1 = 0 ∧ a2 = 0 ∧ b1 ^ 2 + c1 ^ 2 + d1 ^ 2 = 1 ∧ b2 ^ 2 + c2 ^ 2 + d2 ^ 2 = 1) := by
  intro Q
  have h1 : (Qᵀ = -Q) ↔ (a1 = 0 ∧ a2 = 0) := by
    simp only [Q, M_cos0_transpose, M_cos0_neg, Rquat_transpose, Rquat_neg]
    constructor
    · intro h
      obtain ⟨hL, hR⟩ := M_cos0_inj _ _ _ _ h
      rw [Rquat_eq_iff] at hL hR
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      simp
  constructor
  · rintro ⟨ht, hsq⟩
    obtain ⟨ha1, ha2⟩ := h1.1 ht
    subst ha1; subst ha2
    have hmul : M_cos0 (Rquat (-(b1 ^ 2 + c1 ^ 2 + d1 ^ 2)) 0 0 0)
        (Rquat (-(b2 ^ 2 + c2 ^ 2 + d2 ^ 2)) 0 0 0) = M_cos0 (-1) (-1) := by
      have hQsq : Q * Q = M_cos0 (Rquat (-(b1 ^ 2 + c1 ^ 2 + d1 ^ 2)) 0 0 0)
          (Rquat (-(b2 ^ 2 + c2 ^ 2 + d2 ^ 2)) 0 0 0) := by
        simp only [Q, M_cos0_mul, Rquat_pure_sq]
      rw [← hQsq, hsq, ← M_cos0_one, M_cos0_neg]
    obtain ⟨hL, hR⟩ := M_cos0_inj _ _ _ _ hmul
    have hL' : Rquat (-(b1 ^ 2 + c1 ^ 2 + d1 ^ 2)) 0 0 0 = Rquat (-1) 0 0 0 := by
      simpa [Rquat] using hL
    have hR' : Rquat (-(b2 ^ 2 + c2 ^ 2 + d2 ^ 2)) 0 0 0 = Rquat (-1) 0 0 0 := by
      simpa [Rquat] using hR
    rw [Rquat_eq_iff] at hL' hR'
    exact ⟨rfl, rfl, by linarith, by linarith⟩
  · rintro ⟨ha1, ha2, hn1, hn2⟩
    refine ⟨h1.2 ⟨ha1, ha2⟩, ?_⟩
    subst ha1; subst ha2
    simp only [Q, M_cos0_mul, Rquat_pure_sq, hn1, hn2]
    calc M_cos0 (Rquat (-1) 0 0 0) (Rquat (-1) 0 0 0)
        = M_cos0 (-1) (-1) := by simp [Rquat]
      _ = -(M_cos0 1 1) := (M_cos0_neg 1 1).symm
      _ = -1 := by rw [M_cos0_one]

#print axioms M4_comm_L_iff_Rquat
#print axioms pair_commutant_cos_zero
#print axioms pair_commutant_cos_zero_iff
#print axioms M_cos0_one
#print axioms M_cos0_mul
#print axioms M_cos0_transpose
#print axioms M_cos0_skew_sq_iff

end Physics.SpaceTime.CosMZeroCommutant
