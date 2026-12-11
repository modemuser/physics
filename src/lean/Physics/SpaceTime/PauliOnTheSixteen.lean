import Mathlib
import Physics.Stack.Weil16

/-!
# Pauli's exclusion principle on the model's sixteen

**Records:** CRY-766
**Shows:**
- **Shown (exact algebra on `16 × 16` matrices over `ℤ` and their complexification over `ℂ`; zero `sorry`, zero `native_decide`, standard axioms only).**
- On the model's own `16`-dimensional Basis B representation `Weil16.hatT 0..8` of `2^(1+8)_+`, the four real matrices `A₀ = hatT 2`, `B₀ = hatT 3`, `A₁ = hatT 0 * hatT 2`, `B₁ = hatT 1 * hatT 3` are all skew-symmetric (`Xᵀ = -X`), square to `-1` (`X * X = -1`), and pairwise anticommute (`X * Y + Y * X = 0`) on the.
- Complexifying as bookkeeping (`cmapZ : Matrix (Fin 16) (Fin 16) ℤ →+* Matrix (Fin 16) (Fin 16) ℂ`), the two fermionic modes `modeA = (1 / 2) • (cmapZ A₀ + i • cmapZ B₀)` and `modeB = (1 / 2) • (cmapZ A₁ + i • cmapZ B₁)` satisfy the exact Canonical Anticommutation Relations (CAR) and Pauli exclusion:
- `modeA * modeA = 0`, `modeAᴴ * modeAᴴ = 0` (no state can be doubly occupied),
- `modeA * modeAᴴ + modeAᴴ * modeA = 1` (exact CAR),
**Does not show:**
- The complexification `cmapZ` over `ℂ` is bookkeeping for the real skew generators (`ComplexTick.no_complex_structure`: the model's own tick has real amplitudes).
- Reading: "the modes `modeA`, `modeB` and their number projections `numA`, `numB` represent the occupation of identical fermionic particles on the sixteen."
- That two *walkers* (bodies on the model's lattice) obey exchange antisymmetry or the spin-statistics theorem (`CRY-163`, `QUA-102`).
- A single pair `(hatT i, hatT j)` of degree-1 generators cannot supply a second anticommuting mode `(hatT k, hatT l)` because the Bourbaki `E9` tree `adj9` is bipartite; degree-2 products `hatT 0 * hatT 2` and `hatT 1 * hatT 3` are needed for the second mode `modeB`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.PauliOnTheSixteen

open Matrix
open Physics.Stack.Weil16

noncomputable section

abbrev M16Z := Matrix (Fin 16) (Fin 16) ℤ
abbrev M16C := Matrix (Fin 16) (Fin 16) ℂ

/-- Complexification bookkeeping map on `16 × 16` integer matrices. -/
def cmapZ : M16Z →+* M16C := (Int.castRingHom ℂ).mapMatrix

theorem cmapZ_conjTranspose (M : M16Z) : (cmapZ M)ᴴ = cmapZ Mᵀ := by
  ext i j
  simp [cmapZ, Matrix.conjTranspose_apply]

theorem cmapZ_transpose (M : M16Z) : (cmapZ M)ᵀ = cmapZ Mᵀ := by
  ext i j
  simp [cmapZ]

/-! ### 1. Whole-space Clifford relations on `Fin 16 × Fin 16` from `Weil16.hatT` -/

private lemma hatT_comm {i j : Fin 9} (h : adj9 i j = false) :
    hatT i * hatT j = hatT j * hatT i := by
  have hc := hatT_comm_anticomm i j
  simp [h] at hc
  exact hc

private lemma hatT_anti {i j : Fin 9} (h : adj9 i j = true) :
    hatT i * hatT j = -(hatT j * hatT i) := by
  have hc := hatT_comm_anticomm i j
  simp [h] at hc
  exact hc

private lemma hatT_sq (k : Fin 9) : hatT k * hatT k = -1 :=
  (hatT_skew_and_sq k).2

private lemma hatT_skew (k : Fin 9) : (hatT k)ᵀ = -hatT k :=
  (hatT_skew_and_sq k).1

theorem tower_four_skew :
    (hatT 2)ᵀ = -hatT 2 ∧ (hatT 3)ᵀ = -hatT 3 ∧
    (hatT 0 * hatT 2)ᵀ = -(hatT 0 * hatT 2) ∧
    (hatT 1 * hatT 3)ᵀ = -(hatT 1 * hatT 3) := by
  refine ⟨hatT_skew 2, hatT_skew 3, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hatT_skew 2, hatT_skew 0, neg_mul_neg]
    exact hatT_anti (by decide : adj9 2 0 = true)
  · rw [Matrix.transpose_mul, hatT_skew 3, hatT_skew 1, neg_mul_neg]
    exact hatT_anti (by decide : adj9 3 1 = true)

theorem tower_four_sq :
    hatT 2 * hatT 2 = -1 ∧ hatT 3 * hatT 3 = -1 ∧
    (hatT 0 * hatT 2) * (hatT 0 * hatT 2) = -1 ∧
    (hatT 1 * hatT 3) * (hatT 1 * hatT 3) = -1 := by
  refine ⟨hatT_sq 2, hatT_sq 3, ?_, ?_⟩
  · calc (hatT 0 * hatT 2) * (hatT 0 * hatT 2)
        = hatT 0 * (hatT 2 * hatT 0) * hatT 2 := by simp only [Matrix.mul_assoc]
      _ = hatT 0 * (-(hatT 0 * hatT 2)) * hatT 2 := by
          rw [hatT_anti (by decide : adj9 2 0 = true)]
      _ = -(hatT 0 * hatT 0) * (hatT 2 * hatT 2) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(-1) * (-1) := by rw [hatT_sq 0, hatT_sq 2]
      _ = -1 := by simp
  · calc (hatT 1 * hatT 3) * (hatT 1 * hatT 3)
        = hatT 1 * (hatT 3 * hatT 1) * hatT 3 := by simp only [Matrix.mul_assoc]
      _ = hatT 1 * (-(hatT 1 * hatT 3)) * hatT 3 := by
          rw [hatT_anti (by decide : adj9 3 1 = true)]
      _ = -(hatT 1 * hatT 1) * (hatT 3 * hatT 3) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(-1) * (-1) := by rw [hatT_sq 1, hatT_sq 3]
      _ = -1 := by simp

theorem tower_four_anticomm :
    hatT 2 * hatT 3 + hatT 3 * hatT 2 = 0 ∧
    hatT 2 * (hatT 0 * hatT 2) + (hatT 0 * hatT 2) * hatT 2 = 0 ∧
    hatT 2 * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * hatT 2 = 0 ∧
    hatT 3 * (hatT 0 * hatT 2) + (hatT 0 * hatT 2) * hatT 3 = 0 ∧
    hatT 3 * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * hatT 3 = 0 ∧
    (hatT 0 * hatT 2) * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * (hatT 0 * hatT 2) = 0 := by
  have h02 : hatT 0 * hatT 2 = -(hatT 2 * hatT 0) := hatT_anti (by decide)
  have h13 : hatT 1 * hatT 3 = -(hatT 3 * hatT 1) := hatT_anti (by decide)
  have h23 : hatT 2 * hatT 3 = -(hatT 3 * hatT 2) := hatT_anti (by decide)
  have h01 : hatT 0 * hatT 1 = hatT 1 * hatT 0 := hatT_comm (by decide)
  have h03 : hatT 0 * hatT 3 = hatT 3 * hatT 0 := hatT_comm (by decide)
  have h12 : hatT 1 * hatT 2 = hatT 2 * hatT 1 := hatT_comm (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h23, neg_add_cancel]
  · calc hatT 2 * (hatT 0 * hatT 2) + (hatT 0 * hatT 2) * hatT 2
        = -(hatT 2 * hatT 2 * hatT 0) + hatT 0 * (hatT 2 * hatT 2) := by
          conv_lhs =>
            lhs
            rw [h02]
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hatT_sq 2]; simp
  · calc hatT 2 * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * hatT 2
        = (hatT 2 * hatT 1) * hatT 3 + hatT 1 * (hatT 3 * hatT 2) := by
          simp only [Matrix.mul_assoc]
      _ = (hatT 1 * hatT 2) * hatT 3 + hatT 1 * (hatT 3 * hatT 2) := by rw [h12]
      _ = hatT 1 * (hatT 2 * hatT 3 + hatT 3 * hatT 2) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [h23, neg_add_cancel, Matrix.mul_zero]
  · calc hatT 3 * (hatT 0 * hatT 2) + (hatT 0 * hatT 2) * hatT 3
        = (hatT 3 * hatT 0) * hatT 2 + hatT 0 * (hatT 2 * hatT 3) := by
          simp only [Matrix.mul_assoc]
      _ = (hatT 0 * hatT 3) * hatT 2 + hatT 0 * (hatT 2 * hatT 3) := by rw [← h03]
      _ = hatT 0 * (hatT 3 * hatT 2 + hatT 2 * hatT 3) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [h23, add_neg_cancel, Matrix.mul_zero]
  · calc hatT 3 * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * hatT 3
        = -(hatT 3 * hatT 3 * hatT 1) + hatT 1 * (hatT 3 * hatT 3) := by
          conv_lhs =>
            lhs
            rw [h13]
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hatT_sq 3]; simp
  · calc (hatT 0 * hatT 2) * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * (hatT 0 * hatT 2)
        = hatT 0 * (hatT 2 * hatT 1) * hatT 3 + hatT 1 * (hatT 3 * hatT 0) * hatT 2 := by
          simp only [Matrix.mul_assoc]
      _ = hatT 0 * (hatT 1 * hatT 2) * hatT 3 + hatT 1 * (hatT 0 * hatT 3) * hatT 2 := by
          rw [h12, ← h03]
      _ = (hatT 0 * hatT 1) * (hatT 2 * hatT 3) + (hatT 1 * hatT 0) * (hatT 3 * hatT 2) := by
          simp only [Matrix.mul_assoc]
      _ = (hatT 0 * hatT 1) * (hatT 2 * hatT 3) + (hatT 0 * hatT 1) * (hatT 3 * hatT 2) := by
          rw [h01]
      _ = (hatT 0 * hatT 1) * (hatT 2 * hatT 3 + hatT 3 * hatT 2) := by rw [Matrix.mul_add]
      _ = 0 := by rw [h23, neg_add_cancel, Matrix.mul_zero]

/-! ### 2. Fermionic CAR lemmas from real skew square roots of `-1` -/

private lemma cmapZ_skew {A : M16Z} (hA : Aᵀ = -A) : (cmapZ A)ᴴ = -cmapZ A := by
  rw [cmapZ_conjTranspose, hA, map_neg]

private lemma cmapZ_sq {A : M16Z} (hA : A * A = -1) : cmapZ A * cmapZ A = -1 := by
  rw [← map_mul, hA, map_neg, map_one]

private lemma cmapZ_anti {A B : M16Z} (hAB : A * B + B * A = 0) :
    cmapZ A * cmapZ B + cmapZ B * cmapZ A = 0 := by
  rw [← map_mul, ← map_mul, ← map_add, hAB, map_zero]

private lemma mode_conjTranspose {A B : M16Z} (hAt : Aᵀ = -A) (hBt : Bᵀ = -B) :
    ((1 / 2 : ℂ) • (cmapZ A + Complex.I • cmapZ B))ᴴ =
      (1 / 2 : ℂ) • (-cmapZ A + Complex.I • cmapZ B) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    cmapZ_skew hAt, cmapZ_skew hBt]
  simp only [star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I, neg_smul,
    smul_neg, neg_neg]

theorem pauli_mode_of_skew (A B : M16Z)
    (hAt : Aᵀ = -A) (hBt : Bᵀ = -B)
    (hAsq : A * A = -1) (hBsq : B * B = -1)
    (hAB : A * B + B * A = 0) :
    let a : M16C := (1 / 2 : ℂ) • (cmapZ A + Complex.I • cmapZ B)
    let n : M16C := aᴴ * a
    a * a = 0 ∧ aᴴ * aᴴ = 0 ∧ a * aᴴ + aᴴ * a = 1 ∧ n * n = n ∧ nᴴ = n ∧
      Matrix.trace n = 8 := by
  intro a n
  set Ac : M16C := cmapZ A
  set Bc : M16C := cmapZ B
  have hAc2 : Ac * Ac = -1 := cmapZ_sq hAsq
  have hBc2 : Bc * Bc = -1 := cmapZ_sq hBsq
  have hAcBc : Ac * Bc + Bc * Ac = 0 := cmapZ_anti hAB
  have hBcAc : Bc * Ac = -(Ac * Bc) := eq_neg_of_add_eq_zero_right hAcBc
  have had : aᴴ = (1 / 2 : ℂ) • (-Ac + Complex.I • Bc) := mode_conjTranspose hAt hBt
  have haa : a * a = 0 := by
    change ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) * ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (Ac + Complex.I • Bc) * (Ac + Complex.I • Bc) = 0 := by
      calc (Ac + Complex.I • Bc) * (Ac + Complex.I • Bc)
          = Ac * Ac + Complex.I • (Ac * Bc + Bc * Ac) + (Complex.I * Complex.I) • (Bc * Bc) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
            module
        _ = (-1 : M16C) + Complex.I • (0 : M16C) + (-1 : ℂ) • (-1 : M16C) := by
            rw [hAc2, hAcBc, Complex.I_mul_I, hBc2]
        _ = 0 := by module
    rw [hmul, smul_zero]
  have hadad : aᴴ * aᴴ = 0 := by
    rw [← Matrix.conjTranspose_mul, haa, Matrix.conjTranspose_zero]
  have h1 : (Ac + Complex.I • Bc) * (-Ac + Complex.I • Bc) =
      (2 : ℂ) • (1 : M16C) + (2 * Complex.I) • (Ac * Bc) := by
    calc (Ac + Complex.I • Bc) * (-Ac + Complex.I • Bc)
        = -(Ac * Ac) + Complex.I • (Ac * Bc) - Complex.I • (Bc * Ac) +
            (Complex.I * Complex.I) • (Bc * Bc) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg,
            Matrix.smul_mul, Matrix.mul_smul]
          module
      _ = (1 : M16C) + Complex.I • (Ac * Bc) - Complex.I • (-(Ac * Bc)) + (-1 : ℂ) • (-1 : M16C) := by
          rw [hAc2, hBcAc, Complex.I_mul_I, hBc2]; simp
      _ = (2 : ℂ) • (1 : M16C) + (2 * Complex.I) • (Ac * Bc) := by module
  have h2 : (-Ac + Complex.I • Bc) * (Ac + Complex.I • Bc) =
      (2 : ℂ) • (1 : M16C) - (2 * Complex.I) • (Ac * Bc) := by
    calc (-Ac + Complex.I • Bc) * (Ac + Complex.I • Bc)
        = -(Ac * Ac) - Complex.I • (Ac * Bc) + Complex.I • (Bc * Ac) +
            (Complex.I * Complex.I) • (Bc * Bc) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
            Matrix.smul_mul, Matrix.mul_smul]
          module
      _ = (1 : M16C) - Complex.I • (Ac * Bc) + Complex.I • (-(Ac * Bc)) + (-1 : ℂ) • (-1 : M16C) := by
          rw [hAc2, hBcAc, Complex.I_mul_I, hBc2]; simp
      _ = (2 : ℂ) • (1 : M16C) - (2 * Complex.I) • (Ac * Bc) := by module
  have hcar : a * aᴴ + aᴴ * a = 1 := by
    rw [had]
    change ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) * ((1 / 2 : ℂ) • (-Ac + Complex.I • Bc)) +
      ((1 / 2 : ℂ) • (-Ac + Complex.I • Bc)) * ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) = 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, h2]
    module
  have hn_sq : n * n = n := by
    calc (aᴴ * a) * (aᴴ * a)
        = aᴴ * (a * aᴴ) * a := by simp only [Matrix.mul_assoc]
      _ = aᴴ * (1 - aᴴ * a) * a := by
          rw [eq_sub_of_add_eq hcar]
      _ = aᴴ * a - (aᴴ * aᴴ) * (a * a) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = aᴴ * a := by rw [haa, Matrix.mul_zero, sub_zero]
  have hn_herm : nᴴ = n := by
    dsimp [n]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : Matrix.trace n = 8 := by
    have hskewAB : (A * B)ᵀ = -(A * B) := by
      rw [Matrix.transpose_mul, hBt, hAt, neg_mul_neg]
      exact eq_neg_of_add_eq_zero_right hAB
    have htrAB : Matrix.trace (Ac * Bc) = 0 := by
      have ht1 : Matrix.trace (Ac * Bc) = Matrix.trace ((Ac * Bc)ᵀ) := (Matrix.trace_transpose _).symm
      have ht2 : (Ac * Bc)ᵀ = -(Ac * Bc) := by
        change (cmapZ A * cmapZ B)ᵀ = -(cmapZ A * cmapZ B)
        rw [← map_mul, cmapZ_transpose, hskewAB, map_neg]
      rw [ht2, Matrix.trace_neg] at ht1
      linear_combination (1 / 2 : ℂ) * ht1
    have hn_eq : n = (1 / 2 : ℂ) • (1 : M16C) - (Complex.I / 2) • (Ac * Bc) := by
      dsimp [n]
      rw [had]
      change ((1 / 2 : ℂ) • (-Ac + Complex.I • Bc)) * ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) = _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2]
      module
    rw [hn_eq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htrAB, smul_zero, sub_zero,
      Matrix.trace_one, Fintype.card_fin]
    norm_num
  exact ⟨haa, hadad, hcar, hn_sq, hn_herm, htr⟩

theorem modes_anticomm_of_skew (A B C D : M16Z)
    (hCt : Cᵀ = -C) (hDt : Dᵀ = -D)
    (hAC : A * C + C * A = 0) (hAD : A * D + D * A = 0)
    (hBC : B * C + C * B = 0) (hBD : B * D + D * B = 0) :
    let a : M16C := (1 / 2 : ℂ) • (cmapZ A + Complex.I • cmapZ B)
    let b : M16C := (1 / 2 : ℂ) • (cmapZ C + Complex.I • cmapZ D)
    a * b + b * a = 0 ∧ a * bᴴ + bᴴ * a = 0 ∧ (aᴴ * a) * (bᴴ * b) = (bᴴ * b) * (aᴴ * a) := by
  intro a b
  set Ac : M16C := cmapZ A
  set Bc : M16C := cmapZ B
  set Cc : M16C := cmapZ C
  set Dc : M16C := cmapZ D
  have hAcCc := cmapZ_anti hAC
  have hAcDc := cmapZ_anti hAD
  have hBcCc := cmapZ_anti hBC
  have hBcDc := cmapZ_anti hBD
  have hbd : bᴴ = (1 / 2 : ℂ) • (-Cc + Complex.I • Dc) := mode_conjTranspose hCt hDt
  have hab : a * b + b * a = 0 := by
    change ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) * ((1 / 2 : ℂ) • (Cc + Complex.I • Dc)) +
      ((1 / 2 : ℂ) • (Cc + Complex.I • Dc)) * ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) = 0
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
    have hsum : (Ac + Complex.I • Bc) * (Cc + Complex.I • Dc) +
        (Cc + Complex.I • Dc) * (Ac + Complex.I • Bc) = 0 := by
      calc (Ac + Complex.I • Bc) * (Cc + Complex.I • Dc) +
            (Cc + Complex.I • Dc) * (Ac + Complex.I • Bc)
          = (Ac * Cc + Cc * Ac) + Complex.I • (Ac * Dc + Dc * Ac) +
              Complex.I • (Bc * Cc + Cc * Bc) + (Complex.I * Complex.I) • (Bc * Dc + Dc * Bc) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
            module
        _ = 0 := by rw [hAcCc, hAcDc, hBcCc, hBcDc]; simp
    rw [hsum, smul_zero]
  have habd : a * bᴴ + bᴴ * a = 0 := by
    rw [hbd]
    change ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) * ((1 / 2 : ℂ) • (-Cc + Complex.I • Dc)) +
      ((1 / 2 : ℂ) • (-Cc + Complex.I • Dc)) * ((1 / 2 : ℂ) • (Ac + Complex.I • Bc)) = 0
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
    have hsum : (Ac + Complex.I • Bc) * (-Cc + Complex.I • Dc) +
        (-Cc + Complex.I • Dc) * (Ac + Complex.I • Bc) = 0 := by
      calc (Ac + Complex.I • Bc) * (-Cc + Complex.I • Dc) +
            (-Cc + Complex.I • Dc) * (Ac + Complex.I • Bc)
          = -(Ac * Cc + Cc * Ac) + Complex.I • (Ac * Dc + Dc * Ac) -
              Complex.I • (Bc * Cc + Cc * Bc) + (Complex.I * Complex.I) • (Bc * Dc + Dc * Bc) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.smul_mul, Matrix.mul_smul]
            module
        _ = 0 := by rw [hAcCc, hAcDc, hBcCc, hBcDc]; simp
    rw [hsum, smul_zero]
  have hna_nb : (aᴴ * a) * (bᴴ * b) = (bᴴ * b) * (aᴴ * a) := by
    have hba : b * a = -(a * b) := eq_neg_of_add_eq_zero_right hab
    have hbad : bᴴ * a = -(a * bᴴ) := eq_neg_of_add_eq_zero_right habd
    have hbdad : bᴴ * aᴴ = -(aᴴ * bᴴ) := by
      calc bᴴ * aᴴ = (a * b)ᴴ := (Matrix.conjTranspose_mul a b).symm
        _ = (-(b * a))ᴴ := by rw [eq_neg_of_add_eq_zero_left hab]
        _ = -(aᴴ * bᴴ) := by rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul]
    have hbad' : aᴴ * b = -(b * aᴴ) := by
      calc aᴴ * b = (bᴴ * a)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = (-(a * bᴴ))ᴴ := by rw [hbad]
        _ = -(b * aᴴ) := by
            rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (aᴴ * a) * (bᴴ * b)
        = aᴴ * (a * bᴴ) * b := by simp only [Matrix.mul_assoc]
      _ = aᴴ * (-(bᴴ * a)) * b := by rw [eq_neg_of_add_eq_zero_left habd]
      _ = -(aᴴ * bᴴ) * (a * b) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (bᴴ * aᴴ) * (-(b * a)) := by rw [hbdad, hba]; simp
      _ = bᴴ * (-(aᴴ * b)) * a := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = bᴴ * (b * aᴴ) * a := by rw [hbad', neg_neg]
      _ = (bᴴ * b) * (aᴴ * a) := by simp only [Matrix.mul_assoc]
  exact ⟨hab, habd, hna_nb⟩

/-! ### 3. The tower's two fermionic modes on the sixteen (`pauli_on_the_sixteen`) -/

/-- First fermionic mode built from `Weil16.hatT 2` and `Weil16.hatT 3`. -/
def modeA : M16C := (1 / 2 : ℂ) • (cmapZ (hatT 2) + Complex.I • cmapZ (hatT 3))

/-- Second independent fermionic mode built from `hatT 0 * hatT 2` and `hatT 1 * hatT 3`. -/
def modeB : M16C := (1 / 2 : ℂ) • (cmapZ (hatT 0 * hatT 2) + Complex.I • cmapZ (hatT 1 * hatT 3))

/-- Occupation number operator `n_a = a† a` of `modeA`. -/
def numA : M16C := modeAᴴ * modeA

/-- Occupation number operator `n_b = b† b` of `modeB`. -/
def numB : M16C := modeBᴴ * modeB

/-- **Pauli exclusion on the tower's sixteen (`CRY-162`).**

On the whole `16`-dimensional space of `Weil16.hatT`:
1. The four tower matrices `hatT 2`, `hatT 3`, `hatT 0 * hatT 2`, `hatT 1 * hatT 3` are real
   skew-symmetric square roots of `-1` that pairwise anticommute on all `16` dimensions.
2. The complexified modes `modeA` and `modeB` satisfy exact fermionic CAR (`a² = 0`,
   `a a† + a† a = 1`, and likewise for `b`), so no mode can be doubly occupied and the number
   operators `numA = modeA† modeA`, `numB = modeB† modeB` are Hermitian projections (`n² = n`,
   spectrum `⊆ {0, 1}`).
3. The two modes mutually anticommute (`a b + b a = 0`, `a b† + b† a = 0`) and their occupation
   numbers commute (`numA * numB = numB * numA`).
4. Both modes are non-trivial (`trace numA = 8`, `trace numB = 8`, so neither `0` nor `1`). -/
theorem pauli_on_the_sixteen :
    -- (1) whole-space Clifford relations on the 16-dimensional space
    ((hatT 2)ᵀ = -hatT 2 ∧ (hatT 3)ᵀ = -hatT 3 ∧
      (hatT 0 * hatT 2)ᵀ = -(hatT 0 * hatT 2) ∧ (hatT 1 * hatT 3)ᵀ = -(hatT 1 * hatT 3)) ∧
    (hatT 2 * hatT 2 = -1 ∧ hatT 3 * hatT 3 = -1 ∧
      (hatT 0 * hatT 2) * (hatT 0 * hatT 2) = -1 ∧
      (hatT 1 * hatT 3) * (hatT 1 * hatT 3) = -1) ∧
    (hatT 2 * hatT 3 + hatT 3 * hatT 2 = 0 ∧
      hatT 2 * (hatT 0 * hatT 2) + (hatT 0 * hatT 2) * hatT 2 = 0 ∧
      hatT 2 * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * hatT 2 = 0 ∧
      hatT 3 * (hatT 0 * hatT 2) + (hatT 0 * hatT 2) * hatT 3 = 0 ∧
      hatT 3 * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * hatT 3 = 0 ∧
      (hatT 0 * hatT 2) * (hatT 1 * hatT 3) + (hatT 1 * hatT 3) * (hatT 0 * hatT 2) = 0) ∧
    -- (2) modeA: Pauli exclusion, CAR, Hermitian projection
    (modeA * modeA = 0 ∧ modeAᴴ * modeAᴴ = 0 ∧
      modeA * modeAᴴ + modeAᴴ * modeA = 1 ∧
      numA * numA = numA ∧ numAᴴ = numA) ∧
    -- (3) modeB: Pauli exclusion, CAR, Hermitian projection
    (modeB * modeB = 0 ∧ modeBᴴ * modeBᴴ = 0 ∧
      modeB * modeBᴴ + modeBᴴ * modeB = 1 ∧
      numB * numB = numB ∧ numBᴴ = numB) ∧
    -- (4) mutual anticommutation and commuting occupations
    (modeA * modeB + modeB * modeA = 0 ∧
      modeA * modeBᴴ + modeBᴴ * modeA = 0 ∧
      numA * numB = numB * numA) ∧
    -- (5) non-triviality: trace 8 on the 16-dimensional space
    (Matrix.trace numA = 8 ∧ Matrix.trace numB = 8 ∧
      numA ≠ 0 ∧ numA ≠ 1 ∧ numB ≠ 0 ∧ numB ≠ 1) := by
  obtain ⟨ht2, ht3, ht02, ht13⟩ := tower_four_skew
  obtain ⟨hs2, hs3, hs02, hs13⟩ := tower_four_sq
  obtain ⟨h23, h202, h213, h302, h313, h0213⟩ := tower_four_anticomm
  obtain ⟨ha1, ha2, ha3, ha4, ha5, htra⟩ :=
    pauli_mode_of_skew (hatT 2) (hatT 3) ht2 ht3 hs2 hs3 h23
  obtain ⟨hb1, hb2, hb3, hb4, hb5, htrb⟩ :=
    pauli_mode_of_skew (hatT 0 * hatT 2) (hatT 1 * hatT 3) ht02 ht13 hs02 hs13 h0213
  obtain ⟨hab1, hab2, hab3⟩ :=
    modes_anticomm_of_skew (hatT 2) (hatT 3) (hatT 0 * hatT 2) (hatT 1 * hatT 3)
      ht02 ht13 h202 h213 h302 h313
  have htra' : Matrix.trace numA = 8 := htra
  have htrb' : Matrix.trace numB = 8 := htrb
  have hna0 : numA ≠ 0 := by
    intro h
    have := congrArg Matrix.trace h
    rw [htra', Matrix.trace_zero] at this
    norm_num at this
  have hna1 : numA ≠ 1 := by
    intro h
    have := congrArg Matrix.trace h
    rw [htra', Matrix.trace_one, Fintype.card_fin] at this
    norm_num at this
  have hnb0 : numB ≠ 0 := by
    intro h
    have := congrArg Matrix.trace h
    rw [htrb', Matrix.trace_zero] at this
    norm_num at this
  have hnb1 : numB ≠ 1 := by
    intro h
    have := congrArg Matrix.trace h
    rw [htrb', Matrix.trace_one, Fintype.card_fin] at this
    norm_num at this
  exact ⟨⟨ht2, ht3, ht02, ht13⟩, ⟨hs2, hs3, hs02, hs13⟩, ⟨h23, h202, h213, h302, h313, h0213⟩,
    ⟨ha1, ha2, ha3, ha4, ha5⟩, ⟨hb1, hb2, hb3, hb4, hb5⟩, ⟨hab1, hab2, hab3⟩,
    ⟨htra', htrb', hna0, hna1, hnb0, hnb1⟩⟩

end

end Physics.SpaceTime.PauliOnTheSixteen

#print axioms Physics.SpaceTime.PauliOnTheSixteen.pauli_on_the_sixteen
