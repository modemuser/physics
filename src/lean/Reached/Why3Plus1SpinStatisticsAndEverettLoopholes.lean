import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.Billiard.ChiralCliffordAndKasner
import Physics.SpaceTime.E12ParityAndS1WaveBridge
import Physics.SpaceTime.Core
import Physics.Gravity.E10KasnerBilliard
import Reached.QuaternionicE1GravityAndHorizonWalk
import Physics.Particles.E8DiscreteGleasonBornRule
import Physics.SpaceTime.BellAndSpeedLimit
import Reached.SternGerlachAndNoSignalling
import Reached.LightConeAndLocality
import Reached.Photon
import Physics.Particles.SpinorAndDirac
import Reached.QuantumMotionAndTunnelling
import Reached.DoubleSlitAndSternGerlach
import Reached.GravitationalWaves
import Reached.FCCDiracWalk3D
import Reached.LightBendingAndShapiro

/-!
# Clean-lattice Why `3+1` (`CRY-130`), Spin-Statistics Obstruction (`CRY-163`), Bell's Loopholes (`CRY-170`), Everettian Branching vs Single-Click Obstructions (`CRY-181`), and Tripartite Hayden-Preskill

**Records:** CRY-130, CRY-170, CRY-473
**Shows:**
- **§1 (`Why3 Plus1 E8 To E14 Signatures E8 Perp chain D4 Uniqueness And E10 Kasner Symmetry`, `CRY-130`):**
- General `E_n` Cartan matrix `cartanE_gen n` (`n = 8..14`) with exact determinants `det = 9 - n` (`1, 0, -1, -2, -3, -4, -5`) and explicit triangular rational Sylvester congruences proving exact signatures `(8, 0, 0)` for `E_8`, `(8, 0, 1)` for `E_9`, and Lorentzian `(n - 1, 1, 0)` for ALL `n = 10, 11, 12, 13, 14`.
- Exact `E_8^perp` orthogonal commutant model (`n = 9..14`): explicit primitive `Z^n` bases orthogonal to all `8` `E_8` simple roots, spatial `A_{n-9}` Cartan sub-blocks (`null delta_9`, `A_1..A_5`), exact `E_8^perp` determinants `9 - n` and Lorentzian `(n - 9, 1, 0)` signatures, and unique primitive timelike vectors.
- Exact `D = 4` (`d = 3`) uniqueness across `d >= 1`: quaternionic `E_1` (`Im(H) = R^3`, explicit `SU(2) -> SO(3)` homomorphism with kernel `{+-1}`, `C (x) H ~= M_2(C)` `SL(2, C) = Spin(1, 3)` preserving Minkowski norm `det(X)`), `Cl(1, 3)` `gamma5_4` Weyl splitting `C^4 = C^2_L (+) C^2_R` vs `Cl(1, 4)` (`D = 5`,.
- Honest `E_{10}` level-`0` `S_{10}` symmetry: `dewittG 10` and `IsKasner10` are invariant under ALL `10!` coordinate permutations (`S_{10}`), so level-`0` `E_{10}` does not pick `3` directions.
**Does not show:**
- Dynamical derivation of `E_8` or `E_{12}` from discrete ticks, full interacting `3+1D` Wightman reconstruction, or dynamical single-click collapse postulates beyond linear unitary `U(t)`.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/SpaceTime/BellAndSpeedLimit, Physics/Particles/E8DiscreteGleasonBornRule, Reached/Why3Plus1SpinStatisticsAndEverettLoopholes] is a top-down target specification (continuum.
**Rests on:** none (mathematics only)
-/

namespace Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

open Physics.SpaceTime Physics.Gravity Physics.Particles

open Matrix BigOperators Filter Topology
open Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open scoped Kronecker Topology

/-! ## §0 Local Tactical Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma tendsto_geom_abs_zero (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => c * r ^ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hr_zero : r = 0
  · refine ⟨1, fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by omega
    rw [hr_zero, zero_pow hn0, mul_zero, dist_zero_right, Real.norm_eq_abs, abs_zero]
    exact hε
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    set δ : ℝ := 1 / r - 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [sub_pos, one_lt_div hr_pos]
      exact hr1
    have h1d : 1 + δ = 1 / r := by dsimp only [δ]; ring
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        calc 1 + ((k + 1 : ℕ) : ℝ) * δ
            = (1 + (k : ℝ) * δ) + δ := by push_cast; ring
          _ ≤ (1 + (k : ℝ) * δ) + (1 + (k : ℝ) * δ) * δ := by
              nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ_pos.le, sq_nonneg δ]
          _ = (1 + (k : ℝ) * δ) * (1 + δ) := by ring
          _ ≤ (1 + δ) ^ k * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
          _ = (1 + δ) ^ (k + 1) := by rw [pow_succ]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|c| + 1) / (ε * δ))
    refine ⟨N₀, fun n hn => ?_⟩
    have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hN_gt : (|c| + 1) / (ε * δ) < (n : ℝ) := lt_of_lt_of_le hN₀ hn_ge
    have hmul : |c| + 1 < (n : ℝ) * (ε * δ) := (div_lt_iff₀ (mul_pos hε hδ_pos)).mp hN_gt
    have hbern_pos : 0 < 1 + (n : ℝ) * δ := by positivity
    have hr_pow : r ^ n = 1 / (1 + δ) ^ n := by
      rw [h1d, _root_.one_div_pow, one_div_one_div]
    have hr_le : r ^ n ≤ 1 / (1 + (n : ℝ) * δ) := by
      rw [hr_pow]
      exact one_div_le_one_div_of_le hbern_pos (hbern n)
    have hbound : |c| * r ^ n < ε := by
      have h1 : |c| * r ^ n ≤ |c| * (1 / (1 + (n : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left hr_le (abs_nonneg c)
      have h2 : |c| * (1 / (1 + (n : ℝ) * δ)) < (|c| + 1) / (1 + (n : ℝ) * δ) := by
        rw [mul_one_div]
        exact div_lt_div_of_pos_right (by linarith) hbern_pos
      have h3 : (|c| + 1) / (1 + (n : ℝ) * δ) < ε := by
        rw [div_lt_iff₀ hbern_pos]
        nlinarith [hε]
      linarith
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0]
    exact hbound


/-! ## §1 Why `3+1` from `E_8..E_{14}` Signatures, `E_8^perp`, `E_1`/`Cl(1, d)` Rigidity, & `E_{10}` Symmetry (`CRY-130`) -/

/-- General Bourbaki `E_n` Cartan matrix (`n = 8..14`, tail `0..n-1`), identical to
`E10126AndE11E12GravityLine.cartanE n` and Mathlib's `CartanMatrix.E n`. -/
def cartanE_gen (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  E10126AndE11E12GravityLine.cartanE n

private def congCheckBool (n : ℕ) : Bool :=
  let C := (E10126AndE11E12GravityLine.cartanE n).submatrix
    (E10126AndE11E12GravityLine.permEn n) (E10126AndE11E12GravityLine.permEn n)
  let U := E10126AndE11E12GravityLine.uInt n
  let D := E10126AndE11E12GravityLine.dInt n
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      ((List.finRange n).map fun b =>
        ((List.finRange n).map fun a => U a i * C a b).sum * U b j).sum ==
          (if i = j then D i else 0)

private lemma cong_of_congCheckBool (n : ℕ) (h : congCheckBool n = true) :
    (E10126AndE11E12GravityLine.uInt n)ᵀ *
      ((E10126AndE11E12GravityLine.cartanE n).submatrix
        (E10126AndE11E12GravityLine.permEn n) (E10126AndE11E12GravityLine.permEn n)) *
      (E10126AndE11E12GravityLine.uInt n) =
    Matrix.diagonal (E10126AndE11E12GravityLine.dInt n) := by
  ext i j
  unfold congCheckBool at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  have hij := h i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  rw [Fin.sum_univ_def]
  simp only [Fin.sum_univ_def]
  exact hij

private lemma cong8_bool : congCheckBool 8 = true := by decide +kernel
private lemma cong9_bool : congCheckBool 9 = true := by decide +kernel
private lemma cong10_bool : congCheckBool 10 = true := by decide +kernel
private lemma cong11_bool : congCheckBool 11 = true := by decide +kernel
private lemma cong12_bool : congCheckBool 12 = true := by decide +kernel
private lemma cong13_bool : congCheckBool 13 = true := by decide +kernel
private lemma cong14_bool : congCheckBool 14 = true := by decide +kernel

private lemma uInt_isUpper_gen (n : ℕ) :
    (E10126AndE11E12GravityLine.uInt n).IsUpperTriangular := by
  intro i j hij
  have hlt : j.val < i.val := hij
  unfold E10126AndE11E12GravityLine.uInt
  simp only [Matrix.of_apply, hlt, ↓reduceDIte]

private lemma uInt_diag_pos_gen (n : ℕ) (i : Fin n) :
    0 < E10126AndE11E12GravityLine.uInt n i i := by
  have hn : ¬ i.val < i.val := lt_irrefl _
  have hu8 : ∀ k : Fin 8, 0 < E10126AndE11E12GravityLine.u8Entry k k := by decide
  simp only [E10126AndE11E12GravityLine.uInt, Matrix.of_apply, hn, ↓reduceDIte]
  by_cases hi8 : i.val < 8
  · simp only [hi8, ↓reduceDIte]
    exact hu8 ⟨i.val, hi8⟩
  · simp only [hi8, ↓reduceDIte]
    by_cases hj : i.val + 1 < n
    · simp only [hj, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hj, ↓reduceIte]
      by_cases h9 : n = 9
      · simp only [h9, ↓reduceIte]
        norm_num
      · simp only [h9, ↓reduceIte]
        omega

private lemma permEn_inv_gen (n : ℕ) :
    (E10126AndE11E12GravityLine.permEn n)⁻¹ = E10126AndE11E12GravityLine.permEn n := rfl

private lemma en_cong_bundle (n : ℕ)
    (hcong : (E10126AndE11E12GravityLine.uInt n)ᵀ *
      ((E10126AndE11E12GravityLine.cartanE n).submatrix
        (E10126AndE11E12GravityLine.permEn n) (E10126AndE11E12GravityLine.permEn n)) *
      (E10126AndE11E12GravityLine.uInt n) =
      Matrix.diagonal (E10126AndE11E12GravityLine.dInt n))
    (hprod : (∏ i : Fin n, E10126AndE11E12GravityLine.dInt n i) =
      (9 - (n : ℤ)) * (∏ i : Fin n, E10126AndE11E12GravityLine.uInt n i i) ^ 2) :
    (cartanE_gen n).det = 9 - (n : ℤ) ∧
    (E10126AndE11E12GravityLine.bCongRat n).det ≠ 0 ∧
    (E10126AndE11E12GravityLine.bCongRat n)ᵀ *
      (cartanE_gen n).map (Int.cast : ℤ → ℚ) *
      (E10126AndE11E12GravityLine.bCongRat n) =
      Matrix.diagonal (E10126AndE11E12GravityLine.dRat n) := by
  have hdet_E : (cartanE_gen n).det = 9 - (n : ℤ) := by
    have hd := congrArg Matrix.det hcong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_submatrix_equiv_self (E10126AndE11E12GravityLine.permEn n)
        (E10126AndE11E12GravityLine.cartanE n),
      Matrix.det_of_isUpperTriangular (uInt_isUpper_gen n), Matrix.det_diagonal] at hd
    have hnz : (∏ i : Fin n, E10126AndE11E12GravityLine.uInt n i i) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ =>
        ne_of_gt (uInt_diag_pos_gen n i))
    apply mul_left_cancel₀ hnz
    dsimp only [cartanE_gen]
    rw [hprod] at hd
    calc (∏ i : Fin n, E10126AndE11E12GravityLine.uInt n i i) ^ 2 *
          (E10126AndE11E12GravityLine.cartanE n).det
        = (∏ i : Fin n, E10126AndE11E12GravityLine.uInt n i i) *
            (E10126AndE11E12GravityLine.cartanE n).det *
            (∏ i : Fin n, E10126AndE11E12GravityLine.uInt n i i) := by ring
      _ = (∏ i : Fin n, E10126AndE11E12GravityLine.uInt n i i) ^ 2 * (9 - (n : ℤ)) := by
          rw [hd]; ring
  let UQ : Matrix (Fin n) (Fin n) ℚ :=
    (E10126AndE11E12GravityLine.uInt n).map (Int.cast : ℤ → ℚ)
  let S : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.diagonal fun j => ((E10126AndE11E12GravityLine.uInt n j j : ℤ) : ℚ)⁻¹
  let P : Matrix (Fin n) (Fin n) ℚ := (E10126AndE11E12GravityLine.permEn n).permMatrix ℚ
  have hne : ∀ j : Fin n, ((E10126AndE11E12GravityLine.uInt n j j : ℤ) : ℚ) ≠ 0 := fun j =>
    Int.cast_ne_zero.mpr (ne_of_gt (uInt_diag_pos_gen n j))
  have hU_det : UQ.det =
      ∏ j : Fin n, ((E10126AndE11E12GravityLine.uInt n j j : ℤ) : ℚ) := by
    have hut : UQ.IsUpperTriangular := fun i j hij => by
      simp [UQ, uInt_isUpper_gen n hij]
    rw [Matrix.det_of_isUpperTriangular hut]
    rfl
  have hS_det : S.det =
      ∏ j : Fin n, ((E10126AndE11E12GravityLine.uInt n j j : ℤ) : ℚ)⁻¹ := by
    simp [S, Matrix.det_diagonal]
  have hB_det : (E10126AndE11E12GravityLine.bCongRat n).det =
      ((Equiv.Perm.sign (E10126AndE11E12GravityLine.permEn n) : ℤ) : ℚ) := by
    change (P * (UQ * S)).det = _
    rw [Matrix.det_mul, Matrix.det_mul, hU_det, hS_det, ← Finset.prod_mul_distrib]
    have hp1 : (∏ x : Fin n, ((E10126AndE11E12GravityLine.uInt n x x : ℤ) : ℚ) *
        ((E10126AndE11E12GravityLine.uInt n x x : ℤ) : ℚ)⁻¹) = 1 :=
      Finset.prod_eq_one fun x _ => mul_inv_cancel₀ (hne x)
    rw [hp1, mul_one]
    simp [P, Matrix.det_permutation]
  have hdet_ne : (E10126AndE11E12GravityLine.bCongRat n).det ≠ 0 := by
    rw [hB_det]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (E10126AndE11E12GravityLine.permEn n)) with
      hs | hs <;> simp [hs]
  have hcast_mul : ∀ A B : Matrix (Fin n) (Fin n) ℤ,
      (A * B).map (Int.cast : ℤ → ℚ) =
        A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := fun A B => by
    ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  have hcast_tr : ∀ A : Matrix (Fin n) (Fin n) ℤ,
      Aᵀ.map (Int.cast : ℤ → ℚ) = (A.map (Int.cast : ℤ → ℚ))ᵀ := fun A => by
    ext i j; simp
  have hcongQ : UQᵀ *
      ((cartanE_gen n).map (Int.cast : ℤ → ℚ)).submatrix
        (E10126AndE11E12GravityLine.permEn n) (E10126AndE11E12GravityLine.permEn n) * UQ =
      Matrix.diagonal (fun j => (E10126AndE11E12GravityLine.dInt n j : ℚ)) := by
    have hmap := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hcong
    rw [hcast_mul, hcast_mul, hcast_tr, ← Matrix.submatrix_map] at hmap
    refine hmap.trans ?_
    ext i j
    simp [Matrix.diagonal_apply]
  have hconj : Pᵀ * (cartanE_gen n).map (Int.cast : ℤ → ℚ) * P =
      ((cartanE_gen n).map (Int.cast : ℤ → ℚ)).submatrix
        (E10126AndE11E12GravityLine.permEn n) (E10126AndE11E12GravityLine.permEn n) := by
    dsimp only [P]
    rw [Matrix.transpose_permMatrix, permEn_inv_gen]
    change (E10126AndE11E12GravityLine.permEn n).toPEquiv.toMatrix *
        (cartanE_gen n).map (Int.cast : ℤ → ℚ) *
        (E10126AndE11E12GravityLine.permEn n).symm.toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix,
      Equiv.symm_symm]
    rfl
  have hB_cong : (E10126AndE11E12GravityLine.bCongRat n)ᵀ *
      (cartanE_gen n).map (Int.cast : ℤ → ℚ) *
      (E10126AndE11E12GravityLine.bCongRat n) =
      Matrix.diagonal (E10126AndE11E12GravityLine.dRat n) := by
    change (P * (UQ * S))ᵀ * (cartanE_gen n).map Int.cast * (P * (UQ * S)) = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc S * UQᵀ * Pᵀ * (cartanE_gen n).map Int.cast * (P * (UQ * S))
        = S * (UQᵀ * (Pᵀ * (cartanE_gen n).map Int.cast * P) * UQ) * S := by
            simp only [Matrix.mul_assoc]
      _ = S * Matrix.diagonal (fun j => (E10126AndE11E12GravityLine.dInt n j : ℚ)) * S := by
            rw [hconj, hcongQ]
      _ = Matrix.diagonal (E10126AndE11E12GravityLine.dRat n) := by
            simp only [S, Matrix.diagonal_mul_diagonal]
            congr 1; ext j; simp only [E10126AndE11E12GravityLine.dRat]; ring
  exact ⟨hdet_E, hdet_ne, hB_cong⟩

private lemma dRat_sig_iff (n : ℕ) (npos nneg nzero : ℕ)
    (hp : (Finset.univ.filter fun i : Fin n => 0 < E10126AndE11E12GravityLine.dInt n i).card = npos)
    (hn : (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dInt n i < 0).card = nneg)
    (hz : (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dInt n i = 0).card = nzero) :
    (Finset.univ.filter fun i : Fin n => 0 < E10126AndE11E12GravityLine.dRat n i).card = npos ∧
    (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dRat n i < 0).card = nneg ∧
    (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dRat n i = 0).card = nzero := by
  have hsq : ∀ i : Fin n, 0 < ((E10126AndE11E12GravityLine.uInt n i i : ℤ) : ℚ) ^ 2 := fun i => by
    have : (0 : ℚ) < ((E10126AndE11E12GravityLine.uInt n i i : ℤ) : ℚ) :=
      Int.cast_pos.mpr (uInt_diag_pos_gen n i)
    positivity
  have hpos_iff : ∀ i : Fin n,
      0 < E10126AndE11E12GravityLine.dRat n i ↔ 0 < E10126AndE11E12GravityLine.dInt n i := fun i => by
    simp only [E10126AndE11E12GravityLine.dRat, div_pos_iff_of_pos_right (hsq i), Int.cast_pos]
  have hneg_iff : ∀ i : Fin n,
      E10126AndE11E12GravityLine.dRat n i < 0 ↔ E10126AndE11E12GravityLine.dInt n i < 0 := fun i => by
    simp only [E10126AndE11E12GravityLine.dRat, div_neg_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith [hsq i]
      · exact Int.cast_lt_zero.mp h1
    · intro h; right; exact ⟨Int.cast_lt_zero.mpr h, hsq i⟩
  have hzero_iff : ∀ i : Fin n,
      E10126AndE11E12GravityLine.dRat n i = 0 ↔ E10126AndE11E12GravityLine.dInt n i = 0 := fun i => by
    simp only [E10126AndE11E12GravityLine.dRat, div_eq_zero_iff, (hsq i).ne', or_false,
      Int.cast_eq_zero]
  simp_rw [hpos_iff, hneg_iff, hzero_iff]
  exact ⟨hp, hn, hz⟩

private lemma prod_dInt8 : (∏ i : Fin 8, E10126AndE11E12GravityLine.dInt 8 i) =
    (9 - (8 : ℤ)) * (∏ i : Fin 8, E10126AndE11E12GravityLine.uInt 8 i i) ^ 2 := by decide +kernel
private lemma prod_dInt9 : (∏ i : Fin 9, E10126AndE11E12GravityLine.dInt 9 i) =
    (9 - (9 : ℤ)) * (∏ i : Fin 9, E10126AndE11E12GravityLine.uInt 9 i i) ^ 2 := by decide +kernel
private lemma prod_dInt10 : (∏ i : Fin 10, E10126AndE11E12GravityLine.dInt 10 i) =
    (9 - (10 : ℤ)) * (∏ i : Fin 10, E10126AndE11E12GravityLine.uInt 10 i i) ^ 2 := by decide +kernel
private lemma prod_dInt11 : (∏ i : Fin 11, E10126AndE11E12GravityLine.dInt 11 i) =
    (9 - (11 : ℤ)) * (∏ i : Fin 11, E10126AndE11E12GravityLine.uInt 11 i i) ^ 2 := by decide +kernel
private lemma prod_dInt12 : (∏ i : Fin 12, E10126AndE11E12GravityLine.dInt 12 i) =
    (9 - (12 : ℤ)) * (∏ i : Fin 12, E10126AndE11E12GravityLine.uInt 12 i i) ^ 2 := by decide +kernel
private lemma prod_dInt13 : (∏ i : Fin 13, E10126AndE11E12GravityLine.dInt 13 i) =
    (9 - (13 : ℤ)) * (∏ i : Fin 13, E10126AndE11E12GravityLine.uInt 13 i i) ^ 2 := by decide +kernel
private lemma prod_dInt14 : (∏ i : Fin 14, E10126AndE11E12GravityLine.dInt 14 i) =
    (9 - (14 : ℤ)) * (∏ i : Fin 14, E10126AndE11E12GravityLine.uInt 14 i i) ^ 2 := by decide +kernel

/-- Affine null vector `delta_9` embedded in `ℤ^n` (`n ≥ 9`). -/
def delta9_n (n : ℕ) : Fin n → ℤ :=
  fun i => if h : i.val < 9 then (![2, 3, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℤ) ⟨i.val, h⟩ else 0

/-- Lorentzian-ordered primitive `ℤ^n` basis of `E_8^perp` (`n ≥ 9`):
first `n - 9` spatial simple roots `e_9..e_{n-1}`, then affine null vector `delta_9`. -/
def perpBasisLor (n : ℕ) (a : Fin (n - 8)) : Fin n → ℤ :=
  if _ : a.val + 1 < n - 8 then
    E10126AndE11E12GravityLine.eVec n ⟨a.val + 9, by have := a.isLt; omega⟩
  else delta9_n n

/-- `(n - 8) x (n - 8)` Cartan Gram matrix of `E_8^perp` in Lorentzian order `perpBasisLor n`. -/
def gramPerpLor (n : ℕ) : Matrix (Fin (n - 8)) (Fin (n - 8)) ℤ :=
  Matrix.of fun a b =>
    E10126AndE11E12GravityLine.pairE n (perpBasisLor n a) (perpBasisLor n b)

/-- Index embedding of the `A_{n-9}` spatial tail `{9..n-1}` inside `Fin n`. -/
def idxTailA (n : ℕ) (i : Fin (n - 9)) : Fin n :=
  ⟨i.val + 9, by have := i.isLt; omega⟩

/-- Primitive timelike (`n ≥ 10`) or null (`n = 9`) vector `w_time(n)` orthogonal to `E_8 x A_{n-9}`. -/
def wTime (n : ℕ) : Fin n → ℤ :=
  ((n : ℤ) - 8) • delta9_n n +
    ∑ k : Fin (n - 9), ((n - 9 - k.val : ℕ) : ℤ) •
      E10126AndE11E12GravityLine.eVec n ⟨k.val + 9, by have := k.isLt; omega⟩

/-- Explicit upper-triangular integer congruence matrix for `gramPerpLor n`. -/
def bPerpMat (n : ℕ) : Matrix (Fin (n - 8)) (Fin (n - 8)) ℤ :=
  Matrix.of fun r c =>
    if c.val < r.val then 0
    else if c.val + 1 < n - 8 then (r.val : ℤ) + 1
    else if r.val + 1 < n - 8 then ((n : ℤ) - 9) - (r.val : ℤ)
    else (n : ℤ) - 8

/-- Diagonal entries `[2, 6, ..., (n-9)(n-8), -(n-9)(n-8)]` of `bPerpMat^T * gramPerpLor * bPerpMat`. -/
def dPerpInt (n : ℕ) (j : Fin (n - 8)) : ℤ :=
  if j.val + 1 < n - 8 then ((j.val : ℤ) + 1) * ((j.val : ℤ) + 2)
  else -((n : ℤ) - 9) * ((n : ℤ) - 8)

private lemma bPerpMat_upper (n : ℕ) : (bPerpMat n).IsUpperTriangular := by
  intro r c hrc
  simp only [bPerpMat, Matrix.of_apply, show c.val < r.val from hrc, ↓reduceIte]

private lemma bPerpMat_diag_pos (n : ℕ) (hn : 9 ≤ n) (i : Fin (n - 8)) :
    0 < bPerpMat n i i := by
  have hnlt : ¬ i.val < i.val := lt_irrefl _
  simp only [bPerpMat, Matrix.of_apply, hnlt, ↓reduceIte]
  split_ifs <;> omega

private lemma gramPerpLor_cong_and_det (n : ℕ) (hn : 9 ≤ n)
    (hcong : (bPerpMat n)ᵀ * gramPerpLor n * (bPerpMat n) = Matrix.diagonal (dPerpInt n))
    (hprod : (∏ j : Fin (n - 8), dPerpInt n j) =
      (9 - (n : ℤ)) * (∏ j : Fin (n - 8), bPerpMat n j j) ^ 2) :
    (gramPerpLor n).det = 9 - (n : ℤ) ∧
    (bPerpMat n).det ≠ 0 ∧
    (bPerpMat n)ᵀ * gramPerpLor n * (bPerpMat n) = Matrix.diagonal (dPerpInt n) ∧
    (∀ j : Fin (n - 8),
      (j.val + 1 < n - 8 → 0 < dPerpInt n j) ∧
      (j.val + 1 = n - 8 → n = 9 → dPerpInt n j = 0) ∧
      (j.val + 1 = n - 8 → 10 ≤ n → dPerpInt n j < 0)) := by
  have hb_det : (bPerpMat n).det = ∏ j : Fin (n - 8), bPerpMat n j j := by
    rw [Matrix.det_of_isUpperTriangular (bPerpMat_upper n)]
  have hbnz : (bPerpMat n).det ≠ 0 := by
    rw [hb_det]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => ne_of_gt (bPerpMat_diag_pos n hn j)
  have hb2nz : (∏ j : Fin (n - 8), bPerpMat n j j) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by rw [← hb_det]; exact hbnz)
  have hdet_g : (gramPerpLor n).det = 9 - (n : ℤ) := by
    have hd := congrArg Matrix.det hcong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hb_det, Matrix.det_diagonal] at hd
    apply mul_left_cancel₀ hb2nz
    rw [hprod] at hd
    calc (∏ j : Fin (n - 8), bPerpMat n j j) ^ 2 * (gramPerpLor n).det
        = (∏ j : Fin (n - 8), bPerpMat n j j) * (gramPerpLor n).det *
            (∏ j : Fin (n - 8), bPerpMat n j j) := by ring
      _ = (∏ j : Fin (n - 8), bPerpMat n j j) ^ 2 * (9 - (n : ℤ)) := by rw [hd]; ring
  have hsig : ∀ j : Fin (n - 8),
      (j.val + 1 < n - 8 → 0 < dPerpInt n j) ∧
      (j.val + 1 = n - 8 → n = 9 → dPerpInt n j = 0) ∧
      (j.val + 1 = n - 8 → 10 ≤ n → dPerpInt n j < 0) := by
    intro j
    refine ⟨?_, ?_, ?_⟩
    · intro hj
      simp only [dPerpInt, hj, ↓reduceIte]
      nlinarith
    · intro hj hn9
      subst hn9
      simp only [dPerpInt, show ¬ (j.val + 1 < 9 - 8) by omega, ↓reduceIte]
      norm_num
    · intro hj hn10
      simp only [dPerpInt, show ¬ (j.val + 1 < n - 8) by omega, ↓reduceIte]
      have h1 : (1 : ℤ) ≤ (n : ℤ) - 9 := by omega
      have h2 : (2 : ℤ) ≤ (n : ℤ) - 8 := by omega
      nlinarith
  exact ⟨hdet_g, hbnz, hcong, hsig⟩

private lemma perp9_orthog :
    ∀ (a : Fin 1) (i : Fin 8),
      E10126AndE11E12GravityLine.pairE 9 (perpBasisLor 9 a)
        (E10126AndE11E12GravityLine.eVec 9 ⟨i.val, by omega⟩) = 0 := by decide +kernel
private lemma perp10_orthog :
    ∀ (a : Fin 2) (i : Fin 8),
      E10126AndE11E12GravityLine.pairE 10 (perpBasisLor 10 a)
        (E10126AndE11E12GravityLine.eVec 10 ⟨i.val, by omega⟩) = 0 := by decide +kernel
private lemma perp11_orthog :
    ∀ (a : Fin 3) (i : Fin 8),
      E10126AndE11E12GravityLine.pairE 11 (perpBasisLor 11 a)
        (E10126AndE11E12GravityLine.eVec 11 ⟨i.val, by omega⟩) = 0 := by decide +kernel
private lemma perp12_orthog :
    ∀ (a : Fin 4) (i : Fin 8),
      E10126AndE11E12GravityLine.pairE 12 (perpBasisLor 12 a)
        (E10126AndE11E12GravityLine.eVec 12 ⟨i.val, by omega⟩) = 0 := by decide +kernel
private lemma perp13_orthog :
    ∀ (a : Fin 5) (i : Fin 8),
      E10126AndE11E12GravityLine.pairE 13 (perpBasisLor 13 a)
        (E10126AndE11E12GravityLine.eVec 13 ⟨i.val, by omega⟩) = 0 := by decide +kernel
private lemma perp14_orthog :
    ∀ (a : Fin 6) (i : Fin 8),
      E10126AndE11E12GravityLine.pairE 14 (perpBasisLor 14 a)
        (E10126AndE11E12GravityLine.eVec 14 ⟨i.val, by omega⟩) = 0 := by decide +kernel

private lemma gramPerp9_cong :
    (bPerpMat 9)ᵀ * gramPerpLor 9 * (bPerpMat 9) = Matrix.diagonal (dPerpInt 9) := by decide +kernel
private lemma gramPerp10_cong :
    (bPerpMat 10)ᵀ * gramPerpLor 10 * (bPerpMat 10) = Matrix.diagonal (dPerpInt 10) := by decide +kernel
private lemma gramPerp11_cong :
    (bPerpMat 11)ᵀ * gramPerpLor 11 * (bPerpMat 11) = Matrix.diagonal (dPerpInt 11) := by decide +kernel
private lemma gramPerp12_cong :
    (bPerpMat 12)ᵀ * gramPerpLor 12 * (bPerpMat 12) = Matrix.diagonal (dPerpInt 12) := by decide +kernel
private lemma gramPerp13_cong :
    (bPerpMat 13)ᵀ * gramPerpLor 13 * (bPerpMat 13) = Matrix.diagonal (dPerpInt 13) := by decide +kernel
private lemma gramPerp14_cong :
    (bPerpMat 14)ᵀ * gramPerpLor 14 * (bPerpMat 14) = Matrix.diagonal (dPerpInt 14) := by decide +kernel

private lemma gramPerp9_prod :
    (∏ j : Fin 1, dPerpInt 9 j) = (9 - (9 : ℤ)) * (∏ j : Fin 1, bPerpMat 9 j j) ^ 2 := by decide +kernel
private lemma gramPerp10_prod :
    (∏ j : Fin 2, dPerpInt 10 j) = (9 - (10 : ℤ)) * (∏ j : Fin 2, bPerpMat 10 j j) ^ 2 := by decide +kernel
private lemma gramPerp11_prod :
    (∏ j : Fin 3, dPerpInt 11 j) = (9 - (11 : ℤ)) * (∏ j : Fin 3, bPerpMat 11 j j) ^ 2 := by decide +kernel
private lemma gramPerp12_prod :
    (∏ j : Fin 4, dPerpInt 12 j) = (9 - (12 : ℤ)) * (∏ j : Fin 4, bPerpMat 12 j j) ^ 2 := by decide +kernel
private lemma gramPerp13_prod :
    (∏ j : Fin 5, dPerpInt 13 j) = (9 - (13 : ℤ)) * (∏ j : Fin 5, bPerpMat 13 j j) ^ 2 := by decide +kernel
private lemma gramPerp14_prod :
    (∏ j : Fin 6, dPerpInt 14 j) = (9 - (14 : ℤ)) * (∏ j : Fin 6, bPerpMat 14 j j) ^ 2 := by decide +kernel

private lemma tailA10_eq : (cartanE_gen 10).submatrix (idxTailA 10) (idxTailA 10) = CartanMatrix.A 1 := by
  decide +kernel
private lemma tailA11_eq : (cartanE_gen 11).submatrix (idxTailA 11) (idxTailA 11) = CartanMatrix.A 2 := by
  decide +kernel
private lemma tailA12_eq : (cartanE_gen 12).submatrix (idxTailA 12) (idxTailA 12) = CartanMatrix.A 3 := by
  decide +kernel
private lemma tailA13_eq : (cartanE_gen 13).submatrix (idxTailA 13) (idxTailA 13) = CartanMatrix.A 4 := by
  decide +kernel
private lemma tailA14_eq : (cartanE_gen 14).submatrix (idxTailA 14) (idxTailA 14) = CartanMatrix.A 5 := by
  decide +kernel

private lemma wTime_n9_laws :
    (∀ i : Fin 9, E10126AndE11E12GravityLine.pairE 9 (wTime 9) (E10126AndE11E12GravityLine.eVec 9 i) =
      if i.val = 8 then -((9 : ℤ) - 9) else 0) ∧
    E10126AndE11E12GravityLine.nrmE 9 (wTime 9) = -((9 : ℤ) - 9) * ((9 : ℤ) - 8) := by decide +kernel
private lemma wTime_n10_laws :
    (∀ i : Fin 10, E10126AndE11E12GravityLine.pairE 10 (wTime 10) (E10126AndE11E12GravityLine.eVec 10 i) =
      if i.val = 8 then -((10 : ℤ) - 9) else 0) ∧
    E10126AndE11E12GravityLine.nrmE 10 (wTime 10) = -((10 : ℤ) - 9) * ((10 : ℤ) - 8) := by decide +kernel
private lemma wTime_n11_laws :
    (∀ i : Fin 11, E10126AndE11E12GravityLine.pairE 11 (wTime 11) (E10126AndE11E12GravityLine.eVec 11 i) =
      if i.val = 8 then -((11 : ℤ) - 9) else 0) ∧
    E10126AndE11E12GravityLine.nrmE 11 (wTime 11) = -((11 : ℤ) - 9) * ((11 : ℤ) - 8) := by decide +kernel
private lemma wTime_n12_laws :
    (∀ i : Fin 12, E10126AndE11E12GravityLine.pairE 12 (wTime 12) (E10126AndE11E12GravityLine.eVec 12 i) =
      if i.val = 8 then -((12 : ℤ) - 9) else 0) ∧
    E10126AndE11E12GravityLine.nrmE 12 (wTime 12) = -((12 : ℤ) - 9) * ((12 : ℤ) - 8) := by decide +kernel
private lemma wTime_n13_laws :
    (∀ i : Fin 13, E10126AndE11E12GravityLine.pairE 13 (wTime 13) (E10126AndE11E12GravityLine.eVec 13 i) =
      if i.val = 8 then -((13 : ℤ) - 9) else 0) ∧
    E10126AndE11E12GravityLine.nrmE 13 (wTime 13) = -((13 : ℤ) - 9) * ((13 : ℤ) - 8) := by decide +kernel
private lemma wTime_n14_laws :
    (∀ i : Fin 14, E10126AndE11E12GravityLine.pairE 14 (wTime 14) (E10126AndE11E12GravityLine.eVec 14 i) =
      if i.val = 8 then -((14 : ℤ) - 9) else 0) ∧
    E10126AndE11E12GravityLine.nrmE 14 (wTime 14) = -((14 : ℤ) - 9) * ((14 : ℤ) - 8) := by decide +kernel

private lemma wTime_12_eq_E10126 :
    wTime 12 = E10126AndE11E12GravityLine.w_time := by decide +kernel

private lemma perp_coeff_lt (n k : ℕ) (hk : k + 1 < n - 8) :
    ((if _ : (⟨k, by omega⟩ : Fin (n - 8)).val + 1 < n - 8
      then ((n - 9 - (⟨k, by omega⟩ : Fin (n - 8)).val : ℕ) : ℚ) else (n : ℚ) - 8) /
        ((n : ℚ) - 8)) =
      (((n - 9 - k : ℕ) : ℚ) / ((n : ℚ) - 8)) := by
  dsimp only
  split_ifs
  rfl

private lemma perp_coeff_last (n : ℕ) (hn : 9 ≤ n) :
    ((if _ : (⟨n - 9, by omega⟩ : Fin (n - 8)).val + 1 < n - 8
      then ((n - 9 - (⟨n - 9, by omega⟩ : Fin (n - 8)).val : ℕ) : ℚ) else (n : ℚ) - 8) /
        ((n : ℚ) - 8)) = 1 := by
  dsimp only
  split_ifs with h
  · omega
  · have hne : (n : ℚ) - 8 ≠ 0 := by
      have : (9 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    exact div_self hne

private lemma wTime_unique_perp_clean (n : ℕ) (hn1 : 9 ≤ n) (hn2 : n ≤ 14) :
    ∀ c : Fin (n - 8) → ℚ,
      (∀ j : Fin (n - 8), j.val + 1 < n - 8 →
        ∑ a : Fin (n - 8), c a * (gramPerpLor n a j : ℚ) = 0) →
      ∀ a : Fin (n - 8),
        c a = ((if _ : a.val + 1 < n - 8 then ((n - 9 - a.val : ℕ) : ℚ) else (n : ℚ) - 8) /
          ((n : ℚ) - 8)) * c ⟨n - 9, by omega⟩ := by
  intro c hc a
  rcases (by omega : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · fin_cases a
    dsimp only
    simp only [show ¬(0 + 1 < 9 - 8) by decide, ↓reduceDIte]
    norm_num
  · have hsum : ∀ f : Fin (10 - 8) → ℚ, ∑ i, f i = f 0 + f 1 := fun f => Fin.sum_univ_two f
    have h0 := hc 0 (by decide)
    have hg : gramPerpLor 10 0 0 = 2 ∧ gramPerpLor 10 1 0 = -1 := by decide
    rw [hsum, hg.1, hg.2] at h0
    norm_num at h0
    rw [show (⟨10 - 9, by omega⟩ : Fin (10 - 8)) = 1 from rfl]
    fin_cases a <;> dsimp only
    · rw [perp_coeff_lt 10 0 (by omega), show (⟨0, _⟩ : Fin (10 - 8)) = 0 from rfl]
      norm_num; linarith
    · simp only [show ¬(1 + 1 < 10 - 8) by decide, ↓reduceDIte]
      norm_num
  · have hsum : ∀ f : Fin (11 - 8) → ℚ, ∑ i, f i = f 0 + f 1 + f 2 := fun f => by
      simpa [add_assoc] using Fin.sum_univ_three f
    have h0 := hc 0 (by decide)
    have h1 := hc 1 (by decide)
    have hg : gramPerpLor 11 0 0 = 2 ∧ gramPerpLor 11 1 0 = -1 ∧ gramPerpLor 11 2 0 = -1 ∧
        gramPerpLor 11 0 1 = -1 ∧ gramPerpLor 11 1 1 = 2 ∧ gramPerpLor 11 2 1 = 0 := by decide
    rw [hsum, hg.1, hg.2.1, hg.2.2.1] at h0
    rw [hsum, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2] at h1
    norm_num at h0 h1
    rw [show (⟨11 - 9, by omega⟩ : Fin (11 - 8)) = 2 from rfl]
    fin_cases a <;> dsimp only
    · rw [perp_coeff_lt 11 0 (by omega), show (⟨0, _⟩ : Fin (11 - 8)) = 0 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 11 1 (by omega), show (⟨1, _⟩ : Fin (11 - 8)) = 1 from rfl]
      norm_num; linarith
    · simp only [show ¬(2 + 1 < 11 - 8) by decide, ↓reduceDIte]
      norm_num
  · have hsum : ∀ f : Fin (12 - 8) → ℚ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => by
      simpa [add_assoc] using Fin.sum_univ_four f
    have h0 := hc 0 (by decide)
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    have hg0 : gramPerpLor 12 0 0 = 2 ∧ gramPerpLor 12 1 0 = -1 ∧ gramPerpLor 12 2 0 = 0 ∧
        gramPerpLor 12 3 0 = -1 := by decide
    have hg1 : gramPerpLor 12 0 1 = -1 ∧ gramPerpLor 12 1 1 = 2 ∧ gramPerpLor 12 2 1 = -1 ∧
        gramPerpLor 12 3 1 = 0 := by decide
    have hg2 : gramPerpLor 12 0 2 = 0 ∧ gramPerpLor 12 1 2 = -1 ∧ gramPerpLor 12 2 2 = 2 ∧
        gramPerpLor 12 3 2 = 0 := by decide
    rw [hsum, hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2] at h0
    rw [hsum, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2] at h1
    rw [hsum, hg2.1, hg2.2.1, hg2.2.2.1, hg2.2.2.2] at h2
    norm_num at h0 h1 h2
    rw [show (⟨12 - 9, by omega⟩ : Fin (12 - 8)) = 3 from rfl]
    fin_cases a <;> dsimp only
    · rw [perp_coeff_lt 12 0 (by omega), show (⟨0, _⟩ : Fin (12 - 8)) = 0 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 12 1 (by omega), show (⟨1, _⟩ : Fin (12 - 8)) = 1 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 12 2 (by omega), show (⟨2, _⟩ : Fin (12 - 8)) = 2 from rfl]
      norm_num; linarith
    · simp only [show ¬(3 + 1 < 12 - 8) by decide, ↓reduceDIte]
      norm_num
  · have hsum : ∀ f : Fin (13 - 8) → ℚ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
      simpa [add_assoc] using Fin.sum_univ_five f
    have h0 := hc 0 (by decide)
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    have h3 := hc 3 (by decide)
    have hg0 : gramPerpLor 13 0 0 = 2 ∧ gramPerpLor 13 1 0 = -1 ∧ gramPerpLor 13 2 0 = 0 ∧
        gramPerpLor 13 3 0 = 0 ∧ gramPerpLor 13 4 0 = -1 := by decide
    have hg1 : gramPerpLor 13 0 1 = -1 ∧ gramPerpLor 13 1 1 = 2 ∧ gramPerpLor 13 2 1 = -1 ∧
        gramPerpLor 13 3 1 = 0 ∧ gramPerpLor 13 4 1 = 0 := by decide
    have hg2 : gramPerpLor 13 0 2 = 0 ∧ gramPerpLor 13 1 2 = -1 ∧ gramPerpLor 13 2 2 = 2 ∧
        gramPerpLor 13 3 2 = -1 ∧ gramPerpLor 13 4 2 = 0 := by decide
    have hg3 : gramPerpLor 13 0 3 = 0 ∧ gramPerpLor 13 1 3 = 0 ∧ gramPerpLor 13 2 3 = -1 ∧
        gramPerpLor 13 3 3 = 2 ∧ gramPerpLor 13 4 3 = 0 := by decide
    rw [hsum, hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2.1, hg0.2.2.2.2] at h0
    rw [hsum, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2.1, hg1.2.2.2.2] at h1
    rw [hsum, hg2.1, hg2.2.1, hg2.2.2.1, hg2.2.2.2.1, hg2.2.2.2.2] at h2
    rw [hsum, hg3.1, hg3.2.1, hg3.2.2.1, hg3.2.2.2.1, hg3.2.2.2.2] at h3
    norm_num at h0 h1 h2 h3
    rw [show (⟨13 - 9, by omega⟩ : Fin (13 - 8)) = 4 from rfl]
    fin_cases a <;> dsimp only
    · rw [perp_coeff_lt 13 0 (by omega), show (⟨0, _⟩ : Fin (13 - 8)) = 0 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 13 1 (by omega), show (⟨1, _⟩ : Fin (13 - 8)) = 1 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 13 2 (by omega), show (⟨2, _⟩ : Fin (13 - 8)) = 2 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 13 3 (by omega), show (⟨3, _⟩ : Fin (13 - 8)) = 3 from rfl]
      norm_num; linarith
    · simp only [show ¬(4 + 1 < 13 - 8) by decide, ↓reduceDIte]
      norm_num
  · have hsum : ∀ f : Fin (14 - 8) → ℚ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
      simpa [add_assoc] using Fin.sum_univ_six f
    have h0 := hc 0 (by decide)
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    have h3 := hc 3 (by decide)
    have h4 := hc 4 (by decide)
    have hg0 : gramPerpLor 14 0 0 = 2 ∧ gramPerpLor 14 1 0 = -1 ∧ gramPerpLor 14 2 0 = 0 ∧
        gramPerpLor 14 3 0 = 0 ∧ gramPerpLor 14 4 0 = 0 ∧ gramPerpLor 14 5 0 = -1 := by decide
    have hg1 : gramPerpLor 14 0 1 = -1 ∧ gramPerpLor 14 1 1 = 2 ∧ gramPerpLor 14 2 1 = -1 ∧
        gramPerpLor 14 3 1 = 0 ∧ gramPerpLor 14 4 1 = 0 ∧ gramPerpLor 14 5 1 = 0 := by decide
    have hg2 : gramPerpLor 14 0 2 = 0 ∧ gramPerpLor 14 1 2 = -1 ∧ gramPerpLor 14 2 2 = 2 ∧
        gramPerpLor 14 3 2 = -1 ∧ gramPerpLor 14 4 2 = 0 ∧ gramPerpLor 14 5 2 = 0 := by decide
    have hg3 : gramPerpLor 14 0 3 = 0 ∧ gramPerpLor 14 1 3 = 0 ∧ gramPerpLor 14 2 3 = -1 ∧
        gramPerpLor 14 3 3 = 2 ∧ gramPerpLor 14 4 3 = -1 ∧ gramPerpLor 14 5 3 = 0 := by decide
    have hg4 : gramPerpLor 14 0 4 = 0 ∧ gramPerpLor 14 1 4 = 0 ∧ gramPerpLor 14 2 4 = 0 ∧
        gramPerpLor 14 3 4 = -1 ∧ gramPerpLor 14 4 4 = 2 ∧ gramPerpLor 14 5 4 = 0 := by decide
    rw [hsum, hg0.1, hg0.2.1, hg0.2.2.1, hg0.2.2.2.1, hg0.2.2.2.2.1, hg0.2.2.2.2.2] at h0
    rw [hsum, hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2.1, hg1.2.2.2.2.1, hg1.2.2.2.2.2] at h1
    rw [hsum, hg2.1, hg2.2.1, hg2.2.2.1, hg2.2.2.2.1, hg2.2.2.2.2.1, hg2.2.2.2.2.2] at h2
    rw [hsum, hg3.1, hg3.2.1, hg3.2.2.1, hg3.2.2.2.1, hg3.2.2.2.2.1, hg3.2.2.2.2.2] at h3
    rw [hsum, hg4.1, hg4.2.1, hg4.2.2.1, hg4.2.2.2.1, hg4.2.2.2.2.1, hg4.2.2.2.2.2] at h4
    norm_num at h0 h1 h2 h3 h4
    rw [show (⟨14 - 9, by omega⟩ : Fin (14 - 8)) = 5 from rfl]
    fin_cases a <;> dsimp only
    · rw [perp_coeff_lt 14 0 (by omega), show (⟨0, _⟩ : Fin (14 - 8)) = 0 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 14 1 (by omega), show (⟨1, _⟩ : Fin (14 - 8)) = 1 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 14 2 (by omega), show (⟨2, _⟩ : Fin (14 - 8)) = 2 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 14 3 (by omega), show (⟨3, _⟩ : Fin (14 - 8)) = 3 from rfl]
      norm_num; linarith
    · rw [perp_coeff_lt 14 4 (by omega), show (⟨4, _⟩ : Fin (14 - 8)) = 4 from rfl]
      norm_num; linarith
    · simp only [show ¬(5 + 1 < 14 - 8) by decide, ↓reduceDIte]
      norm_num

/-! ### §1c Quaternionic `E_1` (`SU(2) -> SO(3)`), `SL(2, C)`, `Cl(1, 3)` vs `Cl(1, 4)`, & `D = 4` Uniqueness -/

/-- Pure imaginary quaternion basis vectors `i, j, k` spanning `Im(H) = R^3`. -/
def qI : Fin 4 → ℝ := ![0, 1, 0, 0]
def qJ : Fin 4 → ℝ := ![0, 0, 1, 0]
def qK : Fin 4 → ℝ := ![0, 0, 0, 1]

/-- `3 x 3` `SO(3)` rotation matrix induced by quaternion conjugation `v |-> q * v * conj(q)`. -/
def so3OfQuat (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3), 2 * (q 1 * q 3 + q 0 * q 2);
     2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 - q 0 * q 1);
     2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

/-- Standard `3D` spatial rotation by angle `theta` around the `z`-axis. -/
noncomputable def rotZ3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ, Real.cos θ, 0;
     0, 0, 1]

/-- Hermitian `2 x 2` Minkowski matrix `X = t I + x sigma_1 + y sigma_2 + z sigma_3`
with `det(X) = t^2 - x^2 - y^2 - z^2`. -/
noncomputable def hermMink (t x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(t + z : ℂ), (x : ℂ) - Complex.I * (y : ℂ);
     (x : ℂ) + Complex.I * (y : ℂ), (t - z : ℂ)]

/-- `4 x 4` chiral Weyl projectors `P_L = (1/2)(1 - gamma_5)` and `P_R = (1/2)(1 + gamma_5)`. -/
noncomputable def chiralProjL : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - SpinorAndDirac.gamma5_4)

noncomputable def chiralProjR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + SpinorAndDirac.gamma5_4)

/-- `Cl(1, 4)` (`D = 5`, `E_{13}`) gamma matrices extending `gamma_p` (`0..3`) by `gamma_4 = i gamma_5`. -/
noncomputable def gamma5D : Fin 5 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | ⟨0, _⟩ => SpinorAndDirac.gamma_p 0
  | ⟨1, _⟩ => SpinorAndDirac.gamma_p 1
  | ⟨2, _⟩ => SpinorAndDirac.gamma_p 2
  | ⟨3, _⟩ => SpinorAndDirac.gamma_p 3
  | ⟨4, _⟩ => Complex.I • SpinorAndDirac.gamma5_4

/-- `D = 5` Minkowski metric diagonal `diag(1, -1, -1, -1, -1)`. -/
def etaMink5 (μ : Fin 5) : ℂ := if μ = 0 then 1 else -1

/-- Ehrenfest central-force effective potential `V_eff(d, k, L, r) = -k / r^(d-2) + L^2 / (2 r^2)`
for spatial dimension `d >= 3`. -/
noncomputable def vEff (d : ℕ) (k L r : ℝ) : ℝ :=
  -k / r ^ (d - 2) + L ^ 2 / (2 * r ^ 2)

private lemma so3OfQuat_laws (p q : Fin 4 → ℝ) (v : Fin 3 → ℝ) :
    QuaternionicE1GravityAndHorizonWalk.qmulR q
        (QuaternionicE1GravityAndHorizonWalk.qmulR
          (QuaternionicE1GravityAndHorizonWalk.uQuatR v)
          (QuaternionicE1GravityAndHorizonWalk.qconjR q)) =
      QuaternionicE1GravityAndHorizonWalk.uQuatR (so3OfQuat q *ᵥ v) ∧
    so3OfQuat (QuaternionicE1GravityAndHorizonWalk.qmulR p q) = so3OfQuat p * so3OfQuat q ∧
    (so3OfQuat q)ᵀ * so3OfQuat q = (QuaternionicE1GravityAndHorizonWalk.qnormSqR q ^ 2) • 1 ∧
    (so3OfQuat q).det = QuaternionicE1GravityAndHorizonWalk.qnormSqR q ^ 3 ∧
    so3OfQuat (-q) = so3OfQuat q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [QuaternionicE1GravityAndHorizonWalk.qmulR,
        QuaternionicE1GravityAndHorizonWalk.uQuatR,
        QuaternionicE1GravityAndHorizonWalk.qconjR,
        so3OfQuat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [so3OfQuat, QuaternionicE1GravityAndHorizonWalk.qmulR, Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring
  · ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [so3OfQuat, QuaternionicE1GravityAndHorizonWalk.qnormSqR, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three] <;> ring
  · rw [Matrix.det_fin_three]
    simp [so3OfQuat, QuaternionicE1GravityAndHorizonWalk.qnormSqR]
    ring
  · ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [so3OfQuat]

private lemma so3OfQuat_biquatMat_conj (q : Fin 4 → ℝ) (v : Fin 3 → ℝ) :
    let U := QuaternionicE1GravityAndHorizonWalk.biquatMat (fun i => (q i : ℂ))
    U * QuaternionicE1GravityAndHorizonWalk.biquatMat
          (fun i => (QuaternionicE1GravityAndHorizonWalk.uQuatR v i : ℂ)) * Uᴴ =
      QuaternionicE1GravityAndHorizonWalk.biquatMat
        (fun i => (QuaternionicE1GravityAndHorizonWalk.uQuatR (so3OfQuat q *ᵥ v) i : ℂ)) := by
  intro U
  have hmul := QuaternionicE1GravityAndHorizonWalk.QuaternionicE1_ComplexTime_LorentzFlip_And_PGHorizon.1
  have hdag : Uᴴ = QuaternionicE1GravityAndHorizonWalk.biquatMat
      (QuaternionicE1GravityAndHorizonWalk.qconjC (fun i => (q i : ℂ))) := by
    have hq_entries : ∀ r : Fin 4 → ℂ,
        QuaternionicE1GravityAndHorizonWalk.biquatMat r =
          !![r 0 - Complex.I * r 3, -Complex.I * r 1 - r 2;
             -Complex.I * r 1 + r 2, r 0 + Complex.I * r 3] := by
      intro r
      have hp := BellAndSpeedLimit.CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.1.2.2.2
      unfold QuaternionicE1GravityAndHorizonWalk.biquatMat
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hp.1, hp.2.1, hp.2.2]
      rcases fin2_cases i with rfl | rfl
      · rcases fin2_cases j with rfl | rfl
        · simp; ring
        · simp; linear_combination r 2 * Complex.I_sq
      · rcases fin2_cases j with rfl | rfl
        · simp; linear_combination -(r 2) * Complex.I_sq
        · simp
    dsimp only [U]
    rw [hq_entries, hq_entries]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [Matrix.conjTranspose_apply, QuaternionicE1GravityAndHorizonWalk.qconjC]
    all_goals ring
  have hcast_mul : ∀ a b : Fin 4 → ℝ,
      QuaternionicE1GravityAndHorizonWalk.qmulC (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) =
        fun i => (QuaternionicE1GravityAndHorizonWalk.qmulR a b i : ℂ) := by
    intro a b; ext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [QuaternionicE1GravityAndHorizonWalk.qmulC, QuaternionicE1GravityAndHorizonWalk.qmulR]
  have hcast_conj : ∀ a : Fin 4 → ℝ,
      QuaternionicE1GravityAndHorizonWalk.qconjC (fun i => (a i : ℂ)) =
        fun i => (QuaternionicE1GravityAndHorizonWalk.qconjR a i : ℂ) := by
    intro a; ext i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [QuaternionicE1GravityAndHorizonWalk.qconjC, QuaternionicE1GravityAndHorizonWalk.qconjR]
  rw [hdag, hcast_conj, Matrix.mul_assoc, ← hmul, hcast_mul, ← hmul, hcast_mul,
    (so3OfQuat_laws q q v).1]

private lemma so3OfQuat_eq_one_iff (q : Fin 4 → ℝ)
    (hq : QuaternionicE1GravityAndHorizonWalk.qnormSqR q = 1) :
    so3OfQuat q = 1 ↔ q = ![1, 0, 0, 0] ∨ q = ![-1, 0, 0, 0] := by
  constructor
  · intro h1
    have h00 := congrFun (congrFun h1 0) 0
    have h11 := congrFun (congrFun h1 1) 1
    have h22 := congrFun (congrFun h1 2) 2
    simp only [so3OfQuat, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h00 h11 h22
    unfold QuaternionicE1GravityAndHorizonWalk.qnormSqR at hq
    have hq0sq : q 0 ^ 2 = 1 := by linarith
    have hq123 : q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 0 := by linarith
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq3 : q 3 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    rcases sq_eq_one_iff.mp hq0sq with h0p | h0m
    · left; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0p, hq1, hq2, hq3]
    · right; ext i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [h0m, hq1, hq2, hq3]
  · rintro (rfl | rfl) <;>
    · ext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        simp [so3OfQuat]

private lemma hermMink_sl2c (t x y z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det = 1) :
    (hermMink t x y z)ᴴ = hermMink t x y z ∧
    (hermMink t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) ∧
    (M * hermMink t x y z * Mᴴ)ᴴ = M * hermMink t x y z * Mᴴ ∧
    (M * hermMink t x y z * Mᴴ).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  have hH : (hermMink t x y z)ᴴ = hermMink t x y z := by
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [hermMink, Matrix.conjTranspose_apply]
    all_goals ring
  have hDetX : (hermMink t x y z).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
    rw [hermMink, Matrix.det_fin_two_of]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (y : ℂ) ^ 2 * hI2
  have hH' : (M * hermMink t x y z * Mᴴ)ᴴ = M * hermMink t x y z * Mᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH, Matrix.mul_assoc]
  have hDetDag : (Mᴴ).det = star M.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.conjTranspose_apply, star_sub, star_mul']
    ring
  have hDet' : (M * hermMink t x y z * Mᴴ).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_mul, hDetDag, hdet, star_one, one_mul, mul_one, hDetX]
  exact ⟨hH, hDetX, hH', hDet'⟩

private lemma cl13_vs_cl14_weyl_obstruction :
    (SpinorAndDirac.gamma5_4 * SpinorAndDirac.gamma5_4 = 1 ∧
      (∀ μ : Fin 4, SpinorAndDirac.gamma5_4 * SpinorAndDirac.gamma_p μ +
          SpinorAndDirac.gamma_p μ * SpinorAndDirac.gamma5_4 = 0) ∧
      chiralProjL * chiralProjL = chiralProjL ∧
      chiralProjR * chiralProjR = chiralProjR ∧
      chiralProjL * chiralProjR = 0 ∧
      chiralProjL + chiralProjR = 1 ∧
      Matrix.trace chiralProjL = 2 ∧
      Matrix.trace chiralProjR = 2 ∧
      (∀ a : Fin 3,
        chiralProjL * SpinorAndDirac.J_su2 a = SpinorAndDirac.J_su2 a * chiralProjL ∧
        chiralProjL * SpinorAndDirac.K_boost a = SpinorAndDirac.K_boost a * chiralProjL)) ∧
    ((∀ μ ν : Fin 5, gamma5D μ * gamma5D ν + gamma5D ν * gamma5D μ =
        (if μ = ν then 2 * etaMink5 μ else 0) • 1) ∧
      gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4 = 1 ∧
      (∀ μ : Fin 5, (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4) * gamma5D μ =
        gamma5D μ * (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4)) ∧
      (∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (∀ μ : Fin 5, X * gamma5D μ + gamma5D μ * X = 0) → X = 0)) := by
  obtain ⟨hCl4, _, hg5_prod, hg5_anti, hg5_lor⟩ :=
    SpinorAndDirac.E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.2.2.2.2.2.2.1
  have hW := BellAndSpeedLimit.W_chiral_unitary_and_pauli
  have hg5_sq : SpinorAndDirac.gamma5_4 * SpinorAndDirac.gamma5_4 = 1 := by
    have hdiag2 : (BellAndSpeedLimit.giC3 (BellAndSpeedLimit.matSZZ_3 ⊗ₖ BellAndSpeedLimit.matI2_3) 0) *
        (BellAndSpeedLimit.giC3 (BellAndSpeedLimit.matSZZ_3 ⊗ₖ BellAndSpeedLimit.matI2_3) 0) = 1 := by
      rw [BellAndSpeedLimit.giC3_mul, ← BellAndSpeedLimit.giC3_one]
      exact BellAndSpeedLimit.giC3_eq_of_bool
        (Br := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ)) (Bi := 0)
        (by decide) (by decide)
    have hconj := hW.2.2.1
    have hg5_eq : BellAndSpeedLimit.W_chiral *
        BellAndSpeedLimit.giC3 (BellAndSpeedLimit.matSZZ_3 ⊗ₖ BellAndSpeedLimit.matI2_3) 0 *
        BellAndSpeedLimit.W_chiralᴴ = SpinorAndDirac.gamma5_4 := by
      rw [← hconj]
      calc BellAndSpeedLimit.W_chiral *
              (BellAndSpeedLimit.W_chiralᴴ * SpinorAndDirac.gamma5_4 * BellAndSpeedLimit.W_chiral) *
              BellAndSpeedLimit.W_chiralᴴ
          = (BellAndSpeedLimit.W_chiral * BellAndSpeedLimit.W_chiralᴴ) *
              SpinorAndDirac.gamma5_4 *
              (BellAndSpeedLimit.W_chiral * BellAndSpeedLimit.W_chiralᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = SpinorAndDirac.gamma5_4 := by rw [hW.2.1, Matrix.one_mul, Matrix.mul_one]
    rw [← hg5_eq]
    calc (BellAndSpeedLimit.W_chiral *
            BellAndSpeedLimit.giC3 (BellAndSpeedLimit.matSZZ_3 ⊗ₖ BellAndSpeedLimit.matI2_3) 0 *
            BellAndSpeedLimit.W_chiralᴴ) *
          (BellAndSpeedLimit.W_chiral *
            BellAndSpeedLimit.giC3 (BellAndSpeedLimit.matSZZ_3 ⊗ₖ BellAndSpeedLimit.matI2_3) 0 *
            BellAndSpeedLimit.W_chiralᴴ)
        = BellAndSpeedLimit.W_chiral *
            (BellAndSpeedLimit.giC3 (BellAndSpeedLimit.matSZZ_3 ⊗ₖ BellAndSpeedLimit.matI2_3) 0 *
              ((BellAndSpeedLimit.W_chiralᴴ * BellAndSpeedLimit.W_chiral) *
                BellAndSpeedLimit.giC3 (BellAndSpeedLimit.matSZZ_3 ⊗ₖ BellAndSpeedLimit.matI2_3) 0)) *
            BellAndSpeedLimit.W_chiralᴴ := by simp only [Matrix.mul_assoc]
      _ = BellAndSpeedLimit.W_chiral * 1 * BellAndSpeedLimit.W_chiralᴴ := by
            rw [hW.1, Matrix.one_mul, hdiag2]
      _ = 1 := by rw [Matrix.mul_one, hW.2.1]
  have hPL2 : chiralProjL * chiralProjL = chiralProjL := by
    unfold chiralProjL
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hg5_sq]
    ext i j; simp; ring
  have hPR2 : chiralProjR * chiralProjR = chiralProjR := by
    unfold chiralProjR
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hg5_sq]
    ext i j; simp; ring
  have hPLR : chiralProjL * chiralProjR = 0 := by
    unfold chiralProjL chiralProjR
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hg5_sq]
    ext i j; simp; ring
  have hsum : chiralProjL + chiralProjR = 1 := by
    unfold chiralProjL chiralProjR
    ext i j; simp; ring
  have htr5 : Matrix.trace SpinorAndDirac.gamma5_4 = 0 := by
    have h0 : ∀ i : Fin 2, SpinorAndDirac.matSXZ i i = 0 := by decide
    rw [SpinorAndDirac.gamma5_4]
    simp [Matrix.trace, Core.giC, h0]
  have htr1 : Matrix.trace (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 4 := by
    simp [Matrix.trace]
  have htrL : Matrix.trace chiralProjL = 2 := by
    unfold chiralProjL
    rw [Matrix.trace_smul, Matrix.trace_sub, htr1, htr5, smul_eq_mul]
    norm_num
  have htrR : Matrix.trace chiralProjR = 2 := by
    unfold chiralProjR
    rw [Matrix.trace_smul, Matrix.trace_add, htr1, htr5, smul_eq_mul]
    norm_num
  have hcomm' : ∀ a : Fin 3,
      chiralProjL * SpinorAndDirac.J_su2 a = SpinorAndDirac.J_su2 a * chiralProjL ∧
      chiralProjL * SpinorAndDirac.K_boost a = SpinorAndDirac.K_boost a * chiralProjL := by
    intro a
    obtain ⟨hJ, hK⟩ := hg5_lor a
    refine ⟨?_, ?_⟩
    · unfold chiralProjL
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hJ]
    · unfold chiralProjL
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hK]
  have hg4_eq' : ∀ (μ : Fin 5) (hμ : μ.val < 4), gamma5D μ = SpinorAndDirac.gamma_p ⟨μ.val, hμ⟩ := by
    intro μ hμ; fin_cases μ <;> dsimp only at hμ ⊢ <;> first | omega | rfl
  have hCl5 : ∀ μ ν : Fin 5, gamma5D μ * gamma5D ν + gamma5D ν * gamma5D μ =
      (if μ = ν then 2 * etaMink5 μ else 0) • 1 := by
    intro μ ν
    by_cases hμ4 : μ.val < 4 <;> by_cases hν4 : ν.val < 4
    · have h1 := hCl4 ⟨μ.val, hμ4⟩ ⟨ν.val, hν4⟩
      have heta : SpinorAndDirac.etaMink ⟨μ.val, hμ4⟩ = etaMink5 μ := by
        fin_cases μ <;> dsimp only at hμ4 ⊢ <;> first | omega | rfl
      rw [hg4_eq' μ hμ4, hg4_eq' ν hν4, h1]
      congr 1
      by_cases h : μ = ν
      · subst h; simp [heta]
      · have hne4 : (⟨μ.val, hμ4⟩ : Fin 4) ≠ ⟨ν.val, hν4⟩ :=
          fun h4 => h (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h4))
        simp [h, hne4]
    · have hν : ν = 4 := Fin.ext (by omega)
      subst hν
      have hne : μ ≠ 4 := Fin.ne_of_val_ne (by omega)
      rw [hg4_eq' μ hμ4, show gamma5D 4 = Complex.I • SpinorAndDirac.gamma5_4 from rfl,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        add_comm (SpinorAndDirac.gamma_p _ * _), hg5_anti _, smul_zero]
      simp [hne]
    · have hμ : μ = 4 := Fin.ext (by omega)
      subst hμ
      have hne : (4 : Fin 5) ≠ ν := Fin.ne_of_val_ne (by omega)
      rw [hg4_eq' ν hν4, show gamma5D 4 = Complex.I • SpinorAndDirac.gamma5_4 from rfl,
        Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hg5_anti _, smul_zero]
      simp [hne]
    · have hμ : μ = 4 := Fin.ext (by omega)
      have hν : ν = 4 := Fin.ext (by omega)
      subst hμ hν
      have h4ne0 : (4 : Fin 5) ≠ 0 := by decide
      rw [show gamma5D 4 = Complex.I • SpinorAndDirac.gamma5_4 from rfl,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hg5_sq, neg_one_smul]
      ext i j; simp [etaMink5, h4ne0]; ring
  have hprod03 : gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 =
      (-Complex.I) • SpinorAndDirac.gamma5_4 := by
    have h03 : Complex.I • (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3) =
        SpinorAndDirac.gamma5_4 := hg5_prod
    have hmul := congrArg ((-Complex.I) • ·) h03
    rw [smul_smul, show (-Complex.I) * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
      one_smul] at hmul
    exact hmul
  have hvol5 : gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4 = 1 := by
    rw [hprod03]
    change ((-Complex.I) • SpinorAndDirac.gamma5_4) * (Complex.I • SpinorAndDirac.gamma5_4) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (-Complex.I) * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
      one_smul, hg5_sq]
  have hvol_comm : ∀ μ : Fin 5,
      (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4) * gamma5D μ =
        gamma5D μ * (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4) := by
    intro μ; rw [hvol5, Matrix.one_mul, Matrix.mul_one]
  have hno_anti : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ μ : Fin 5, X * gamma5D μ + gamma5D μ * X = 0) → X = 0 := by
    intro X hX
    have hanti : ∀ μ : Fin 5, X * gamma5D μ = -(gamma5D μ * X) := fun μ =>
      eq_neg_of_add_eq_zero_left (hX μ)
    have hprod_comm : X * (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3) =
        (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3) * X := by
      calc X * (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3)
          = (X * gamma5D 0) * gamma5D 1 * gamma5D 2 * gamma5D 3 := by simp only [Matrix.mul_assoc]
        _ = -(gamma5D 0 * (X * gamma5D 1) * gamma5D 2 * gamma5D 3) := by
            rw [hanti 0]
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = gamma5D 0 * gamma5D 1 * (X * gamma5D 2) * gamma5D 3 := by
            rw [hanti 1]
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = -(gamma5D 0 * gamma5D 1 * gamma5D 2 * (X * gamma5D 3)) := by
            rw [hanti 2]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3) * X := by
            rw [hanti 3]
            simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hcomm4 : X * gamma5D 4 = gamma5D 4 * X := by
      have h4_eq : gamma5D 4 = -(gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3) := by
        rw [hprod03]
        change Complex.I • SpinorAndDirac.gamma5_4 = -((-Complex.I) • SpinorAndDirac.gamma5_4)
        rw [neg_smul, neg_neg]
      rw [h4_eq, Matrix.mul_neg, Matrix.neg_mul, hprod_comm]
    have hzero4 : X * gamma5D 4 = 0 := by
      have h4 := hX 4
      rw [← hcomm4] at h4
      have h2 : (2 : ℂ) • (X * gamma5D 4) = 0 := by
        rw [two_smul]; exact h4
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hsq4 : gamma5D 4 * gamma5D 4 = -1 := by
      change (Complex.I • SpinorAndDirac.gamma5_4) * (Complex.I • SpinorAndDirac.gamma5_4) = -1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hg5_sq, neg_one_smul]
    have hfin := congrArg (· * gamma5D 4) hzero4
    rw [Matrix.mul_assoc, hsq4, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at hfin
    exact hfin
  exact ⟨⟨hg5_sq, hg5_anti, hPL2, hPR2, hPLR, hsum, htrL, htrR, hcomm'⟩,
    ⟨hCl5, hvol5, hvol_comm, hno_anti⟩⟩

private lemma vEff_d3_stable (k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    let r0 := L ^ 2 / k
    0 < r0 ∧
    HasDerivAt (vEff 3 k L) 0 r0 ∧
    HasDerivAt (fun r : ℝ => k / r ^ 2 - L ^ 2 / r ^ 3) (k ^ 4 / L ^ 6) r0 ∧
    0 < k ^ 4 / L ^ 6 ∧
    (∀ r : ℝ, 0 < r → vEff 3 k L r0 ≤ vEff 3 k L r) := by
  intro r0
  have hr0_pos : 0 < r0 := div_pos (sq_pos_of_pos hL) hk
  have hv_eq : vEff 3 k L = fun r : ℝ => -k / r + L ^ 2 / (2 * r ^ 2) := by
    ext r; simp [vEff]
  have hder1 : HasDerivAt (vEff 3 k L) (k / r0 ^ 2 - L ^ 2 / r0 ^ 3) r0 := by
    rw [hv_eq]
    have hid := hasDerivAt_id r0
    have h1 := (hasDerivAt_const r0 (-k)).fun_div hid hr0_pos.ne'
    have h2 := (hasDerivAt_const r0 (L ^ 2)).fun_div ((hid.fun_pow 2).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr0_pos.ne'))
    refine (h1.fun_add h2).congr_deriv ?_
    simp only [id]
    field_simp [hr0_pos.ne']
    ring
  have hval0 : k / r0 ^ 2 - L ^ 2 / r0 ^ 3 = 0 := by
    dsimp only [r0]
    field_simp [hk.ne', hL.ne']
    ring
  rw [hval0] at hder1
  have hder2 : HasDerivAt (fun r : ℝ => k / r ^ 2 - L ^ 2 / r ^ 3) (k ^ 4 / L ^ 6) r0 := by
    have hid := hasDerivAt_id r0
    have h1 := (hasDerivAt_const r0 k).fun_div (hid.fun_pow 2) (pow_ne_zero 2 hr0_pos.ne')
    have h2 := (hasDerivAt_const r0 (L ^ 2)).fun_div (hid.fun_pow 3) (pow_ne_zero 3 hr0_pos.ne')
    refine (h1.fun_sub h2).congr_deriv ?_
    dsimp only [r0, id]
    norm_num
    field_simp [hk.ne', hL.ne']
    ring
  have hmin : ∀ r : ℝ, 0 < r → vEff 3 k L r0 ≤ vEff 3 k L r := by
    intro r hr
    have hdiff : vEff 3 k L r - vEff 3 k L r0 = (k * r - L ^ 2) ^ 2 / (2 * r ^ 2 * L ^ 2) := by
      rw [hv_eq]
      dsimp only [r0]
      field_simp [hr.ne', hk.ne', hL.ne']
      ring
    have hnn : 0 ≤ (k * r - L ^ 2) ^ 2 / (2 * r ^ 2 * L ^ 2) := by positivity
    linarith
  exact ⟨hr0_pos, hder1, hder2, by positivity, hmin⟩

private lemma vEff_d4_and_d5 (k L : ℝ) (hk : 0 < k) :
    (L ^ 2 ≠ 2 * k → ∀ r : ℝ, 0 < r →
      HasDerivAt (vEff 4 k L) ((2 * k - L ^ 2) / r ^ 3) r ∧
      (2 * k - L ^ 2) / r ^ 3 ≠ 0) ∧
    (∀ d : ℕ, 5 ≤ d → Tendsto (vEff d k L) (𝓝[>] 0) atBot) := by
  refine ⟨?_, ?_⟩
  · intro hne r hr
    have hv4 : vEff 4 k L = fun s : ℝ => (L ^ 2 / 2 - k) / s ^ 2 := by
      ext s
      simp only [vEff, show (4 : ℕ) - 2 = 2 by decide]
      ring
    have hder : HasDerivAt (vEff 4 k L) ((2 * k - L ^ 2) / r ^ 3) r := by
      rw [hv4]
      have hid := hasDerivAt_id r
      refine ((hasDerivAt_const r (L ^ 2 / 2 - k)).fun_div (hid.fun_pow 2)
        (pow_ne_zero 2 hr.ne')).congr_deriv ?_
      simp only [id]
      field_simp [hr.ne']
      ring
    have hnz : (2 * k - L ^ 2) / r ^ 3 ≠ 0 := by
      apply div_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (pow_ne_zero 3 hr.ne')
    exact ⟨hder, hnz⟩
  · intro d hd
    rw [Filter.tendsto_atBot]
    intro B
    set M : ℝ := max (-B) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right (-B) 1)
    have hBM : -M ≤ B := by dsimp only [M]; exact neg_le.mp (le_max_left (-B) 1)
    have hk_pos : 0 < k := hk
    set r_cap1 : ℝ := k / (L ^ 2 + 1)
    set r_cap2 : ℝ := (k / 2) / M
    set δ : ℝ := min 1 (min r_cap1 r_cap2)
    have hδ_pos : 0 < δ := by
      dsimp only [δ, r_cap1, r_cap2]
      exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr0, hrδ⟩
    have hr1 : r < 1 := lt_of_lt_of_le hrδ (min_le_left _ _)
    have hr_c1 : r < r_cap1 := lt_of_lt_of_le hrδ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr_c2 : r < r_cap2 := lt_of_lt_of_le hrδ (le_trans (min_le_right _ _) (min_le_right _ _))
    have hd4_pos : 1 ≤ d - 4 := by omega
    have hr_d4 : r ^ (d - 4) ≤ r := by
      have h1 : r ^ (d - 4 - 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
      calc r ^ (d - 4) = r ^ (d - 4 - 1 + 1) := by congr 1; omega
        _ = r ^ (d - 4 - 1) * r := by rw [pow_succ]
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right h1 hr0.le
        _ = r := one_mul r
    have hL2_bound : L ^ 2 * r ^ (d - 4) / 2 ≤ k / 2 := by
      have hL2_le : L ^ 2 * r ^ (d - 4) ≤ (L ^ 2 + 1) * r := by
        calc L ^ 2 * r ^ (d - 4) ≤ L ^ 2 * r := mul_le_mul_of_nonneg_left hr_d4 (sq_nonneg L)
          _ ≤ (L ^ 2 + 1) * r := by nlinarith [sq_nonneg L, hr0]
      have hL1_pos : 0 < L ^ 2 + 1 := by positivity
      have hr_mul : (L ^ 2 + 1) * r < k := by
        have h := mul_lt_mul_of_pos_left hr_c1 hL1_pos
        dsimp only [r_cap1] at h
        rw [mul_div_cancel₀ k hL1_pos.ne'] at h
        exact h
      linarith
    have hr_d2_eq : r ^ (d - 2) = r ^ (d - 4) * r ^ 2 := by
      rw [← pow_add]
      congr 1; omega
    have hr_d2_pos : 0 < r ^ (d - 2) := pow_pos hr0 (d - 2)
    have hr_d2_le : r ^ (d - 2) ≤ r := by
      have h1 : r ^ (d - 3) ≤ 1 := pow_le_one₀ hr0.le hr1.le
      calc r ^ (d - 2) = r ^ (d - 3 + 1) := by congr 1; omega
        _ = r ^ (d - 3) * r := by rw [pow_succ]
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right h1 hr0.le
        _ = r := one_mul r
    have hv_eq : vEff d k L r = (L ^ 2 * r ^ (d - 4) / 2 - k) / r ^ (d - 2) := by
      unfold vEff
      rw [hr_d2_eq]
      field_simp [hr0.ne', (pow_ne_zero (d - 4) hr0.ne')]
      ring
    have hnum_le : L ^ 2 * r ^ (d - 4) / 2 - k ≤ -(k / 2) := by linarith
    have hv_le1 : vEff d k L r ≤ -(k / 2) / r ^ (d - 2) := by
      rw [hv_eq]
      exact div_le_div_of_nonneg_right hnum_le hr_d2_pos.le
    have hk2M : (k / 2) / r > M := by
      rw [gt_iff_lt, lt_div_iff₀ hr0]
      have h := mul_lt_mul_of_pos_left hr_c2 hM_pos
      dsimp only [r_cap2] at h
      rw [mul_div_cancel₀ (k / 2) hM_pos.ne'] at h
      exact h
    have hv_le2 : -(k / 2) / r ^ (d - 2) ≤ -(k / 2) / r := by
      have hpos : (k / 2) / r ≤ (k / 2) / r ^ (d - 2) :=
        div_le_div_of_nonneg_left (by positivity) hr_d2_pos hr_d2_le
      rw [neg_div, neg_div]
      exact neg_le_neg hpos
    have hM_lt : -(k / 2) / r < -M := by
      rw [neg_div]
      exact neg_lt_neg hk2M
    linarith

/-! ### §1d `E_{10}` Level-`0` `S_{10}` Permutation Symmetry -/

/-- Exact `10 x 10` permutation matrix `permMat10 R sigma` (`sigma : Perm (Fin 10)`). -/
def permMat10 (R : Type*) [Zero R] [One R] (σ : Equiv.Perm (Fin 10)) : Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun i j => if j = σ i then 1 else 0

private lemma dewittG10_s10_symmetric (σ : Equiv.Perm (Fin 10)) :
    (permMat10 ℚ σ)ᵀ * E10KasnerBilliard.dewittG 10 * (permMat10 ℚ σ) =
      E10KasnerBilliard.dewittG 10 ∧
    (σ.permMatrix ℚ)ᵀ * E10KasnerBilliard.dewittG 10 * (σ.permMatrix ℚ) =
      E10KasnerBilliard.dewittG 10 ∧
    (∀ p : Fin 10 → ℝ,
      E10KasnerBilliard.dewittForm10 (p ∘ σ) = E10KasnerBilliard.dewittForm10 p ∧
      (E10KasnerBilliard.IsKasner10 (p ∘ σ) ↔ E10KasnerBilliard.IsKasner10 p)) := by
  have hsub : ∀ τ : Equiv.Perm (Fin 10),
      (E10KasnerBilliard.dewittG 10).submatrix τ τ = E10KasnerBilliard.dewittG 10 := by
    intro τ
    ext i j
    simp [E10KasnerBilliard.dewittG, τ.injective.eq_iff]
  have hp1 : (permMat10 ℚ σ)ᵀ * E10KasnerBilliard.dewittG 10 * (permMat10 ℚ σ) =
      E10KasnerBilliard.dewittG 10 := by
    ext i j
    have hleft : ∀ b : Fin 10,
        ((permMat10 ℚ σ)ᵀ * E10KasnerBilliard.dewittG 10) i b =
          E10KasnerBilliard.dewittG 10 (σ.symm i) b := by
      intro b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat10, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp
      · intro a _ ha
        have hne : i ≠ σ a := fun h => ha (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    change (∑ b : Fin 10, ((permMat10 ℚ σ)ᵀ * E10KasnerBilliard.dewittG 10) i b *
      permMat10 ℚ σ b j) = E10KasnerBilliard.dewittG 10 i j
    simp_rw [hleft]
    simp only [permMat10, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp [E10KasnerBilliard.dewittG, σ.symm.injective.eq_iff]
    · intro b _ hb
      have hne : j ≠ σ b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  have hp2 : (σ.permMatrix ℚ)ᵀ * E10KasnerBilliard.dewittG 10 * (σ.permMatrix ℚ) =
      E10KasnerBilliard.dewittG 10 := by
    let τ : Equiv.Perm (Fin 10) := σ.symm
    rw [Matrix.transpose_permMatrix]
    change τ.toPEquiv.toMatrix * E10KasnerBilliard.dewittG 10 * τ.symm.toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix,
      Equiv.symm_symm]
    exact hsub τ
  have hkas : ∀ p : Fin 10 → ℝ,
      E10KasnerBilliard.dewittForm10 (p ∘ σ) = E10KasnerBilliard.dewittForm10 p ∧
      (E10KasnerBilliard.IsKasner10 (p ∘ σ) ↔ E10KasnerBilliard.IsKasner10 p) := by
    intro p
    have hs1 : ∑ i : Fin 10, (p ∘ σ) i = ∑ i : Fin 10, p i := Equiv.sum_comp σ p
    have hs2 : ∑ i : Fin 10, ((p ∘ σ) i) ^ 2 = ∑ i : Fin 10, p i ^ 2 :=
      Equiv.sum_comp σ (fun i => p i ^ 2)
    refine ⟨?_, ?_⟩
    · simp only [E10KasnerBilliard.dewittForm10, hs1, hs2]
    · simp only [E10KasnerBilliard.IsKasner10, E10KasnerBilliard.IsKasner, hs1, hs2]
  exact ⟨hp1, hp2, hkas⟩

private lemma nrmE9_delta9_eq_zero : E10126AndE11E12GravityLine.nrmE 9 (delta9_n 9) = 0 := by
  decide +kernel

private lemma a3Roots12_len_12 : E10126AndE11E12GravityLine.a3Roots12.length = 12 := by
  decide +kernel

private lemma sig8_bool :
    (Finset.univ.filter fun i : Fin 8 => 0 < E10126AndE11E12GravityLine.dInt 8 i).card = 8 ∧
    (Finset.univ.filter fun i : Fin 8 => E10126AndE11E12GravityLine.dInt 8 i < 0).card = 0 ∧
    (Finset.univ.filter fun i : Fin 8 => E10126AndE11E12GravityLine.dInt 8 i = 0).card = 0 := by
  decide +kernel

private lemma sig9_bool :
    (Finset.univ.filter fun i : Fin 9 => 0 < E10126AndE11E12GravityLine.dInt 9 i).card = 8 ∧
    (Finset.univ.filter fun i : Fin 9 => E10126AndE11E12GravityLine.dInt 9 i < 0).card = 0 ∧
    (Finset.univ.filter fun i : Fin 9 => E10126AndE11E12GravityLine.dInt 9 i = 0).card = 1 := by
  decide +kernel

private lemma sig10_bool :
    (Finset.univ.filter fun i : Fin 10 => 0 < E10126AndE11E12GravityLine.dInt 10 i).card = 9 ∧
    (Finset.univ.filter fun i : Fin 10 => E10126AndE11E12GravityLine.dInt 10 i < 0).card = 1 ∧
    (Finset.univ.filter fun i : Fin 10 => E10126AndE11E12GravityLine.dInt 10 i = 0).card = 0 := by
  decide +kernel

private lemma sig11_bool :
    (Finset.univ.filter fun i : Fin 11 => 0 < E10126AndE11E12GravityLine.dInt 11 i).card = 10 ∧
    (Finset.univ.filter fun i : Fin 11 => E10126AndE11E12GravityLine.dInt 11 i < 0).card = 1 ∧
    (Finset.univ.filter fun i : Fin 11 => E10126AndE11E12GravityLine.dInt 11 i = 0).card = 0 := by
  decide +kernel

private lemma sig12_bool :
    (Finset.univ.filter fun i : Fin 12 => 0 < E10126AndE11E12GravityLine.dInt 12 i).card = 11 ∧
    (Finset.univ.filter fun i : Fin 12 => E10126AndE11E12GravityLine.dInt 12 i < 0).card = 1 ∧
    (Finset.univ.filter fun i : Fin 12 => E10126AndE11E12GravityLine.dInt 12 i = 0).card = 0 := by
  decide +kernel

private lemma sig13_bool :
    (Finset.univ.filter fun i : Fin 13 => 0 < E10126AndE11E12GravityLine.dInt 13 i).card = 12 ∧
    (Finset.univ.filter fun i : Fin 13 => E10126AndE11E12GravityLine.dInt 13 i < 0).card = 1 ∧
    (Finset.univ.filter fun i : Fin 13 => E10126AndE11E12GravityLine.dInt 13 i = 0).card = 0 := by
  decide +kernel

private lemma sig14_bool :
    (Finset.univ.filter fun i : Fin 14 => 0 < E10126AndE11E12GravityLine.dInt 14 i).card = 13 ∧
    (Finset.univ.filter fun i : Fin 14 => E10126AndE11E12GravityLine.dInt 14 i < 0).card = 1 ∧
    (Finset.univ.filter fun i : Fin 14 => E10126AndE11E12GravityLine.dInt 14 i = 0).card = 0 := by
  decide +kernel

/-- **Headline Section 1 Theorem (`Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry`, `CRY-130`, `shape, not a result`):**
1. **`E_8..E_{14}` Determinants & Exact Sylvester Signatures:** `det(cartanE_gen n) = 9 - n`
   (`1, 0, -1, -2, -3, -4, -5`), rational triangular congruence `(bCongRat n)^T C_n bCongRat n = diag(dRat n)`
   with `(8, 0, 0)` for `E_8`, `(8, 0, 1)` for `E_9`, and Lorentzian `(n - 1, 1, 0)` for ALL `n = 10..14`.
2. **`E_8^perp` Commutant Tower & `E_{12} = E_8 perp (A_3 + 1 time)`:** Primitive `Z^n` bases
   orthogonal to `E_8`, spatial `A_{n-9}` blocks (`A_1..A_5`), exact determinants `9 - n` and
   Lorentzian `(n - 9, 1, 0)` signatures, unique primitive `wTime n` orthogonal to `E_8 x A_{n-9}`
   with squared norm `-(n - 9)(n - 8)` (`0, -2, -6, -12, -20, -30`), and `E_{12}` matching `A_3` (`12` `FCC` roots).
3. **`D = 4` (`d = 3`) Algebraic & Dynamical Uniqueness:** Quaternionic `E_1` (`Im(H) = R^3`,
   `SU(2) -> SO(3)` homomorphism with kernel `{+-1}`, `SL(2, C)` preserving `t^2 - x^2 - y^2 - z^2 = det(hermMink)`),
   `Cl(1, 3)` chiral Weyl splitting `C^4 = C^2_L (+) C^2_R` vs `Cl(1, 4)` (`D = 5`) non-existence
   of any nontrivial chiral grading, graviton TT count `D(D-3)/2 = 2 <-> D = 4`, GR trace-reversal
   ratio `rSplit D = 2 <-> D = 4`, arithmetic Ehrenfest (`d < 4`) + external Huygens (`3 <= d` odd) pin `d = 3`,
   and `V_eff` circular orbit stability (`d = 3`) vs `V'_eff != 0` for `L^2 != 2k` (`d = 4`) vs `r -> 0+` collapse (`d >= 5`).
4. **Honest `E_{10}` Level-`0` `S_{10}` Symmetry:** `dewittG 10`, `GDeWitt`, and `IsKasner10` are
   invariant under ALL `10!` coordinate permutations (`S_{10}`), preserving subset cardinalities under `σ`. -/
theorem Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry :
    ((∀ n : ℕ, cartanE_gen n = CartanMatrix.E n) ∧
      ((cartanE_gen 8).det = 1 ∧
        (E10126AndE11E12GravityLine.bCongRat 8).det ≠ 0 ∧
        (E10126AndE11E12GravityLine.bCongRat 8)ᵀ * (cartanE_gen 8).map Int.cast *
          E10126AndE11E12GravityLine.bCongRat 8 = Matrix.diagonal (E10126AndE11E12GravityLine.dRat 8) ∧
        (Finset.univ.filter fun i : Fin 8 => 0 < E10126AndE11E12GravityLine.dRat 8 i).card = 8 ∧
        (Finset.univ.filter fun i : Fin 8 => E10126AndE11E12GravityLine.dRat 8 i < 0).card = 0 ∧
        (Finset.univ.filter fun i : Fin 8 => E10126AndE11E12GravityLine.dRat 8 i = 0).card = 0) ∧
      ((cartanE_gen 9).det = 0 ∧
        (E10126AndE11E12GravityLine.bCongRat 9).det ≠ 0 ∧
        (E10126AndE11E12GravityLine.bCongRat 9)ᵀ * (cartanE_gen 9).map Int.cast *
          E10126AndE11E12GravityLine.bCongRat 9 = Matrix.diagonal (E10126AndE11E12GravityLine.dRat 9) ∧
        (Finset.univ.filter fun i : Fin 9 => 0 < E10126AndE11E12GravityLine.dRat 9 i).card = 8 ∧
        (Finset.univ.filter fun i : Fin 9 => E10126AndE11E12GravityLine.dRat 9 i < 0).card = 0 ∧
        (Finset.univ.filter fun i : Fin 9 => E10126AndE11E12GravityLine.dRat 9 i = 0).card = 1) ∧
      (∀ n ∈ ([10, 11, 12, 13, 14] : List ℕ),
        (cartanE_gen n).det = 9 - (n : ℤ) ∧
        (E10126AndE11E12GravityLine.bCongRat n).det ≠ 0 ∧
        (E10126AndE11E12GravityLine.bCongRat n)ᵀ * (cartanE_gen n).map Int.cast *
          E10126AndE11E12GravityLine.bCongRat n = Matrix.diagonal (E10126AndE11E12GravityLine.dRat n) ∧
        (Finset.univ.filter fun i : Fin n => 0 < E10126AndE11E12GravityLine.dRat n i).card = n - 1 ∧
        (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dRat n i < 0).card = 1 ∧
        (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dRat n i = 0).card = 0)) ∧
    ((∀ n ∈ ([9, 10, 11, 12, 13, 14] : List ℕ),
        (∀ (a : Fin (n - 8)) (i : Fin 8),
          E10126AndE11E12GravityLine.pairE n (perpBasisLor n a)
            (E10126AndE11E12GravityLine.eVec n ⟨i.val, by have := a.isLt; omega⟩) = 0) ∧
        (gramPerpLor n).det = 9 - (n : ℤ) ∧
        (bPerpMat n).det ≠ 0 ∧
        (bPerpMat n)ᵀ * gramPerpLor n * (bPerpMat n) = Matrix.diagonal (dPerpInt n) ∧
        (∀ j : Fin (n - 8),
          (j.val + 1 < n - 8 → 0 < dPerpInt n j) ∧
          (j.val + 1 = n - 8 → n = 9 → dPerpInt n j = 0) ∧
          (j.val + 1 = n - 8 → 10 ≤ n → dPerpInt n j < 0)) ∧
        (∀ i : Fin n, E10126AndE11E12GravityLine.pairE n (wTime n)
            (E10126AndE11E12GravityLine.eVec n i) = if i.val = 8 then -((n : ℤ) - 9) else 0) ∧
        E10126AndE11E12GravityLine.nrmE n (wTime n) = -((n : ℤ) - 9) * ((n : ℤ) - 8) ∧
        (∀ c : Fin (n - 8) → ℚ,
          (∀ j : Fin (n - 8), j.val + 1 < n - 8 →
            ∑ a : Fin (n - 8), c a * (gramPerpLor n a j : ℚ) = 0) →
          ∀ a : Fin (n - 8),
            c a = ((if _ : a.val + 1 < n - 8 then ((n - 9 - a.val : ℕ) : ℚ) else (n : ℚ) - 8) /
              ((n : ℚ) - 8)) * c ⟨n - 9, by have := a.isLt; omega⟩)) ∧
      (E10126AndE11E12GravityLine.nrmE 9 (delta9_n 9) = 0 ∧
        (cartanE_gen 10).submatrix (idxTailA 10) (idxTailA 10) = CartanMatrix.A 1 ∧
        (cartanE_gen 11).submatrix (idxTailA 11) (idxTailA 11) = CartanMatrix.A 2 ∧
        (cartanE_gen 12).submatrix (idxTailA 12) (idxTailA 12) = CartanMatrix.A 3 ∧
        (cartanE_gen 13).submatrix (idxTailA 13) (idxTailA 13) = CartanMatrix.A 4 ∧
        (cartanE_gen 14).submatrix (idxTailA 14) (idxTailA 14) = CartanMatrix.A 5 ∧
        wTime 12 = E10126AndE11E12GravityLine.w_time ∧
        E10126AndE11E12GravityLine.a3Roots12.length = 12)) ∧
    (((QuaternionicE1GravityAndHorizonWalk.qmulR qI qI = ![-1, 0, 0, 0] ∧
        QuaternionicE1GravityAndHorizonWalk.qmulR qJ qJ = ![-1, 0, 0, 0] ∧
        QuaternionicE1GravityAndHorizonWalk.qmulR qK qK = ![-1, 0, 0, 0] ∧
        QuaternionicE1GravityAndHorizonWalk.qmulR qI (QuaternionicE1GravityAndHorizonWalk.qmulR qJ qK) =
          ![-1, 0, 0, 0]) ∧
        (∀ p q : Fin 4 → ℝ, ∀ v : Fin 3 → ℝ,
          so3OfQuat (QuaternionicE1GravityAndHorizonWalk.qmulR p q) = so3OfQuat p * so3OfQuat q ∧
          (so3OfQuat q)ᵀ * so3OfQuat q =
            (QuaternionicE1GravityAndHorizonWalk.qnormSqR q ^ 2) • 1 ∧
          (so3OfQuat q).det = QuaternionicE1GravityAndHorizonWalk.qnormSqR q ^ 3 ∧
          so3OfQuat (-q) = so3OfQuat q ∧
          (QuaternionicE1GravityAndHorizonWalk.qnormSqR q = 1 →
            (so3OfQuat q = 1 ↔ q = ![1, 0, 0, 0] ∨ q = ![-1, 0, 0, 0])) ∧
          let U := QuaternionicE1GravityAndHorizonWalk.biquatMat (fun i => (q i : ℂ))
          U * QuaternionicE1GravityAndHorizonWalk.biquatMat
                (fun i => (QuaternionicE1GravityAndHorizonWalk.uQuatR v i : ℂ)) * Uᴴ =
            QuaternionicE1GravityAndHorizonWalk.biquatMat
              (fun i => (QuaternionicE1GravityAndHorizonWalk.uQuatR (so3OfQuat q *ᵥ v) i : ℂ))) ∧
        (∀ (t x y z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), M.det = 1 →
          (M * hermMink t x y z * Mᴴ)ᴴ = M * hermMink t x y z * Mᴴ ∧
          (M * hermMink t x y z * Mᴴ).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ))) ∧
      ((SpinorAndDirac.gamma5_4 * SpinorAndDirac.gamma5_4 = 1 ∧
          (∀ μ : Fin 4, SpinorAndDirac.gamma5_4 * SpinorAndDirac.gamma_p μ +
            SpinorAndDirac.gamma_p μ * SpinorAndDirac.gamma5_4 = 0) ∧
          chiralProjL * chiralProjL = chiralProjL ∧ chiralProjR * chiralProjR = chiralProjR ∧
          chiralProjL * chiralProjR = 0 ∧ chiralProjL + chiralProjR = 1 ∧
          Matrix.trace chiralProjL = 2 ∧ Matrix.trace chiralProjR = 2 ∧
          (∀ a : Fin 3,
            chiralProjL * SpinorAndDirac.J_su2 a = SpinorAndDirac.J_su2 a * chiralProjL ∧
            chiralProjL * SpinorAndDirac.K_boost a = SpinorAndDirac.K_boost a * chiralProjL)) ∧
        (∀ μ ν : Fin 5, gamma5D μ * gamma5D ν + gamma5D ν * gamma5D μ =
            (if μ = ν then 2 * etaMink5 μ else 0) • 1) ∧
        gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4 = 1 ∧
        (∀ μ : Fin 5, (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4) * gamma5D μ =
          gamma5D μ * (gamma5D 0 * gamma5D 1 * gamma5D 2 * gamma5D 3 * gamma5D 4)) ∧
        (∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          (∀ μ : Fin 5, X * gamma5D μ + gamma5D μ * X = 0) → X = 0)) ∧
      ((∀ D : ℕ, 3 ≤ D → (D * (D - 3) / 2 = 2 ↔ D = 4)) ∧
        (∀ D : ℕ, 4 ≤ D → (E10126AndE11E12GravityLine.rSplit (D : ℚ) = 2 ↔ D = 4)) ∧
        (∀ d : ℕ, 1 ≤ d → ((4 - (d : ℤ) > 0) ∧ 3 ≤ d ∧ Odd d ↔ d = 3)) ∧
        (∀ k L : ℝ, 0 < k → 0 < L →
          0 < L ^ 2 / k ∧
          HasDerivAt (vEff 3 k L) 0 (L ^ 2 / k) ∧
          HasDerivAt (fun r : ℝ => k / r ^ 2 - L ^ 2 / r ^ 3) (k ^ 4 / L ^ 6) (L ^ 2 / k) ∧
          0 < k ^ 4 / L ^ 6 ∧
          (∀ r : ℝ, 0 < r → vEff 3 k L (L ^ 2 / k) ≤ vEff 3 k L r)) ∧
        (∀ k L : ℝ, 0 < k → L ^ 2 ≠ 2 * k → ∀ r : ℝ, 0 < r →
          HasDerivAt (vEff 4 k L) ((2 * k - L ^ 2) / r ^ 3) r ∧
          (2 * k - L ^ 2) / r ^ 3 ≠ 0) ∧
        (∀ d : ℕ, 5 ≤ d → ∀ k L : ℝ, 0 < k → Tendsto (vEff d k L) (𝓝[>] 0) atBot) ∧
        (∀ G M b : ℝ, 0 < G → 0 < M → 0 < b →
          LightBendingAndShapiro.deflectionAngle 1 G M b =
            (E10126AndE11E12GravityLine.rSplit 4 : ℝ) *
              LightBendingAndShapiro.deflectionAngle 0 G M b))) ∧
    ((∀ σ : Equiv.Perm (Fin 10),
        (permMat10 ℚ σ)ᵀ * E10KasnerBilliard.dewittG 10 * (permMat10 ℚ σ) =
          E10KasnerBilliard.dewittG 10 ∧
        (σ.permMatrix ℚ)ᵀ * E10KasnerBilliard.dewittG 10 * (σ.permMatrix ℚ) =
          E10KasnerBilliard.dewittG 10 ∧
        (∀ p : Fin 10 → ℝ,
          E10KasnerBilliard.dewittForm10 (p ∘ σ) = E10KasnerBilliard.dewittForm10 p ∧
          (E10KasnerBilliard.IsKasner10 (p ∘ σ) ↔ E10KasnerBilliard.IsKasner10 p)) ∧
        (∀ s : Finset (Fin 10), (s.image σ).card = s.card)) ∧
      (∀ a b : Fin 10,
        (E10KasnerBilliard.swapMatZ a b)ᵀ * ChiralCliffordAndKasner.GDeWitt *
          E10KasnerBilliard.swapMatZ a b = ChiralCliffordAndKasner.GDeWitt)) := by
  have hb8 := en_cong_bundle 8 (cong_of_congCheckBool 8 cong8_bool) prod_dInt8
  have hb9 := en_cong_bundle 9 (cong_of_congCheckBool 9 cong9_bool) prod_dInt9
  have hb10 := en_cong_bundle 10 (cong_of_congCheckBool 10 cong10_bool) prod_dInt10
  have hb11 := en_cong_bundle 11 (cong_of_congCheckBool 11 cong11_bool) prod_dInt11
  have hb12 := en_cong_bundle 12 (cong_of_congCheckBool 12 cong12_bool) prod_dInt12
  have hb13 := en_cong_bundle 13 (cong_of_congCheckBool 13 cong13_bool) prod_dInt13
  have hb14 := en_cong_bundle 14 (cong_of_congCheckBool 14 cong14_bool) prod_dInt14
  have hs8 := dRat_sig_iff 8 8 0 0 sig8_bool.1 sig8_bool.2.1 sig8_bool.2.2
  have hs9 := dRat_sig_iff 9 8 0 1 sig9_bool.1 sig9_bool.2.1 sig9_bool.2.2
  have hs10 := dRat_sig_iff 10 9 1 0 sig10_bool.1 sig10_bool.2.1 sig10_bool.2.2
  have hs11 := dRat_sig_iff 11 10 1 0 sig11_bool.1 sig11_bool.2.1 sig11_bool.2.2
  have hs12 := dRat_sig_iff 12 11 1 0 sig12_bool.1 sig12_bool.2.1 sig12_bool.2.2
  have hs13 := dRat_sig_iff 13 12 1 0 sig13_bool.1 sig13_bool.2.1 sig13_bool.2.2
  have hs14 := dRat_sig_iff 14 13 1 0 sig14_bool.1 sig14_bool.2.1 sig14_bool.2.2
  have hall_Lor : ∀ n ∈ ([10, 11, 12, 13, 14] : List ℕ),
      (cartanE_gen n).det = 9 - (n : ℤ) ∧
      (E10126AndE11E12GravityLine.bCongRat n).det ≠ 0 ∧
      (E10126AndE11E12GravityLine.bCongRat n)ᵀ * (cartanE_gen n).map Int.cast *
        E10126AndE11E12GravityLine.bCongRat n = Matrix.diagonal (E10126AndE11E12GravityLine.dRat n) ∧
      (Finset.univ.filter fun i : Fin n => 0 < E10126AndE11E12GravityLine.dRat n i).card = n - 1 ∧
      (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dRat n i < 0).card = 1 ∧
      (Finset.univ.filter fun i : Fin n => E10126AndE11E12GravityLine.dRat n i = 0).card = 0 := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hb10.1, hb10.2.1, hb10.2.2, hs10.1, hs10.2.1, hs10.2.2⟩
    · exact ⟨hb11.1, hb11.2.1, hb11.2.2, hs11.1, hs11.2.1, hs11.2.2⟩
    · exact ⟨hb12.1, hb12.2.1, hb12.2.2, hs12.1, hs12.2.1, hs12.2.2⟩
    · exact ⟨hb13.1, hb13.2.1, hb13.2.2, hs13.1, hs13.2.1, hs13.2.2⟩
    · exact ⟨hb14.1, hb14.2.1, hb14.2.2, hs14.1, hs14.2.1, hs14.2.2⟩
  have hgp9 := gramPerpLor_cong_and_det 9 (by omega) gramPerp9_cong gramPerp9_prod
  have hgp10 := gramPerpLor_cong_and_det 10 (by omega) gramPerp10_cong gramPerp10_prod
  have hgp11 := gramPerpLor_cong_and_det 11 (by omega) gramPerp11_cong gramPerp11_prod
  have hgp12 := gramPerpLor_cong_and_det 12 (by omega) gramPerp12_cong gramPerp12_prod
  have hgp13 := gramPerpLor_cong_and_det 13 (by omega) gramPerp13_cong gramPerp13_prod
  have hgp14 := gramPerpLor_cong_and_det 14 (by omega) gramPerp14_cong gramPerp14_prod
  have hperp_all : ∀ n ∈ ([9, 10, 11, 12, 13, 14] : List ℕ),
      (∀ (a : Fin (n - 8)) (i : Fin 8),
        E10126AndE11E12GravityLine.pairE n (perpBasisLor n a)
          (E10126AndE11E12GravityLine.eVec n ⟨i.val, by have := a.isLt; omega⟩) = 0) ∧
      (gramPerpLor n).det = 9 - (n : ℤ) ∧
      (bPerpMat n).det ≠ 0 ∧
      (bPerpMat n)ᵀ * gramPerpLor n * (bPerpMat n) = Matrix.diagonal (dPerpInt n) ∧
      (∀ j : Fin (n - 8),
        (j.val + 1 < n - 8 → 0 < dPerpInt n j) ∧
        (j.val + 1 = n - 8 → n = 9 → dPerpInt n j = 0) ∧
        (j.val + 1 = n - 8 → 10 ≤ n → dPerpInt n j < 0)) ∧
      (∀ i : Fin n, E10126AndE11E12GravityLine.pairE n (wTime n)
          (E10126AndE11E12GravityLine.eVec n i) = if i.val = 8 then -((n : ℤ) - 9) else 0) ∧
      E10126AndE11E12GravityLine.nrmE n (wTime n) = -((n : ℤ) - 9) * ((n : ℤ) - 8) ∧
      (∀ c : Fin (n - 8) → ℚ,
        (∀ j : Fin (n - 8), j.val + 1 < n - 8 →
          ∑ a : Fin (n - 8), c a * (gramPerpLor n a j : ℚ) = 0) →
        ∀ a : Fin (n - 8),
          c a = ((if _ : a.val + 1 < n - 8 then ((n - 9 - a.val : ℕ) : ℚ) else (n : ℚ) - 8) /
            ((n : ℚ) - 8)) * c ⟨n - 9, by have := a.isLt; omega⟩) := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨perp9_orthog, hgp9.1, hgp9.2.1, hgp9.2.2.1, hgp9.2.2.2, wTime_n9_laws.1, wTime_n9_laws.2,
        wTime_unique_perp_clean 9 (by omega) (by omega)⟩
    · exact ⟨perp10_orthog, hgp10.1, hgp10.2.1, hgp10.2.2.1, hgp10.2.2.2, wTime_n10_laws.1, wTime_n10_laws.2,
        wTime_unique_perp_clean 10 (by omega) (by omega)⟩
    · exact ⟨perp11_orthog, hgp11.1, hgp11.2.1, hgp11.2.2.1, hgp11.2.2.2, wTime_n11_laws.1, wTime_n11_laws.2,
        wTime_unique_perp_clean 11 (by omega) (by omega)⟩
    · exact ⟨perp12_orthog, hgp12.1, hgp12.2.1, hgp12.2.2.1, hgp12.2.2.2, wTime_n12_laws.1, wTime_n12_laws.2,
        wTime_unique_perp_clean 12 (by omega) (by omega)⟩
    · exact ⟨perp13_orthog, hgp13.1, hgp13.2.1, hgp13.2.2.1, hgp13.2.2.2, wTime_n13_laws.1, wTime_n13_laws.2,
        wTime_unique_perp_clean 13 (by omega) (by omega)⟩
    · exact ⟨perp14_orthog, hgp14.1, hgp14.2.1, hgp14.2.2.1, hgp14.2.2.2, wTime_n14_laws.1, wTime_n14_laws.2,
        wTime_unique_perp_clean 14 (by omega) (by omega)⟩
  have hqijk :
      QuaternionicE1GravityAndHorizonWalk.qmulR qI qI = ![-1, 0, 0, 0] ∧
      QuaternionicE1GravityAndHorizonWalk.qmulR qJ qJ = ![-1, 0, 0, 0] ∧
      QuaternionicE1GravityAndHorizonWalk.qmulR qK qK = ![-1, 0, 0, 0] ∧
      QuaternionicE1GravityAndHorizonWalk.qmulR qI (QuaternionicE1GravityAndHorizonWalk.qmulR qJ qK) =
        ![-1, 0, 0, 0] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;>
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      norm_num [qI, qJ, qK, QuaternionicE1GravityAndHorizonWalk.qmulR]
  have hso3 : ∀ p q : Fin 4 → ℝ, ∀ v : Fin 3 → ℝ,
      so3OfQuat (QuaternionicE1GravityAndHorizonWalk.qmulR p q) = so3OfQuat p * so3OfQuat q ∧
      (so3OfQuat q)ᵀ * so3OfQuat q =
        (QuaternionicE1GravityAndHorizonWalk.qnormSqR q ^ 2) • 1 ∧
      (so3OfQuat q).det = QuaternionicE1GravityAndHorizonWalk.qnormSqR q ^ 3 ∧
      so3OfQuat (-q) = so3OfQuat q ∧
      (QuaternionicE1GravityAndHorizonWalk.qnormSqR q = 1 →
        (so3OfQuat q = 1 ↔ q = ![1, 0, 0, 0] ∨ q = ![-1, 0, 0, 0])) ∧
      let U := QuaternionicE1GravityAndHorizonWalk.biquatMat (fun i => (q i : ℂ))
      U * QuaternionicE1GravityAndHorizonWalk.biquatMat
            (fun i => (QuaternionicE1GravityAndHorizonWalk.uQuatR v i : ℂ)) * Uᴴ =
        QuaternionicE1GravityAndHorizonWalk.biquatMat
          (fun i => (QuaternionicE1GravityAndHorizonWalk.uQuatR (so3OfQuat q *ᵥ v) i : ℂ)) := by
    intro p q v
    have hl := so3OfQuat_laws p q v
    exact ⟨hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2, so3OfQuat_eq_one_iff q,
      so3OfQuat_biquatMat_conj q v⟩
  have hsl2c : ∀ (t x y z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), M.det = 1 →
      (M * hermMink t x y z * Mᴴ)ᴴ = M * hermMink t x y z * Mᴴ ∧
      (M * hermMink t x y z * Mᴴ).det = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
    intro t x y z M hdet
    exact ⟨(hermMink_sl2c t x y z M hdet).2.2.1, (hermMink_sl2c t x y z M hdet).2.2.2⟩
  have hgrav_pol : ∀ D : ℕ, 3 ≤ D → (D * (D - 3) / 2 = 2 ↔ D = 4) := by
    intro D hD
    constructor
    · intro h
      by_cases hD3 : D = 3
      · subst hD3; omega
      · by_cases hD4 : D = 4
        · exact hD4
        · have h5 : 5 ≤ D := by omega
          have hsub : 2 ≤ D - 3 := by omega
          have hge : 10 ≤ D * (D - 3) := Nat.mul_le_mul h5 hsub
          have hdiv : 5 ≤ D * (D - 3) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr hge
          omega
    · rintro rfl; decide
  have hrSplit_uniq : ∀ D : ℕ, 4 ≤ D →
      (E10126AndE11E12GravityLine.rSplit (D : ℚ) = 2 ↔ D = 4) :=
    fun D hD => (E10126AndE11E12GravityLine.Dim_TraceReversal_Unique_D4_RSplit2.2.2.1 D hD).2
  have heh_huy : ∀ d : ℕ, 1 ≤ d → ((4 - (d : ℤ) > 0) ∧ 3 ≤ d ∧ Odd d ↔ d = 3) := by
    intro d hd
    constructor
    · rintro ⟨h1, h2, _⟩; omega
    · rintro rfl; exact ⟨by omega, by omega, ⟨1, by ring⟩⟩
  have hdef : ∀ G M b : ℝ, 0 < G → 0 < M → 0 < b →
      LightBendingAndShapiro.deflectionAngle 1 G M b =
        (E10126AndE11E12GravityLine.rSplit 4 : ℝ) *
          LightBendingAndShapiro.deflectionAngle 0 G M b :=
    fun G M b hG hM hb =>
      (LightBendingAndShapiro.LightBendingAndShapiro_D4FactorTwo_LogarithmicDelay_FCC12Ray_And_NullBinet4GMOverB.2.2.1 G M b hG hM hb).2.2
  have hswap : ∀ a b : Fin 10,
      (E10KasnerBilliard.swapMatZ a b)ᵀ * ChiralCliffordAndKasner.GDeWitt *
        E10KasnerBilliard.swapMatZ a b = ChiralCliffordAndKasner.GDeWitt := by
    intro a b
    let σ : Equiv.Perm (Fin 10) := Equiv.swap a b
    ext i j
    have hleft : ∀ k : Fin 10,
        ((E10KasnerBilliard.swapMatZ a b)ᵀ * ChiralCliffordAndKasner.GDeWitt) i k =
          ChiralCliffordAndKasner.GDeWitt (σ.symm i) k := by
      intro k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, E10KasnerBilliard.swapMatZ,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp [σ]
      · intro r _ hr
        have hne : i ≠ σ r := fun h => hr (by rw [h, Equiv.symm_apply_apply])
        simp [σ, hne]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    change (∑ k : Fin 10, ((E10KasnerBilliard.swapMatZ a b)ᵀ * ChiralCliffordAndKasner.GDeWitt) i k *
      E10KasnerBilliard.swapMatZ a b k j) = ChiralCliffordAndKasner.GDeWitt i j
    simp_rw [hleft]
    simp only [E10KasnerBilliard.swapMatZ, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp [σ, ChiralCliffordAndKasner.GDeWitt]
    · intro k _ hk
      have hne : j ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [σ, hne]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  refine ⟨⟨E10126AndE11E12GravityLine.cartanE_eq_mathlib,
      ⟨hb8.1, hb8.2.1, hb8.2.2, hs8.1, hs8.2.1, hs8.2.2⟩,
      ⟨hb9.1, hb9.2.1, hb9.2.2, hs9.1, hs9.2.1, hs9.2.2⟩, hall_Lor⟩,
    ⟨hperp_all, nrmE9_delta9_eq_zero, tailA10_eq, tailA11_eq, tailA12_eq, tailA13_eq, tailA14_eq,
      wTime_12_eq_E10126, a3Roots12_len_12⟩,
    ⟨⟨hqijk, hso3, hsl2c⟩, cl13_vs_cl14_weyl_obstruction,
      ⟨hgrav_pol, hrSplit_uniq, heh_huy, vEff_d3_stable,
        fun k L hk => (vEff_d4_and_d5 k L hk).1,
        fun d hd k L hk => (vEff_d4_and_d5 k L hk).2 d hd, hdef⟩⟩,
    ⟨fun σ => ⟨(dewittG10_s10_symmetric σ).1, (dewittG10_s10_symmetric σ).2.1,
        (dewittG10_s10_symmetric σ).2.2, fun s => Finset.card_image_of_injective s σ.injective⟩,
      hswap⟩⟩


/-! ## §2 Exact Clean-Crystal Spin-Statistics Obstruction (`CRY-163`) -/

/-- Two-mode fermionic Dirac Fock space `Fin 4 -> C` (`0=|00>, 1=|10>, 2=|01>, 3=|11>`),
reusing `QuaternionicE1GravityAndHorizonWalk.c1_ann` and `c2_ann`. -/
def bFermi : Matrix (Fin 4) (Fin 4) ℂ := QuaternionicE1GravityAndHorizonWalk.c1_ann
def dFermi : Matrix (Fin 4) (Fin 4) ℂ := QuaternionicE1GravityAndHorizonWalk.c2_ann

/-- Positive-definite normal-ordered fermionic Dirac Hamiltonian `H_CAR = omega (b^dag b + d^dag d)`. -/
noncomputable def H_CAR_fock (ω : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (ω : ℂ) • (bFermiᴴ * bFermi + dFermiᴴ * dFermi)

/-- Two-species bosonic Fock space `N -> N -> C` (`|n_b, n_d>`). -/
abbrev BoseDiracFock := ℕ → ℕ → ℂ

def ketBose (nb nd : ℕ) : BoseDiracFock :=
  fun m p => if m = nb ∧ p = nd then 1 else 0

noncomputable def bAnnBose (ψ : BoseDiracFock) : BoseDiracFock :=
  fun nb nd => (Real.sqrt ((nb + 1 : ℕ) : ℝ) : ℂ) * ψ (nb + 1) nd

noncomputable def bDagBose (ψ : BoseDiracFock) : BoseDiracFock :=
  fun nb nd => match nb with
    | 0 => 0
    | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ k nd

noncomputable def dAnnBose (ψ : BoseDiracFock) : BoseDiracFock :=
  fun nb nd => (Real.sqrt ((nd + 1 : ℕ) : ℝ) : ℂ) * ψ nb (nd + 1)

noncomputable def dDagBose (ψ : BoseDiracFock) : BoseDiracFock :=
  fun nb nd => match nd with
    | 0 => 0
    | k + 1 => (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * ψ nb k

/-- Wrong positive-norm bosonic Dirac Hamiltonian `H_CCR_std = omega (b^dag b - d^dag d)`. -/
noncomputable def H_CCR_std (ω : ℝ) (ψ : BoseDiracFock) : BoseDiracFock :=
  fun nb nd => (ω : ℂ) * ((bDagBose (bAnnBose ψ) nb nd) - (dDagBose (dAnnBose ψ) nb nd))

/-- Recursive flipped-sign ghost norm sequence `ghostNorm n = (-1)^n * n!` modeling the
indefinite-metric recurrence `<n + 1 | n + 1>_G = -(n + 1) <n | n>_G` of `[d, d^dag] = -1`. -/
def ghostNorm : ℕ → ℝ
  | 0 => 1
  | n + 1 => -((n + 1 : ℕ) : ℝ) * ghostNorm n

private lemma car_fock_positivity (ω : ℝ) (hω : 0 < ω) :
    (bFermi * bFermiᴴ + bFermiᴴ * bFermi = 1 ∧
      dFermi * dFermiᴴ + dFermiᴴ * dFermi = 1 ∧
      bFermi * bFermi = 0 ∧ dFermi * dFermi = 0) ∧
    H_CAR_fock ω = Matrix.diagonal ![0, (ω : ℂ), (ω : ℂ), (2 * ω : ℂ)] ∧
    (∀ ψ : Fin 4 → ℂ, 0 ≤ Core.expVal (H_CAR_fock ω) ψ) := by
  have hc1 : bFermi = (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℂ) := rfl
  have hc2 : dFermi = (!![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℂ) := rfl
  have hb_map : bFermi = (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ).map
      (Int.cast : ℤ → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc1]
  have hd_map : dFermi = (!![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ).map
      (Int.cast : ℤ → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc2]
  have hmap_mul : ∀ A B : Matrix (Fin 4) (Fin 4) ℤ,
      A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = (A * B).map Int.cast := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hmap_add : ∀ A B : Matrix (Fin 4) (Fin 4) ℤ,
      A.map (Int.cast : ℤ → ℂ) + B.map (Int.cast : ℤ → ℂ) = (A + B).map Int.cast := by
    intro A B; ext i j; simp
  have hmap_ct : ∀ A : Matrix (Fin 4) (Fin 4) ℤ,
      (A.map (Int.cast : ℤ → ℂ))ᴴ = Aᵀ.map Int.cast := by
    intro A; ext i j; simp [Matrix.conjTranspose_apply]
  let bZ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  let dZ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0]
  have hb1 : bZ * bZᵀ + bZᵀ * bZ = 1 := by decide
  have hd1 : dZ * dZᵀ + dZᵀ * dZ = 1 := by decide
  have hb0 : bZ * bZ = 0 := by decide
  have hd0 : dZ * dZ = 0 := by decide
  have hH0 : bZᵀ * bZ + dZᵀ * dZ = Matrix.diagonal ![0, 1, 1, 2] := by decide
  have h1 : bFermi * bFermiᴴ + bFermiᴴ * bFermi = 1 := by
    rw [hb_map, show (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = bZ from rfl,
      hmap_ct, hmap_mul, hmap_mul, hmap_add, hb1]
    ext i j; simp [Matrix.one_apply]
  have h2 : dFermi * dFermiᴴ + dFermiᴴ * dFermi = 1 := by
    rw [hd_map, show (!![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = dZ from rfl,
      hmap_ct, hmap_mul, hmap_mul, hmap_add, hd1]
    ext i j; simp [Matrix.one_apply]
  have hb2 : bFermi * bFermi = 0 := by
    rw [hb_map, show (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = bZ from rfl,
      hmap_mul, hb0]
    ext i j; simp
  have hd2 : dFermi * dFermi = 0 := by
    rw [hd_map, show (!![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = dZ from rfl,
      hmap_mul, hd0]
    ext i j; simp
  have hH : H_CAR_fock ω = Matrix.diagonal ![0, (ω : ℂ), (ω : ℂ), (2 * ω : ℂ)] := by
    rw [H_CAR_fock, hb_map, hd_map,
      show (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = bZ from rfl,
      show (!![0, 0, 1, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ) = dZ from rfl,
      hmap_ct, hmap_ct, hmap_mul, hmap_mul, hmap_add, hH0]
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp
    ring
  have hpos : ∀ ψ : Fin 4 → ℂ, 0 ≤ Core.expVal (H_CAR_fock ω) ψ := by
    intro ψ
    rw [hH]
    simp only [Core.expVal, Core.cInner, Matrix.mulVec_diagonal, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add]
    have hre : ∀ z : ℂ, (star z * ((ω : ℂ) * z)).re = ω * ‖z‖ ^ 2 := fun z => by
      have hsz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [show star z * ((ω : ℂ) * z) = (ω : ℂ) * (star z * z) by ring, hsz,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre2 : ∀ z : ℂ, (star z * (((2 * ω : ℝ) : ℂ) * z)).re = 2 * ω * ‖z‖ ^ 2 := fun z => by
      have hsz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [show star z * (((2 * ω : ℝ) : ℂ) * z) = ((2 * ω : ℝ) : ℂ) * (star z * z) by ring, hsz,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2cast : (2 * (ω : ℂ)) = ((2 * ω : ℝ) : ℂ) := by push_cast; ring
    simp only [h2cast, Complex.add_re, hre, hre2]
    nlinarith [sq_nonneg ‖ψ 1‖, sq_nonneg ‖ψ 2‖, sq_nonneg ‖ψ 3‖]
  exact ⟨⟨h1, h2, hb2, hd2⟩, hH, hpos⟩

private lemma ccr_std_and_ghost_obstructions (ω : ℝ) (hω : 0 < ω) :
    ((∀ ψ : BoseDiracFock,
        bAnnBose (bDagBose ψ) - bDagBose (bAnnBose ψ) = ψ ∧
        dAnnBose (dDagBose ψ) - dDagBose (dAnnBose ψ) = ψ) ∧
      (∀ nb nd : ℕ, H_CCR_std ω (ketBose nb nd) =
        ((ω * ((nb : ℝ) - (nd : ℝ)) : ℝ) : ℂ) • ketBose nb nd) ∧
      (∀ B : ℝ, ∃ nd : ℕ, ω * ((0 : ℝ) - (nd : ℝ)) < B)) ∧
    ((∀ n : ℕ, ghostNorm (n + 1) = -((n + 1 : ℕ) : ℝ) * ghostNorm n) ∧
      (∀ n : ℕ, ghostNorm n = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ)) ∧
      ghostNorm 1 = -1 ∧
      (∀ k : ℕ, ghostNorm (2 * k + 1) < 0)) := by
  have hsqrtC : ∀ m : ℕ, (Real.sqrt (m : ℝ) : ℂ) * (Real.sqrt (m : ℝ) : ℂ) = (m : ℂ) := fun m => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  have hccr : ∀ ψ : BoseDiracFock,
      bAnnBose (bDagBose ψ) - bDagBose (bAnnBose ψ) = ψ ∧
      dAnnBose (dDagBose ψ) - dDagBose (dAnnBose ψ) = ψ := by
    intro ψ
    refine ⟨?_, ?_⟩
    · ext nb nd
      cases nb with
      | zero => simp [bAnnBose, bDagBose]
      | succ k =>
        simp only [Pi.sub_apply, bAnnBose, bDagBose]
        rw [← mul_assoc, ← mul_assoc, hsqrtC (k + 2), hsqrtC (k + 1)]
        push_cast; ring
    · ext nb nd
      cases nd with
      | zero => simp [dAnnBose, dDagBose]
      | succ k =>
        simp only [Pi.sub_apply, dAnnBose, dDagBose]
        rw [← mul_assoc, ← mul_assoc, hsqrtC (k + 2), hsqrtC (k + 1)]
        push_cast; ring
  have hnum_b : ∀ nb nd : ℕ, bDagBose (bAnnBose (ketBose nb nd)) = (nb : ℂ) • ketBose nb nd := by
    intro nb nd
    ext m p
    cases m with
    | zero =>
      simp only [bDagBose, ketBose, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : (0 : ℕ) = nb ∧ p = nd
      · simp [← h0.1, h0.2]
      · simp [h0]
    | succ k =>
      simp only [bDagBose, bAnnBose, ketBose, Pi.smul_apply, smul_eq_mul]
      by_cases h : k + 1 = nb ∧ p = nd
      · have hk : k + 1 = nb := h.1
        have hp : p = nd := h.2
        subst hk hp
        simp only [and_self, ↓reduceIte, mul_one]
        exact hsqrtC (k + 1)
      · simp [h]
  have hnum_d : ∀ nb nd : ℕ, dDagBose (dAnnBose (ketBose nb nd)) = (nd : ℂ) • ketBose nb nd := by
    intro nb nd
    ext m p
    cases p with
    | zero =>
      simp only [dDagBose, ketBose, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : m = nb ∧ (0 : ℕ) = nd
      · simp [h0.1, ← h0.2]
      · simp [h0]
    | succ k =>
      simp only [dDagBose, dAnnBose, ketBose, Pi.smul_apply, smul_eq_mul]
      by_cases h : m = nb ∧ k + 1 = nd
      · have hm : m = nb := h.1
        have hk : k + 1 = nd := h.2
        subst hm hk
        simp only [and_self, ↓reduceIte, mul_one]
        exact hsqrtC (k + 1)
      · simp [h]
  have hH_eig : ∀ nb nd : ℕ, H_CCR_std ω (ketBose nb nd) =
      ((ω * ((nb : ℝ) - (nd : ℝ)) : ℝ) : ℂ) • ketBose nb nd := by
    intro nb nd
    ext m p
    simp only [H_CCR_std, hnum_b, hnum_d, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hunb : ∀ B : ℝ, ∃ nd : ℕ, ω * ((0 : ℝ) - (nd : ℝ)) < B := by
    intro B
    obtain ⟨nd, hnd⟩ := exists_nat_gt ((-B) / ω)
    refine ⟨nd, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hnd hω
    rw [mul_div_cancel₀ (-B) hω.ne'] at hmul
    linarith
  have hghost_closed : ∀ n : ℕ, ghostNorm n = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero => simp [ghostNorm]
    | succ k ih =>
      rw [ghostNorm, ih, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      ring
  have hghost_odd : ∀ k : ℕ, ghostNorm (2 * k + 1) < 0 := by
    intro k
    rw [hghost_closed]
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [hodd.neg_one_pow]
    have hfac : (0 : ℝ) < (Nat.factorial (2 * k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    linarith
  exact ⟨⟨hccr, hH_eig, hunb⟩,
    ⟨fun n => rfl, hghost_closed, by norm_num [ghostNorm], hghost_odd⟩⟩

/-! ### §2b Equal-Time (`t = 0`) Spacelike Microcausality Obstruction on Clean-Crystal Lattices -/

/-- `Fin L` modular negation `m |-> -m mod L` (`0 < L`). -/
def negFinEquiv (L : ℕ) (hL : 0 < L) : Equiv.Perm (Fin L) where
  toFun m := ⟨(L - m.val) % L, Nat.mod_lt _ hL⟩
  invFun m := ⟨(L - m.val) % L, Nat.mod_lt _ hL⟩
  left_inv m := by
    apply Fin.ext
    by_cases hm : m.val = 0
    · simp [hm]
    · have h1 : L - m.val < L := by omega
      have h2 : L - (L - m.val) < L := by omega
      simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
  right_inv m := by
    apply Fin.ext
    by_cases hm : m.val = 0
    · simp [hm]
    · have h1 : L - m.val < L := by omega
      have h2 : L - (L - m.val) < L := by omega
      simp [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega

/-- `3D` momentum-space inversion `m |-> -m mod L` on `Fin 3 -> Fin L`. -/
def negFin3Equiv (L : ℕ) (hL : 0 < L) : Equiv.Perm (Fin 3 → Fin L) :=
  Equiv.piCongrRight fun _ => negFinEquiv L hL

/-- `3D` discrete momentum grid point `k_a = 2 pi m_a / L` on `Fin 3 -> Fin L`. -/
noncomputable def kGrid3 (L : ℕ) (m : Fin 3 → Fin L) : Fin 3 → ℝ :=
  fun a => 2 * Real.pi * ((m a).val : ℝ) / (L : ℝ)

/-- Bosonic CCR equal-time two-point commutator on `(Fin 3 -> Fin L)` for dispersion `omega`:
`Delta_-(x) = (1 / L^3) sum_{omega(k) > 0} (1 / (2 omega(k))) (e^{i k.x} - e^{-i k.x})`. -/
noncomputable def deltaCCR3 (L : ℕ) (ω : (Fin 3 → Fin L) → ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * ∑ m : Fin 3 → Fin L,
    if ω m = 0 then 0
    else ((1 / (2 * ω m) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((Core.dot3R (kGrid3 L m) x : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 L m) x : ℝ) : ℂ)))

/-- Wrong fermionic CAR equal-time two-point anticommutator for scalar/photon dispersion `omega`:
`Delta_+(x) = (1 / L^3) sum_{omega(k) > 0} (1 / (2 omega(k))) (e^{i k.x} + e^{-i k.x})`. -/
noncomputable def deltaCAR3 (L : ℕ) (ω : (Fin 3 → Fin L) → ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) * ∑ m : Fin 3 → Fin L,
    if ω m = 0 then 0
    else ((1 / (2 * ω m) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((Core.dot3R (kGrid3 L m) x : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 L m) x : ℝ) : ℂ)))

/-- `FCC12` `ttPol5` equal-time transverse photon commutator `[A_i(x, 0), A_j(y, 0)]_-`. -/
noncomputable def photonCCR3 (L : ℕ) (ω : (Fin 3 → Fin L) → ℝ) (x : Fin 3 → ℝ) (i j : Fin 5) : ℂ :=
  ((∑ p : Fin 2, Photon.ttPol5 p i * Photon.ttPol5 p j : ℚ) : ℂ) * deltaCCR3 L ω x

/-- `1+1D` lattice Dirac Hamiltonian `H(k) = sin(k) sigma_x + m sigma_z`. -/
noncomputable def dirac1D_H (m k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(m : ℂ), (Real.sin k : ℂ); (Real.sin k : ℂ), -(m : ℂ)]

noncomputable def dirac1D_omega (m k : ℝ) : ℝ :=
  Real.sqrt (Real.sin k ^ 2 + m ^ 2)

/-- `1+1D` `L`-site lattice Fourier mode `k_j = 2 pi j / L`. -/
noncomputable def kGrid1 (L : ℕ) (j : Fin L) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / (L : ℝ)

/-- `1+1D` equal-time Dirac CAR anticommutator `{psi(x), psi^dag(y)}_+` (`P_+ + P_- = I_2`). -/
noncomputable def dirac1D_CAR_t0 (L : ℕ) (dx : Fin L) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (L : ℝ) : ℝ) : ℂ) • ∑ j : Fin L,
    Complex.exp (Complex.I * ((kGrid1 L j * (dx.val : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- `1+1D` wrong positive-norm bosonic CCR commutator `[psi(x), psi^dag(y)]_-` (`P_+ - P_- = H(k)/omega(k)`). -/
noncomputable def dirac1D_CCR_t0 (L : ℕ) (m : ℝ) (dx : Fin L) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (L : ℝ) : ℝ) : ℂ) • ∑ j : Fin L,
    (Complex.exp (Complex.I * ((kGrid1 L j * (dx.val : ℝ) : ℝ) : ℂ)) /
      (dirac1D_omega m (kGrid1 L j) : ℂ)) • dirac1D_H m (kGrid1 L j)

/-- `3+1D` `FCC` `H_FCC_W4` equal-time CAR anticommutator `{psi(x), psi^dag(y)}_+` (`P_+ + P_- = I_4`). -/
noncomputable def fccDirac_CAR_t0 (L : ℕ) (dx : Fin 3 → Fin L) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) • ∑ m : Fin 3 → Fin L,
    Complex.exp (Complex.I * ((∑ a : Fin 3, kGrid3 L m a * ((dx a).val : ℝ) : ℝ) : ℂ)) •
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

/-- `3+1D` `FCC` `H_FCC_W4` wrong positive-norm bosonic CCR commutator (`H_FCC_W4 / fccEnergyW4`). -/
noncomputable def fccDirac_CCR_t0 (L : ℕ) (r4 m : ℝ) (dx : Fin 3 → Fin L) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / ((L : ℝ) ^ 3) : ℝ) : ℂ) • ∑ j : Fin 3 → Fin L,
    (Complex.exp (Complex.I * ((∑ a : Fin 3, kGrid3 L j a * ((dx a).val : ℝ) : ℝ) : ℂ)) /
      (FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 L j) : ℂ)) •
      FCCDiracWalk3D.H_FCC_W4 r4 m (kGrid3 L j)

private lemma cexp_kGrid1_eq_pow (L : ℕ) (j dx : Fin L) :
    Complex.exp (Complex.I * ((kGrid1 L j * (dx.val : ℝ) : ℝ) : ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I * (dx.val : ℂ) / (L : ℂ))) ^ j.val := by
  rw [← Complex.exp_nat_mul]
  congr 1
  simp only [kGrid1, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  ring

private lemma fin_fourier_orthog {L : ℕ} (hL : 0 < L) (dx : Fin L) :
    ∑ j : Fin L, Complex.exp (Complex.I * ((kGrid1 L j * (dx.val : ℝ) : ℝ) : ℂ)) =
      if dx = ⟨0, hL⟩ then (L : ℂ) else 0 := by
  simp_rw [cexp_kGrid1_eq_pow L _ dx]
  by_cases hdx : dx = ⟨0, hL⟩
  · subst hdx
    simp
  · simp only [hdx, ↓reduceIte]
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (dx.val : ℂ) / (L : ℂ))
    have hzL : z ^ L = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      refine Complex.exp_eq_one_iff.mpr ⟨(dx.val : ℤ), ?_⟩
      have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      push_cast
      field_simp [hLne]
    have hzne : z ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        exact Complex.I_ne_zero
      have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hn' := congrArg (· * (L : ℂ)) hn
      rw [div_mul_cancel₀ _ hLne] at hn'
      have hmul : ((dx.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
          ((n * (L : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        linear_combination hn'
      have hdxZ : (dx.val : ℤ) = n * (L : ℤ) := Int.cast_injective (mul_right_cancel₀ hpi hmul)
      have hdx_pos : 0 < (dx.val : ℤ) := by
        have : dx.val ≠ 0 := fun hz => hdx (Fin.ext hz)
        omega
      have hdx_lt : (dx.val : ℤ) < (L : ℤ) := by exact_mod_cast dx.isLt
      nlinarith [show (0 : ℤ) < n by nlinarith]
    have hgeom : ∀ n : ℕ, (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hLsum : (z - 1) * ∑ j : Fin L, z ^ j.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range, hgeom L, hzL, sub_self]
    rcases mul_eq_zero.mp hLsum with h0 | hsum
    · exact absurd (sub_eq_zero.mp h0) hzne
    · exact hsum

private lemma pi3_sum_prod {L : ℕ} (f0 f1 f2 : Fin L → ℂ) :
    (∑ m : Fin 3 → Fin L, f0 (m 0) * f1 (m 1) * f2 (m 2)) =
      (∑ i : Fin L, f0 i) * (∑ j : Fin L, f1 j) * (∑ k : Fin L, f2 k) := by
  let e : (Fin 3 → Fin L) ≃ (Fin L × Fin L × Fin L) :=
    ⟨fun m => (m 0, m 1, m 2), fun t => ![t.1, t.2.1, t.2.2],
      fun m => by ext a; fin_cases a <;> rfl,
      fun ⟨_, _, _⟩ => rfl⟩
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
  calc ∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L, f0 i * f1 j * f2 k
      = ∑ i : Fin L, ∑ j : Fin L, (f0 i * f1 j) * (∑ k : Fin L, f2 k) := by
          simp_rw [← Finset.mul_sum]
    _ = ∑ i : Fin L, (f0 i * ∑ j : Fin L, f1 j) * (∑ k : Fin L, f2 k) := by
          congr 1; ext i; rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ i : Fin L, f0 i) * (∑ j : Fin L, f1 j) * (∑ k : Fin L, f2 k) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma negFin3Equiv_apply (L : ℕ) (hL : 0 < L) (m : Fin 3 → Fin L) (a : Fin 3) :
    negFin3Equiv L hL m a = negFinEquiv L hL (m a) := rfl

/-- Spatial lattice displacement `x : Fin 3 -> ℤ` embedded into `ℝ^3`. -/
def intVec3R (x : Fin 3 → ℤ) : Fin 3 → ℝ := fun a => (x a : ℝ)

private lemma deltaCCR3_lattice_eq_zero (L : ℕ) (hL : 0 < L) (ω : (Fin 3 → Fin L) → ℝ)
    (hω_sym : ∀ m, ω (negFin3Equiv L hL m) = ω m) (x : Fin 3 → ℤ) :
    deltaCCR3 L ω (intVec3R x) = 0 := by
  have hneg_k_exp : ∀ (m : Fin 3 → Fin L),
      Complex.exp (Complex.I * ((Core.dot3R (kGrid3 L (negFin3Equiv L hL m)) (intVec3R x) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ)) := by
    intro m
    have hax : ∀ a : Fin 3,
        Complex.exp (Complex.I * ((kGrid3 L (negFin3Equiv L hL m) a * intVec3R x a : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((kGrid3 L m a * intVec3R x a : ℝ) : ℂ)) := by
      intro a
      rw [kGrid3, negFin3Equiv_apply]
      simp only [negFinEquiv, Equiv.coe_fn_mk, kGrid3, intVec3R]
      by_cases hm0 : (m a).val = 0
      · simp [hm0]
      · have hlt : L - (m a).val < L := by have := (m a).isLt; omega
        rw [Nat.mod_eq_of_lt hlt]
        have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
        have hcast : ((L - (m a).val : ℕ) : ℝ) = (L : ℝ) - ((m a).val : ℝ) :=
          Nat.cast_sub (m a).isLt.le
        rw [hcast]
        have hsplit : Complex.I *
              (((2 * Real.pi * ((L : ℝ) - ((m a).val : ℝ)) / (L : ℝ)) * (x a : ℝ) : ℝ) : ℂ) =
            ((x a : ℂ) * (2 * Real.pi * Complex.I)) +
              (-Complex.I * (((2 * Real.pi * ((m a).val : ℝ) / (L : ℝ)) * (x a : ℝ) : ℝ) : ℂ)) := by
          push_cast; field_simp [hLne]; ring
        rw [hsplit, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨x a, by ring⟩, one_mul]
    simp only [Core.dot3R, Fin.sum_univ_three, Complex.ofReal_add, mul_add, Complex.exp_add, hax]
  have hneg_k_exp_neg : ∀ (m : Fin 3 → Fin L),
      Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 L (negFin3Equiv L hL m)) (intVec3R x) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ)) := by
    intro m
    have h2 := congrArg (·⁻¹) (hneg_k_exp m)
    rw [← Complex.exp_neg, ← Complex.exp_neg] at h2
    convert h2 using 2 <;> ring
  set S := ∑ m : Fin 3 → Fin L,
    if ω m = 0 then (0 : ℂ)
    else ((1 / (2 * ω m) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ)))
  have hS_neg : S = -S := by
    have hcomp := Equiv.sum_comp (negFin3Equiv L hL) (fun m =>
      if ω m = 0 then (0 : ℂ)
      else ((1 / (2 * ω m) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ))))
    dsimp only [S]
    nth_rw 1 [← hcomp]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hω_sym m, hneg_k_exp m, hneg_k_exp_neg m]
    split_ifs <;> ring
  have hS0 : S = 0 := by
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = S + (-S) := by nth_rw 2 [hS_neg]
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  unfold deltaCCR3
  rw [show (∑ m : Fin 3 → Fin L,
    if ω m = 0 then (0 : ℂ)
    else ((1 / (2 * ω m) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 L m) (intVec3R x) : ℝ) : ℂ)))) = S from rfl,
    hS0, mul_zero]

private lemma omegaFCC_neg_symm (L : ℕ) (hL : 0 < L) (m : Fin 3 → Fin L) :
    Photon.omegaFCC (kGrid3 L (negFin3Equiv L hL m) 0)
        (kGrid3 L (negFin3Equiv L hL m) 1) (kGrid3 L (negFin3Equiv L hL m) 2) =
      Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2) := by
  have hcos : ∀ a : Fin 3,
      Real.cos (kGrid3 L (negFin3Equiv L hL m) a) = Real.cos (kGrid3 L m a) := by
    intro a
    rw [kGrid3, negFin3Equiv_apply]
    simp only [negFinEquiv, Equiv.coe_fn_mk, kGrid3]
    by_cases hm0 : (m a).val = 0
    · simp [hm0]
    · have hlt : L - (m a).val < L := by have := (m a).isLt; omega
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (m a).isLt.le]
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [show 2 * Real.pi * ((L : ℝ) - ((m a).val : ℝ)) / (L : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((m a).val : ℝ) / (L : ℝ) by field_simp [hLne]]
      rw [Real.cos_two_pi_sub]
  have hcf := QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  unfold Photon.omegaFCC
  rw [hcf, hcf, hcos 0, hcos 1, hcos 2]

private lemma fcc_L4_wrong_car_110 :
    deltaCAR3 4
      (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
      (intVec3R ![1, 1, 0]) = (((2 * Real.sqrt 2 - 3) / 64 : ℝ) : ℂ) ∧
    deltaCAR3 4
      (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
      (intVec3R ![1, 1, 0]) ≠ 0 := by
  have hcf := QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation.2.2.1
  have h_eadd : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := fun θ => by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hk_vals : ∀ j : Fin 4,
      Real.cos (kGrid3 4 (fun _ => j) 0) = (![1, 0, -1, 0] : Fin 4 → ℝ) j ∧
      Real.sin (kGrid3 4 (fun _ => j) 0) = (![0, 1, 0, -1] : Fin 4 → ℝ) j := by
    intro j
    fin_cases j <;> simp [kGrid3]
    · rw [show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · rw [show (2 * Real.pi * 2 / 4 : ℝ) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
      norm_num
    · rw [show (2 * Real.pi * 3 / 4 : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
  have hterm : ∀ m : Fin 3 → Fin 4,
      (if Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) = 0 then (0 : ℂ)
      else ((1 / (2 * Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2)) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((Core.dot3R (kGrid3 4 m) (intVec3R ![1, 1, 0]) : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((Core.dot3R (kGrid3 4 m) (intVec3R ![1, 1, 0]) : ℝ) : ℂ)))) =
      (((if 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) = 0
        then (0 : ℝ)
        else Real.cos (kGrid3 4 m 0 + kGrid3 4 m 1) /
          Real.sqrt (3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))) : ℝ) : ℂ) := by
    intro m
    have hdot : Core.dot3R (kGrid3 4 m) (intVec3R ![1, 1, 0]) = kGrid3 4 m 0 + kGrid3 4 m 1 := by
      simp [Core.dot3R, intVec3R, Fin.sum_univ_three]
    rw [hdot, h_eadd]
    have hd_nn : 0 ≤ 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) := by
      rw [hcf]
      have ha := Real.abs_cos_le_one (kGrid3 4 m 0)
      have hb := Real.abs_cos_le_one (kGrid3 4 m 1)
      have hc := Real.abs_cos_le_one (kGrid3 4 m 2)
      have hab : Real.cos (kGrid3 4 m 0) * Real.cos (kGrid3 4 m 1) ≤ 1 := by
        nlinarith [abs_le.mp ha, abs_le.mp hb]
      have hac : Real.cos (kGrid3 4 m 0) * Real.cos (kGrid3 4 m 2) ≤ 1 := by
        nlinarith [abs_le.mp ha, abs_le.mp hc]
      have hbc : Real.cos (kGrid3 4 m 1) * Real.cos (kGrid3 4 m 2) ≤ 1 := by
        nlinarith [abs_le.mp hb, abs_le.mp hc]
      linarith
    have hom_zero : Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) = 0 ↔
        3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) = 0 := by
      unfold Photon.omegaFCC
      rw [Real.sqrt_eq_zero hd_nn]
    by_cases hz : 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) = 0
    · simp [hom_zero.mpr hz, hz]
    · have hsq_ne : Real.sqrt (3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hd_nn (Ne.symm hz))
      have hnz : Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) ≠ 0 :=
        fun h => hz (hom_zero.mp h)
      simp only [hnz, hz, ↓reduceIte]
      unfold Photon.omegaFCC
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp [hsq_ne]
  have hsum_real :
      (∑ m : Fin 3 → Fin 4,
        if 3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2) = 0
        then (0 : ℝ)
        else Real.cos (kGrid3 4 m 0 + kGrid3 4 m 1) /
          Real.sqrt (3 * QuantumMotionAndTunnelling.fccDisp (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))) =
      2 * Real.sqrt 2 - 3 := by
    let e : (Fin 3 → Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4) :=
      ⟨fun m => (m 0, m 1, m 2), fun t => ![t.1, t.2.1, t.2.2],
        fun m => by ext a; fin_cases a <;> rfl, fun ⟨_, _, _⟩ => rfl⟩
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, hcf]
    have hcos_grid : ∀ (a b c : Fin 4) (idx : Fin 3),
        Real.cos (kGrid3 4 ![a, b, c] idx) =
          (![1, 0, -1, 0] : Fin 4 → ℝ) (![a, b, c] idx) := by
      intro a b c idx
      have hk := (hk_vals (![a, b, c] idx)).1
      simpa [kGrid3] using hk
    have hsin_grid : ∀ (a b c : Fin 4) (idx : Fin 3),
        Real.sin (kGrid3 4 ![a, b, c] idx) =
          (![0, 1, 0, -1] : Fin 4 → ℝ) (![a, b, c] idx) := by
      intro a b c idx
      have hk := (hk_vals (![a, b, c] idx)).2
      simpa [kGrid3] using hk
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2_inv' : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    let term : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
      let ca := (![1, 0, -1, 0] : Fin 4 → ℝ) a
      let cb := (![1, 0, -1, 0] : Fin 4 → ℝ) b
      let cc := (![1, 0, -1, 0] : Fin 4 → ℝ) c
      let sa := (![0, 1, 0, -1] : Fin 4 → ℝ) a
      let sb := (![0, 1, 0, -1] : Fin 4 → ℝ) b
      let d := 3 * (1 - (1 / 3 : ℝ) * (ca * cb + ca * cc + cb * cc))
      if d = 0 then 0 else (ca * cb - sa * sb) / Real.sqrt d
    have hsum_term :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          if 3 * (1 - (1 / 3 : ℝ) *
              (Real.cos (kGrid3 4 ![a, b, c] 0) * Real.cos (kGrid3 4 ![a, b, c] 1) +
               Real.cos (kGrid3 4 ![a, b, c] 0) * Real.cos (kGrid3 4 ![a, b, c] 2) +
               Real.cos (kGrid3 4 ![a, b, c] 1) * Real.cos (kGrid3 4 ![a, b, c] 2))) = 0
          then (0 : ℝ)
          else Real.cos (kGrid3 4 ![a, b, c] 0 + kGrid3 4 ![a, b, c] 1) /
            Real.sqrt (3 * (1 - (1 / 3 : ℝ) *
              (Real.cos (kGrid3 4 ![a, b, c] 0) * Real.cos (kGrid3 4 ![a, b, c] 1) +
               Real.cos (kGrid3 4 ![a, b, c] 0) * Real.cos (kGrid3 4 ![a, b, c] 2) +
               Real.cos (kGrid3 4 ![a, b, c] 1) * Real.cos (kGrid3 4 ![a, b, c] 2))))) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, term a b c := by
      simp_rw [Real.cos_add, hcos_grid, hsin_grid]
      rfl
    have hinner : ∀ a b : Fin 4,
        (∑ c : Fin 4, term a b c) =
          if a = 0 ∧ b = 0 then Real.sqrt 2 + 1 / 2
          else if a = 2 ∧ b = 2 then Real.sqrt 2 + 1 / 2
          else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then -2
          else if (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 3) then -(4 / Real.sqrt 3)
          else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 4 / Real.sqrt 3
          else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        (simp only [term, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
         norm_num [hs4, hs2_inv'])
      all_goals ring
    rw [hsum_term]
    simp_rw [hinner]
    simp only [Fin.sum_univ_four]
    norm_num
    ring
  have hval : deltaCAR3 4
      (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
      (intVec3R ![1, 1, 0]) = (((2 * Real.sqrt 2 - 3) / 64 : ℝ) : ℂ) := by
    unfold deltaCAR3
    simp_rw [hterm, ← Complex.ofReal_sum, hsum_real, ← Complex.ofReal_mul]
    congr 1; norm_num; ring
  have hnz : deltaCAR3 4
      (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
      (intVec3R ![1, 1, 0]) ≠ 0 := by
    rw [hval]
    intro h0
    have hr := Complex.ofReal_injective (by simpa using h0 : (((2 * Real.sqrt 2 - 3) / 64 : ℝ) : ℂ) = (0 : ℝ))
    have h2 : 2 * Real.sqrt 2 = 3 := by linarith
    have hsq := congrArg (· ^ 2) h2
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
  exact ⟨hval, hnz⟩

private lemma dirac_microcausality_laws :
    (∀ (L : ℕ) (hL : 0 < L) (dx : Fin L),
      dirac1D_CAR_t0 L dx = (if dx = ⟨0, hL⟩ then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0)) ∧
    (∀ (L : ℕ) (hL : 0 < L) (dx : Fin 3 → Fin L),
      fccDirac_CAR_t0 L dx =
        (if dx = (fun _ => ⟨0, hL⟩) then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else 0)) ∧
    (∀ m : ℝ,
      dirac1D_CCR_t0 4 m 1 0 1 = Complex.I / (2 * (Real.sqrt (1 + m ^ 2) : ℂ)) ∧
      dirac1D_CCR_t0 4 m 1 ≠ 0) ∧
    (∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
      0 < (fccDirac_CCR_t0 4 r4 m ![1, 1, 0] (0, 0) (1, 1)).re ∧
      fccDirac_CCR_t0 4 r4 m ![1, 1, 0] ≠ 0) := by
  have h1D_car : ∀ (L : ℕ) (hL : 0 < L) (dx : Fin L),
      dirac1D_CAR_t0 L dx = (if dx = ⟨0, hL⟩ then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) := by
    intro L hL dx
    unfold dirac1D_CAR_t0
    rw [← Finset.sum_smul, fin_fourier_orthog hL dx]
    by_cases hdx : dx = ⟨0, hL⟩
    · simp only [hdx, ↓reduceIte, smul_smul]
      have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      simp [hLne]
    · simp [hdx]
  have h3D_car : ∀ (L : ℕ) (hL : 0 < L) (dx : Fin 3 → Fin L),
      fccDirac_CAR_t0 L dx =
        (if dx = (fun _ => ⟨0, hL⟩) then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else 0) := by
    intro L hL dx
    unfold fccDirac_CAR_t0
    rw [← Finset.sum_smul]
    have hsplit : ∀ m : Fin 3 → Fin L,
        Complex.exp (Complex.I * ((∑ a : Fin 3, kGrid3 L m a * ((dx a).val : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((kGrid1 L (m 0) * ((dx 0).val : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((kGrid1 L (m 1) * ((dx 1).val : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((kGrid1 L (m 2) * ((dx 2).val : ℝ) : ℝ) : ℂ)) := by
      intro m
      simp only [Fin.sum_univ_three, Complex.ofReal_add, mul_add, Complex.exp_add]
      rfl
    simp_rw [hsplit]
    rw [pi3_sum_prod
        (fun j => Complex.exp (Complex.I * ((kGrid1 L j * ((dx 0).val : ℝ) : ℝ) : ℂ)))
        (fun j => Complex.exp (Complex.I * ((kGrid1 L j * ((dx 1).val : ℝ) : ℝ) : ℂ)))
        (fun j => Complex.exp (Complex.I * ((kGrid1 L j * ((dx 2).val : ℝ) : ℝ) : ℂ))),
      fin_fourier_orthog hL (dx 0), fin_fourier_orthog hL (dx 1),
      fin_fourier_orthog hL (dx 2)]
    by_cases hdx : dx = (fun _ => ⟨0, hL⟩)
    · simp only [hdx, ↓reduceIte, smul_smul]
      have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hc : ((1 / (L : ℝ) ^ 3 : ℝ) : ℂ) * ((L : ℂ) * (L : ℂ) * (L : ℂ)) = 1 := by
        push_cast; field_simp [hLne]
      rw [hc, one_smul]
    · have hne : dx 0 ≠ ⟨0, hL⟩ ∨ dx 1 ≠ ⟨0, hL⟩ ∨ dx 2 ≠ ⟨0, hL⟩ := by
        by_contra hnot
        push Not at hnot
        apply hdx
        ext a; fin_cases a <;> simp [hnot]
      simp only [hdx, ↓reduceIte]
      rcases hne with h | h | h <;> simp [h]
  have h1D_ccr : ∀ m : ℝ,
      dirac1D_CCR_t0 4 m 1 0 1 = Complex.I / (2 * (Real.sqrt (1 + m ^ 2) : ℂ)) ∧
      dirac1D_CCR_t0 4 m 1 ≠ 0 := by
    intro m
    have hk_vals : ∀ j : Fin 4,
        kGrid1 4 j = (![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2] : Fin 4 → ℝ) j := by
      intro j; fin_cases j <;> simp [kGrid1] <;> ring
    have h01 : dirac1D_CCR_t0 4 m 1 0 1 = Complex.I / (2 * (Real.sqrt (1 + m ^ 2) : ℂ)) := by
      unfold dirac1D_CCR_t0
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_four,
        smul_eq_mul, dirac1D_H, dirac1D_omega, hk_vals, Fin.val_one, Nat.cast_one, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
        rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add]
        simp [Real.cos_pi, Real.sin_pi, Real.sin_pi_div_two]
      have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add]
        simp [Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]
      have h3 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
        rw [show Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) = ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc3, hs3]
        simp
      simp only [Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two, hs3, h1, h3]
      norm_num
      have hrt : (Real.sqrt (1 + m ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      field_simp [hrt]
      ring
    have hnz : dirac1D_CCR_t0 4 m 1 ≠ 0 := by
      intro h0
      have h01z := congrFun (congrFun h0 0) 1
      rw [h01, Matrix.zero_apply] at h01z
      have hrt : (2 * (Real.sqrt (1 + m ^ 2) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))
      rw [div_eq_zero_iff] at h01z
      rcases h01z with hI | hd
      · exact Complex.I_ne_zero hI
      · exact hrt hd
    exact ⟨h01, hnz⟩
  have h3D_ccr : ∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
      0 < (fccDirac_CCR_t0 4 r4 m ![1, 1, 0] (0, 0) (1, 1)).re ∧
      fccDirac_CCR_t0 4 r4 m ![1, 1, 0] ≠ 0 := by
    intro r4 m hr4 hm
    have hprod0 : SpinorAndDirac.t10_4 * SpinorAndDirac.t11_4 * SpinorAndDirac.t12_4 =
        Core.giC (-((SpinorAndDirac.matI2Z ⊗ₖ SpinorAndDirac.matJ2Z) *
          (SpinorAndDirac.matSZZ ⊗ₖ SpinorAndDirac.matSZZ) *
          (SpinorAndDirac.matSXZ ⊗ₖ SpinorAndDirac.matI2Z))) 0 := by
      simp only [SpinorAndDirac.t10_4, SpinorAndDirac.t11_4, SpinorAndDirac.t12_4,
        Core.giC_mul, Matrix.zero_mul, Matrix.mul_zero, zero_sub, add_zero, sub_zero]
    have he0 : (-((SpinorAndDirac.matI2Z ⊗ₖ SpinorAndDirac.matJ2Z) *
        (SpinorAndDirac.matSZZ ⊗ₖ SpinorAndDirac.matSZZ) *
        (SpinorAndDirac.matSXZ ⊗ₖ SpinorAndDirac.matI2Z))) (0, 0) (1, 1) = -1 := by decide
    have ha0 : FCCDiracWalk3D.diracAlpha 0 (0, 0) (1, 1) = -Complex.I := by
      rw [FCCDiracWalk3D.diracAlpha, SpinorAndDirac.K_boost]
      rw [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul,
        Matrix.smul_apply, smul_eq_mul, hprod0]
      simp only [Core.giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.zero_apply, smul_eq_mul, he0]
      norm_num
    have he1 : (SpinorAndDirac.matI2Z ⊗ₖ SpinorAndDirac.matJ2Z) (0, 0) (1, 1) = 0 := by decide
    have ha1 : FCCDiracWalk3D.diracAlpha 1 (0, 0) (1, 1) = 0 := by
      rw [FCCDiracWalk3D.diracAlpha, SpinorAndDirac.K_boost]
      rw [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul,
        Matrix.smul_apply, smul_eq_mul, SpinorAndDirac.t10_4]
      simp only [Core.giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.zero_apply, smul_eq_mul, he1]
      norm_num
    have hprod2 : SpinorAndDirac.t10_4 * SpinorAndDirac.t11_4 =
        Core.giC 0 ((SpinorAndDirac.matI2Z ⊗ₖ SpinorAndDirac.matJ2Z) *
          (SpinorAndDirac.matSZZ ⊗ₖ SpinorAndDirac.matSZZ)) := by
      simp only [SpinorAndDirac.t10_4, SpinorAndDirac.t11_4,
        Core.giC_mul, Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero]
    have he2 : ((SpinorAndDirac.matI2Z ⊗ₖ SpinorAndDirac.matJ2Z) *
        (SpinorAndDirac.matSZZ ⊗ₖ SpinorAndDirac.matSZZ)) (0, 0) (1, 1) = 0 := by decide
    have ha2 : FCCDiracWalk3D.diracAlpha 2 (0, 0) (1, 1) = 0 := by
      rw [FCCDiracWalk3D.diracAlpha, SpinorAndDirac.K_boost]
      rw [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul,
        Matrix.smul_apply, smul_eq_mul, hprod2]
      simp only [Core.giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.zero_apply, smul_eq_mul, he2]
      norm_num
    have heb : (SpinorAndDirac.matI2Z ⊗ₖ SpinorAndDirac.matSZZ) (0, 0) (1, 1) = 0 := by decide
    have hbeta : FCCDiracWalk3D.diracBeta (0, 0) (1, 1) = 0 := by
      rw [FCCDiracWalk3D.diracBeta, SpinorAndDirac.gamma0_p]
      simp only [Core.giC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.zero_apply, smul_eq_mul, heb]
      norm_num
    have hH_entry : ∀ k : Fin 3 → ℝ,
        FCCDiracWalk3D.H_FCC_W4 r4 m k (0, 0) (1, 1) = -Complex.I * (FCCDiracWalk3D.fccSinVec k 0 : ℂ) := by
      intro k
      simp only [FCCDiracWalk3D.H_FCC_W4, Matrix.add_apply, Matrix.smul_apply,
        Fin.sum_univ_three, smul_eq_mul, ha0, ha1, ha2, hbeta, mul_zero, add_zero]
      ring
    have hre_entry : (fccDirac_CCR_t0 4 r4 m ![1, 1, 0] (0, 0) (1, 1)).re =
        (1 / (4 : ℝ) ^ 3) * ∑ j : Fin 3 → Fin 4,
          (FCCDiracWalk3D.fccSinVec (kGrid3 4 j) 0 * Real.sin (kGrid3 4 j 0 + kGrid3 4 j 1)) /
            FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j) := by
      unfold fccDirac_CCR_t0
      simp only [Matrix.smul_apply, Matrix.sum_apply, hH_entry, smul_eq_mul]
      have hsc : ∀ z : ℂ, (((1 / ((4 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) * z).re = (1 / (4 : ℝ) ^ 3) * z.re := by
        intro z
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        norm_num
      rw [hsc, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : (∑ a : Fin 3, kGrid3 4 j a * ((![(1 : Fin 4), 1, 0] a).val : ℝ)) =
          kGrid3 4 j 0 + kGrid3 4 j 1 := by
        simp [Fin.sum_univ_three]
      rw [harg, show Complex.I * ((kGrid3 4 j 0 + kGrid3 4 j 1 : ℝ) : ℂ) =
          ((kGrid3 4 j 0 + kGrid3 4 j 1 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hdiv : ((Real.cos (kGrid3 4 j 0 + kGrid3 4 j 1) : ℂ) +
            (Real.sin (kGrid3 4 j 0 + kGrid3 4 j 1) : ℂ) * Complex.I) /
            (FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j) : ℂ) *
            (-Complex.I * (FCCDiracWalk3D.fccSinVec (kGrid3 4 j) 0 : ℂ)) =
          (((FCCDiracWalk3D.fccSinVec (kGrid3 4 j) 0 *
            Real.sin (kGrid3 4 j 0 + kGrid3 4 j 1) /
            FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j) : ℝ) : ℂ)) +
          Complex.I * (((-(FCCDiracWalk3D.fccSinVec (kGrid3 4 j) 0 *
            Real.cos (kGrid3 4 j 0 + kGrid3 4 j 1) /
            FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j)) : ℝ) : ℂ)) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hE_ne : (FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j) : ℂ) ≠ 0 := by
          apply Complex.ofReal_ne_zero.mpr
          unfold FCCDiracWalk3D.fccEnergyW4 FCCDiracWalk3D.fccDispSqW4
          apply Real.sqrt_ne_zero'.mpr
          have h1 : 0 ≤ ∑ i : Fin 3, FCCDiracWalk3D.fccSinVec (kGrid3 4 j) i ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hw_nn : 0 ≤ FCCDiracWalk3D.fccWilson4 r4 (kGrid3 4 j) := by
            unfold FCCDiracWalk3D.fccWilson4
            exact mul_nonneg hr4 (sq_nonneg _)
          have hm_pos : 0 < (m + FCCDiracWalk3D.fccWilson4 r4 (kGrid3 4 j)) ^ 2 :=
            sq_pos_of_pos (by linarith)
          linarith
        simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul]
        field_simp [hE_ne]
        linear_combination -(FCCDiracWalk3D.fccSinVec (kGrid3 4 j) 0 : ℂ) *
          (Real.sin (kGrid3 4 j 0 + kGrid3 4 j 1) : ℂ) * hI2
      rw [hdiv]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hE_pos : ∀ k : Fin 3 → ℝ, 0 < FCCDiracWalk3D.fccEnergyW4 r4 m k := by
      intro k
      unfold FCCDiracWalk3D.fccEnergyW4 FCCDiracWalk3D.fccDispSqW4
      apply Real.sqrt_pos.mpr
      have h1 : 0 ≤ ∑ i : Fin 3, FCCDiracWalk3D.fccSinVec k i ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hw_nn : 0 ≤ FCCDiracWalk3D.fccWilson4 r4 k := by
        unfold FCCDiracWalk3D.fccWilson4
        exact mul_nonneg hr4 (sq_nonneg _)
      have hm_pos : 0 < (m + FCCDiracWalk3D.fccWilson4 r4 k) ^ 2 :=
        sq_pos_of_pos (by linarith)
      linarith
    have hsin0_eq : ∀ k : Fin 3 → ℝ,
        FCCDiracWalk3D.fccSinVec k 0 = (1 / 2 : ℝ) * Real.sin (k 0) * (Real.cos (k 1) + Real.cos (k 2)) := by
      intro k
      simp only [FCCDiracWalk3D.fccSinVec, Fin.sum_univ_six, FCCDiracWalk3D.fccEdge6,
        Core.dot3R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hs1 : Real.sin (k 0 * 1 + k 1 * 1 + k 2 * 0) + Real.sin (k 0 * 1 + k 1 * (-1) + k 2 * 0) =
          2 * Real.sin (k 0) * Real.cos (k 1) := by
        rw [show k 0 * 1 + k 1 * 1 + k 2 * 0 = k 0 + k 1 by ring,
          show k 0 * 1 + k 1 * (-1) + k 2 * 0 = k 0 - k 1 by ring,
          Real.sin_add, Real.sin_sub]
        ring
      have hs2 : Real.sin (k 0 * 1 + k 1 * 0 + k 2 * 1) + Real.sin (k 0 * 1 + k 1 * 0 + k 2 * (-1)) =
          2 * Real.sin (k 0) * Real.cos (k 2) := by
        rw [show k 0 * 1 + k 1 * 0 + k 2 * 1 = k 0 + k 2 by ring,
          show k 0 * 1 + k 1 * 0 + k 2 * (-1) = k 0 - k 2 by ring,
          Real.sin_add, Real.sin_sub]
        ring
      linarith
    have hk4_vals : ∀ q : Fin 4,
        (kGrid3 4 (fun _ => q) 0 = (![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2] : Fin 4 → ℝ) q) ∧
        (Real.sin (kGrid3 4 (fun _ => q) 0) = (![0, 1, 0, -1] : Fin 4 → ℝ) q) ∧
        (Real.cos (kGrid3 4 (fun _ => q) 0) = (![1, 0, -1, 0] : Fin 4 → ℝ) q) := by
      have hk0 : kGrid3 4 (fun _ => (0 : Fin 4)) 0 = 0 := by simp [kGrid3]
      have hk1 : kGrid3 4 (fun _ => (1 : Fin 4)) 0 = Real.pi / 2 := by simp [kGrid3]; ring
      have hk2 : kGrid3 4 (fun _ => (2 : Fin 4)) 0 = Real.pi := by simp [kGrid3]; ring
      have hk3 : kGrid3 4 (fun _ => (3 : Fin 4)) 0 = Real.pi + Real.pi / 2 := by simp [kGrid3]; ring
      intro q
      fin_cases q
      · simp [hk0]
      · simp [hk1]
      · simp [hk2]
      · simp [hk3, Real.sin_add, Real.cos_add]; ring
    have hterm_nn : ∀ j : Fin 3 → Fin 4,
        0 ≤ (FCCDiracWalk3D.fccSinVec (kGrid3 4 j) 0 *
          Real.sin (kGrid3 4 j 0 + kGrid3 4 j 1)) /
          FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j) := by
      intro j
      refine div_nonneg ?_ (hE_pos _).le
      rw [hsin0_eq, Real.sin_add]
      have h0 := hk4_vals (j 0)
      have h1 := hk4_vals (j 1)
      have h2 := hk4_vals (j 2)
      have hk0 : kGrid3 4 j 0 = kGrid3 4 (fun _ => j 0) 0 := rfl
      have hk1 : kGrid3 4 j 1 = kGrid3 4 (fun _ => j 1) 0 := rfl
      have hk2 : kGrid3 4 j 2 = kGrid3 4 (fun _ => j 2) 0 := rfl
      rw [hk0, hk1, hk2, h0.2.1, h0.2.2, h1.2.1, h1.2.2, h2.2.2]
      set s0 := (![0, 1, 0, -1] : Fin 4 → ℝ) (j 0)
      set c0 := (![1, 0, -1, 0] : Fin 4 → ℝ) (j 0)
      set c1 := (![1, 0, -1, 0] : Fin 4 → ℝ) (j 1)
      set s1 := (![0, 1, 0, -1] : Fin 4 → ℝ) (j 1)
      set c2 := (![1, 0, -1, 0] : Fin 4 → ℝ) (j 2)
      have hsc0 : s0 * c0 = 0 := by
        have hq : ∀ q : Fin 4, (![0, 1, 0, -1] : Fin 4 → ℝ) q * (![1, 0, -1, 0] : Fin 4 → ℝ) q = 0 := by
          intro q; fin_cases q <;> norm_num
        exact hq (j 0)
      have hc12 : 0 ≤ c1 * (c1 + c2) := by
        have habs2 : |c2| ≤ 1 := by
          have hq : ∀ q : Fin 4, |((![1, 0, -1, 0] : Fin 4 → ℝ) q)| ≤ 1 := by
            intro q; fin_cases q <;> norm_num
          exact hq (j 2)
        have hsq1 : c1 = 0 ∨ c1 ^ 2 = 1 := by
          have hq : ∀ q : Fin 4, (![1, 0, -1, 0] : Fin 4 → ℝ) q = 0 ∨
              (![1, 0, -1, 0] : Fin 4 → ℝ) q ^ 2 = 1 := by
            intro q; fin_cases q <;> norm_num
          exact hq (j 1)
        rcases hsq1 with hzero | hsq
        · rw [hzero, zero_mul]
        · have hle := abs_le.mp habs2
          rcases sq_eq_one_iff.mp hsq with h1p | h1m <;> nlinarith [hle.1, hle.2]
      calc (1 / 2 : ℝ) * s0 * (c1 + c2) * (s0 * c1 + c0 * s1)
          = (1 / 2 : ℝ) * s0 ^ 2 * (c1 * (c1 + c2)) + (1 / 2 : ℝ) * (c1 + c2) * s1 * (s0 * c0) := by ring
        _ = (1 / 2 : ℝ) * s0 ^ 2 * (c1 * (c1 + c2)) := by rw [hsc0, mul_zero, add_zero]
        _ ≥ 0 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s0)) hc12
    let j0 : Fin 3 → Fin 4 := ![1, 0, 0]
    have hj0_pos : 0 < (FCCDiracWalk3D.fccSinVec (kGrid3 4 j0) 0 *
        Real.sin (kGrid3 4 j0 0 + kGrid3 4 j0 1)) /
        FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j0) := by
      refine div_pos ?_ (hE_pos _)
      rw [hsin0_eq, Real.sin_add]
      have h0 := hk4_vals 1
      have h1 := hk4_vals 0
      have hk0 : kGrid3 4 j0 0 = kGrid3 4 (fun _ => 1) 0 := rfl
      have hk1 : kGrid3 4 j0 1 = kGrid3 4 (fun _ => 0) 0 := rfl
      have hk2 : kGrid3 4 j0 2 = kGrid3 4 (fun _ => 0) 0 := rfl
      rw [hk0, hk1, hk2, h0.2.1, h0.2.2, h1.2.1, h1.2.2]
      norm_num
    have hsum_pos : 0 < ∑ j : Fin 3 → Fin 4,
        (FCCDiracWalk3D.fccSinVec (kGrid3 4 j) 0 * Real.sin (kGrid3 4 j 0 + kGrid3 4 j 1)) /
          FCCDiracWalk3D.fccEnergyW4 r4 m (kGrid3 4 j) :=
      lt_of_lt_of_le hj0_pos (Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ j0))
    have hre_pos : 0 < (fccDirac_CCR_t0 4 r4 m ![1, 1, 0] (0, 0) (1, 1)).re := by
      rw [hre_entry]
      exact mul_pos (by norm_num) hsum_pos
    have hnz : fccDirac_CCR_t0 4 r4 m ![1, 1, 0] ≠ 0 := by
      intro h0
      have he := congrArg Complex.re (congrFun (congrFun h0 (0, 0)) (1, 1))
      rw [Matrix.zero_apply, Complex.zero_re] at he
      linarith
    exact ⟨hre_pos, hnz⟩
  exact ⟨h1D_car, h3D_car, h1D_ccr, h3D_ccr⟩

/-- **Headline Section 2 Theorem (`CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase`, `CRY-163`, `shape, not a result`):**
1. **Spin-`1/2` Dirac Fock Dichotomy (`omega > 0`):** Single-species fermionic `CAR` (`bFermi, dFermi`) gives
   `b^2 = d^2 = 0` and positive-semidefinite spectrum `{0, omega, omega, 2 omega}` (`0 <= expVal H_CAR psi`);
   wrong positive-norm bosonic `CCR` (`[b, b^dag] = [d, d^dag] = 1`) has `E_CCR(n_b, n_d) = omega (n_b - n_d)`
   unbounded below; recursive flipped-sign ghost norm recurrence (`ghostNorm (n+1) = -(n+1) ghostNorm n`)
   gives `ghostNorm n = (-1)^n n! < 0` for EVERY odd occupation `n`.
2. **Spin-`0` / Spin-`1` (`FCC12` `ttPol5`) Microcausality Obstruction:** General finite-BZ bosonic `CCR`
   `deltaCCR3` (and `FCC12` `ttPol5` `photonCCR3`) vanishes identically for ALL lattice separations by
   `k -> -k` symmetry (`omega(-k) = omega(k)`), whereas wrong fermionic `CAR` `deltaCAR3` on `FCC`
   `L = 4` at nearest neighbor `sep = (1, 1, 0)` equals `(2 sqrt 2 - 3) / 64 != 0`.
3. **Spin-`1/2` Dirac Microcausality Obstruction:** Fermionic `CAR` vanishes identically (`= 0`) for
   all `dx != 0` in both `1+1D` (`dirac1D_CAR_t0`) and `3+1D` `FCC` (`fccDirac_CAR_t0`), whereas wrong
   positive-norm bosonic `CCR` breaks spacelike microcausality at nearest neighbor (`i / (2 sqrt(1 + m^2)) != 0`
   in `1+1D` `L = 4`, and strictly positive real part at `(1, 1, 0)` in `3+1D` `FCC` `H_FCC_W4` `L = 4`
   for ALL `r4 >= 0, m > 0`).
4. **Exact `2 pi` Rotation Phase `(-1)^{2s}`:** `E_{12}` `(U64 10 * U64 11)^3 = -1` and `R_SG_E12 n (2*pi) = -1`
   and quaternionic `E_1` `SU(2)` at `2*pi` equal `-1`, whereas `SO(3)` spin-`1` `rotZ3 (2*pi) = 1`
   and `FCC12` `ttPol5` / `rotZ4 (2*pi) = 1`. -/
theorem CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase :
    (∀ ω : ℝ, 0 < ω →
      ((bFermi * bFermiᴴ + bFermiᴴ * bFermi = 1 ∧
        dFermi * dFermiᴴ + dFermiᴴ * dFermi = 1 ∧
        bFermi * bFermi = 0 ∧ dFermi * dFermi = 0) ∧
        H_CAR_fock ω = Matrix.diagonal ![0, (ω : ℂ), (ω : ℂ), (2 * ω : ℂ)] ∧
        (∀ ψ : Fin 4 → ℂ, 0 ≤ Core.expVal (H_CAR_fock ω) ψ)) ∧
      ((∀ ψ : BoseDiracFock,
          bAnnBose (bDagBose ψ) - bDagBose (bAnnBose ψ) = ψ ∧
          dAnnBose (dDagBose ψ) - dDagBose (dAnnBose ψ) = ψ) ∧
        (∀ nb nd : ℕ, H_CCR_std ω (ketBose nb nd) =
          ((ω * ((nb : ℝ) - (nd : ℝ)) : ℝ) : ℂ) • ketBose nb nd) ∧
        (∀ B : ℝ, ∃ nd : ℕ, ω * ((0 : ℝ) - (nd : ℝ)) < B)) ∧
      ((∀ n : ℕ, ghostNorm (n + 1) = -((n + 1 : ℕ) : ℝ) * ghostNorm n) ∧
        (∀ n : ℕ, ghostNorm n = (-1 : ℝ) ^ n * (Nat.factorial n : ℝ)) ∧
        ghostNorm 1 = -1 ∧
        (∀ k : ℕ, ghostNorm (2 * k + 1) < 0))) ∧
    ((∀ (L : ℕ) (hL : 0 < L) (ω : (Fin 3 → Fin L) → ℝ),
        (∀ m, ω (negFin3Equiv L hL m) = ω m) →
        ∀ (x : Fin 3 → ℤ) (i j : Fin 5),
          deltaCCR3 L ω (intVec3R x) = 0 ∧ photonCCR3 L ω (intVec3R x) i j = 0) ∧
      (∀ (L : ℕ) (_hL : 0 < L) (x : Fin 3 → ℤ) (i j : Fin 5),
        photonCCR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
          (intVec3R x) i j = 0) ∧
      ((∀ i j : Fin 5, ∑ p : Fin 2, Photon.ttPol5 p i * Photon.ttPol5 p j =
          if i = j ∧ i.val < 2 then 1 else 0) ∧
        deltaCAR3 4
          (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
          (intVec3R ![1, 1, 0]) = (((2 * Real.sqrt 2 - 3) / 64 : ℝ) : ℂ) ∧
        deltaCAR3 4
          (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
          (intVec3R ![1, 1, 0]) ≠ 0)) ∧
    ((∀ (L : ℕ) (hL : 0 < L) (dx : Fin L),
        dirac1D_CAR_t0 L dx = (if dx = ⟨0, hL⟩ then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0)) ∧
      (∀ (L : ℕ) (hL : 0 < L) (dx : Fin 3 → Fin L),
        fccDirac_CAR_t0 L dx =
          (if dx = (fun _ => ⟨0, hL⟩) then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else 0)) ∧
      (∀ m : ℝ, dirac1D_CCR_t0 4 m 1 0 1 = Complex.I / (2 * (Real.sqrt (1 + m ^ 2) : ℂ)) ∧
        dirac1D_CCR_t0 4 m 1 ≠ 0) ∧
      (∀ r4 m : ℝ, 0 ≤ r4 → 0 < m →
        0 < (fccDirac_CCR_t0 4 r4 m ![1, 1, 0] (0, 0) (1, 1)).re ∧
        fccDirac_CCR_t0 4 r4 m ![1, 1, 0] ≠ 0)) ∧
    (((SpinorAndDirac.U64 10 * SpinorAndDirac.U64 11) ^ 3 = -1 ∧
        (∀ n : Fin 3 → ℝ, Core.dot3R n n = 1 →
          DoubleSlitAndSternGerlach.R_SG_E12 n (2 * Real.pi) = -1 ∧
          DoubleSlitAndSternGerlach.R_SG_E12 n (2 * Real.pi) ≠ 1 ∧
          DoubleSlitAndSternGerlach.R_SG_E12 n (4 * Real.pi) = 1) ∧
        QuaternionicE1GravityAndHorizonWalk.biquatMat
          (fun i => (![Real.cos Real.pi, 0, 0, Real.sin Real.pi] : Fin 4 → ℝ) i) = -1) ∧
      (so3OfQuat ![Real.cos Real.pi, 0, 0, Real.sin Real.pi] = 1 ∧
        rotZ3 (2 * Real.pi) = 1 ∧
        GravitationalWaves.rotZ4 (2 * Real.pi) * GravitationalWaves.epsPlus4 *
          (GravitationalWaves.rotZ4 (2 * Real.pi))ᵀ = GravitationalWaves.epsPlus4 ∧
        GravitationalWaves.rotZ4 (2 * Real.pi) * GravitationalWaves.epsCross4 *
          (GravitationalWaves.rotZ4 (2 * Real.pi))ᵀ = GravitationalWaves.epsCross4)) := by
  have hTT_proj : ∀ i j : Fin 5, ∑ p : Fin 2, Photon.ttPol5 p i * Photon.ttPol5 p j =
      if i = j ∧ i.val < 2 then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Photon.ttPol5, DiscreteMaxwellFCC.ePlus5, DiscreteMaxwellFCC.eCross5, Fin.sum_univ_two]
  have hSG := DoubleSlitAndSternGerlach.E12_FCC12_SternGerlach_SpinQuantization_BeamSplitting_And_SequentialSG.1
  have hGW := GravitationalWaves.GravitationalWave_Helicity2_TidalRingShear_And_IsaacsonFlux.1.1
  have hbiquat_pi : QuaternionicE1GravityAndHorizonWalk.biquatMat
      (fun i => (![Real.cos Real.pi, 0, 0, Real.sin Real.pi] : Fin 4 → ℝ) i) = -1 := by
    have h0 : ((![Real.cos Real.pi, 0, 0, Real.sin Real.pi] : Fin 4 → ℝ) 0 : ℂ) = -1 := by
      simp [Real.cos_pi]
    have h1 : ((![Real.cos Real.pi, 0, 0, Real.sin Real.pi] : Fin 4 → ℝ) 1 : ℂ) = 0 := by simp
    have h2 : ((![Real.cos Real.pi, 0, 0, Real.sin Real.pi] : Fin 4 → ℝ) 2 : ℂ) = 0 := by simp
    have h3 : ((![Real.cos Real.pi, 0, 0, Real.sin Real.pi] : Fin 4 → ℝ) 3 : ℂ) = 0 := by
      simp [Real.sin_pi]
    unfold QuaternionicE1GravityAndHorizonWalk.biquatMat
    dsimp only
    rw [h0, h1, h2, h3]
    simp
  have hso3_pi : so3OfQuat ![Real.cos Real.pi, 0, 0, Real.sin Real.pi] = 1 := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [so3OfQuat, Real.cos_pi, Real.sin_pi]
  have hrotZ3_2pi : rotZ3 (2 * Real.pi) = 1 := by
    ext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp [rotZ3, Real.cos_two_pi, Real.sin_two_pi]
  have hGW_2pi : GravitationalWaves.rotZ4 (2 * Real.pi) * GravitationalWaves.epsPlus4 *
        (GravitationalWaves.rotZ4 (2 * Real.pi))ᵀ = GravitationalWaves.epsPlus4 ∧
      GravitationalWaves.rotZ4 (2 * Real.pi) * GravitationalWaves.epsCross4 *
        (GravitationalWaves.rotZ4 (2 * Real.pi))ᵀ = GravitationalWaves.epsCross4 := by
    have h4p : Real.cos (2 * (2 * Real.pi)) = 1 ∧ Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add, Real.sin_add,
        Real.cos_two_pi, Real.sin_two_pi]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [(hGW (2 * Real.pi)).1, h4p.1, h4p.2]; simp
    · rw [(hGW (2 * Real.pi)).2, h4p.1, h4p.2]; simp
  refine ⟨fun ω hω => ⟨car_fock_positivity ω hω, ccr_std_and_ghost_obstructions ω hω⟩,
    ⟨fun L hL ω hsym x i j =>
        ⟨deltaCCR3_lattice_eq_zero L hL ω hsym x,
          by simp [photonCCR3, deltaCCR3_lattice_eq_zero L hL ω hsym x]⟩,
      fun L hL x i j => by
        simp [photonCCR3,
          deltaCCR3_lattice_eq_zero L hL
            (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
            (omegaFCC_neg_symm L hL) x],
      ⟨hTT_proj, fcc_L4_wrong_car_110.1, fcc_L4_wrong_car_110.2⟩⟩,
    dirac_microcausality_laws,
    ⟨⟨hSG.1, fun n hn => ⟨(hSG.2.2 n (2 * Real.pi) 0 0 hn).2.2.2.1,
          (hSG.2.2 n (2 * Real.pi) 0 0 hn).2.2.2.2.1,
          (hSG.2.2 n (2 * Real.pi) 0 0 hn).2.2.2.2.2⟩,
        hbiquat_pi⟩,
      ⟨hso3_pi, hrotZ3_2pi, hGW_2pi.1, hGW_2pi.2⟩⟩⟩


/-! ## §3 Bell's Loopholes (`CRY-170`), Everettian Branching vs Single-Click Obstructions (`CRY-181`), & Tripartite Hayden-Preskill (`CRY-179`) -/

/-- Setting-dependent CHSH correlation sum `E(A0, B0) + E(A0, B1) + E(A1, B0) - E(A1, B1)`
with hidden-variable distribution `p (x, y) : Λ -> ℝ`. -/
def chshCorrMD {Λ : Type} [Fintype Λ]
    (p : Fin 2 × Fin 2 → Λ → ℝ) (A0 A1 B0 B1 : Λ → ℝ) : ℝ :=
  BellAndSpeedLimit.lhvCorr (p (0, 0)) A0 B0 +
  BellAndSpeedLimit.lhvCorr (p (0, 1)) A0 B1 +
  BellAndSpeedLimit.lhvCorr (p (1, 0)) A1 B0 -
  BellAndSpeedLimit.lhvCorr (p (1, 1)) A1 B1

/-- Hall (2010) common-core / setting-independent overlap deficiency
`M_overlap = 1 - ∑_λ min_{x, y} p(λ | x, y)`. Vanishes iff `p(λ | x, y)` is measurement-independent. -/
def measurementDepOverlap {Λ : Type} [Fintype Λ] (p : Fin 2 × Fin 2 → Λ → ℝ) : ℝ :=
  1 - ∑ l : Λ, min (min (p (0, 0) l) (p (0, 1) l)) (min (p (1, 0) l) (p (1, 1) l))

private lemma hall_superdeterminism_bounds {Λ : Type} [Fintype Λ]
    (p : Fin 2 × Fin 2 → Λ → ℝ) (A0 A1 B0 B1 : Λ → ℝ)
    (hp_nn : ∀ xy l, 0 ≤ p xy l) (hp_sum : ∀ xy, ∑ l : Λ, p xy l = 1)
    (hA0 : ∀ l, |A0 l| ≤ 1) (hA1 : ∀ l, |A1 l| ≤ 1)
    (hB0 : ∀ l, |B0 l| ≤ 1) (hB1 : ∀ l, |B1 l| ≤ 1) :
    |chshCorrMD p A0 A1 B0 B1| ≤ 2 + 2 * measurementDepOverlap p ∧
    (|chshCorrMD p A0 A1 B0 B1| = 2 * Real.sqrt 2 →
      Real.sqrt 2 - 1 ≤ measurementDepOverlap p ∧ (41 / 100 : ℝ) < measurementDepOverlap p) ∧
    (∀ M_L1 : ℝ,
      (∀ xy xy' : Fin 2 × Fin 2, ∑ l : Λ, |p xy l - p xy' l| ≤ M_L1) →
      |chshCorrMD p A0 A1 B0 B1| ≤ 2 + 3 * M_L1) := by
  let m : Λ → ℝ := fun l => min (min (p (0, 0) l) (p (0, 1) l)) (min (p (1, 0) l) (p (1, 1) l))
  let r : Fin 2 × Fin 2 → Λ → ℝ := fun xy l => p xy l - m l
  have hm_nn : ∀ l, 0 ≤ m l := fun l =>
    le_min (le_min (hp_nn (0, 0) l) (hp_nn (0, 1) l)) (le_min (hp_nn (1, 0) l) (hp_nn (1, 1) l))
  have hr_nn : ∀ xy l, 0 ≤ r xy l := fun xy l => by
    dsimp only [r, m]
    rcases xy with ⟨x, y⟩
    rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl
    · linarith [min_le_left (min (p (0, 0) l) (p (0, 1) l)) (min (p (1, 0) l) (p (1, 1) l)),
        min_le_left (p (0, 0) l) (p (0, 1) l)]
    · linarith [min_le_left (min (p (0, 0) l) (p (0, 1) l)) (min (p (1, 0) l) (p (1, 1) l)),
        min_le_right (p (0, 0) l) (p (0, 1) l)]
    · linarith [min_le_right (min (p (0, 0) l) (p (0, 1) l)) (min (p (1, 0) l) (p (1, 1) l)),
        min_le_left (p (1, 0) l) (p (1, 1) l)]
    · linarith [min_le_right (min (p (0, 0) l) (p (0, 1) l)) (min (p (1, 0) l) (p (1, 1) l)),
        min_le_right (p (1, 0) l) (p (1, 1) l)]
  have hpoint_chsh : ∀ l : Λ, |A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l| ≤ 2 := by
    intro l
    have hb01 : |B0 l + B1 l| + |B0 l - B1 l| ≤ 2 := by
      have h0 := abs_le.mp (hB0 l)
      have h1 := abs_le.mp (hB1 l)
      rcases le_total 0 (B0 l + B1 l) with ha | ha <;>
        rcases le_total 0 (B0 l - B1 l) with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith
      · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
      · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
      · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith
    rw [show A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l =
      A0 l * (B0 l + B1 l) + A1 l * (B0 l - B1 l) by ring]
    calc |A0 l * (B0 l + B1 l) + A1 l * (B0 l - B1 l)|
        ≤ |A0 l * (B0 l + B1 l)| + |A1 l * (B0 l - B1 l)| := abs_add_le _ _
      _ = |A0 l| * |B0 l + B1 l| + |A1 l| * |B0 l - B1 l| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |B0 l + B1 l| + 1 * |B0 l - B1 l| :=
          add_le_add (mul_le_mul_of_nonneg_right (hA0 l) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hA1 l) (abs_nonneg _))
      _ ≤ 2 := by linarith
  have hS_decomp : chshCorrMD p A0 A1 B0 B1 =
      (∑ l : Λ, m l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)) +
      (∑ l : Λ, (r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
        r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l)) := by
    unfold chshCorrMD BellAndSpeedLimit.lhvCorr
    calc (∑ l : Λ, p (0, 0) l * A0 l * B0 l) + (∑ l : Λ, p (0, 1) l * A0 l * B1 l) +
          (∑ l : Λ, p (1, 0) l * A1 l * B0 l) - (∑ l : Λ, p (1, 1) l * A1 l * B1 l)
        = ∑ l : Λ, (p (0, 0) l * A0 l * B0 l + p (0, 1) l * A0 l * B1 l +
            p (1, 0) l * A1 l * B0 l - p (1, 1) l * A1 l * B1 l) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      _ = (∑ l : Λ, m l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)) +
          (∑ l : Λ, (r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
            r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [r]; ring
  have h1_bound : |∑ l : Λ, m l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)| ≤
      2 * (∑ l : Λ, m l) := by
    calc |∑ l : Λ, m l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)|
        ≤ ∑ l : Λ, |m l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Λ, m l * |A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l| := by
          refine Finset.sum_congr rfl fun l _ => by rw [abs_mul, abs_of_nonneg (hm_nn l)]
      _ ≤ ∑ l : Λ, m l * 2 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hpoint_chsh l) (hm_nn l)
      _ = 2 * (∑ l : Λ, m l) := by rw [← Finset.sum_mul]; ring
  have hprod_le_one : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have hr_sum : ∀ xy : Fin 2 × Fin 2, ∑ l : Λ, r xy l = 1 - ∑ l : Λ, m l := fun xy => by
    dsimp only [r]
    rw [Finset.sum_sub_distrib, hp_sum xy]
  have h2_bound :
      |∑ l : Λ, (r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
        r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l)| ≤
      4 * (1 - ∑ l : Λ, m l) := by
    have hpt : ∀ l : Λ,
        |r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
          r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l| ≤
        r (0, 0) l + r (0, 1) l + r (1, 0) l + r (1, 1) l := by
      intro l
      have t00 : |r (0, 0) l * (A0 l * B0 l)| ≤ r (0, 0) l := by
        rw [abs_mul, abs_of_nonneg (hr_nn (0, 0) l)]
        nlinarith [hr_nn (0, 0) l, hprod_le_one (A0 l) (B0 l) (hA0 l) (hB0 l)]
      have t01 : |r (0, 1) l * (A0 l * B1 l)| ≤ r (0, 1) l := by
        rw [abs_mul, abs_of_nonneg (hr_nn (0, 1) l)]
        nlinarith [hr_nn (0, 1) l, hprod_le_one (A0 l) (B1 l) (hA0 l) (hB1 l)]
      have t10 : |r (1, 0) l * (A1 l * B0 l)| ≤ r (1, 0) l := by
        rw [abs_mul, abs_of_nonneg (hr_nn (1, 0) l)]
        nlinarith [hr_nn (1, 0) l, hprod_le_one (A1 l) (B0 l) (hA1 l) (hB0 l)]
      have t11 : |r (1, 1) l * (A1 l * B1 l)| ≤ r (1, 1) l := by
        rw [abs_mul, abs_of_nonneg (hr_nn (1, 1) l)]
        nlinarith [hr_nn (1, 1) l, hprod_le_one (A1 l) (B1 l) (hA1 l) (hB1 l)]
      have htri1 : |r (0, 0) l * (A0 l * B0 l) + r (0, 1) l * (A0 l * B1 l) +
          r (1, 0) l * (A1 l * B0 l) - r (1, 1) l * (A1 l * B1 l)| ≤
          |r (0, 0) l * (A0 l * B0 l) + r (0, 1) l * (A0 l * B1 l) +
          r (1, 0) l * (A1 l * B0 l)| + |r (1, 1) l * (A1 l * B1 l)| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have htri2 := abs_add_le (r (0, 0) l * (A0 l * B0 l) + r (0, 1) l * (A0 l * B1 l))
        (r (1, 0) l * (A1 l * B0 l))
      have htri3 := abs_add_le (r (0, 0) l * (A0 l * B0 l)) (r (0, 1) l * (A0 l * B1 l))
      have hrw : r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
          r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l =
          r (0, 0) l * (A0 l * B0 l) + r (0, 1) l * (A0 l * B1 l) +
          r (1, 0) l * (A1 l * B0 l) - r (1, 1) l * (A1 l * B1 l) := by ring
      rw [hrw]
      linarith
    calc |∑ l : Λ, (r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
            r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l)|
        ≤ ∑ l : Λ, |r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
            r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Λ, (r (0, 0) l + r (0, 1) l + r (1, 0) l + r (1, 1) l) :=
          Finset.sum_le_sum fun l _ => hpt l
      _ = (∑ l : Λ, r (0, 0) l) + (∑ l : Λ, r (0, 1) l) +
            (∑ l : Λ, r (1, 0) l) + (∑ l : Λ, r (1, 1) l) := by
          simp only [Finset.sum_add_distrib]
      _ = 4 * (1 - ∑ l : Λ, m l) := by
          rw [hr_sum (0, 0), hr_sum (0, 1), hr_sum (1, 0), hr_sum (1, 1)]; ring
  have hHall_ov : |chshCorrMD p A0 A1 B0 B1| ≤ 2 + 2 * measurementDepOverlap p := by
    have htri := abs_add_le
      (∑ l : Λ, m l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l))
      (∑ l : Λ, (r (0, 0) l * A0 l * B0 l + r (0, 1) l * A0 l * B1 l +
        r (1, 0) l * A1 l * B0 l - r (1, 1) l * A1 l * B1 l))
    rw [← hS_decomp] at htri
    change |chshCorrMD p A0 A1 B0 B1| ≤ 2 + 2 * (1 - ∑ l : Λ, m l)
    linarith
  have hHall_min : |chshCorrMD p A0 A1 B0 B1| = 2 * Real.sqrt 2 →
      Real.sqrt 2 - 1 ≤ measurementDepOverlap p ∧ (41 / 100 : ℝ) < measurementDepOverlap p := by
    intro hS
    rw [hS] at hHall_ov
    have hge : Real.sqrt 2 - 1 ≤ measurementDepOverlap p := by linarith
    have hsq2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
      have hsq : ((141 / 100 : ℝ) ^ 2) < 2 := by norm_num
      have h141 : (0 : ℝ) ≤ 141 / 100 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact ⟨hge, by linarith⟩
  have hL1_bound : ∀ M_L1 : ℝ,
      (∀ xy xy' : Fin 2 × Fin 2, ∑ l : Λ, |p xy l - p xy' l| ≤ M_L1) →
      |chshCorrMD p A0 A1 B0 B1| ≤ 2 + 3 * M_L1 := by
    intro M_L1 hM
    let S00 := BellAndSpeedLimit.lhvCorr (p (0, 0)) A0 B0 +
      BellAndSpeedLimit.lhvCorr (p (0, 0)) A0 B1 +
      BellAndSpeedLimit.lhvCorr (p (0, 0)) A1 B0 -
      BellAndSpeedLimit.lhvCorr (p (0, 0)) A1 B1
    have hS00 : |S00| ≤ 2 :=
      BellAndSpeedLimit.CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.1
        (p (0, 0)) A0 A1 B0 B1 (hp_nn (0, 0)) (hp_sum (0, 0)) hA0 hA1 hB0 hB1
    have hdiff_corr : ∀ (xy : Fin 2 × Fin 2) (A B : Λ → ℝ),
        (∀ l, |A l| ≤ 1) → (∀ l, |B l| ≤ 1) →
        |BellAndSpeedLimit.lhvCorr (p xy) A B - BellAndSpeedLimit.lhvCorr (p (0, 0)) A B| ≤ M_L1 := by
      intro xy A B hA hB
      unfold BellAndSpeedLimit.lhvCorr
      rw [← Finset.sum_sub_distrib]
      calc |∑ l : Λ, (p xy l * A l * B l - p (0, 0) l * A l * B l)|
          ≤ ∑ l : Λ, |(p xy l - p (0, 0) l) * (A l * B l)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun l _ => by ring_nf
        _ = ∑ l : Λ, |p xy l - p (0, 0) l| * |A l * B l| := by
            refine Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ l : Λ, |p xy l - p (0, 0) l| * 1 := by
            refine Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (hprod_le_one (A l) (B l) (hA l) (hB l)) (abs_nonneg _)
        _ ≤ M_L1 := by simpa using hM xy (0, 0)
    have h01 := hdiff_corr (0, 1) A0 B1 hA0 hB1
    have h10 := hdiff_corr (1, 0) A1 B0 hA1 hB0
    have h11 := hdiff_corr (1, 1) A1 B1 hA1 hB1
    have hdiff_eq : chshCorrMD p A0 A1 B0 B1 - S00 =
        (BellAndSpeedLimit.lhvCorr (p (0, 1)) A0 B1 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A0 B1) +
        (BellAndSpeedLimit.lhvCorr (p (1, 0)) A1 B0 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A1 B0) -
        (BellAndSpeedLimit.lhvCorr (p (1, 1)) A1 B1 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A1 B1) := by
      dsimp only [chshCorrMD, S00]; ring
    have hdiff_b : |chshCorrMD p A0 A1 B0 B1 - S00| ≤ 3 * M_L1 := by
      rw [hdiff_eq, sub_eq_add_neg]
      have h1 := abs_add_le
        ((BellAndSpeedLimit.lhvCorr (p (0, 1)) A0 B1 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A0 B1) +
         (BellAndSpeedLimit.lhvCorr (p (1, 0)) A1 B0 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A1 B0))
        (-(BellAndSpeedLimit.lhvCorr (p (1, 1)) A1 B1 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A1 B1))
      rw [abs_neg] at h1
      have h2 := abs_add_le
        (BellAndSpeedLimit.lhvCorr (p (0, 1)) A0 B1 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A0 B1)
        (BellAndSpeedLimit.lhvCorr (p (1, 0)) A1 B0 - BellAndSpeedLimit.lhvCorr (p (0, 0)) A1 B0)
      linarith
    have htri := abs_add_le (chshCorrMD p A0 A1 B0 B1 - S00) S00
    rw [sub_add_cancel] at htri
    linarith
  exact ⟨hHall_ov, hHall_min, hL1_bound⟩

/-! ### §3b Everettian Decoherent-Histories Functional & Single-Click Collapse Obstructions (`CRY-181`) -/

/-- Single environment qubit pointer state `|e_alpha(theta)>` (`<e_0 | e_1> = cos(2 * theta)`). -/
noncomputable def envQubit (α : Fin 2) (θ : ℝ) : Fin 2 → ℂ :=
  fun k => match α, k with
    | 0, 0 => ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) / (Real.sqrt 2 : ℂ)
    | 0, 1 => ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) / (Real.sqrt 2 : ℂ)
    | 1, 0 => ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) / (Real.sqrt 2 : ℂ)
    | 1, 1 => ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) / (Real.sqrt 2 : ℂ)

/-- `N`-register environment branch state `|e_alpha>^{otimes N}` on `(Fin N -> Fin 2) -> C`. -/
noncomputable def envBranch (α : Fin 2) (θ : ℝ) (N : ℕ) : (Fin N → Fin 2) → ℂ :=
  fun b => ∏ m : Fin N, envQubit α θ (b m)

/-- Global pure entangled system-environment pointer state
`|Psi_N> = c_0 |0> (x) |e_0>^{otimes N} + c_1 |1> (x) |e_1>^{otimes N}`. -/
noncomputable def psiGMH (c0 c1 : ℂ) (θ : ℝ) (N : ℕ) : Fin 2 × (Fin N → Fin 2) → ℂ :=
  fun ⟨s, b⟩ => if s = 0 then c0 * envBranch 0 θ N b else c1 * envBranch 1 θ N b

/-- System reduced density matrix `rho_S(N) = Tr_E(|Psi_N><Psi_N|)`. -/
noncomputable def rhoSysGMH (c0 c1 : ℂ) (θ : ℝ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  SternGerlachAndNoSignalling.partialTraceB
    (Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N))

/-- `2`-time Gell-Mann-Hartle decoherence functional `D(alpha, alpha') = <Psi_{alpha', 0} | Psi_{alpha, 0}>`
after second-time unitary probe `U_2 = exp(-i (pi/4) sigma_x)` and projection onto `|0>`. -/
noncomputable def decohGMH (c0 c1 : ℂ) (θ : ℝ) (N : ℕ) (α α' : Fin 2) : ℂ :=
  let branch : Fin 2 → (Fin N → Fin 2) → ℂ := fun a =>
    if a = 0 then (c0 / (Real.sqrt 2 : ℂ)) • envBranch 0 θ N
    else (-Complex.I * c1 / (Real.sqrt 2 : ℂ)) • envBranch 1 θ N
  Core.cInner (branch α') (branch α)

/-- Norm-preserving Cayley Schrodinger-Newton dimer step (`H_SN(psi) = sigma_x - (|psi_0|^2 - |psi_1|^2) sigma_z`). -/
noncomputable def phiSN_Cayley (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let dz : ℝ := ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2
  let d2 : ℝ := 1 + dz ^ 2
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    (((1 / (1 + d2) : ℝ) : ℂ)) •
      !![((1 - d2 : ℝ) : ℂ) + 2 * Complex.I * (dz : ℂ), -2 * Complex.I;
         -2 * Complex.I, ((1 - d2 : ℝ) : ℂ) - 2 * Complex.I * (dz : ℂ)]
  U *ᵥ ψ

/-- Diagonal quadratic Schrodinger-Newton phase map `Phi_NL(psi) = diag(e^{i g |psi_0|^2}, e^{i g |psi_1|^2}) psi`. -/
noncomputable def phiNL_diag (g : ℝ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (Complex.I * ((g * ‖ψ 0‖ ^ 2 : ℝ) : ℂ)) * ψ 0,
    Complex.exp (Complex.I * ((g * ‖ψ 1‖ ^ 2 : ℝ) : ℂ)) * ψ 1]

/-- Overdamped complex-time pointer tilt survival probability `P_0(t_im)`. -/
noncomputable def p0_complexTilt (c0 c1 : ℂ) (t_im : ℝ) : ℝ :=
  ‖c0‖ ^ 2 / (‖c0‖ ^ 2 + Real.exp (-2 * t_im) * ‖c1‖ ^ 2)

/-- Non-commuting `PT`-symmetric complex-time Hamiltonian `H_PT = -i eps sigma_z + g sigma_x`. -/
noncomputable def H_PT_tilt (eps g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * (eps : ℂ), (g : ℂ); (g : ℂ), Complex.I * (eps : ℂ)]

private lemma piFin_prod_sum_C {m : ℕ} :
    ∀ (N : ℕ) (g : Fin N → Fin m → ℂ),
      ∑ ω : Fin N → Fin m, ∏ t : Fin N, g t (ω t) =
        ∏ t : Fin N, ∑ a : Fin m, g t a
  | 0, g => by simp
  | N + 1, g => by
      have hce : ∀ a (ω : Fin N → Fin m),
          Fin.consEquiv (fun _ : Fin (N + 1) => Fin m) (a, ω) = Fin.cons a ω :=
        fun _ _ => rfl
      rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Fin m)).sum_comp,
        Fintype.sum_prod_type]
      simp_rw [hce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      rw [piFin_prod_sum_C N (fun t => g t.succ), ← Finset.sum_mul]

private lemma envQubit_inner (θ : ℝ) (α β : Fin 2) :
    Core.cInner (envQubit α θ) (envQubit β θ) =
      if α = β then 1 else (Real.cos (2 * θ) : ℂ) := by
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases β with rfl | rfl <;>
    simp only [Core.cInner, Fin.sum_univ_two, envQubit, ↓reduceIte,
      Complex.star_def, map_div₀, map_add, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
  · simp only [div_mul_div_comm, hsq2]
    rw [← add_div, div_eq_one_iff_eq (by norm_num)]
    linear_combination (-(Real.sin θ : ℂ) ^ 2 * 2) * hI2 + 2 * (by exact_mod_cast hc2 :
      (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1)
  · simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, div_mul_div_comm, hsq2, hcos2]
    rw [← add_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    linear_combination ((Real.sin θ : ℂ) ^ 2) * hI2
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, div_mul_div_comm, hsq2, hcos2]
    rw [← add_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    linear_combination ((Real.sin θ : ℂ) ^ 2) * hI2
  · simp only [div_mul_div_comm, hsq2]
    rw [← add_div, div_eq_one_iff_eq (by norm_num)]
    linear_combination (-(Real.sin θ : ℂ) ^ 2 * 2) * hI2 + 2 * (by exact_mod_cast hc2 :
      (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1)

private lemma envBranch_inner (θ : ℝ) (N : ℕ) (α β : Fin 2) :
    Core.cInner (envBranch α θ N) (envBranch β θ N) =
      if α = β then 1 else (Real.cos (2 * θ) : ℂ) ^ N := by
  unfold Core.cInner envBranch
  simp_rw [Complex.star_def, map_prod, ← Complex.star_def, ← Finset.prod_mul_distrib]
  rw [piFin_prod_sum_C N (fun _ a => star (envQubit α θ a) * envQubit β θ a)]
  have h1 : (∑ a : Fin 2, star (envQubit α θ a) * envQubit β θ a) =
      Core.cInner (envQubit α θ) (envQubit β θ) := rfl
  simp_rw [h1, envQubit_inner θ α β]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> simp

private lemma gmh_decoherence_laws (c0 c1 : ℂ) (θ : ℝ) (N : ℕ) :
    rhoSysGMH c0 c1 θ N 0 0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) ∧
    rhoSysGMH c0 c1 θ N 1 1 = ((‖c1‖ ^ 2 : ℝ) : ℂ) ∧
    rhoSysGMH c0 c1 θ N 0 1 = c0 * star c1 * (Real.cos (2 * θ) : ℂ) ^ N ∧
    ‖rhoSysGMH c0 c1 θ N 0 1‖ = ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N ∧
    decohGMH c0 c1 θ N 0 0 = (((1 / 2 : ℝ) * ‖c0‖ ^ 2 : ℝ) : ℂ) ∧
    decohGMH c0 c1 θ N 1 1 = (((1 / 2 : ℝ) * ‖c1‖ ^ 2 : ℝ) : ℂ) ∧
    decohGMH c0 c1 θ N 0 1 =
      ((1 / 2 : ℂ) * Complex.I * c0 * star c1) * (Real.cos (2 * θ) : ℂ) ^ N ∧
    ‖decohGMH c0 c1 θ N 0 1‖ = (1 / 2 : ℝ) * ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N ∧
    (‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
      Core.cNormSq (psiGMH c0 c1 θ N) = 1 ∧
      Matrix.trace (Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) *
        Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N)) = 1) := by
  have hnormC : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hrho_entry : ∀ i j : Fin 2,
      rhoSysGMH c0 c1 θ N i j =
        ∑ b : Fin N → Fin 2, psiGMH c0 c1 θ N (i, b) * star (psiGMH c0 c1 θ N (j, b)) := by
    intro i j
    simp [rhoSysGMH, SternGerlachAndNoSignalling.partialTraceB, Core.outerC]
  have h00 : rhoSysGMH c0 c1 θ N 0 0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) := by
    rw [hrho_entry]
    simp only [psiGMH, ↓reduceIte, star_mul']
    have hsum : (∑ b : Fin N → Fin 2, c0 * envBranch 0 θ N b * (star c0 * star (envBranch 0 θ N b))) =
        (c0 * star c0) * Core.cInner (envBranch 0 θ N) (envBranch 0 θ N) := by
      simp only [Core.cInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, envBranch_inner]
    simp [hnormC]
  have h11 : rhoSysGMH c0 c1 θ N 1 1 = ((‖c1‖ ^ 2 : ℝ) : ℂ) := by
    rw [hrho_entry]
    simp only [psiGMH, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, star_mul']
    have hsum : (∑ b : Fin N → Fin 2, c1 * envBranch 1 θ N b * (star c1 * star (envBranch 1 θ N b))) =
        (c1 * star c1) * Core.cInner (envBranch 1 θ N) (envBranch 1 θ N) := by
      simp only [Core.cInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, envBranch_inner]
    simp [hnormC]
  have h01 : rhoSysGMH c0 c1 θ N 0 1 = c0 * star c1 * (Real.cos (2 * θ) : ℂ) ^ N := by
    rw [hrho_entry]
    simp only [psiGMH, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, star_mul']
    have hsum : (∑ b : Fin N → Fin 2, c0 * envBranch 0 θ N b * (star c1 * star (envBranch 1 θ N b))) =
        (c0 * star c1) * Core.cInner (envBranch 1 θ N) (envBranch 0 θ N) := by
      simp only [Core.cInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, envBranch_inner]
    simp [show (1 : Fin 2) ≠ 0 by decide]
  have hn01 : ‖rhoSysGMH c0 c1 θ N 0 1‖ = ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N := by
    rw [h01, norm_mul, norm_mul, norm_pow, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have hs2C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hd00 : decohGMH c0 c1 θ N 0 0 = (((1 / 2 : ℝ) * ‖c0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [decohGMH, ↓reduceIte, Core.cInner_smul_left, Core.cInner_smul_right,
      envBranch_inner, mul_one, Complex.star_def, map_div₀, Complex.conj_ofReal]
    rw [show c0 / (Real.sqrt 2 : ℂ) * ((starRingEnd ℂ) c0 / (Real.sqrt 2 : ℂ)) =
        (c0 * starRingEnd ℂ c0) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring,
      hs2C, hnormC]
    push_cast; ring
  have hd11 : decohGMH c0 c1 θ N 1 1 = (((1 / 2 : ℝ) * ‖c1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [decohGMH, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      Core.cInner_smul_left, Core.cInner_smul_right, envBranch_inner, mul_one,
      Complex.star_def, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [show -Complex.I * c1 / (Real.sqrt 2 : ℂ) * (- -Complex.I * (starRingEnd ℂ) c1 / (Real.sqrt 2 : ℂ)) =
        (-(Complex.I * Complex.I)) * (c1 * starRingEnd ℂ c1) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring,
      hI2, hs2C, hnormC]
    push_cast; ring
  have hd01 : decohGMH c0 c1 θ N 0 1 =
      ((1 / 2 : ℂ) * Complex.I * c0 * star c1) * (Real.cos (2 * θ) : ℂ) ^ N := by
    simp only [decohGMH, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      Core.cInner_smul_left, Core.cInner_smul_right, envBranch_inner,
      Complex.star_def, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    rw [show c0 / (Real.sqrt 2 : ℂ) * (- -Complex.I * (starRingEnd ℂ) c1 / (Real.sqrt 2 : ℂ) *
          (Real.cos (2 * θ) : ℂ) ^ N) =
        (Complex.I * c0 * (starRingEnd ℂ) c1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) *
          (Real.cos (2 * θ) : ℂ) ^ N by ring, hs2C]
    rw [← Complex.star_def]
    ring
  have hdn01 : ‖decohGMH c0 c1 θ N 0 1‖ = (1 / 2 : ℝ) * ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N := by
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hd01, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hhalf,
      Complex.norm_I, norm_star, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hpure : ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
      Core.cNormSq (psiGMH c0 c1 θ N) = 1 ∧
      Matrix.trace (Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) *
        Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N)) = 1 := by
    intro hsum1
    have hnorm_C : Core.cInner (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) = 1 := by
      unfold Core.cInner
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [psiGMH, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, star_mul']
      have s0 : (∑ b : Fin N → Fin 2, star c0 * star (envBranch 0 θ N b) * (c0 * envBranch 0 θ N b)) =
          (c0 * star c0) * Core.cInner (envBranch 0 θ N) (envBranch 0 θ N) := by
        simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have s1 : (∑ b : Fin N → Fin 2, star c1 * star (envBranch 1 θ N b) * (c1 * envBranch 1 θ N b)) =
          (c1 * star c1) * Core.cInner (envBranch 1 θ N) (envBranch 1 θ N) := by
        simp only [Core.cInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [s0, s1, envBranch_inner, envBranch_inner]
      simp only [↓reduceIte, mul_one, Complex.star_def, hnormC]
      rw [← Complex.ofReal_add, hsum1, Complex.ofReal_one]
    have hcn : Core.cNormSq (psiGMH c0 c1 θ N) = 1 := by
      apply Complex.ofReal_injective
      rw [← Core.cInner_self_eq, hnorm_C, Complex.ofReal_one]
    have htr : Matrix.trace (Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) *
        Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N)) = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Core.outerC, Matrix.of_apply]
      have hmul : ∀ u : Fin 2 × (Fin N → Fin 2),
          (∑ k : Fin 2 × (Fin N → Fin 2),
            psiGMH c0 c1 θ N u * star (psiGMH c0 c1 θ N k) *
              (psiGMH c0 c1 θ N k * star (psiGMH c0 c1 θ N u))) =
          (psiGMH c0 c1 θ N u * star (psiGMH c0 c1 θ N u)) *
            Core.cInner (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) := by
        intro u
        simp only [Core.cInner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hmul, hnorm_C, mul_one]
      have hsum_eq : (∑ u : Fin 2 × (Fin N → Fin 2), psiGMH c0 c1 θ N u * star (psiGMH c0 c1 θ N u)) =
          Core.cInner (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) := by
        refine Finset.sum_congr rfl fun u _ => mul_comm _ _
      rw [hsum_eq, hnorm_C]
    exact ⟨hcn, htr⟩
  exact ⟨h00, h11, h01, hn01, hd00, hd11, hd01, hdn01, hpure⟩

private lemma sn_epr_nosignalling_violation :
    (∀ ψ : Fin 2 → ℂ, Core.cNormSq (phiSN_Cayley ψ) = Core.cNormSq ψ) ∧
    (let p0 := phiSN_Cayley ![1, 0]
     let p1 := phiSN_Cayley ![0, 1]
     let pp := phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
     let pm := phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
     let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
     let rhoX := (1 / 2 : ℂ) • (Core.outerC pp pp + Core.outerC pm pm)
     rhoZ 0 1 = -(4 / 9 : ℂ) ∧ rhoX 0 1 = 0 ∧ rhoZ ≠ rhoX) ∧
    (∀ (g : ℝ) (ψ : Fin 2 → ℂ), Core.cNormSq (phiNL_diag g ψ) = Core.cNormSq ψ) ∧
    (let c : ℝ := Real.sqrt 3 / 2
     let s : ℝ := 1 / 2
     let p0 := phiNL_diag Real.pi ![1, 0]
     let p1 := phiNL_diag Real.pi ![0, 1]
     let p_th := phiNL_diag Real.pi ![(c : ℂ), (s : ℂ)]
     let m_th := phiNL_diag Real.pi ![-(s : ℂ), (c : ℂ)]
     let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
     let rhoTh := (1 / 2 : ℂ) • (Core.outerC p_th p_th + Core.outerC m_th m_th)
     rhoZ 0 1 = 0 ∧ rhoTh 0 1 = Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) ∧ rhoTh ≠ rhoZ) := by
  have hSN_norm : ∀ ψ : Fin 2 → ℂ, Core.cNormSq (phiSN_Cayley ψ) = Core.cNormSq ψ := by
    intro ψ
    let dz : ℝ := ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2
    let d2 : ℝ := 1 + dz ^ 2
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      (((1 / (1 + d2) : ℝ) : ℂ)) •
        !![((1 - d2 : ℝ) : ℂ) + 2 * Complex.I * (dz : ℂ), -2 * Complex.I;
           -2 * Complex.I, ((1 - d2 : ℝ) : ℂ) - 2 * Complex.I * (dz : ℂ)]
    have hd_pos : 0 < 1 + d2 := by dsimp only [d2]; positivity
    have hUU : Uᴴ * U = 1 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hdC : (1 + (d2 : ℂ)) ≠ 0 := by exact_mod_cast hd_pos.ne'
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
      · field_simp [hdC]; push_cast [d2]
        linear_combination -(4 * ((dz : ℂ) ^ 2 + 1)) * hI2
      · ring
      · ring
      · field_simp [hdC]; push_cast [d2]
        linear_combination -(4 * ((dz : ℂ) ^ 2 + 1)) * hI2
    exact Core.cNormSq_unitary U hUU ψ
  have hSN_diff :
      let p0 := phiSN_Cayley ![1, 0]
      let p1 := phiSN_Cayley ![0, 1]
      let pp := phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
      let pm := phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
      let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
      let rhoX := (1 / 2 : ℂ) • (Core.outerC pp pp + Core.outerC pm pm)
      rhoZ 0 1 = -(4 / 9 : ℂ) ∧ rhoX 0 1 = 0 ∧ rhoZ ≠ rhoX := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hp0_val : phiSN_Cayley ![1, 0] = ![-1 / 3 + 2 * Complex.I / 3, -2 * Complex.I / 3] := by
      ext i; rcases fin2_cases i with rfl | rfl <;> (simp [phiSN_Cayley]; ring)
    have hp1_val : phiSN_Cayley ![0, 1] = ![-2 * Complex.I / 3, -1 / 3 + 2 * Complex.I / 3] := by
      ext i; rcases fin2_cases i with rfl | rfl <;> (simp [phiSN_Cayley]; ring)
    have hpp_val : phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)] =
        ![(-Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ), (-Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)] := by
      ext i; rcases fin2_cases i with rfl | rfl <;> (simp [phiSN_Cayley]; ring)
    have hpm_val : phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)] =
        ![Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ), (-Complex.I) * ((1 / Real.sqrt 2 : ℝ) : ℂ)] := by
      ext i; rcases fin2_cases i with rfl | rfl <;> (simp [phiSN_Cayley]; ring)
    have hz : ((1 / 2 : ℂ) • (Core.outerC (phiSN_Cayley ![1, 0]) (phiSN_Cayley ![1, 0]) +
        Core.outerC (phiSN_Cayley ![0, 1]) (phiSN_Cayley ![0, 1]))) 0 1 = -(4 / 9 : ℂ) := by
      rw [hp0_val, hp1_val]
      simp [Core.outerC, map_ofNat]
      linear_combination (4 / 9 : ℂ) * hI2
    have hx : ((1 / 2 : ℂ) • (Core.outerC
          (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)])
          (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]) +
        Core.outerC
          (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)])
          (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]))) 0 1 = 0 := by
      rw [hpp_val, hpm_val]
      simp [Core.outerC]
    have hne : (1 / 2 : ℂ) • (Core.outerC (phiSN_Cayley ![1, 0]) (phiSN_Cayley ![1, 0]) +
          Core.outerC (phiSN_Cayley ![0, 1]) (phiSN_Cayley ![0, 1])) ≠
        (1 / 2 : ℂ) • (Core.outerC
            (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)])
            (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]) +
          Core.outerC
            (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)])
            (phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)])) := by
      intro h
      have h01 := congrFun (congrFun h 0) 1
      rw [hz, hx] at h01
      norm_num at h01
    exact ⟨hz, hx, hne⟩
  have hNL_norm : ∀ (g : ℝ) (ψ : Fin 2 → ℂ), Core.cNormSq (phiNL_diag g ψ) = Core.cNormSq ψ := by
    intro g ψ
    simp only [Core.cNormSq, Fin.sum_univ_two, phiNL_diag, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul,
      show Complex.I * ((g * ‖ψ 0‖ ^ 2 : ℝ) : ℂ) = ((g * ‖ψ 0‖ ^ 2 : ℝ) : ℂ) * Complex.I by ring,
      show Complex.I * ((g * ‖ψ 1‖ ^ 2 : ℝ) : ℂ) = ((g * ‖ψ 1‖ ^ 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hNL_diff :
      let c : ℝ := Real.sqrt 3 / 2
      let s : ℝ := 1 / 2
      let p0 := phiNL_diag Real.pi ![1, 0]
      let p1 := phiNL_diag Real.pi ![0, 1]
      let p_th := phiNL_diag Real.pi ![(c : ℂ), (s : ℂ)]
      let m_th := phiNL_diag Real.pi ![-(s : ℂ), (c : ℂ)]
      let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
      let rhoTh := (1 / 2 : ℂ) • (Core.outerC p_th p_th + Core.outerC m_th m_th)
      rhoZ 0 1 = 0 ∧ rhoTh 0 1 = Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) ∧ rhoTh ≠ rhoZ := by
    have hc_sq : ‖((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ ^ 2 = (3 / 4 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs_sq : ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
    have hns_sq : ‖-((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [norm_neg, hs_sq]
    have hZ01 : ((1 / 2 : ℂ) • (Core.outerC (phiNL_diag Real.pi ![1, 0]) (phiNL_diag Real.pi ![1, 0]) +
        Core.outerC (phiNL_diag Real.pi ![0, 1]) (phiNL_diag Real.pi ![0, 1]))) 0 1 = 0 := by
      simp [phiNL_diag, Core.outerC]
    have hexp_half : Complex.exp (Complex.I * ((Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ)) = Complex.I := by
      rw [show Complex.I * ((Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hTh01 :
        ((1 / 2 : ℂ) •
          (Core.outerC (phiNL_diag Real.pi ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)])
              (phiNL_diag Real.pi ![((Real.sqrt 3 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) +
            Core.outerC (phiNL_diag Real.pi ![-((1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)])
              (phiNL_diag Real.pi ![-((1 / 2 : ℝ) : ℂ), ((Real.sqrt 3 / 2 : ℝ) : ℂ)]))) 0 1 =
          Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, Core.outerC, Matrix.of_apply, smul_eq_mul,
        phiNL_diag, Matrix.cons_val_zero, Matrix.cons_val_one,
        hc_sq, hs_sq, hns_sq, Complex.star_def, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_conj]
      have hp1 : Complex.exp (Complex.I * ((Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) = Complex.I := by
        rw [← Complex.exp_add]
        convert hexp_half using 2
        push_cast; ring
      have hp2 : Complex.exp (Complex.I * ((Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ)) = -Complex.I := by
        rw [← Complex.exp_add]
        have he : Complex.exp (Complex.I * ((Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) +
            -Complex.I * ((Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ)) =
            Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
          congr 1; push_cast; ring
        rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      calc (1 / 2 : ℂ) *
            ((Complex.exp (Complex.I * ((Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ)) *
                ((Real.sqrt 3 / 2 : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * ((Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) *
                ((1 / 2 : ℝ) : ℂ)) +
              (Complex.exp (Complex.I * ((Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) *
                (-((1 / 2 : ℝ) : ℂ))) *
              (Complex.exp (-Complex.I * ((Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ)) *
                ((Real.sqrt 3 / 2 : ℝ) : ℂ)))
          = (1 / 2 : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) *
              ((Complex.exp (Complex.I * ((Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ))) -
              (Complex.exp (Complex.I * ((Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((Real.pi * (3 / 4 : ℝ) : ℝ) : ℂ)))) := by ring
        _ = (1 / 2 : ℂ) * ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) *
              (Complex.I - (-Complex.I)) := by rw [hp1, hp2]
        _ = Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) := by push_cast; ring
    refine ⟨hZ01, hTh01, ?_⟩
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hTh01, hZ01] at h01
    have him := congrArg Complex.im h01
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, Complex.zero_im] at him
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hSN_norm, hSN_diff, hNL_norm, hNL_diff⟩

private lemma complex_tilt_obstructions :
    (∀ c0 c1 : ℂ, c0 ≠ 0 →
      Tendsto (p0_complexTilt c0 c1) atTop (𝓝 1) ∧
      (c1 ≠ 0 → ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 → ‖c0‖ ^ 2 < 1)) ∧
    (∀ (eps g : ℝ), 0 < eps → eps < g →
      let ω := Real.sqrt (g ^ 2 - eps ^ 2)
      let vp : Fin 2 → ℂ := ![(g : ℂ), (ω : ℂ) + Complex.I * (eps : ℂ)]
      let vm : Fin 2 → ℂ := ![(g : ℂ), -(ω : ℂ) + Complex.I * (eps : ℂ)]
      0 < ω ∧
      H_PT_tilt eps g * H_PT_tilt eps g = ((g ^ 2 - eps ^ 2 : ℝ) : ℂ) • 1 ∧
      vp ≠ 0 ∧ vm ≠ 0 ∧
      H_PT_tilt eps g *ᵥ vp = (ω : ℂ) • vp ∧
      H_PT_tilt eps g *ᵥ vm = (-(ω : ℂ)) • vm ∧
      (∀ t : ℝ, ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1)) := by
  have h1 : ∀ c0 c1 : ℂ, c0 ≠ 0 →
      Tendsto (p0_complexTilt c0 c1) atTop (𝓝 1) ∧
      (c1 ≠ 0 → ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 → ‖c0‖ ^ 2 < 1) := by
    intro c0 c1 hc0
    have hc0_pos : 0 < ‖c0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc0)
    have hm : Tendsto (fun t : ℝ => 2 * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).congr fun t => by
        dsimp; congr 1; ring
    have hden : Tendsto (fun t : ℝ => ‖c0‖ ^ 2 + Real.exp (-2 * t) * ‖c1‖ ^ 2)
        atTop (𝓝 (‖c0‖ ^ 2 + 0 * ‖c1‖ ^ 2)) :=
      tendsto_const_nhds.add (hexp0.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at hden
    have hlim : Tendsto (p0_complexTilt c0 c1) atTop (𝓝 (‖c0‖ ^ 2 / ‖c0‖ ^ 2)) :=
      tendsto_const_nhds.div hden hc0_pos.ne'
    rw [div_self hc0_pos.ne'] at hlim
    refine ⟨hlim, fun hc1 hsum => ?_⟩
    have hc1_pos : 0 < ‖c1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc1)
    linarith
  have h2 : ∀ (eps g : ℝ), 0 < eps → eps < g →
      let ω := Real.sqrt (g ^ 2 - eps ^ 2)
      let vp : Fin 2 → ℂ := ![(g : ℂ), (ω : ℂ) + Complex.I * (eps : ℂ)]
      let vm : Fin 2 → ℂ := ![(g : ℂ), -(ω : ℂ) + Complex.I * (eps : ℂ)]
      0 < ω ∧
      H_PT_tilt eps g * H_PT_tilt eps g = ((g ^ 2 - eps ^ 2 : ℝ) : ℂ) • 1 ∧
      vp ≠ 0 ∧ vm ≠ 0 ∧
      H_PT_tilt eps g *ᵥ vp = (ω : ℂ) • vp ∧
      H_PT_tilt eps g *ᵥ vm = (-(ω : ℂ)) • vm ∧
      (∀ t : ℝ, ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1) := by
    intro eps g heps hlt ω vp vm
    have hdiff_pos : 0 < g ^ 2 - eps ^ 2 := by nlinarith
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hdiff_pos
    have hω_sq : (ω : ℂ) ^ 2 = ((g ^ 2 - eps ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hdiff_pos.le]
    have hω_sqC : (ω : ℂ) ^ 2 = (g : ℂ) ^ 2 - (eps : ℂ) ^ 2 := by
      rw [hω_sq]; push_cast; ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hH2 : H_PT_tilt eps g * H_PT_tilt eps g = ((g ^ 2 - eps ^ 2 : ℝ) : ℂ) • 1 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [H_PT_tilt, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (eps : ℂ) ^ 2 * hI2
      · ring
      · ring
      · linear_combination (eps : ℂ) ^ 2 * hI2
    have hvp_nz : vp ≠ 0 := by
      intro h0
      have h : g = 0 := Complex.ofReal_eq_zero.mp (by simpa [vp] using congrFun h0 0)
      linarith
    have hvm_nz : vm ≠ 0 := by
      intro h0
      have h : g = 0 := Complex.ofReal_eq_zero.mp (by simpa [vm] using congrFun h0 0)
      linarith
    have hv_p : H_PT_tilt eps g *ᵥ vp = (ω : ℂ) • vp := by
      ext i; rcases fin2_cases i with rfl | rfl <;>
        simp [H_PT_tilt, vp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linear_combination (eps : ℂ) ^ 2 * hI2 - hω_sqC
    have hv_m : H_PT_tilt eps g *ᵥ vm = (-(ω : ℂ)) • vm := by
      ext i; rcases fin2_cases i with rfl | rfl <;>
        simp [H_PT_tilt, vm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linear_combination (eps : ℂ) ^ 2 * hI2 - hω_sqC
    have hnorm1 : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
      intro t
      rw [show -Complex.I * (ω : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    exact ⟨hω_pos, hH2, hvp_nz, hvm_nz, hv_p, hv_m, hnorm1⟩
  exact ⟨h1, h2⟩

/-! ### §3c Tripartite Hayden-Preskill Identity & Bekenstein Entropy Bound (`CRY-179`, `CRY-182`) -/

/-- Mutual information `I(A : B) = S(A) + S(B) - S(AB)`. -/
def mutualInfo (S_A S_B S_AB : ℝ) : ℝ := S_A + S_B - S_AB

/-- Finite-dimensional von Neumann / Shannon entropy `S(p) = sum_i (-p_i log p_i)`. -/
noncomputable def vnEntropy {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, -(p i * Real.log (p i))

private lemma bekenstein_entropy_bound {d : ℕ} (hd : 0 < d) (p : Fin d → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin d, p i = 1) :
    vnEntropy p ≤ Real.log (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hterm : ∀ i : Fin d, -(p i * Real.log (p i)) - p i * Real.log (d : ℝ) ≤
      1 / (d : ℝ) - p i := by
    intro i
    by_cases hpi : p i = 0
    · rw [hpi]; simp
    · have hpos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
      have harg : 0 < 1 / ((d : ℝ) * p i) := by positivity
      have hle := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      have hlog : Real.log (1 / ((d : ℝ) * p i)) = -Real.log (p i) - Real.log (d : ℝ) := by
        rw [one_div, Real.log_inv, Real.log_mul hdR.ne' hpos.ne']; ring
      rw [hlog] at hmul
      have hcalc : p i * (1 / ((d : ℝ) * p i) - 1) = 1 / (d : ℝ) - p i := by
        field_simp [hdR.ne', hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hd1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := mul_one_div_cancel hdR.ne'
  unfold vnEntropy
  linarith

/-- **Headline Section 3 Theorem (`CleanCrystal_BellLoopholes_EverettDecoherence_And_HaydenPreskill`, `CRY-170`, `CRY-181`, `CRY-179`, `shape, not a result`):**
1. **Clean-Crystal Bell's Loopholes (`CRY-170`):**
   - Violations & kept pillars: `E_{12}` spin singlet saturates `2 sqrt 2 > 2`; `FCC12` `1`-hop
     lightcone has exact `0` leak outside `t` hops (`CRY-065`); universal bipartite partial trace
     obeys exact no-signalling (`CRY-098`) with `rhoSinglet` marginals `(1/2) I_2`; `E_8` `11`-frame
     `39`-line Kochen-Specker theorem rules out counterfactual definiteness (`0` `{0,1}` colorings vs
     `D_8` `56`-line colorability).
   - Minimum superdeterminism bound (Hall 2010): any local model reproducing `|CHSH| = 2 sqrt 2`
     must satisfy `|S| <= 2 + 2 M_overlap`, forcing `M_overlap >= sqrt 2 - 1 > 41 / 100` (and
     pairwise `L^1` distance `M_L1` satisfies `|S| <= 2 + 3 M_L1`).
2. **Everettian Decoherent-Histories Functional vs Single-Click Obstructions (`CRY-181`):**
   - Gell-Mann-Hartle decoherence functional on `2`-state pointer + `N` env qubits gives exact Born
     diagonal weights `‖c_0‖^2, ‖c_1‖^2` (`D(a, a) = ‖c_a‖^2 / 2`), exponential off-diagonal decay
     `|D(0, 1)| = (1/2) ‖c_0‖ ‖c_1‖ |cos(2 theta)|^N -> 0` as `N -> infinity` (`|cos(2 theta)| < 1`),
     and strict global purity `Tr(rho_tot^2) = 1` for ALL `N`.
   - Single-click obstructions: norm-preserving nonlinear Schrodinger-Newton maps (`phiSN_Cayley`
     on `Z` vs `X`, and `phiNL_diag` on `Z` vs `pi/6`) strictly violate EPR no-signalling; overdamped
     complex-time tilt drives `p0_complexTilt -> 1` (breaking Born whenever `c0, c1 != 0`); non-commuting
     `PT`-symmetric tilt (`0 < eps < g`) has strictly real eigenvalues `+- sqrt(g^2 - eps^2)` with
     unit-modulus oscillations (zero `|0>` selection).
3. **Algebraic Hayden-Preskill Tripartite Identity & Bekenstein Bound (`CRY-179`, `CRY-182`):**
   - Given real entropy numbers satisfying complementary-subsystem identities `S_RE = S_L` and
     `S_RL = S_E` (encoding pure-state Schmidt complementarity), `I(R:E) + I(R:L) = 2 * S_R`
     identically (`= 2 log 2` for `S_R = log 2`).
   - Finite-dimensional Bekenstein saturation bound: `vnEntropy p <= log d` (`<= k * log 2` for `d = 2^k`). -/
theorem CleanCrystal_BellLoopholes_EverettDecoherence_And_HaydenPreskill :
    ((Core.expVal
          (BellAndSpeedLimit.chshOp
            ((BellAndSpeedLimit.sigXZ 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ((BellAndSpeedLimit.sigXZ (Real.pi / 2)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (BellAndSpeedLimit.sigXZ (-3 * Real.pi / 4)))
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (BellAndSpeedLimit.sigXZ (3 * Real.pi / 4))))
          BellAndSpeedLimit.psiSinglet = 2 * Real.sqrt 2 ∧
        2 < 2 * Real.sqrt 2) ∧
      (∀ (k : ℚ) (δ src : ℕ → E12ParityAndS1WaveBridge.FCC12 → ℚ)
          (T : ℕ) (x : E12ParityAndS1WaveBridge.FCC12),
        (∀ s y, LightConeAndLocality.ReachableWithin LightConeAndLocality.fccAdj T x y → δ s y = 0) →
        (∀ s y, LightConeAndLocality.ReachableWithin LightConeAndLocality.fccAdj T x y → src s y = 0) →
        (∀ t ≤ T + 1, E12ParityAndS1WaveBridge.ufWeightedS1 (E12ParityAndS1WaveBridge.fccWeights k) k δ t x = 0) ∧
        (∀ t ≤ T + 2, E12ParityAndS1WaveBridge.waveWeightedU (E12ParityAndS1WaveBridge.fccWeights k) k src t x = 0)) ∧
      (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
          (ρ : Matrix (α × β) (α × β) ℂ) (U_B : Matrix β β ℂ) (U_A : Matrix α α ℂ),
        U_Bᴴ * U_B = 1 → U_Aᴴ * U_A = 1 →
        SternGerlachAndNoSignalling.partialTraceB (((1 : Matrix α α ℂ) ⊗ₖ U_B) * ρ *
          ((1 : Matrix α α ℂ) ⊗ₖ U_B)ᴴ) = SternGerlachAndNoSignalling.partialTraceB ρ ∧
        SternGerlachAndNoSignalling.partialTraceA ((U_A ⊗ₖ (1 : Matrix β β ℂ)) * ρ *
          (U_A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) = SternGerlachAndNoSignalling.partialTraceA ρ) ∧
      (SternGerlachAndNoSignalling.partialTraceB SternGerlachAndNoSignalling.rhoSinglet = (1 / 2 : ℂ) • 1 ∧
        SternGerlachAndNoSignalling.partialTraceA SternGerlachAndNoSignalling.rhoSinglet = (1 / 2 : ℂ) • 1) ∧
      (¬ ∃ c : Fin 120 → Bool,
        ∀ r : Fin 85, (Finset.univ.filter fun k : Fin 8 =>
          c (E8DiscreteGleasonBornRule.gleasonFrames85 r k)).card = 1) ∧
      (∀ F : Fin 8 → Fin 120,
        (∀ k : Fin 8, E8DiscreteGleasonBornRule.IsD8Line (F k)) →
        E8DiscreteGleasonBornRule.IsE8OrthoFrame F →
        (Finset.univ.filter fun k : Fin 8 =>
          E8DiscreteGleasonBornRule.d8Color (F k) = true).card = 1) ∧
      (∀ {Λ : Type} [Fintype Λ] (p : Fin 2 × Fin 2 → Λ → ℝ) (A0 A1 B0 B1 : Λ → ℝ),
        (∀ xy l, 0 ≤ p xy l) → (∀ xy, ∑ l : Λ, p xy l = 1) →
        (∀ l, |A0 l| ≤ 1) → (∀ l, |A1 l| ≤ 1) → (∀ l, |B0 l| ≤ 1) → (∀ l, |B1 l| ≤ 1) →
        |chshCorrMD p A0 A1 B0 B1| ≤ 2 + 2 * measurementDepOverlap p ∧
        (|chshCorrMD p A0 A1 B0 B1| = 2 * Real.sqrt 2 →
          Real.sqrt 2 - 1 ≤ measurementDepOverlap p ∧ (41 / 100 : ℝ) < measurementDepOverlap p) ∧
        (∀ M_L1 : ℝ, (∀ xy xy' : Fin 2 × Fin 2, ∑ l : Λ, |p xy l - p xy' l| ≤ M_L1) →
          |chshCorrMD p A0 A1 B0 B1| ≤ 2 + 3 * M_L1))) ∧
    ((∀ (c0 c1 : ℂ) (θ : ℝ) (N : ℕ),
        rhoSysGMH c0 c1 θ N 0 0 = ((‖c0‖ ^ 2 : ℝ) : ℂ) ∧
        rhoSysGMH c0 c1 θ N 1 1 = ((‖c1‖ ^ 2 : ℝ) : ℂ) ∧
        ‖rhoSysGMH c0 c1 θ N 0 1‖ = ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N ∧
        decohGMH c0 c1 θ N 0 0 = (((1 / 2 : ℝ) * ‖c0‖ ^ 2 : ℝ) : ℂ) ∧
        decohGMH c0 c1 θ N 1 1 = (((1 / 2 : ℝ) * ‖c1‖ ^ 2 : ℝ) : ℂ) ∧
        ‖decohGMH c0 c1 θ N 0 1‖ = (1 / 2 : ℝ) * ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N ∧
        (‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 →
          Core.cNormSq (psiGMH c0 c1 θ N) = 1 ∧
          Matrix.trace (Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N) *
            Core.outerC (psiGMH c0 c1 θ N) (psiGMH c0 c1 θ N)) = 1)) ∧
      (∀ (c0 c1 : ℂ) (θ : ℝ), |Real.cos (2 * θ)| < 1 →
        Tendsto (fun N : ℕ => ‖rhoSysGMH c0 c1 θ N 0 1‖) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ‖decohGMH c0 c1 θ N 0 1‖) atTop (𝓝 0)) ∧
      ((∀ ψ : Fin 2 → ℂ, Core.cNormSq (phiSN_Cayley ψ) = Core.cNormSq ψ) ∧
        (let p0 := phiSN_Cayley ![1, 0]
         let p1 := phiSN_Cayley ![0, 1]
         let pp := phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
         let pm := phiSN_Cayley ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]
         let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
         let rhoX := (1 / 2 : ℂ) • (Core.outerC pp pp + Core.outerC pm pm)
         rhoZ 0 1 = -(4 / 9 : ℂ) ∧ rhoX 0 1 = 0 ∧ rhoZ ≠ rhoX) ∧
        (∀ (g : ℝ) (ψ : Fin 2 → ℂ), Core.cNormSq (phiNL_diag g ψ) = Core.cNormSq ψ) ∧
        (let c : ℝ := Real.sqrt 3 / 2
         let s : ℝ := 1 / 2
         let p0 := phiNL_diag Real.pi ![1, 0]
         let p1 := phiNL_diag Real.pi ![0, 1]
         let p_th := phiNL_diag Real.pi ![(c : ℂ), (s : ℂ)]
         let m_th := phiNL_diag Real.pi ![-(s : ℂ), (c : ℂ)]
         let rhoZ := (1 / 2 : ℂ) • (Core.outerC p0 p0 + Core.outerC p1 p1)
         let rhoTh := (1 / 2 : ℂ) • (Core.outerC p_th p_th + Core.outerC m_th m_th)
         rhoZ 0 1 = 0 ∧ rhoTh 0 1 = Complex.I * ((Real.sqrt 3 / 4 : ℝ) : ℂ) ∧ rhoTh ≠ rhoZ)) ∧
      (∀ c0 c1 : ℂ, c0 ≠ 0 →
        Tendsto (p0_complexTilt c0 c1) atTop (𝓝 1) ∧
        (c1 ≠ 0 → ‖c0‖ ^ 2 + ‖c1‖ ^ 2 = 1 → ‖c0‖ ^ 2 < 1)) ∧
      (∀ (eps g : ℝ), 0 < eps → eps < g →
        let ω := Real.sqrt (g ^ 2 - eps ^ 2)
        let vp : Fin 2 → ℂ := ![(g : ℂ), (ω : ℂ) + Complex.I * (eps : ℂ)]
        let vm : Fin 2 → ℂ := ![(g : ℂ), -(ω : ℂ) + Complex.I * (eps : ℂ)]
        0 < ω ∧
        H_PT_tilt eps g * H_PT_tilt eps g = ((g ^ 2 - eps ^ 2 : ℝ) : ℂ) • 1 ∧
        vp ≠ 0 ∧ vm ≠ 0 ∧
        H_PT_tilt eps g *ᵥ vp = (ω : ℂ) • vp ∧
        H_PT_tilt eps g *ᵥ vm = (-(ω : ℂ)) • vm ∧
        (∀ t : ℝ, ‖Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1))) ∧
    ((∀ S_R S_E S_L S_RE S_RL : ℝ,
        S_RE = S_L → S_RL = S_E →
        mutualInfo S_R S_E S_RE + mutualInfo S_R S_L S_RL = 2 * S_R ∧
        (S_R = Real.log 2 → mutualInfo S_R S_E S_RE + mutualInfo S_R S_L S_RL = 2 * Real.log 2)) ∧
      (∀ (d : ℕ) (_hd : 0 < d) (p : Fin d → ℝ),
        (∀ i, 0 ≤ p i) → ∑ i : Fin d, p i = 1 →
        vnEntropy p ≤ Real.log (d : ℝ)) ∧
      (∀ (k : ℕ) (p : Fin (2 ^ k) → ℝ),
        (∀ i, 0 ≤ p i) → ∑ i : Fin (2 ^ k), p i = 1 →
        vnEntropy p ≤ (k : ℝ) * Real.log 2)) := by
  have hbell := BellAndSpeedLimit.CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2.2.2.2.2.2.2.1
  have hNS := SternGerlachAndNoSignalling.CleanCrystal_BipartiteNoSignalling_PartialTrace_E12AndQubit
  have hlc :=
    LightConeAndLocality.CleanCrystal_S1_And_Walk_Strict_LightCone_LiebRobinson.{0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1.2.1
  refine ⟨⟨⟨hbell.1, hbell.1 ▸ hbell.2⟩,
      hlc,
      fun ρ U_B U_A hUB hUA =>
        ⟨((hNS.1 ρ).2.2.1 1 U_B hUB (mul_eq_one_comm.mp hUB)).1,
         ((hNS.1 ρ).2.2.2 1 U_A hUA (mul_eq_one_comm.mp hUA)).1⟩,
      ⟨hNS.2.2.1.2.2.1, hNS.2.2.1.2.2.2⟩,
      E8DiscreteGleasonBornRule.E8_kochen_specker_no_coloring.1,
      E8DiscreteGleasonBornRule.D8_56_lines_colorable,
      fun p A0 A1 B0 B1 hp hs ha0 ha1 hb0 hb1 =>
        hall_superdeterminism_bounds p A0 A1 B0 B1 hp hs ha0 ha1 hb0 hb1⟩,
    ⟨fun c0 c1 θ N =>
        let hg := gmh_decoherence_laws c0 c1 θ N
        ⟨hg.1, hg.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
          hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2⟩,
      fun c0 c1 θ hcos => by
        refine ⟨?_, ?_⟩
        · rw [show (fun N : ℕ => ‖rhoSysGMH c0 c1 θ N 0 1‖) =
              fun N : ℕ => ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N by
              funext N; exact (gmh_decoherence_laws c0 c1 θ N).2.2.2.1]
          exact tendsto_geom_abs_zero (‖c0‖ * ‖c1‖) |Real.cos (2 * θ)| (abs_nonneg _) hcos
        · rw [show (fun N : ℕ => ‖decohGMH c0 c1 θ N 0 1‖) =
              fun N : ℕ => (1 / 2 : ℝ) * ‖c0‖ * ‖c1‖ * |Real.cos (2 * θ)| ^ N by
              funext N; exact (gmh_decoherence_laws c0 c1 θ N).2.2.2.2.2.2.2.1]
          exact tendsto_geom_abs_zero ((1 / 2 : ℝ) * ‖c0‖ * ‖c1‖) |Real.cos (2 * θ)| (abs_nonneg _) hcos,
      sn_epr_nosignalling_violation,
      complex_tilt_obstructions.1,
      complex_tilt_obstructions.2⟩,
    ⟨fun S_R S_E S_L S_RE S_RL hRE hRL => by
        unfold mutualInfo
        rw [hRE, hRL]
        exact ⟨by ring, fun h => by rw [h]; ring⟩,
      fun _d hd p hp_nn hp_sum => bekenstein_entropy_bound hd p hp_nn hp_sum,
      fun k p hp_nn hp_sum => by
        have h1 := bekenstein_entropy_bound (pow_pos (by norm_num) k) p hp_nn hp_sum
        push_cast at h1
        rw [Real.log_pow] at h1
        exact h1⟩⟩


/-! ## §4 Master Clean-Crystal Synthesis & Standard Axioms Check -/

/-- **Master Theorem (`Why3Plus1_SpinStatistics_And_EverettLoopholes_master`, `CRY-130`, `CRY-163`, `CRY-170`, `CRY-181`, `CRY-179`, `shape, not a result`):**
Bundles all three Wave 8 clean-crystal headline pillars into a single verified theorem:
1. Why `3+1` (`CRY-130`): `E_8..E_{14}` determinants `9 - n` & Lorentzian `(n - 1, 1, 0)` (`n = 10..14`),
   `E_8^perp` orthogonal commutant tower isolating `E_{12} = E_8 perp (A_3 + 1 time)`, quaternionic
   `E_1` / `SL(2, C)` / `Cl(1, 3)` vs `Cl(1, 4)` Weyl splitting obstruction / `D = 4` (`d = 3`) uniqueness,
   and honest `E_{10}` level-`0` `S_{10}` symmetry;
2. Clean-crystal spin-statistics obstruction (`CRY-163`): Dirac Fock positivity vs unbounded-below &
   ghost bosonic `CCR`, `FCC12` & Dirac `t = 0` spacelike microcausality obstructions, and exact `(-1)^{2s}`
   `2*pi` rotation dichotomy;
3. Bell's loopholes (`CRY-170`), Everettian decoherence vs single-click obstructions (`CRY-181`), and
   tripartite Hayden-Preskill identity `I(R:E) + I(R:L) = 2 S(R)` with Bekenstein bound (`CRY-179`, `CRY-182`). -/
theorem Why3Plus1_SpinStatistics_And_EverettLoopholes_master :
    (∀ n ∈ ([10, 11, 12, 13, 14] : List ℕ),
      (cartanE_gen n).det = 9 - (n : ℤ) ∧
      (gramPerpLor n).det = 9 - (n : ℤ) ∧
      E10126AndE11E12GravityLine.nrmE n (wTime n) = -((n : ℤ) - 9) * ((n : ℤ) - 8)) ∧
    ((cartanE_gen 12).submatrix (idxTailA 12) (idxTailA 12) = CartanMatrix.A 3 ∧
      wTime 12 = E10126AndE11E12GravityLine.w_time ∧
      (∀ D : ℕ, 3 ≤ D → (D * (D - 3) / 2 = 2 ↔ D = 4)) ∧
      (∀ D : ℕ, 4 ≤ D → (E10126AndE11E12GravityLine.rSplit (D : ℚ) = 2 ↔ D = 4)) ∧
      (∀ d : ℕ, 1 ≤ d → ((4 - (d : ℤ) > 0) ∧ 3 ≤ d ∧ Odd d ↔ d = 3)) ∧
      (∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        (∀ μ : Fin 5, X * gamma5D μ + gamma5D μ * X = 0) → X = 0) ∧
      (∀ σ : Equiv.Perm (Fin 10),
        (permMat10 ℚ σ)ᵀ * E10KasnerBilliard.dewittG 10 * (permMat10 ℚ σ) =
          E10KasnerBilliard.dewittG 10)) ∧
    ((∀ ω : ℝ, 0 < ω →
        (∀ ψ : Fin 4 → ℂ, 0 ≤ Core.expVal (H_CAR_fock ω) ψ) ∧
        (∀ B : ℝ, ∃ nd : ℕ, ω * ((0 : ℝ) - (nd : ℝ)) < B) ∧
        (∀ k : ℕ, ghostNorm (2 * k + 1) < 0)) ∧
      (∀ (L : ℕ) (_hL : 0 < L) (x : Fin 3 → ℤ) (i j : Fin 5),
        photonCCR3 L (fun m => Photon.omegaFCC (kGrid3 L m 0) (kGrid3 L m 1) (kGrid3 L m 2))
          (intVec3R x) i j = 0) ∧
      deltaCAR3 4
        (fun m => Photon.omegaFCC (kGrid3 4 m 0) (kGrid3 4 m 1) (kGrid3 4 m 2))
        (intVec3R ![1, 1, 0]) ≠ 0 ∧
      (∀ (L : ℕ) (hL : 0 < L) (dx : Fin 3 → Fin L),
        fccDirac_CAR_t0 L dx =
          (if dx = (fun _ => ⟨0, hL⟩) then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else 0)) ∧
      (∀ r4 m : ℝ, 0 ≤ r4 → 0 < m → fccDirac_CCR_t0 4 r4 m ![1, 1, 0] ≠ 0) ∧
      (SpinorAndDirac.U64 10 * SpinorAndDirac.U64 11) ^ 3 = -1 ∧
      rotZ3 (2 * Real.pi) = 1) ∧
    ((2 < Core.expVal
        (BellAndSpeedLimit.chshOp
          ((BellAndSpeedLimit.sigXZ 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ((BellAndSpeedLimit.sigXZ (Real.pi / 2)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (BellAndSpeedLimit.sigXZ (-3 * Real.pi / 4)))
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (BellAndSpeedLimit.sigXZ (3 * Real.pi / 4))))
        BellAndSpeedLimit.psiSinglet) ∧
      (∀ {Λ : Type} [Fintype Λ] (p : Fin 2 × Fin 2 → Λ → ℝ) (A0 A1 B0 B1 : Λ → ℝ),
        (∀ xy l, 0 ≤ p xy l) → (∀ xy, ∑ l : Λ, p xy l = 1) →
        (∀ l, |A0 l| ≤ 1) → (∀ l, |A1 l| ≤ 1) → (∀ l, |B0 l| ≤ 1) → (∀ l, |B1 l| ≤ 1) →
        |chshCorrMD p A0 A1 B0 B1| = 2 * Real.sqrt 2 →
        Real.sqrt 2 - 1 ≤ measurementDepOverlap p ∧ (41 / 100 : ℝ) < measurementDepOverlap p) ∧
      (∀ (c0 c1 : ℂ) (θ : ℝ), |Real.cos (2 * θ)| < 1 →
        Tendsto (fun N : ℕ => ‖decohGMH c0 c1 θ N 0 1‖) atTop (𝓝 0)) ∧
      (∀ c0 c1 : ℂ, c0 ≠ 0 → Tendsto (p0_complexTilt c0 c1) atTop (𝓝 1)) ∧
      (∀ (eps g : ℝ), 0 < eps → eps < g →
        H_PT_tilt eps g *ᵥ ![(g : ℂ), (Real.sqrt (g ^ 2 - eps ^ 2) : ℂ) + Complex.I * (eps : ℂ)] =
          (Real.sqrt (g ^ 2 - eps ^ 2) : ℂ) •
            ![(g : ℂ), (Real.sqrt (g ^ 2 - eps ^ 2) : ℂ) + Complex.I * (eps : ℂ)]) ∧
      (∀ S_R S_E S_L S_RE S_RL : ℝ, S_RE = S_L → S_RL = S_E →
        mutualInfo S_R S_E S_RE + mutualInfo S_R S_L S_RL = 2 * S_R) ∧
      (∀ (d : ℕ) (_hd : 0 < d) (p : Fin d → ℝ),
        (∀ i, 0 ≤ p i) → ∑ i : Fin d, p i = 1 → vnEntropy p ≤ Real.log (d : ℝ))) := by
  obtain ⟨⟨_, _, _, hLor⟩, ⟨hperp_all, _, _, _, hA3, _, _, hw12, _⟩,
      ⟨_, ⟨_, _, _, _, hnoAnti⟩, ⟨hGpol, hrS, hEH, _⟩⟩, ⟨hS10, _⟩⟩ :=
    Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry
  obtain ⟨hfock, ⟨_, hphFCC, ⟨_, _, hCAR110⟩⟩, ⟨_, hDiracCAR, _, hDiracCCR⟩,
      ⟨⟨hU64, _⟩, ⟨_, hRot3, _⟩⟩⟩ :=
    CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase
  obtain ⟨⟨hB_val, _, _, _, _, _, hHall⟩, ⟨_, hDecohLim, _, hTiltLim, hPT⟩, ⟨hHP, hBek, _⟩⟩ :=
    CleanCrystal_BellLoopholes_EverettDecoherence_And_HaydenPreskill
  refine ⟨fun n hn => ?_, ⟨hA3, hw12, hGpol, hrS, hEH, hnoAnti, fun σ => (hS10 σ).1⟩,
    ⟨fun ω hω => ?_, hphFCC, hCAR110, hDiracCAR, fun r4 m hr4 hm => (hDiracCCR r4 m hr4 hm).2,
      hU64, hRot3⟩,
    ⟨hB_val.1 ▸ hB_val.2,
      fun p A0 A1 B0 B1 hp hs ha0 ha1 hb0 hb1 hS =>
        (hHall p A0 A1 B0 B1 hp hs ha0 ha1 hb0 hb1).2.1 hS,
      fun c0 c1 θ hcos => (hDecohLim c0 c1 θ hcos).2,
      fun c0 c1 hc0 => (hTiltLim c0 c1 hc0).1,
      fun eps g heps hlt => by
        obtain ⟨_, _, _, _, hvp, _⟩ := hPT eps g heps hlt
        exact hvp,
      fun S_R S_E S_L S_RE S_RL hRE hRL => (hHP S_R S_E S_L S_RE S_RL hRE hRL).1,
      fun d hd p hp_nn hp_sum => hBek d hd p hp_nn hp_sum⟩⟩
  · obtain ⟨_, hperp_det, _, _, _, _, hperp_nrm, _⟩ := hperp_all n (List.mem_cons_of_mem 9 hn)
    exact ⟨(hLor n hn).1, hperp_det, hperp_nrm⟩
  · obtain ⟨⟨_, _, hcarPos⟩, ⟨_, _, hccrUnb⟩, ⟨_, _, _, hghost⟩⟩ := hfock ω hω
    exact ⟨hcarPos, hccrUnb, hghost⟩

#print axioms Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry
#print axioms CleanCrystal_SpinStatistics_FockPositivity_Microcausality_And_2PiPhase
#print axioms CleanCrystal_BellLoopholes_EverettDecoherence_And_HaydenPreskill
#print axioms Why3Plus1_SpinStatistics_And_EverettLoopholes_master

end Reached.Why3Plus1SpinStatisticsAndEverettLoopholes

