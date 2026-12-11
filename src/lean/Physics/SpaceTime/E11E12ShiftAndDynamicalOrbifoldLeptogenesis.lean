import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Physics.Particles.ThreeGenerations
import Physics.Particles.WeinbergAngle
import Physics.Particles.StrongCP
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Physics.Particles.E10126AndE11E12GravityLine

/-!
# `E_{11}`/`E_{12}` Gravitomagnetic `g_{0i}` Shift, `4D` Trace Obstruction, Dynamical `E_8` Orbifold Instability, Hosotani `m_W / M_c = 3/8`, and `w_0 * CP` lattice Leptogenesis

**Records:** CRY-138, CRY-467
**Shows:**
- Exact rational DeWitt metrics `dewittMetric n = I_n - (1 / (n - 9)) J_n` and embeddings `dewittPhi n` for `n = 10, 11, 12, 13`: exact Cartan isometries `(dewittPhi n)ᵀ * dewittMetric n * dewittPhi n = (cartanE n).map Int.cast`, determinants `(1/3, 2/3, 1, 4/3)` (unimodular at `E_{12}`) and `(-9, -9/2, -3, -9/4)`, `l =.
- Dynamical `1D` Bernoulli `B_4` Casimir instability of trivial `E_8` (`Z_1`) under periodic fermion BCs across exact `e8Roots` orbifolds (`E_per(Z_3) = -328/9 < E_per(N = 4) = -29/2 < E_per(K3 Z_5) = -1592/125 < E_per(SU(5) x SU(5)) = -88/25 < E_per(Z_1) = 8`), plus the honest antiperiodic sign flip (`E_AP(Z_1) = -232`.
- `w_0 * CP` lattice Leptogenesis (`theta_QCD = 0` with `epsilon_1 != 0`): universal `1`-step skew-symmetric `w_0 * CP` no-go (`epsilon_i = 0`), contrasted with explicit Gaussian, `Z_5`, and `Z_{30}` `1+2`-step `w_0 * CP`-invariant `(Y_nu, M_R)` witnesses achieving `(det (Y_u * Y_d)).im = 0`, `(det M_R).im = 0`.
**Does not show:**
- Numerical Boltzmann ODE integration, dynamical modulus stabilization fixing `alpha_GUT` or `M_R` scale, or any comparison with experimental parameters.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/SpaceTime/E11E12ShiftAndDynamicalOrbifoldLeptogenesis, Physics/Particles/Z5Z6OrbifoldAndNelsonBarrCP, Reached/Why3Plus1HuygensProtonBaryogenesisAndDarkMatter] is a top-down.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.Core
open Physics.Particles.StandardModelBase
open Physics.Particles.ThreeGenerations
open Physics.Particles.WeinbergAngle
open Physics.Particles.StrongCP
open Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP

/-! ## §1 `E_{10}..E_{13}` DeWitt Isometries, `l = 0` `g_{0i}` Shift Roots, and `4D` Trace Obstruction -/

/-- DeWitt metric `G_n = I_n - (1 / (n - 9)) J_n` on `ℚ^n` (`n ≥ 10`). -/
def dewittMetric (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (if i = j then (1 : ℚ) else 0) - 1 / ((n : ℚ) - 9)

/-- Exact DeWitt Cartan embedding `Phi_n : ℚ^n → ℚ^n`:
`e_0 ↦ (-1, 1, 0..0)`, `e_1 ↦ (2/3, 2/3, 2/3, -1/3, ..., -1/3)`,
and `e_k ↦ e_k - e_{k-1}` for `k ≥ 2`. -/
def dewittPhi (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if j.val = 0 then (if i.val = 0 then -1 else if i.val = 1 then 1 else 0)
    else if j.val = 1 then (if i.val < 3 then (2 / 3 : ℚ) else -(1 / 3 : ℚ))
    else if i = j then 1 else if i.val + 1 = j.val then -1 else 0

/-- Integer cleared matrix `3 * dewittPhi n`. -/
def phi3Z (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val = 0 then (if i.val = 0 then -3 else if i.val = 1 then 3 else 0)
    else if j.val = 1 then (if i.val < 3 then 2 else -1)
    else if i = j then 3 else if i.val + 1 = j.val then -3 else 0

/-- Integer cleared DeWitt metric `(n - 9) * dewittMetric n`. -/
def gClearedZ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then (n : ℤ) - 9 else 0) - 1

/-- Lower-triangular unit-diagonal cumulative sum matrix `lCumZ n`. -/
def lCumZ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if j.val ≤ i.val then 1 else 0

private lemma phi3Z_cast (n : ℕ) :
    (3 : ℚ) • dewittPhi n = (phi3Z n).map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, dewittPhi, phi3Z, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma gClearedZ_cast (n : ℕ) (hn : 10 ≤ n) :
    (((n : ℚ) - 9) : ℚ) • dewittMetric n = (gClearedZ n).map (Int.cast : ℤ → ℚ) := by
  have hne : (n : ℚ) - 9 ≠ 0 := by
    have : (10 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, dewittMetric, gClearedZ, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> (push_cast; field_simp [hne]; try ring)

private lemma lCumZ_det (n : ℕ) : (lCumZ n).det = 1 := by
  have htri : (lCumZ n)ᵀ.IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    simp only [Matrix.transpose_apply, lCumZ, Matrix.of_apply]
    split_ifs with h
    · omega
    · rfl
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [lCumZ]

private lemma dewitt_isom10_chk :
    (phi3Z 10)ᵀ * gClearedZ 10 * phi3Z 10 = (9 * (10 - 9) : ℤ) • cartanE 10 := by
  decide +kernel

private lemma dewitt_isom11_chk :
    (phi3Z 11)ᵀ * gClearedZ 11 * phi3Z 11 = (9 * (11 - 9) : ℤ) • cartanE 11 := by
  decide +kernel

private lemma dewitt_isom12_chk :
    (phi3Z 12)ᵀ * gClearedZ 12 * phi3Z 12 = (9 * (12 - 9) : ℤ) • cartanE 12 := by
  decide +kernel

private lemma dewitt_isom13_chk :
    (phi3Z 13)ᵀ * gClearedZ 13 * phi3Z 13 = (9 * (13 - 9) : ℤ) • cartanE 13 := by
  decide +kernel

private lemma dewitt_isom_from_chk (n : ℕ) (hn : 10 ≤ n)
    (hchk : (phi3Z n)ᵀ * gClearedZ n * phi3Z n = (9 * ((n : ℤ) - 9)) • cartanE n) :
    (dewittPhi n)ᵀ * dewittMetric n * dewittPhi n = (cartanE n).map (Int.cast : ℤ → ℚ) := by
  have hq := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hchk
  rw [intCast_matrix_mul_gen, intCast_matrix_mul_gen, intCast_matrix_trans_gen,
    intCast_matrix_smul_gen, ← phi3Z_cast, ← gClearedZ_cast n hn] at hq
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hq
  have hne : (3 * (((n : ℚ) - 9) * 3) : ℚ) ≠ 0 := by
    have : (10 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  have hcast_eq : (((9 * ((n : ℤ) - 9) : ℤ) : ℚ)) = (3 * (((n : ℚ) - 9) * 3) : ℚ) := by
    push_cast; ring
  rw [hcast_eq] at hq
  ext i j
  have hij := congrFun (congrFun hq i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hne hij

private def cycPerm10 : Equiv.Perm (Fin 10) :=
  Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5 *
  Equiv.swap 5 6 * Equiv.swap 6 7 * Equiv.swap 7 8 * Equiv.swap 8 9

private def cycPerm11 : Equiv.Perm (Fin 11) :=
  Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5 *
  Equiv.swap 5 6 * Equiv.swap 6 7 * Equiv.swap 7 8 * Equiv.swap 8 9 * Equiv.swap 9 10

private def cycPerm12 : Equiv.Perm (Fin 12) :=
  Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5 *
  Equiv.swap 5 6 * Equiv.swap 6 7 * Equiv.swap 7 8 * Equiv.swap 8 9 * Equiv.swap 9 10 *
  Equiv.swap 10 11

private def cycPerm13 : Equiv.Perm (Fin 13) :=
  Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5 *
  Equiv.swap 5 6 * Equiv.swap 6 7 * Equiv.swap 7 8 * Equiv.swap 8 9 * Equiv.swap 9 10 *
  Equiv.swap 10 11 * Equiv.swap 11 12

private lemma phi3Z_10_det_chk :
    ((lCumZ 10 * phi3Z 10).submatrix id cycPerm10).IsUpperTriangular ∧
    (∏ i : Fin 10, ((lCumZ 10 * phi3Z 10).submatrix id cycPerm10) i i) = 19683 ∧
    (Equiv.Perm.sign cycPerm10 : ℤ) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide⟩

private lemma phi3Z_11_det_chk :
    ((lCumZ 11 * phi3Z 11).submatrix id cycPerm11).IsUpperTriangular ∧
    (∏ i : Fin 11, ((lCumZ 11 * phi3Z 11).submatrix id cycPerm11) i i) = -118098 ∧
    (Equiv.Perm.sign cycPerm11 : ℤ) = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide⟩

private lemma phi3Z_12_det_chk :
    ((lCumZ 12 * phi3Z 12).submatrix id cycPerm12).IsUpperTriangular ∧
    (∏ i : Fin 12, ((lCumZ 12 * phi3Z 12).submatrix id cycPerm12) i i) = 531441 ∧
    (Equiv.Perm.sign cycPerm12 : ℤ) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide⟩

private lemma phi3Z_13_det_chk :
    ((lCumZ 13 * phi3Z 13).submatrix id cycPerm13).IsUpperTriangular ∧
    (∏ i : Fin 13, ((lCumZ 13 * phi3Z 13).submatrix id cycPerm13) i i) = -2125764 ∧
    (Equiv.Perm.sign cycPerm13 : ℤ) = -1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide⟩

private lemma dewittPhi_det_of_upper {n : ℕ} (σ : Equiv.Perm (Fin n)) (prodD sgn : ℤ)
    (hut : ((lCumZ n * phi3Z n).submatrix id σ).IsUpperTriangular)
    (hprod : (∏ i : Fin n, ((lCumZ n * phi3Z n).submatrix id σ) i i) = prodD)
    (hsgn : (Equiv.Perm.sign σ : ℤ) = sgn)
    (hsgn_sq : sgn * sgn = 1) :
    (dewittPhi n).det = (sgn * prodD : ℚ) / (3 : ℚ) ^ n := by
  let M := lCumZ n * phi3Z n
  have h1 : (M.submatrix id σ).det = prodD := by
    rw [Matrix.det_of_isUpperTriangular hut, hprod]
  have h2 : (M.submatrix id σ).det = (Equiv.Perm.sign σ : ℤ) * M.det := by
    rw [← Matrix.det_transpose (M.submatrix id σ)]
    have htr : (M.submatrix id σ)ᵀ = Mᵀ.submatrix σ id := by
      ext i j; rfl
    rw [htr, Matrix.det_permute, Matrix.det_transpose]
    rfl
  have hM : M.det = sgn * prodD := by
    rw [h1, hsgn] at h2
    have hmul := congrArg (sgn * ·) h2
    calc M.det = (sgn * sgn) * M.det := by rw [hsgn_sq, one_mul]
      _ = sgn * (sgn * M.det) := by ring
      _ = sgn * prodD := hmul.symm
  have hphiZ : (phi3Z n).det = sgn * prodD := by
    have hM' : M.det = (lCumZ n).det * (phi3Z n).det := Matrix.det_mul _ _
    rw [lCumZ_det, one_mul] at hM'
    rw [← hM', hM]
  have hcast : ((3 : ℚ) ^ n) * (dewittPhi n).det = ((sgn * prodD : ℤ) : ℚ) := by
    have hd := congrArg Matrix.det (phi3Z_cast n)
    rw [Matrix.det_smul, Fintype.card_fin] at hd
    change (3 : ℚ) ^ n * (dewittPhi n).det = ((Int.castRingHom ℚ).mapMatrix (phi3Z n)).det at hd
    rw [← RingHom.map_det (Int.castRingHom ℚ) (phi3Z n), hphiZ] at hd
    simpa using hd
  have h3pow : (3 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact eq_div_of_mul_eq h3pow (by simpa [mul_comm] using hcast)

/-- **Theorem 1.1 (`E_{10}..E_{13}` Exact Rational DeWitt Isometries & Determinants, `W4-2`, `shape, not a result`):**
1. `(dewittPhi n)ᵀ * dewittMetric n * dewittPhi n = (cartanE n).map Int.cast` for `n = 10, 11, 12, 13`.
2. Exact determinants `(dewittPhi 10).det = 1/3`, `(dewittPhi 11).det = 2/3`,
   `(dewittPhi 12).det = 1` (unimodular), `(dewittPhi 13).det = 4/3`, and
   `(dewittMetric 10..13).det = (-9, -9/2, -3, -9/4)`. -/
theorem dewitt_isometries_and_dets :
    (∀ n ∈ ([10, 11, 12, 13] : List ℕ),
      (dewittPhi n)ᵀ * dewittMetric n * dewittPhi n = (cartanE n).map (Int.cast : ℤ → ℚ)) ∧
    ((dewittPhi 10).det = 1 / 3 ∧ (dewittPhi 11).det = 2 / 3 ∧
      (dewittPhi 12).det = 1 ∧ (dewittPhi 13).det = 4 / 3) ∧
    ((dewittMetric 10).det = -9 ∧ (dewittMetric 11).det = -9 / 2 ∧
      (dewittMetric 12).det = -3 ∧ (dewittMetric 13).det = -9 / 4) := by
  have his10 := dewitt_isom_from_chk 10 (by omega) dewitt_isom10_chk
  have his11 := dewitt_isom_from_chk 11 (by omega) dewitt_isom11_chk
  have his12 := dewitt_isom_from_chk 12 (by omega) dewitt_isom12_chk
  have his13 := dewitt_isom_from_chk 13 (by omega) dewitt_isom13_chk
  have his_all : ∀ n ∈ ([10, 11, 12, 13] : List ℕ),
      (dewittPhi n)ᵀ * dewittMetric n * dewittPhi n = (cartanE n).map (Int.cast : ℤ → ℚ) := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> assumption
  have hd10 : (dewittPhi 10).det = 1 / 3 := by
    have h := dewittPhi_det_of_upper cycPerm10 19683 1
      phi3Z_10_det_chk.1 phi3Z_10_det_chk.2.1 phi3Z_10_det_chk.2.2 (by norm_num)
    norm_num at h ⊢; exact h
  have hd11 : (dewittPhi 11).det = 2 / 3 := by
    have h := dewittPhi_det_of_upper cycPerm11 (-118098) (-1)
      phi3Z_11_det_chk.1 phi3Z_11_det_chk.2.1 phi3Z_11_det_chk.2.2 (by norm_num)
    norm_num at h ⊢; exact h
  have hd12 : (dewittPhi 12).det = 1 := by
    have h := dewittPhi_det_of_upper cycPerm12 531441 1
      phi3Z_12_det_chk.1 phi3Z_12_det_chk.2.1 phi3Z_12_det_chk.2.2 (by norm_num)
    norm_num at h ⊢; exact h
  have hd13 : (dewittPhi 13).det = 4 / 3 := by
    have h := dewittPhi_det_of_upper cycPerm13 (-2125764) (-1)
      phi3Z_13_det_chk.1 phi3Z_13_det_chk.2.1 phi3Z_13_det_chk.2.2 (by norm_num)
    norm_num at h ⊢; exact h
  rcases E8_To_E13_CartanDet_Signature_And_GravityLineCuts.1 with ⟨_, _, hC10, hC11, hC12, hC13⟩
  have hg_of : ∀ (n : ℕ) (dP : ℚ) (dC : ℤ),
      (dewittPhi n)ᵀ * dewittMetric n * dewittPhi n = (cartanE n).map (Int.cast : ℤ → ℚ) →
      (dewittPhi n).det = dP → (cartanE n).det = dC →
      dP ^ 2 * (dewittMetric n).det = (dC : ℚ) := by
    intro n dP dC his hd hc
    have hdm := congrArg Matrix.det his
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd] at hdm
    have hcQ : ((cartanE n).map (Int.cast : ℤ → ℚ)).det = (dC : ℚ) := by
      change ((Int.castRingHom ℚ).mapMatrix (cartanE n)).det = (dC : ℚ)
      rw [← RingHom.map_det (Int.castRingHom ℚ) (cartanE n), hc]; simp
    rw [hcQ] at hdm
    linear_combination hdm
  have hg10 : (dewittMetric 10).det = -9 := by
    have h := hg_of 10 (1 / 3) (-1) his10 hd10 hC10; norm_num at h; linarith
  have hg11 : (dewittMetric 11).det = -9 / 2 := by
    have h := hg_of 11 (2 / 3) (-2) his11 hd11 hC11; norm_num at h; linarith
  have hg12 : (dewittMetric 12).det = -3 := by
    have h := hg_of 12 1 (-3) his12 hd12 hC12; norm_num at h; linarith
  have hg13 : (dewittMetric 13).det = -9 / 4 := by
    have h := hg_of 13 (4 / 3) (-4) his13 hd13 hC13; norm_num at h; linarith
  exact ⟨his_all, ⟨hd10, hd11, hd12, hd13⟩, ⟨hg10, hg11, hg12, hg13⟩⟩

/-! ### `l = 0` Gravitomagnetic `g_{0i}` Shift Roots and Temporal Involution `Omega_t` -/

/-- The `55` pairs `(a, b)` with `0 ≤ a < b ≤ 10`. -/
def a10PosPairs55 : List (Fin 11 × Fin 11) :=
  (List.finRange 11).flatMap fun a =>
    (List.finRange 11).filterMap fun b => if a.val < b.val then some (a, b) else none

/-- Positive `A_{10}` root `∑_{p=a}^{b-1} eVec 11 (idxE11_A10 p)` inside `E_{11}` (`l = 0`, node `1` absent). -/
def a10RootOf (a b : Fin 11) : Fin 11 → ℤ :=
  ∑ p : Fin 10, if a.val ≤ p.val ∧ p.val < b.val then eVec 11 (idxE11_A10 p) else 0

/-- The `55` positive roots of `A_{10}` in `E_{11}` (`l = 0`, cutting node `1`). -/
def a10PosRoots55 : List (Fin 11 → ℤ) :=
  a10PosPairs55.map fun p => a10RootOf p.1 p.2

/-- The `6` positive roots of `A_3` in `E_{12}` (`l = 0`, cutting node `8`). -/
def a3PosRoots6_E12 : List (Fin 12 → ℤ) :=
  [eVec 12 9,
   eVec 12 10,
   eVec 12 11,
   eVec 12 9 + eVec 12 10,
   eVec 12 10 + eVec 12 11,
   eVec 12 9 + eVec 12 10 + eVec 12 11]

/-- Ordered strict pairs `{ (i, j) : Fin n × Fin n // i < j }`. -/
abbrev PairLt (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Ordered weak pairs `{ (i, j) : Fin n × Fin n // i ≤ j }`. -/
abbrev PairLe (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- Elementary `n x n` rational matrix `E_{r, c}`. -/
def eMatQ {n : ℕ} (r c : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i = r ∧ j = c then 1 else 0

/-- Lorentzian spatial-first / time-last metric `eta = diag(+1, ..., +1, -1)`. -/
def etaSpatialLast (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal fun i : Fin n => if i.val + 1 = n then (-1 : ℚ) else 1

/-- Lorentzian temporal involution `Omega_t(X) = -eta Xᵀ eta` on `gl(n)`. -/
def omegaT (n : ℕ) (X : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  -(etaSpatialLast n * Xᵀ * etaSpatialLast n)

/-- `so(1, n-1)` basis generator (`+1`-eigenspace of `omegaT n`) indexed by `PairLt n`:
spatial rotations (`j.val + 1 < n`) and boosts (`j.val + 1 = n`). -/
def soLorentzGen (n : ℕ) (p : PairLt n) : Matrix (Fin n) (Fin n) ℚ :=
  let sgn : ℚ := if p.1.2.val + 1 = n then 1 else -1
  eMatQ p.1.1 p.1.2 + sgn • eMatQ p.1.2 p.1.1

/-- Symmetric metric mode generator (`-1`-eigenspace of `omegaT n`) indexed by `PairLe n`:
lapse (`i = j = n-1`), shifts `g_{0i}` (`i < j = n-1`), and spatial metrics (`i ≤ j < n-1`). -/
def symMetricGen (n : ℕ) (p : PairLe n) : Matrix (Fin n) (Fin n) ℚ :=
  if p.1.1 = p.1.2 then eMatQ p.1.1 p.1.1
  else if p.1.2.val + 1 = n then eMatQ p.1.1 p.1.2 - eMatQ p.1.2 p.1.1
  else eMatQ p.1.1 p.1.2 + eMatQ p.1.2 p.1.1

private lemma a10RootOf_base :
    ∀ a : Fin 10,
      a10RootOf ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ = eVec 11 (idxE11_A10 a) := by
  decide +kernel

private lemma a10RootOf_step :
    ∀ a b : Fin 11, a.val + 1 < b.val →
      sE 11 (idxE11_A10 ⟨b.val - 1, by omega⟩) (a10RootOf a ⟨b.val - 1, by omega⟩) =
        a10RootOf a b := by
  decide +kernel

private lemma a10RootOf_isRoot :
    ∀ a b : Fin 11, a.val < b.val → IsRoot (cartanE 11) (a10RootOf a b) := by
  intro a b hab
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b.val = a.val + k + 1 := ⟨b.val - a.val - 1, by omega⟩
  induction k generalizing b with
  | zero =>
    have ha10 : a.val < 10 := by omega
    have hb_eq : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb_eq, a10RootOf_base ⟨a.val, ha10⟩]
    exact IsRoot.simple _
  | succ k ih =>
    have hlt1 : a.val + 1 < b.val := by omega
    have hprev_lt : a.val < b.val - 1 := by omega
    have ih_prev := ih ⟨b.val - 1, by omega⟩ hprev_lt (by simp; omega)
    rw [← a10RootOf_step a b hlt1, sE_eq_refl]
    exact IsRoot.refl _ ih_prev

private lemma a10PosRoots55_chk :
    a10PosPairs55.length = 55 ∧
    a10PosRoots55.length = 55 ∧
    a10PosRoots55.Nodup ∧
    (a10PosRoots55.filter fun v => decide (v 10 = 0)).length = 45 ∧
    (a10PosRoots55.filter fun v => decide (v 10 = 1)).length = 10 ∧
    (∀ v ∈ a10PosRoots55, v 1 = 0 ∧ nrmE 11 v = 2) ∧
    (∀ p ∈ a10PosPairs55,
      (phi3Z 11) *ᵥ (a10RootOf p.1 p.2) = (3 : ℤ) • (eVec 11 p.2 - eVec 11 p.1)) := by
  decide +kernel

private lemma a3PosRoots6_E12_chk :
    a3PosRoots6_E12.length = 6 ∧
    a3PosRoots6_E12.Nodup ∧
    (a3PosRoots6_E12.filter fun v => decide (v 11 = 0)).length = 3 ∧
    (a3PosRoots6_E12.filter fun v => decide (v 11 = 1)).length = 3 ∧
    (∀ v ∈ a3PosRoots6_E12, v 8 = 0 ∧ nrmE 12 v = 2 ∧
      ∀ k : Fin 8, pairE 12 v (eVec 12 ⟨k.val, by omega⟩) = 0) := by
  decide +kernel

private lemma a3PosRoots6_E12_isRoot :
    ∀ v ∈ a3PosRoots6_E12, IsRoot (cartanE 12) v := by
  have r9 : IsRoot (cartanE 12) (eVec 12 9) := IsRoot.simple 9
  have r10 : IsRoot (cartanE 12) (eVec 12 10) := IsRoot.simple 10
  have r11 : IsRoot (cartanE 12) (eVec 12 11) := IsRoot.simple 11
  have e910 : Physics.E8.Storeys.refl (cartanE 12) 9 (eVec 12 10) = eVec 12 9 + eVec 12 10 := by decide +kernel
  have r910 : IsRoot (cartanE 12) (eVec 12 9 + eVec 12 10) := by
    rw [← e910]; exact IsRoot.refl 9 r10
  have e1011 : Physics.E8.Storeys.refl (cartanE 12) 10 (eVec 12 11) = eVec 12 10 + eVec 12 11 := by decide +kernel
  have r1011 : IsRoot (cartanE 12) (eVec 12 10 + eVec 12 11) := by
    rw [← e1011]; exact IsRoot.refl 10 r11
  have e91011 : Physics.E8.Storeys.refl (cartanE 12) 9 (eVec 12 10 + eVec 12 11) =
      eVec 12 9 + eVec 12 10 + eVec 12 11 := by decide +kernel
  have r91011 : IsRoot (cartanE 12) (eVec 12 9 + eVec 12 10 + eVec 12 11) := by
    rw [← e91011]; exact IsRoot.refl 9 r1011
  intro v hv
  simp only [a3PosRoots6_E12, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma etaSpatialLast_sq (n : ℕ) : etaSpatialLast n * etaSpatialLast n = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [etaSpatialLast, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq]
    split_ifs <;> norm_num
  · simp [etaSpatialLast, hij]

private lemma etaSpatialLast_eMatQ (n : ℕ) (r c : Fin n) :
    etaSpatialLast n * (eMatQ r c)ᵀ * etaSpatialLast n =
      ((if r.val + 1 = n then (-1 : ℚ) else 1) *
       (if c.val + 1 = n then (-1 : ℚ) else 1)) • eMatQ c r := by
  ext i j
  simp only [etaSpatialLast, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    eMatQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hic : i = c <;> by_cases hjr : j = r
  · subst hic; subst hjr; simp [mul_comm]
  · simp [hjr]
  · simp [hic]
  · simp [hic]

private lemma omegaT_props (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    omegaT n (omegaT n X) = X ∧
    omegaT n (X * Y - Y * X) = omegaT n X * omegaT n Y - omegaT n Y * omegaT n X := by
  have hetaT : (etaSpatialLast n)ᵀ = etaSpatialLast n := by simp [etaSpatialLast]
  have hsq := etaSpatialLast_sq n
  constructor
  · simp only [omegaT, Matrix.transpose_neg, Matrix.transpose_mul, hetaT,
      Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc etaSpatialLast n * (etaSpatialLast n * (X * etaSpatialLast n)) * etaSpatialLast n
        = (etaSpatialLast n * etaSpatialLast n) * X * (etaSpatialLast n * etaSpatialLast n) := by
            simp only [Matrix.mul_assoc]
      _ = X := by rw [hsq, Matrix.one_mul, Matrix.mul_one]
  · simp only [omegaT, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
      Matrix.sub_mul, neg_sub]
    have h1 : etaSpatialLast n * (Yᵀ * Xᵀ) * etaSpatialLast n =
        (etaSpatialLast n * Yᵀ * etaSpatialLast n) * (etaSpatialLast n * Xᵀ * etaSpatialLast n) := by
      calc etaSpatialLast n * (Yᵀ * Xᵀ) * etaSpatialLast n
          = etaSpatialLast n * Yᵀ * (etaSpatialLast n * etaSpatialLast n) * Xᵀ * etaSpatialLast n := by
              rw [hsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (etaSpatialLast n * Yᵀ * etaSpatialLast n) * (etaSpatialLast n * Xᵀ * etaSpatialLast n) := by
              simp only [Matrix.mul_assoc]
    have h2 : etaSpatialLast n * (Xᵀ * Yᵀ) * etaSpatialLast n =
        (etaSpatialLast n * Xᵀ * etaSpatialLast n) * (etaSpatialLast n * Yᵀ * etaSpatialLast n) := by
      calc etaSpatialLast n * (Xᵀ * Yᵀ) * etaSpatialLast n
          = etaSpatialLast n * Xᵀ * (etaSpatialLast n * etaSpatialLast n) * Yᵀ * etaSpatialLast n := by
              rw [hsq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (etaSpatialLast n * Xᵀ * etaSpatialLast n) * (etaSpatialLast n * Yᵀ * etaSpatialLast n) := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2]
    simp only [mul_neg, neg_mul, neg_neg, sub_eq_add_neg]

private lemma soLorentzGen_eig (n : ℕ) (p : PairLt n) :
    omegaT n (soLorentzGen n p) = soLorentzGen n p := by
  have hlt : p.1.1.val < p.1.2.val := p.2
  have hr_ne : ¬ p.1.1.val + 1 = n := by omega
  simp only [soLorentzGen, omegaT, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    etaSpatialLast_eMatQ, hr_ne, ↓reduceIte, one_mul, mul_one, neg_add_rev]
  split_ifs with hj
  · ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma symMetricGen_eig (n : ℕ) (p : PairLe n) :
    omegaT n (symMetricGen n p) = -symMetricGen n p := by
  have hle : p.1.1.val ≤ p.1.2.val := p.2
  by_cases heq : p.1.1 = p.1.2
  · simp only [symMetricGen, heq, ↓reduceIte, omegaT, etaSpatialLast_eMatQ]
    have hsq : ∀ b : Prop, [Decidable b] →
        (if b then (-1 : ℚ) else 1) * (if b then (-1 : ℚ) else 1) = 1 := fun b _ => by
      split_ifs <;> norm_num
    rw [hsq (p.1.2.val + 1 = n), one_smul]
  · have hlt : p.1.1.val < p.1.2.val := Nat.lt_of_le_of_ne hle (fun h => heq (Fin.ext h))
    have hr_ne : ¬ p.1.1.val + 1 = n := by omega
    simp only [symMetricGen, heq, ↓reduceIte, omegaT]
    split_ifs with hj
    · simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul,
        etaSpatialLast_eMatQ, hr_ne, hj, ↓reduceIte, mul_neg, mul_one,
        neg_smul, one_smul, sub_neg_eq_add, neg_sub]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
    · simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
        etaSpatialLast_eMatQ, hr_ne, hj, ↓reduceIte, mul_one, one_smul, neg_add_rev]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply]; ring

private lemma soLorentzGen_linIndep (n : ℕ) : LinearIndependent ℚ (soLorentzGen n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hij := congrFun (congrFun hc p.1.1) p.1.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
  have hentry : ∀ q : PairLt n, soLorentzGen n q p.1.1 p.1.2 = if q = p then 1 else 0 := by
    intro q
    have hq_lt : q.1.1.val < q.1.2.val := q.2
    have hp_lt : p.1.1.val < p.1.2.val := p.2
    have hne : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := by
      rintro ⟨h1, h2⟩
      have hv1 : p.1.1.val = q.1.2.val := congrArg Fin.val h1
      have hv2 : p.1.2.val = q.1.1.val := congrArg Fin.val h2
      omega
    simp only [soLorentzGen, eMatQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply]
    by_cases hqp : q = p
    · subst hqp
      simp [hne]
    · have hne_pair : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
        rintro ⟨h1, h2⟩
        exact hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hqp, hne_pair, hne]
  simp only [hentry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hij
  exact hij

private lemma symMetricGen_linIndep (n : ℕ) : LinearIndependent ℚ (symMetricGen n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hij := congrFun (congrFun hc p.1.1) p.1.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
  have hentry : ∀ q : PairLe n, symMetricGen n q p.1.1 p.1.2 = if q = p then 1 else 0 := by
    intro q
    have hp_le : p.1.1.val ≤ p.1.2.val := p.2
    by_cases heq : q.1.1 = q.1.2
    · simp only [symMetricGen, heq, ↓reduceIte, eMatQ, Matrix.of_apply]
      by_cases hqp : q = p
      · subst hqp; simp [heq]
      · have hne : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.2) := by
          rintro ⟨h1, h2⟩
          apply hqp; apply Subtype.ext; exact Prod.ext (heq.trans h1.symm) h2.symm
        simp [hqp, hne]
    · have hq_lt : q.1.1.val < q.1.2.val := Nat.lt_of_le_of_ne q.2 (fun h => heq (Fin.ext h))
      have hne2 : ¬ (p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := by
        rintro ⟨h1, h2⟩
        have hv1 : p.1.1.val = q.1.2.val := congrArg Fin.val h1
        have hv2 : p.1.2.val = q.1.1.val := congrArg Fin.val h2
        omega
      simp only [symMetricGen, heq, ↓reduceIte]
      by_cases hlast : q.1.2.val + 1 = n
      · simp only [hlast, ↓reduceIte, eMatQ, Matrix.sub_apply, Matrix.of_apply]
        by_cases hqp : q = p
        · subst hqp; simp [hne2]
        · have hne1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
            rintro ⟨h1, h2⟩
            exact hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
          simp [hqp, hne1, hne2]
      · simp only [hlast, ↓reduceIte, eMatQ, Matrix.add_apply, Matrix.of_apply]
        by_cases hqp : q = p
        · subst hqp; simp [hne2]
        · have hne1 : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := by
            rintro ⟨h1, h2⟩
            exact hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
          simp [hqp, hne1, hne2]
  simp only [hentry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hij
  exact hij

private lemma gl_cards_chk :
    Fintype.card (PairLt 11) = 55 ∧
    (Finset.univ.filter fun p : PairLt 11 => p.1.2.val < 10).card = 45 ∧
    (Finset.univ.filter fun p : PairLt 11 => p.1.2.val = 10).card = 10 ∧
    Fintype.card (PairLe 11) = 66 ∧
    (Finset.univ.filter fun p : PairLe 11 => p.1.1.val = 10 ∧ p.1.2.val = 10).card = 1 ∧
    (Finset.univ.filter fun p : PairLe 11 => p.1.1.val < 10 ∧ p.1.2.val = 10).card = 10 ∧
    (Finset.univ.filter fun p : PairLe 11 => p.1.2.val < 10).card = 55 ∧
    Fintype.card (PairLt 4) = 6 ∧
    (Finset.univ.filter fun p : PairLt 4 => p.1.2.val < 3).card = 3 ∧
    (Finset.univ.filter fun p : PairLt 4 => p.1.2.val = 3).card = 3 ∧
    Fintype.card (PairLe 4) = 10 ∧
    (Finset.univ.filter fun p : PairLe 4 => p.1.1.val = 3 ∧ p.1.2.val = 3).card = 1 ∧
    (Finset.univ.filter fun p : PairLe 4 => p.1.1.val < 3 ∧ p.1.2.val = 3).card = 3 ∧
    (Finset.univ.filter fun p : PairLe 4 => p.1.2.val < 3).card = 6 := by
  decide

/-- **Theorem 1.2 (`l = 0` Gravitomagnetic `g_{0i}` Shift Roots & `Omega_t` Splits in `E_{11}` and `E_{12}`, `W4-2`, `CRY-087`, `shape, not a result`):**
1. In `E_{11}` (`A_{10}`, cut node `1`), the `55` positive real roots (`nrmE 11 = 2`, `v 1 = 0`)
   split into `45` spatial `A_9` roots (`v 10 = 0`) and `10` time-space `g_{0i}` shift roots
   (`v 10 = 1`), mapped by `dewittPhi 11` to `e_b - e_a`; under `omegaT 11`, `soLorentzGen 11` (`55`
   linearly independent `+1` eigenvectors) and `symMetricGen 11` (`66` linearly independent `-1`
   eigenvectors) satisfy `55 + 66 = 121` (with `45 + 10 = 55` and `1 + 10 + 55 = 66` sub-counts
   verified inside `gl_cards_chk`; combined spanning of `gl(11)` follows by dimension count).
2. In `E_{12}` (`E_8 x A_3`, cut node `8`), the `6` positive real `A_3` roots (`nrmE 12 = 2`, `v 8 = 0`,
   orthogonal to all `8` `E_8` simple nodes) split into `3` spatial `A_2` roots (`v 11 = 0`) and
   `3` time-space `g_{0i}` shift roots (`v 11 = 1`); under `omegaT 4`, `soLorentzGen 4` (`6`
   linearly independent `+1` eigenvectors) and `symMetricGen 4` (`10` linearly independent `-1`
   eigenvectors) satisfy `6 + 10 = 16` (`3 + 3 = 6`, `1 + 3 + 6 = 10` in `gl_cards_chk`). -/
theorem E11_E12_l0_gravitomagnetic_shift_and_omegaT_split :
    (a10PosRoots55.length = 55 ∧
      (a10PosRoots55.filter fun v => decide (v 10 = 0)).length = 45 ∧
      (a10PosRoots55.filter fun v => decide (v 10 = 1)).length = 10 ∧
      (∀ v ∈ a10PosRoots55, v 1 = 0 ∧ nrmE 11 v = 2 ∧ IsRoot (cartanE 11) v) ∧
      (∀ p ∈ a10PosPairs55,
        dewittPhi 11 *ᵥ (fun i => (a10RootOf p.1 p.2 i : ℚ)) =
          (Pi.single p.2 (1 : ℚ) : Fin 11 → ℚ) - (Pi.single p.1 (1 : ℚ) : Fin 11 → ℚ))) ∧
    (a3PosRoots6_E12.length = 6 ∧
      (a3PosRoots6_E12.filter fun v => decide (v 11 = 0)).length = 3 ∧
      (a3PosRoots6_E12.filter fun v => decide (v 11 = 1)).length = 3 ∧
      (∀ v ∈ a3PosRoots6_E12, v 8 = 0 ∧ nrmE 12 v = 2 ∧ IsRoot (cartanE 12) v ∧
        ∀ k : Fin 8, pairE 12 v (eVec 12 ⟨k.val, by omega⟩) = 0)) ∧
    ((∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ),
        omegaT n (omegaT n X) = X ∧
        omegaT n (X * Y - Y * X) = omegaT n X * omegaT n Y - omegaT n Y * omegaT n X) ∧
      (LinearIndependent ℚ (soLorentzGen 11) ∧ LinearIndependent ℚ (symMetricGen 11) ∧
        (∀ p : PairLt 11, omegaT 11 (soLorentzGen 11 p) = soLorentzGen 11 p) ∧
        (∀ p : PairLe 11, omegaT 11 (symMetricGen 11 p) = -symMetricGen 11 p) ∧
        Fintype.card (PairLt 11) = 55 ∧ Fintype.card (PairLe 11) = 66 ∧
        55 + 66 = 121 ∧ 1 + 10 + 55 = 66) ∧
      (LinearIndependent ℚ (soLorentzGen 4) ∧ LinearIndependent ℚ (symMetricGen 4) ∧
        (∀ p : PairLt 4, omegaT 4 (soLorentzGen 4 p) = soLorentzGen 4 p) ∧
        (∀ p : PairLe 4, omegaT 4 (symMetricGen 4 p) = -symMetricGen 4 p) ∧
        Fintype.card (PairLt 4) = 6 ∧ Fintype.card (PairLe 4) = 10 ∧
        6 + 10 = 16 ∧ 1 + 3 + 6 = 10)) := by
  rcases a10PosRoots55_chk with ⟨_, hlen11, _, h45, h10, hv11, hphi11⟩
  rcases a3PosRoots6_E12_chk with ⟨hlen12, _, h3a, h3b, hv12⟩
  rcases gl_cards_chk with ⟨c11lt, _, _, c11le, _, _, _, c4lt, _, _, c4le, _, _, _⟩
  have hr11 : ∀ v ∈ a10PosRoots55, v 1 = 0 ∧ nrmE 11 v = 2 ∧ IsRoot (cartanE 11) v := by
    intro v hv
    rcases hv11 v hv with ⟨hv1, hnrm⟩
    rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
    have hlt : p.1.val < p.2.val := by
      unfold a10PosPairs55 at hp
      rcases List.mem_flatMap.mp hp with ⟨a, _, hb⟩
      rcases List.mem_filterMap.mp hb with ⟨b, _, hif⟩
      split_ifs at hif with hlt
      injection hif with heq
      rw [← heq]
      exact hlt
    exact ⟨hv1, hnrm, a10RootOf_isRoot p.1 p.2 hlt⟩
  have hphiQ : ∀ p ∈ a10PosPairs55,
      dewittPhi 11 *ᵥ (fun i => (a10RootOf p.1 p.2 i : ℚ)) =
        (Pi.single p.2 (1 : ℚ) : Fin 11 → ℚ) - (Pi.single p.1 (1 : ℚ) : Fin 11 → ℚ) := by
    intro p hp
    have h3z := hphi11 p hp
    have h3q : (3 : ℚ) • (dewittPhi 11 *ᵥ (fun i => (a10RootOf p.1 p.2 i : ℚ))) =
        (3 : ℚ) • ((Pi.single p.2 (1 : ℚ) : Fin 11 → ℚ) - (Pi.single p.1 (1 : ℚ) : Fin 11 → ℚ)) := by
      rw [← Matrix.smul_mulVec, phi3Z_cast]
      ext i
      have hi := congrFun h3z i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, eVec, Pi.single_apply] at hi ⊢
      exact_mod_cast hi
    ext i
    have hi := congrFun h3q i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hr12 : ∀ v ∈ a3PosRoots6_E12, v 8 = 0 ∧ nrmE 12 v = 2 ∧ IsRoot (cartanE 12) v ∧
      ∀ k : Fin 8, pairE 12 v (eVec 12 ⟨k.val, by omega⟩) = 0 := fun v hv =>
    ⟨(hv12 v hv).1, (hv12 v hv).2.1, a3PosRoots6_E12_isRoot v hv, (hv12 v hv).2.2⟩
  refine ⟨⟨hlen11, h45, h10, hr11, hphiQ⟩, ⟨hlen12, h3a, h3b, hr12⟩, ?_⟩
  exact ⟨omegaT_props,
    ⟨soLorentzGen_linIndep 11, symMetricGen_linIndep 11,
      soLorentzGen_eig 11, symMetricGen_eig 11, c11lt, c11le, rfl, rfl⟩,
    ⟨soLorentzGen_linIndep 4, symMetricGen_linIndep 4,
      soLorentzGen_eig 4, symMetricGen_eig 4, c4lt, c4le, rfl, rfl⟩⟩

/-! ### `4D` Isotropic Schwarzschild Anholonomy Trace Obstruction (`W4-2`, `CRY-069`) -/

/-- Linearized `O(U)` orthonormal anholonomy trace formula `Omega_{1 B}{}^B = -alpha + 4 beta + 7 gamma`
entered directly as an algebraic linear form (no frame/anholonomy tensor is formalized in Lean) for
`N = 1 - alpha U`, isotropic spatial metric `g_{ij} = psi^4 delta_{ij}` (`e^i = psi^2 dx^i`,
`psi = 1 + beta U`, where the `2` transverse spatial directions contribute `2 * 2 * beta = 4 beta`),
and `7D` internal conformal factor `phi = 1 + gamma U`. -/
def omegaTrace (α β γ : ℚ) : ℚ := -α + 4 * β + 7 * γ

/-- **Theorem 1.3 (`4D` Isotropic Schwarzschild Anholonomy Trace Obstruction, `W4-2`, `CRY-069`, `shape, not a result`):**
Evaluates the algebraic linear form `omegaTrace α β γ = -α + 4 β + 7 γ` (isotropic spatial metric
`g_{ij} = psi^4 delta_{ij}`, `psi = 1 + beta U`, `N = 1 - alpha U`, `7D` `phi = 1 + gamma U`):
1. On `4D` isotropic Schwarzschild (`alpha = 1, beta = 1/2, gamma = 0`), `omegaTrace 1 (1/2) 0 = 1 != 0`
   (honest obstruction to naive `Omega_{a0}{}^0 + Omega_{ab}{}^b = 0`).
2. Cancellation for `(alpha = 1, beta = 1/2)` holds iff `gamma = -1/7` (`7D` internal contraction
   `phi = 1 - U/7`), while pure `4D` (`gamma = 0`, `beta = 1/2`) cancellation holds iff `alpha = 2`
   (`N = psi^{-4}`, wrong `g_{00}`). -/
theorem schwarzschild_4d_trace_obstruction :
    (omegaTrace 1 (1 / 2) 0 = 1 ∧ omegaTrace 1 (1 / 2) 0 ≠ 0) ∧
    (∀ γ : ℚ, omegaTrace 1 (1 / 2) γ = 0 ↔ γ = -1 / 7) ∧
    (∀ α : ℚ, omegaTrace α (1 / 2) 0 = 0 ↔ α = 2) ∧
    (omegaTrace 3 (1 / 2) 0 = -1 ∧ omegaTrace 1 (1 / 16) (1 / 8) = 1 / 8) := by
  refine ⟨⟨by norm_num [omegaTrace], by norm_num [omegaTrace]⟩, ?_, ?_, ?_⟩
  · intro γ; unfold omegaTrace; constructor <;> intro h <;> linarith
  · intro α; unfold omegaTrace; constructor <;> intro h <;> linarith
  · norm_num [omegaTrace]


/-! ## §2 Dynamical Orbifold Casimir Instability of Unbroken `E_8` & Exact Hosotani `m_W / M_c = 3/8` -/

/-- Exact `1D` periodic-fermion orbifold Casimir Bernoulli polynomial `B_4(x) = x^4 - 2 x^3 + x^2 - 1/30`
(where `30 * B_4(x) = -1 + 30 x^2 (1 - x)^2 = F_cont(2 pi x) / V_1`). -/
def bernoulliB4 (x : ℚ) : ℚ := x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30

/-- Exact `1D` Bernoulli `B_4` Casimir functional summed over `(shift fraction, multiplicity)` pairs. -/
def casimir1D_periodic (counts : List (ℚ × ℕ)) : ℚ :=
  (counts.map fun p => (p.2 : ℚ) * bernoulliB4 p.1).sum

/-- Affine `E_9` Kac vector `Z_1` (trivial unbroken `E_8`, order `1`). -/
def kacZ1 : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Affine `E_9` Kac vector `Z_3` (`E_6 x A_2`, order `3`). -/
def kacZ3 : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Affine `E_9` Kac vector `N = 4` (`D_5 x A_3`, order `4`). -/
def kacN4 : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Affine `E_9` Kac vector `K3 Z_5` (`s_5 = 1, s_8 = 1`, order `5`, reusing `kacS5`). -/
abbrev kacZ5_K3 : Fin 9 → ℤ := kacS5

/-- Affine `E_9` Kac vector `Z_5` (`SU(5) x SU(5)`, order `5`). -/
def kacZ5_SU5 : Fin 9 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0, 0]

/-- Kac order `N = ∑_{i=0}^8 delta9_i s_i`. -/
def orbifoldOrder (s : Fin 9 → ℤ) : ℤ := ∑ i : Fin 9, Ten.delta9 i * s i

/-- Twist residue `(∑_{i=0}^7 s_i r_i) % N` on `E_8` roots. -/
def orbifoldGrade (s : Fin 9 → ℤ) (N : ℤ) (r : Fin 8 → ℤ) : ℤ :=
  (∑ i : Fin 8, s i.castSucc * r i) % N

/-- Total root multiplicities `[(k/N, count)]` of `e8Roots` for Kac vector `s` of order `N`. -/
def orbifoldTotalCounts (s : Fin 9 → ℤ) (N : ℕ) : List (ℚ × ℕ) :=
  (List.finRange N).map fun k =>
    ((k.val : ℚ) / (N : ℚ),
      (e8Roots.filter fun r => decide (orbifoldGrade s (N : ℤ) r = (k.val : ℤ))).length)

/-- Bosonic (`r 5 % 2 = 0`) root multiplicities `[(k/N, count)]` of `e8Roots`. -/
def orbifoldBosonCounts (s : Fin 9 → ℤ) (N : ℕ) : List (ℚ × ℕ) :=
  (List.finRange N).map fun k =>
    ((k.val : ℚ) / (N : ℚ),
      (e8Roots.filter fun r =>
        decide (r 5 % 2 = 0 ∧ orbifoldGrade s (N : ℤ) r = (k.val : ℤ))).length)

/-- Fermionic (`r 5 % 2 != 0`) root multiplicities `[(k/N, count)]` of `e8Roots`. -/
def orbifoldFermionCounts (s : Fin 9 → ℤ) (N : ℕ) : List (ℚ × ℕ) :=
  (List.finRange N).map fun k =>
    ((k.val : ℚ) / (N : ℚ),
      (e8Roots.filter fun r =>
        decide (r 5 % 2 ≠ 0 ∧ orbifoldGrade s (N : ℤ) r = (k.val : ℤ))).length)

/-- Exact periodic `1D` `E_8` orbifold Casimir energy (in `V_1` units `30 * B_4`, including `8` Cartan bosons). -/
def orbifoldCasimirPer (s : Fin 9 → ℤ) : ℚ :=
  let N := orbifoldOrder s
  (8 : ℚ) * (30 * bernoulliB4 0) +
    (e8Roots.map fun r =>
      let q : ℚ := ((orbifoldGrade s N r : ℤ) : ℚ) / (N : ℚ)
      if r 5 % 2 = 0 then 30 * bernoulliB4 q else -(30 * bernoulliB4 q)).sum

/-- Exact antiperiodic (`q_F -> (q_F + 1/2) mod 1`) `1D` `E_8` orbifold Casimir energy (in `V_1` units). -/
def orbifoldCasimirAP (s : Fin 9 → ℤ) : ℚ :=
  let N := orbifoldOrder s
  (8 : ℚ) * (30 * bernoulliB4 0) +
    (e8Roots.map fun r =>
      let q : ℚ := ((orbifoldGrade s N r : ℤ) : ℚ) / (N : ℚ)
      if r 5 % 2 = 0 then 30 * bernoulliB4 q
      else -(30 * bernoulliB4 (if q < 1 / 2 then q + 1 / 2 else q - 1 / 2))).sum

private def b4ScaledZ (N k : ℤ) : ℤ :=
  30 * k ^ 4 - 60 * N * k ^ 3 + 30 * N ^ 2 * k ^ 2 - N ^ 4

private lemma bernoulli30_eq_scaledZ (N k : ℤ) (hN : N ≠ 0) :
    30 * bernoulliB4 ((k : ℚ) / (N : ℚ)) = (b4ScaledZ N k : ℚ) / (N : ℚ) ^ 4 := by
  have hNQ : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  unfold bernoulliB4 b4ScaledZ
  push_cast
  field_simp [hNQ]
  ring

private def orbCasimirPerZ (s : Fin 9 → ℤ) (N : ℤ) : ℤ :=
  -8 * N ^ 4 +
    (e8Roots.map fun r =>
      let k := orbifoldGrade s N r
      if r 5 % 2 = 0 then b4ScaledZ N k else -b4ScaledZ N k).sum

private def orbCasimirAPZ (s : Fin 9 → ℤ) (N : ℤ) : ℤ :=
  -8 * (2 * N) ^ 4 +
    (e8Roots.map fun r =>
      let k := orbifoldGrade s N r
      if r 5 % 2 = 0 then 16 * b4ScaledZ N k
      else -b4ScaledZ (2 * N) (if 2 * k < N then 2 * k + N else 2 * k - N)).sum

private lemma orbCasimirPer_list_eq (L : List (Fin 8 → ℤ)) (s : Fin 9 → ℤ) (N : ℤ) (hNz : N ≠ 0) :
    (L.map fun r =>
      let q : ℚ := ((orbifoldGrade s N r : ℤ) : ℚ) / (N : ℚ)
      if r 5 % 2 = 0 then 30 * bernoulliB4 q else -(30 * bernoulliB4 q)).sum =
    (((L.map fun r =>
      let k := orbifoldGrade s N r
      if r 5 % 2 = 0 then b4ScaledZ N k else -b4ScaledZ N k).sum : ℤ) : ℚ) / (N : ℚ) ^ 4 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;>
    · rw [bernoulli30_eq_scaledZ N _ hNz]; push_cast; ring

private lemma orbCasimirPer_eq_div (s : Fin 9 → ℤ) (N : ℤ) (hN : orbifoldOrder s = N) (hNz : N ≠ 0) :
    orbifoldCasimirPer s = (orbCasimirPerZ s N : ℚ) / (N : ℚ) ^ 4 := by
  have hNQ : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hNz
  unfold orbifoldCasimirPer orbCasimirPerZ
  rw [hN]; dsimp only; rw [orbCasimirPer_list_eq e8Roots s N hNz]
  have h0 : (8 : ℚ) * (30 * bernoulliB4 0) = ((-8 * N ^ 4 : ℤ) : ℚ) / (N : ℚ) ^ 4 := by
    unfold bernoulliB4; push_cast; field_simp [hNQ]; ring
  rw [h0]
  push_cast
  ring

private lemma orbCasimirAP_list_eq (L : List (Fin 8 → ℤ)) (s : Fin 9 → ℤ) (N : ℤ) (hNp : 0 < N) :
    (L.map fun r =>
      let q : ℚ := ((orbifoldGrade s N r : ℤ) : ℚ) / (N : ℚ)
      if r 5 % 2 = 0 then 30 * bernoulliB4 q
      else -(30 * bernoulliB4 (if q < 1 / 2 then q + 1 / 2 else q - 1 / 2))).sum =
    (((L.map fun r =>
      let k := orbifoldGrade s N r
      if r 5 % 2 = 0 then 16 * b4ScaledZ N k
      else -b4ScaledZ (2 * N) (if 2 * k < N then 2 * k + N else 2 * k - N)).sum : ℤ) : ℚ) /
      (2 * (N : ℚ)) ^ 4 := by
  have hNz : N ≠ 0 := hNp.ne'
  have h2Nz : 2 * N ≠ 0 := by omega
  have hNpQ : (0 : ℚ) < (N : ℚ) := Int.cast_pos.mpr hNp
  have hlt_iff : ∀ k : ℤ, ((k : ℚ) / (N : ℚ) < 1 / 2) ↔ 2 * k < N := by
    intro k
    rw [div_lt_div_iff₀ hNpQ (by norm_num)]
    norm_cast
    omega
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases hbf : x 5 % 2 = 0
    · simp only [hbf, ↓reduceIte]
      rw [bernoulli30_eq_scaledZ N _ hNz]
      push_cast; ring
    · simp only [hbf, ↓reduceIte, hlt_iff]
      split_ifs with hlt
      · have hq : ((orbifoldGrade s N x : ℤ) : ℚ) / (N : ℚ) + 1 / 2 =
            ((2 * orbifoldGrade s N x + N : ℤ) : ℚ) / ((2 * N : ℤ) : ℚ) := by
          push_cast; field_simp [hNpQ.ne']
        rw [hq, bernoulli30_eq_scaledZ (2 * N) _ h2Nz]
        push_cast; ring
      · have hq : ((orbifoldGrade s N x : ℤ) : ℚ) / (N : ℚ) - 1 / 2 =
            ((2 * orbifoldGrade s N x - N : ℤ) : ℚ) / ((2 * N : ℤ) : ℚ) := by
          push_cast; field_simp [hNpQ.ne']
        rw [hq, bernoulli30_eq_scaledZ (2 * N) _ h2Nz]
        push_cast; ring

private lemma orbCasimirAP_eq_div (s : Fin 9 → ℤ) (N : ℤ) (hN : orbifoldOrder s = N) (hNp : 0 < N) :
    orbifoldCasimirAP s = (orbCasimirAPZ s N : ℚ) / (2 * (N : ℚ)) ^ 4 := by
  have hNpQ : (0 : ℚ) < (N : ℚ) := Int.cast_pos.mpr hNp
  unfold orbifoldCasimirAP orbCasimirAPZ
  rw [hN]; dsimp only; rw [orbCasimirAP_list_eq e8Roots s N hNp]
  have h0 : (8 : ℚ) * (30 * bernoulliB4 0) = ((-8 * (2 * N) ^ 4 : ℤ) : ℚ) / (2 * (N : ℚ)) ^ 4 := by
    unfold bernoulliB4; push_cast; field_simp [hNpQ.ne']; ring
  rw [h0]
  push_cast
  ring

private lemma orbifold_orders_chk :
    orbifoldOrder kacZ1 = 1 ∧ orbifoldOrder kacZ3 = 3 ∧ orbifoldOrder kacN4 = 4 ∧
    orbifoldOrder kacZ5_K3 = 5 ∧ orbifoldOrder kacZ5_SU5 = 5 := by
  decide

private lemma orbifold_counts_chk :
    ((e8Roots.filter fun r => decide (orbifoldGrade kacZ1 1 r = 0)).length = 240 ∧
     (e8Roots.filter fun r => decide (r 5 % 2 = 0 ∧ orbifoldGrade kacZ1 1 r = 0)).length = 112 ∧
     (e8Roots.filter fun r => decide (r 5 % 2 ≠ 0 ∧ orbifoldGrade kacZ1 1 r = 0)).length = 128) ∧
    (orbifoldTotalCounts kacZ3 3 = [(0, 78), (1 / 3, 81), (2 / 3, 81)] ∧
     orbifoldBosonCounts kacZ3 3 = [(0, 46), (1 / 3, 33), (2 / 3, 33)] ∧
     orbifoldFermionCounts kacZ3 3 = [(0, 32), (1 / 3, 48), (2 / 3, 48)]) ∧
    (orbifoldTotalCounts kacN4 4 = [(0, 52), (1 / 4, 64), (1 / 2, 60), (3 / 4, 64)] ∧
     orbifoldBosonCounts kacN4 4 = [(0, 52), (1 / 4, 0), (1 / 2, 60), (3 / 4, 0)] ∧
     orbifoldFermionCounts kacN4 4 = [(0, 0), (1 / 4, 64), (1 / 2, 0), (3 / 4, 64)]) ∧
    (orbifoldTotalCounts kacZ5_K3 5 = [(0, 46), (1 / 5, 51), (2 / 5, 46), (3 / 5, 46), (4 / 5, 51)] ∧
     orbifoldBosonCounts kacZ5_K3 5 = [(0, 46), (1 / 5, 3), (2 / 5, 30), (3 / 5, 30), (4 / 5, 3)] ∧
     orbifoldFermionCounts kacZ5_K3 5 = [(0, 0), (1 / 5, 48), (2 / 5, 16), (3 / 5, 16), (4 / 5, 48)]) ∧
    (orbifoldTotalCounts kacZ5_SU5 5 = [(0, 40), (1 / 5, 50), (2 / 5, 50), (3 / 5, 50), (4 / 5, 50)] ∧
     orbifoldBosonCounts kacZ5_SU5 5 = [(0, 32), (1 / 5, 10), (2 / 5, 30), (3 / 5, 30), (4 / 5, 10)] ∧
     orbifoldFermionCounts kacZ5_SU5 5 = [(0, 8), (1 / 5, 40), (2 / 5, 20), (3 / 5, 20), (4 / 5, 40)]) := by
  decide +kernel

private lemma orbCasimirZ_vals_chk :
    (orbCasimirPerZ kacZ1 1 = 8 ∧
     orbCasimirPerZ kacZ3 3 = -2952 ∧
     orbCasimirPerZ kacN4 4 = -3712 ∧
     orbCasimirPerZ kacZ5_K3 5 = -7960 ∧
     orbCasimirPerZ kacZ5_SU5 5 = -2200) ∧
    (orbCasimirAPZ kacZ1 1 = -3712 ∧
     orbCasimirAPZ kacZ3 3 = -12672 ∧
     orbCasimirAPZ kacN4 4 = -59392 ∧
     orbCasimirAPZ kacZ5_K3 5 = -184960 ∧
     orbCasimirAPZ kacZ5_SU5 5 = -35200) := by
  decide +kernel

/-- **Theorem 2.1 (`E_8` Dynamical Orbifold Casimir Instability vs Antiperiodic Sign Flip, `W4-5`, `CRY-460`, `shape, not a result`):**
1. Exact `e8Roots` sector multiplicities for trivial `Z_1` (`240` at `0`), `Z_3` `E_6 x A_2`
   (`78, 81, 81`), `N = 4` `D_5 x A_3` (`52, 64, 60, 64`), chiral `K3 Z_5` (`46, 51, 46, 46, 51`),
   and `SU(5) x SU(5)` `Z_5` (`40, 50, 50, 50, 50`).
2. Under periodic fermion BCs, trivial `E_8` (`Z_1`, `E_per = +8`) is strictly higher energy than
   all four nontrivial orbifolds (`-328/9 < -29/2 < -1592/125 < -88/25 < 8`), matching
   `8 * (30 * B_4 0) + 30 * (casimir1D_periodic B - casimir1D_periodic F)`.
3. Under antiperiodic fermion BCs (`q_F -> q_F + 1/2 mod 1`), the sign flips honestly: trivial `Z_1`
   (`E_AP = -232`) sits strictly BELOW `K3 Z_5` (`-2312/125`), `N = 4` (`-29/2`), `Z_3` (`-88/9`),
   and `SU(5) x SU(5)` (`-88/25`). -/
theorem E8_dynamical_orbifold_casimir_instability :
    (orbifoldTotalCounts kacZ1 1 = [(0, 240)] ∧
      orbifoldTotalCounts kacZ3 3 = [(0, 78), (1 / 3, 81), (2 / 3, 81)] ∧
      orbifoldTotalCounts kacN4 4 = [(0, 52), (1 / 4, 64), (1 / 2, 60), (3 / 4, 64)] ∧
      orbifoldTotalCounts kacZ5_K3 5 = [(0, 46), (1 / 5, 51), (2 / 5, 46), (3 / 5, 46), (4 / 5, 51)] ∧
      orbifoldTotalCounts kacZ5_SU5 5 = [(0, 40), (1 / 5, 50), (2 / 5, 50), (3 / 5, 50), (4 / 5, 50)]) ∧
    (orbifoldCasimirPer kacZ3 = -328 / 9 ∧
      orbifoldCasimirPer kacN4 = -29 / 2 ∧
      orbifoldCasimirPer kacZ5_K3 = -1592 / 125 ∧
      orbifoldCasimirPer kacZ5_SU5 = -88 / 25 ∧
      orbifoldCasimirPer kacZ1 = 8 ∧
      orbifoldCasimirPer kacZ3 < orbifoldCasimirPer kacN4 ∧
      orbifoldCasimirPer kacN4 < orbifoldCasimirPer kacZ5_K3 ∧
      orbifoldCasimirPer kacZ5_K3 < orbifoldCasimirPer kacZ5_SU5 ∧
      orbifoldCasimirPer kacZ5_SU5 < orbifoldCasimirPer kacZ1) ∧
    (orbifoldCasimirPer kacZ3 =
        8 * (30 * bernoulliB4 0) +
          30 * (casimir1D_periodic (orbifoldBosonCounts kacZ3 3) -
                casimir1D_periodic (orbifoldFermionCounts kacZ3 3)) ∧
      orbifoldCasimirPer kacN4 =
        8 * (30 * bernoulliB4 0) +
          30 * (casimir1D_periodic (orbifoldBosonCounts kacN4 4) -
                casimir1D_periodic (orbifoldFermionCounts kacN4 4)) ∧
      orbifoldCasimirPer kacZ5_K3 =
        8 * (30 * bernoulliB4 0) +
          30 * (casimir1D_periodic (orbifoldBosonCounts kacZ5_K3 5) -
                casimir1D_periodic (orbifoldFermionCounts kacZ5_K3 5)) ∧
      orbifoldCasimirPer kacZ5_SU5 =
        8 * (30 * bernoulliB4 0) +
          30 * (casimir1D_periodic (orbifoldBosonCounts kacZ5_SU5 5) -
                casimir1D_periodic (orbifoldFermionCounts kacZ5_SU5 5))) ∧
    (orbifoldCasimirAP kacZ1 = -232 ∧
      orbifoldCasimirAP kacZ5_K3 = -2312 / 125 ∧
      orbifoldCasimirAP kacN4 = -29 / 2 ∧
      orbifoldCasimirAP kacZ3 = -88 / 9 ∧
      orbifoldCasimirAP kacZ5_SU5 = -88 / 25 ∧
      orbifoldCasimirAP kacZ1 < orbifoldCasimirAP kacZ5_K3 ∧
      orbifoldCasimirAP kacZ5_K3 < orbifoldCasimirAP kacN4 ∧
      orbifoldCasimirAP kacN4 < orbifoldCasimirAP kacZ3 ∧
      orbifoldCasimirAP kacZ1 < orbifoldCasimirAP kacZ5_SU5) := by
  rcases orbifold_orders_chk with ⟨ho1, ho3, ho4, ho5k, ho5s⟩
  rcases orbifold_counts_chk with ⟨⟨hc1t, hc1b, hc1f⟩, ⟨hc3t, hc3b, hc3f⟩,
    ⟨hc4t, hc4b, hc4f⟩, ⟨hc5kt, hc5kb, hc5kf⟩, ⟨hc5st, hc5sb, hc5sf⟩⟩
  rcases orbCasimirZ_vals_chk with ⟨⟨zp1, zp3, zp4, zp5k, zp5s⟩, ⟨za1, za3, za4, za5k, za5s⟩⟩
  have h1tot : orbifoldTotalCounts kacZ1 1 = [(0, 240)] := by
    simp [orbifoldTotalCounts, List.finRange_succ, hc1t]
  have hp1 : orbifoldCasimirPer kacZ1 = 8 := by
    rw [orbCasimirPer_eq_div kacZ1 1 ho1 (by omega), zp1]; norm_num
  have hp3 : orbifoldCasimirPer kacZ3 = -328 / 9 := by
    rw [orbCasimirPer_eq_div kacZ3 3 ho3 (by omega), zp3]; norm_num
  have hp4 : orbifoldCasimirPer kacN4 = -29 / 2 := by
    rw [orbCasimirPer_eq_div kacN4 4 ho4 (by omega), zp4]; norm_num
  have hp5k : orbifoldCasimirPer kacZ5_K3 = -1592 / 125 := by
    rw [orbCasimirPer_eq_div kacZ5_K3 5 ho5k (by omega), zp5k]; norm_num
  have hp5s : orbifoldCasimirPer kacZ5_SU5 = -88 / 25 := by
    rw [orbCasimirPer_eq_div kacZ5_SU5 5 ho5s (by omega), zp5s]; norm_num
  have ha1 : orbifoldCasimirAP kacZ1 = -232 := by
    rw [orbCasimirAP_eq_div kacZ1 1 ho1 (by omega), za1]; norm_num
  have ha3 : orbifoldCasimirAP kacZ3 = -88 / 9 := by
    rw [orbCasimirAP_eq_div kacZ3 3 ho3 (by omega), za3]; norm_num
  have ha4 : orbifoldCasimirAP kacN4 = -29 / 2 := by
    rw [orbCasimirAP_eq_div kacN4 4 ho4 (by omega), za4]; norm_num
  have ha5k : orbifoldCasimirAP kacZ5_K3 = -2312 / 125 := by
    rw [orbCasimirAP_eq_div kacZ5_K3 5 ho5k (by omega), za5k]; norm_num
  have ha5s : orbifoldCasimirAP kacZ5_SU5 = -88 / 25 := by
    rw [orbCasimirAP_eq_div kacZ5_SU5 5 ho5s (by omega), za5s]; norm_num
  refine ⟨⟨h1tot, hc3t, hc4t, hc5kt, hc5st⟩,
    ⟨hp3, hp4, hp5k, hp5s, hp1, by linarith, by linarith, by linarith, by linarith⟩, ?_,
    ⟨ha1, ha5k, ha4, ha3, ha5s, by linarith, by linarith, by linarith, by linarith⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp3, hc3b, hc3f]; norm_num [casimir1D_periodic, bernoulliB4]
  · rw [hp4, hc4b, hc4f]; norm_num [casimir1D_periodic, bernoulliB4]
  · rw [hp5k, hc5kb, hc5kf]; norm_num [casimir1D_periodic, bernoulliB4]
  · rw [hp5s, hc5sb, hc5sf]; norm_num [casimir1D_periodic, bernoulliB4]

/-! ### Exact `Z_{30}` Hosotani Wilson-Line Global Minimum `a_* = 5 * pi / 4` & `m_W / M_c = 3/8` (`W4-5`) -/

/-- Rational `E_8` Cartan dual vector `w_B = hT3L - hY = ![1/3, 1, 2/3, 1, 0, 0, 0, 0]` along `T_{3L} - Y`. -/
def w_B : Fin 8 → ℚ := hT3L - hY

/-- Rational Wilson-line charge `q_B(r) = T_{3L}(r) - Y(r)`. -/
def q_B (r : Fin 8 → ℤ) : ℚ := qT3L r - qY r

/-- Integer numerator `3 * q_B(r) = 3 * r 1 + r 3 - 3 * r 4`. -/
def qBZ (r : Fin 8 → ℤ) : ℤ := 3 * r 1 + r 3 - 3 * r 4

/-- `Z_{30}` twist shift `(r 5 % 5) / 5 + wDTGrade r / 6` in `[0, 2)` on `E_8` roots. -/
def z30ShiftQ (r : Fin 8 → ℤ) : ℚ := ((r 5 % 5 : ℤ) : ℚ) / 5 + ((wDTGrade r : ℤ) : ℚ) / 6

/-- Reduced integer `Z_{30}` shift residue `(6 * (r 5 % 5) + 5 * wDTGrade r) % 30` in `[0, 29]`. -/
def rootS30 (r : Fin 8 → ℤ) : ℤ := (6 * (r 5 % 5) + 5 * wDTGrade r) % 30

/-- Real fractional part `x - floor x ∈ [0, 1)`. -/
noncomputable def fracReal (x : ℝ) : ℝ := x - (Int.floor x : ℝ)

/-- Real `1`-periodic Bernoulli `B_4` kernel `(fracReal x)^4 - 2*(fracReal x)^3 + (fracReal x)^2 - 1/30`. -/
noncomputable def bernoulliB4Per (x : ℝ) : ℝ :=
  (fracReal x) ^ 4 - 2 * (fracReal x) ^ 3 + (fracReal x) ^ 2 - 1 / 30

/-- Unrescaled `1`-periodic pure-gauge (`+1` uniform sign across all `240` `e8Roots`, without the
§2.1 `SO(16)` `r 5 % 2` fermion sign flip) sum `sum_r bernoulliB4Per (z30ShiftQ r + u * q_B r)`.
(Scope note: inserting the §2.1 `r 5 % 2` fermion sign shifts the global minimum from `u = 5/8`
to `u = 17/8`.) -/
noncomputable def hosotaniRedSum (u : ℝ) : ℝ :=
  (e8Roots.map fun r => bernoulliB4Per ((z30ShiftQ r : ℝ) + u * (q_B r : ℝ))).sum

/-- Exact `4D B_4` pure-gauge (`+1` uniform root sign) Hosotani effective potential
`V_H(a) = (pi^2 / 2) * hosotaniRedSum (a / (2 * pi))` for the `Z_{30}` DT-split winner
`(1, 1, 1, 1, 3)` along `q_B = T_{3L} - Y`. -/
noncomputable def hosotaniV4D (a : ℝ) : ℝ :=
  (Real.pi ^ 2 / 2) * hosotaniRedSum (a / (2 * Real.pi))

/-- Dimensionless `W`-boson mass ratio `m_W(a) / M_c = min({a / (2 * pi)}, 1 - {a / (2 * pi)})`. -/
noncomputable def mWOverMc (a : ℝ) : ℝ :=
  min (fracReal (a / (2 * Real.pi))) (1 - fracReal (a / (2 * Real.pi)))

/-- Algebraic Higgs-to-`W` quartic ratio coefficient `C_H` (`m_H^2 / m_W^2 = C_H * alpha_GUT`)
evaluated at the fixed constants `m_W / M_c = 3/8` and `||w_B||^2 = 4/3`. -/
noncomputable def higgsToWRatioCoeff (Vpp : ℝ) : ℝ :=
  (4 * Real.pi / ((4 / 3 : ℝ) * (2 * Real.pi * (3 / 8 : ℝ)) ^ 2)) * Vpp

private lemma w_B_props :
    w_B = ![1 / 3, 1, 2 / 3, 1, 0, 0, 0, 0] ∧
    pairQ w_B w_B = 4 / 3 ∧
    pairQ hT3L hT3L = 1 / 2 ∧
    pairQ hY hY = 5 / 6 ∧
    pairQ hQ hQ = 4 / 3 ∧
    (pairQ hT3L hT3L / pairQ hQ hQ = 3 / 8) ∧
    (∀ r : Fin 8 → ℤ, q_B r = pairQ w_B (intToRat8 r)) ∧
    (∀ r : Fin 8 → ℤ, q_B r = (qBZ r : ℚ) / 3) := by
  obtain ⟨mL, _, _, mY, mQ, _, _, _⟩ := E8_mulVec_cartanVecs
  have hwB : w_B = ![1 / 3, 1, 2 / 3, 1, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [w_B, hT3L, hY, hT3R, hBL2] <;> norm_num
  have hmB : E8lit.map (Int.cast : ℤ → ℚ) *ᵥ w_B = ![0, 1, 0, 1 / 3, -1, 0, 0, 0] := by
    ext i; fin_cases i <;>
      (simp [hwB, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; try norm_num)
  have hpB : pairQ w_B w_B = 4 / 3 := by
    unfold pairQ; rw [hmB, hwB]; simp [dotProduct, Fin.sum_univ_eight]; norm_num
  have hpL : pairQ hT3L hT3L = 1 / 2 := by
    unfold pairQ; rw [mL]; simp [hT3L, dotProduct, Fin.sum_univ_eight]
  have hpY : pairQ hY hY = 5 / 6 := by
    unfold pairQ; rw [mY]; simp [hY, hT3R, hBL2, dotProduct, Fin.sum_univ_eight]; norm_num
  have hpQ : pairQ hQ hQ = 4 / 3 := by
    unfold pairQ; rw [mQ]; simp [hQ, hT3L, hY, hT3R, hBL2, dotProduct, Fin.sum_univ_eight]; norm_num
  have hpair : ∀ r : Fin 8 → ℤ, q_B r = pairQ w_B (intToRat8 r) := by
    intro r
    unfold q_B
    rw [qT3L_eq_EdgeAxes, qY_eq_EdgeAxes, pairQ_mulVec_const w_B _ hmB]
    simp only [EdgeAxes.twoT3, EdgeAxes.sixY, Fin.sum_univ_eight, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have hqbz : ∀ r : Fin 8 → ℤ, q_B r = (qBZ r : ℚ) / 3 := by
    intro r
    unfold q_B qBZ
    rw [qT3L_eq_EdgeAxes, qY_eq_EdgeAxes]
    simp only [EdgeAxes.twoT3, EdgeAxes.sixY]
    push_cast; ring
  exact ⟨hwB, hpB, hpL, hpY, hpQ, by rw [hpL, hpQ]; norm_num, hpair, hqbz⟩

private lemma fracReal_add_int (x : ℝ) (k : ℤ) : fracReal (x + (k : ℝ)) = fracReal x := by
  unfold fracReal
  rw [Int.floor_add_intCast]
  push_cast; ring

private lemma bernoulliB4Per_add_int (x : ℝ) (k : ℤ) :
    bernoulliB4Per (x + (k : ℝ)) = bernoulliB4Per x := by
  unfold bernoulliB4Per
  rw [fracReal_add_int]

private lemma bernoulliB4Per_eq_of_Icc (x : ℝ) (k : ℤ) (hlo : (k : ℝ) ≤ x) (hhi : x ≤ (k : ℝ) + 1) :
    bernoulliB4Per x = (x - (k : ℝ)) ^ 4 - 2 * (x - (k : ℝ)) ^ 3 + (x - (k : ℝ)) ^ 2 - 1 / 30 := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · have hfl : Int.floor x = k := Int.floor_eq_iff.mpr ⟨hlo, hlt⟩
    simp [bernoulliB4Per, fracReal, hfl]
  · have hfl : Int.floor ((k : ℝ) + 1) = k + 1 := by
      have := Int.floor_add_intCast ((1 : ℝ)) k
      simp
    have hfr : fracReal ((k : ℝ) + 1) = 0 := by
      unfold fracReal
      rw [hfl]
      push_cast; ring
    simp [bernoulliB4Per, hfr]
    ring

private lemma bernoulliB4Per_eq_of_Icc_div (C D t : ℝ) (fl : ℤ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 360) (hCD0 : 0 ≤ C + D) (hCD1 : C + D ≤ 360) :
    360 ^ 4 * bernoulliB4Per ((fl : ℝ) + (C + D * t) / 360) =
      (C + D * t) ^ 4 - 720 * (C + D * t) ^ 3 + 129600 * (C + D * t) ^ 2 - 559872000 := by
  have hlo : 0 ≤ C + D * t := by nlinarith
  have hhi : C + D * t ≤ 360 := by nlinarith
  have hfl : (fl : ℝ) ≤ (fl : ℝ) + (C + D * t) / 360 := by linarith
  have hfl1 : (fl : ℝ) + (C + D * t) / 360 ≤ (fl : ℝ) + 1 := by linarith
  rw [bernoulliB4Per_eq_of_Icc _ fl hfl hfl1]
  have hsub : ((fl : ℝ) + (C + D * t) / 360) - (fl : ℝ) = (C + D * t) / 360 := by ring
  rw [hsub]
  ring

private def insertPairZ (p : ℤ × ℤ) : List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ)
  | [] => [(p.1, p.2, 1)]
  | (s, q, m) :: xs => if s = p.1 ∧ q = p.2 then (s, q, m + 1) :: xs else (s, q, m) :: insertPairZ p xs

private lemma insertPairZ_sum (p : ℤ × ℤ) (acc : List (ℤ × ℤ × ℤ)) (f : ℤ × ℤ → ℝ) :
    ((insertPairZ p acc).map fun t => (t.2.2 : ℝ) * f (t.1, t.2.1)).sum =
      (acc.map fun t => (t.2.2 : ℝ) * f (t.1, t.2.1)).sum + f p := by
  induction acc with
  | nil => simp [insertPairZ]
  | cons t xs ih =>
    rcases t with ⟨s, q, m⟩
    simp only [insertPairZ]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      simp only [List.map_cons, List.sum_cons]
      push_cast; ring
    · simp only [List.map_cons, List.sum_cons, ih]
      ring

private lemma foldl_insertPairZ_sum (L : List (Fin 8 → ℤ)) (g : (Fin 8 → ℤ) → ℤ × ℤ)
    (f : ℤ × ℤ → ℝ) (acc : List (ℤ × ℤ × ℤ)) :
    ((L.foldl (fun a r => insertPairZ (g r) a) acc).map fun t => (t.2.2 : ℝ) * f (t.1, t.2.1)).sum =
      (acc.map fun t => (t.2.2 : ℝ) * f (t.1, t.2.1)).sum + (L.map fun r => f (g r)).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, insertPairZ_sum]
    ring

private def hosotaniPairs : List (ℤ × ℤ × ℤ) :=
  e8Roots.foldl (fun acc r => insertPairZ (rootS30 r, qBZ r) acc) []

private lemma hosotaniRedSum_eq_pairs (u : ℝ) :
    hosotaniRedSum u =
      (hosotaniPairs.map fun p =>
        (p.2.2 : ℝ) * bernoulliB4Per ((p.1 : ℝ) / 30 + u * ((p.2.1 : ℝ) / 3))).sum := by
  let f : ℤ × ℤ → ℝ := fun p => bernoulliB4Per ((p.1 : ℝ) / 30 + u * ((p.2 : ℝ) / 3))
  have hfold := foldl_insertPairZ_sum e8Roots (fun r => (rootS30 r, qBZ r)) f []
  simp only [List.map_nil, List.sum_nil, zero_add] at hfold
  change _ = ((e8Roots.foldl (fun acc r => insertPairZ (rootS30 r, qBZ r) acc) []).map
    fun t => (t.2.2 : ℝ) * f (t.1, t.2.1)).sum
  rw [hfold]
  unfold hosotaniRedSum
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  have hqb : (q_B r : ℝ) = (qBZ r : ℝ) / 3 := by
    have hq := w_B_props.2.2.2.2.2.2.2 r
    exact_mod_cast hq
  have hsh : (z30ShiftQ r : ℝ) =
      (rootS30 r : ℝ) / 30 + (((6 * (r 5 % 5) + 5 * wDTGrade r) / 30 : ℤ) : ℝ) := by
    have hmod : 6 * (r 5 % 5) + 5 * wDTGrade r =
        rootS30 r + 30 * ((6 * (r 5 % 5) + 5 * wDTGrade r) / 30) := by
      unfold rootS30; omega
    have hq : z30ShiftQ r = (rootS30 r : ℚ) / 30 + (((6 * (r 5 % 5) + 5 * wDTGrade r) / 30 : ℤ) : ℚ) := by
      unfold z30ShiftQ
      have hdiv : ((6 * (r 5 % 5) + 5 * wDTGrade r : ℤ) : ℚ) =
          (rootS30 r : ℚ) + 30 * (((6 * (r 5 % 5) + 5 * wDTGrade r) / 30 : ℤ) : ℚ) := by
        exact_mod_cast hmod
      push_cast at hdiv ⊢
      linarith
    exact_mod_cast hq
  dsimp only [f]
  rw [hqb, hsh, show ((rootS30 r : ℝ) / 30 + (((6 * (r 5 % 5) + 5 * wDTGrade r) / 30 : ℤ) : ℝ)) +
      u * ((qBZ r : ℝ) / 3) =
      ((rootS30 r : ℝ) / 30 + u * ((qBZ r : ℝ) / 3)) +
        (((6 * (r 5 % 5) + 5 * wDTGrade r) / 30 : ℤ) : ℝ) by ring,
    bernoulliB4Per_add_int]

private lemma hosotaniRedSum_periodic3 (u : ℝ) : hosotaniRedSum (u + 3) = hosotaniRedSum u := by
  unfold hosotaniRedSum
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  have hqb : (q_B r : ℝ) = (qBZ r : ℝ) / 3 := by
    exact_mod_cast w_B_props.2.2.2.2.2.2.2 r
  rw [hqb, show (z30ShiftQ r : ℝ) + (u + 3) * ((qBZ r : ℝ) / 3) =
      ((z30ShiftQ r : ℝ) + u * ((qBZ r : ℝ) / 3)) + (qBZ r : ℝ) by ring,
    bernoulliB4Per_add_int]

private def bernsteinPoly12 (a0 a1 a2 a3 a4 : ℤ) : Fin 5 → ℤ
  | 0 => 12 * a0
  | 1 => 12 * a0 + 3 * a1
  | 2 => 12 * a0 + 6 * a1 + 2 * a2
  | 3 => 12 * a0 + 9 * a1 + 6 * a2 + 3 * a3
  | 4 => 12 * a0 + 12 * a1 + 12 * a2 + 12 * a3 + 12 * a4

private def intervalAccStep (u0 u1 : ℤ) (acc : Bool × ℤ × ℤ × ℤ × ℤ × ℤ) (p : ℤ × ℤ × ℤ) :
    Bool × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (ok, a0, a1, a2, a3, a4) := acc
  let (s30, q3, m) := p
  let h := u1 - u0
  let fl := (24 * s30 + (u0 + u1) * q3) / 720
  let C := 12 * s30 + u0 * q3 - 360 * fl
  let D := h * q3
  let ok' := ok && decide (0 ≤ C ∧ C ≤ 360 ∧ 0 ≤ C + D ∧ C + D ≤ 360)
  let p0 := C ^ 4 - 720 * C ^ 3 + 129600 * C ^ 2 - 559872000
  let p1 := (4 * C ^ 3 - 2160 * C ^ 2 + 259200 * C) * D
  let p2 := (6 * C ^ 2 - 2160 * C + 129600) * D ^ 2
  let p3 := (4 * C - 720) * D ^ 3
  let p4 := D ^ 4
  (ok', a0 + m * p0, a1 + m * p1, a2 + m * p2, a3 + m * p3, a4 + m * p4)

private def intervalAccZ (pairs : List (ℤ × ℤ × ℤ)) (u0 u1 : ℤ) : Bool × ℤ × ℤ × ℤ × ℤ × ℤ :=
  pairs.foldl (intervalAccStep u0 u1) (true, 0, 0, 0, 0, 0)

private def intervalBernsteinOk (pairs : List (ℤ × ℤ × ℤ)) (u0 u1 : ℤ) : Bool :=
  decide (u0 < u1) &&
    let res := intervalAccZ pairs u0 u1
    let a0' := res.2.1 + 19160266176
    res.1 && (List.finRange 5).all fun k =>
      decide (0 ≤ bernsteinPoly12 a0' res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2 k)

private def chainBernsteinOk (pairs : List (ℤ × ℤ × ℤ)) : List ℤ → Bool
  | [] => true
  | [_] => true
  | u0 :: u1 :: rest => intervalBernsteinOk pairs u0 u1 && chainBernsteinOk pairs (u1 :: rest)

private lemma intervalAccStep_ok_false (u0 u1 : ℤ) (s0 s1 s2 s3 s4 : ℤ)
    (pairs : List (ℤ × ℤ × ℤ)) :
    (pairs.foldl (intervalAccStep u0 u1) (false, s0, s1, s2, s3, s4)).1 = false := by
  induction pairs generalizing s0 s1 s2 s3 s4 with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, intervalAccStep, Bool.false_and]
    exact ih _ _ _ _ _

private lemma intervalAccZ_foldl_eq (pairs : List (ℤ × ℤ × ℤ)) (u0 u1 : ℤ)
    (s0 s1 s2 s3 s4 a0 a1 a2 a3 a4 : ℤ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hfold : pairs.foldl (intervalAccStep u0 u1) (true, s0, s1, s2, s3, s4) =
      (true, a0, a1, a2, a3, a4)) :
    let u := ((u0 : ℝ) + ((u1 - u0 : ℤ) : ℝ) * t) / 120
    (a0 : ℝ) + (a1 : ℝ) * t + (a2 : ℝ) * t ^ 2 + (a3 : ℝ) * t ^ 3 + (a4 : ℝ) * t ^ 4 =
      ((s0 : ℝ) + (s1 : ℝ) * t + (s2 : ℝ) * t ^ 2 + (s3 : ℝ) * t ^ 3 + (s4 : ℝ) * t ^ 4) +
        360 ^ 4 * (pairs.map fun p =>
          (p.2.2 : ℝ) * bernoulliB4Per ((p.1 : ℝ) / 30 + u * ((p.2.1 : ℝ) / 3))).sum := by
  induction pairs generalizing s0 s1 s2 s3 s4 with
  | nil =>
    simp only [List.foldl_nil, Prod.mk.injEq, true_and] at hfold
    rcases hfold with ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp
  | cons p ps ih =>
    rcases p with ⟨s30, q3, m⟩
    simp only [List.foldl_cons] at hfold
    dsimp only [intervalAccStep] at hfold
    by_cases hok : decide (0 ≤ 12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) ∧
        12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) ≤ 360 ∧
        0 ≤ 12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) + (u1 - u0) * q3 ∧
        12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) + (u1 - u0) * q3 ≤ 360) = true
    · simp only [Bool.true_and, hok] at hfold
      have ih_res := ih _ _ _ _ _ hfold
      intro u
      have hb := of_decide_eq_true hok
      set fl : ℤ := (24 * s30 + (u0 + u1) * q3) / 720
      set C : ℤ := 12 * s30 + u0 * q3 - 360 * fl
      set D : ℤ := (u1 - u0) * q3
      have harg : (s30 : ℝ) / 30 + u * ((q3 : ℝ) / 3) = (fl : ℝ) + ((C : ℝ) + (D : ℝ) * t) / 360 := by
        dsimp only [u, C, D]
        push_cast; ring
      have hterm := bernoulliB4Per_eq_of_Icc_div (C : ℝ) (D : ℝ) t fl ht0 ht1
        (by exact_mod_cast hb.1) (by exact_mod_cast hb.2.1)
        (by exact_mod_cast hb.2.2.1) (by exact_mod_cast hb.2.2.2)
      rw [← harg] at hterm
      dsimp only at ih_res
      rw [ih_res]
      simp only [List.map_cons, List.sum_cons]
      have hterm_m : (360 : ℝ) ^ 4 * ((m : ℝ) * bernoulliB4Per ((s30 : ℝ) / 30 + u * ((q3 : ℝ) / 3))) =
          (m : ℝ) * ((360 : ℝ) ^ 4 * bernoulliB4Per ((s30 : ℝ) / 30 + u * ((q3 : ℝ) / 3))) := by ring
      rw [mul_add, hterm_m, hterm]
      set restSum := (ps.map fun p =>
        (p.2.2 : ℝ) * bernoulliB4Per ((p.1 : ℝ) / 30 + ((u0 : ℝ) + ((u1 - u0 : ℤ) : ℝ) * t) / 120 *
          ((p.2.1 : ℝ) / 3))).sum
      have hpoly : (((s0 + m * (C ^ 4 - 720 * C ^ 3 + 129600 * C ^ 2 - 559872000) : ℤ) : ℝ) +
          ((s1 + m * ((4 * C ^ 3 - 2160 * C ^ 2 + 259200 * C) * D) : ℤ) : ℝ) * t +
          ((s2 + m * ((6 * C ^ 2 - 2160 * C + 129600) * D ^ 2) : ℤ) : ℝ) * t ^ 2 +
          ((s3 + m * ((4 * C - 720) * D ^ 3) : ℤ) : ℝ) * t ^ 3 +
          ((s4 + m * D ^ 4 : ℤ) : ℝ) * t ^ 4) =
          ((s0 : ℝ) + (s1 : ℝ) * t + (s2 : ℝ) * t ^ 2 + (s3 : ℝ) * t ^ 3 + (s4 : ℝ) * t ^ 4) +
          (m : ℝ) * ((C : ℝ) + (D : ℝ) * t) ^ 4 - 720 * (m : ℝ) * ((C : ℝ) + (D : ℝ) * t) ^ 3 +
          129600 * (m : ℝ) * ((C : ℝ) + (D : ℝ) * t) ^ 2 - 559872000 * (m : ℝ) := by
        push_cast; ring
      have hrhs : ((s0 : ℝ) + (s1 : ℝ) * t + (s2 : ℝ) * t ^ 2 + (s3 : ℝ) * t ^ 3 + (s4 : ℝ) * t ^ 4) +
          ((m : ℝ) * (((C : ℝ) + (D : ℝ) * t) ^ 4 - 720 * ((C : ℝ) + (D : ℝ) * t) ^ 3 +
            129600 * ((C : ℝ) + (D : ℝ) * t) ^ 2 - 559872000) + 360 ^ 4 * restSum) =
          (((s0 + m * (C ^ 4 - 720 * C ^ 3 + 129600 * C ^ 2 - 559872000) : ℤ) : ℝ) +
            ((s1 + m * ((4 * C ^ 3 - 2160 * C ^ 2 + 259200 * C) * D) : ℤ) : ℝ) * t +
            ((s2 + m * ((6 * C ^ 2 - 2160 * C + 129600) * D ^ 2) : ℤ) : ℝ) * t ^ 2 +
            ((s3 + m * ((4 * C - 720) * D ^ 3) : ℤ) : ℝ) * t ^ 3 +
            ((s4 + m * D ^ 4 : ℤ) : ℝ) * t ^ 4) + 360 ^ 4 * restSum := by
        rw [hpoly]; ring
      exact hrhs.symm
    · have hfalse : decide (0 ≤ 12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) ∧
          12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) ≤ 360 ∧
          0 ≤ 12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) + (u1 - u0) * q3 ∧
          12 * s30 + u0 * q3 - 360 * ((24 * s30 + (u0 + u1) * q3) / 720) + (u1 - u0) * q3 ≤ 360) = false :=
        Bool.eq_false_iff.mpr hok
      simp only [Bool.true_and, hfalse] at hfold
      have h1 := congrArg Prod.fst hfold
      rw [intervalAccStep_ok_false] at h1
      cases h1

private lemma hosotani_interval_nonneg (u0 u1 : ℤ)
    (hok : intervalBernsteinOk hosotaniPairs u0 u1 = true)
    (u : ℝ) (hu0 : (u0 : ℝ) / 120 ≤ u) (hu1 : u ≤ (u1 : ℝ) / 120) :
    (-410671 / 360000 : ℝ) ≤ hosotaniRedSum u := by
  unfold intervalBernsteinOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies] at hok
  rcases hok with ⟨hlt, hres1, hbern⟩
  rcases hpair : intervalAccZ hosotaniPairs u0 u1 with ⟨ok, a0, a1, a2, a3, a4⟩
  rw [hpair] at hres1 hbern
  dsimp only at hres1 hbern
  subst hres1
  have hden : (0 : ℝ) < ((u1 - u0 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < u1 - u0)
  let t : ℝ := (120 * u - (u0 : ℝ)) / ((u1 - u0 : ℤ) : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by push_cast; linarith)
  have hu_eq : u = ((u0 : ℝ) + ((u1 - u0 : ℤ) : ℝ) * t) / 120 := by
    dsimp only [t]; field_simp [hden.ne']; ring
  have heq := intervalAccZ_foldl_eq hosotaniPairs u0 u1 0 0 0 0 0 a0 a1 a2 a3 a4 t ht0 ht1 hpair
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at heq
  rw [← hu_eq, ← hosotaniRedSum_eq_pairs u] at heq
  have h12 : 12 * ((a0 + 19160266176 : ℤ) : ℝ) + 12 * (a1 : ℝ) * t +
      12 * (a2 : ℝ) * t ^ 2 + 12 * (a3 : ℝ) * t ^ 3 + 12 * (a4 : ℝ) * t ^ 4 =
      (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 0 : ℝ) * (1 - t) ^ 4 +
      4 * (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 1 : ℝ) * t * (1 - t) ^ 3 +
      6 * (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 2 : ℝ) * t ^ 2 * (1 - t) ^ 2 +
      4 * (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 3 : ℝ) * t ^ 3 * (1 - t) +
      (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 4 : ℝ) * t ^ 4 := by
    simp only [bernsteinPoly12]
    push_cast; ring
  have hb0 : (0 : ℝ) ≤ (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 0 : ℝ) := by
    exact_mod_cast hbern 0
  have hb1 : (0 : ℝ) ≤ (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 1 : ℝ) := by
    exact_mod_cast hbern 1
  have hb2 : (0 : ℝ) ≤ (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 2 : ℝ) := by
    exact_mod_cast hbern 2
  have hb3 : (0 : ℝ) ≤ (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 3 : ℝ) := by
    exact_mod_cast hbern 3
  have hb4 : (0 : ℝ) ≤ (bernsteinPoly12 (a0 + 19160266176) a1 a2 a3 a4 4 : ℝ) := by
    exact_mod_cast hbern 4
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hpos_bern : 0 ≤ 12 * ((a0 + 19160266176 : ℤ) : ℝ) + 12 * (a1 : ℝ) * t +
      12 * (a2 : ℝ) * t ^ 2 + 12 * (a3 : ℝ) * t ^ 3 + 12 * (a4 : ℝ) * t ^ 4 := by
    rw [h12]; positivity
  have hdiv_ge : (-19160266176 : ℝ) ≤ 360 ^ 4 * hosotaniRedSum u := by
    rw [← heq]
    push_cast at hpos_bern
    linarith
  linarith

private lemma hosotani_chain_nonneg :
    ∀ (u0 u1 : ℤ) (rest : List ℤ) (uEnd : ℤ),
      chainBernsteinOk hosotaniPairs (u0 :: u1 :: rest) = true →
      (u1 :: rest).getLast (List.cons_ne_nil u1 rest) = uEnd →
      ∀ u : ℝ, (u0 : ℝ) / 120 ≤ u → u ≤ (uEnd : ℝ) / 120 →
        (-410671 / 360000 : ℝ) ≤ hosotaniRedSum u
  | u0, u1, [], uEnd, hok, hlast, u, hu0, hu1 => by
    simp only [chainBernsteinOk, Bool.and_true] at hok
    change u1 = uEnd at hlast
    subst hlast
    exact hosotani_interval_nonneg u0 u1 hok u hu0 hu1
  | u0, u1, u2 :: rs, uEnd, hok, hlast, u, hu0, hu1 => by
    unfold chainBernsteinOk at hok
    rw [Bool.and_eq_true] at hok
    by_cases hle : u ≤ (u1 : ℝ) / 120
    · exact hosotani_interval_nonneg u0 u1 hok.1 u hu0 hle
    · have hu1_le : (u1 : ℝ) / 120 ≤ u := le_of_not_ge hle
      exact hosotani_chain_nonneg u1 u2 rs uEnd hok.2 hlast u hu1_le hu1

private def hosotaniChain0 : List ℤ :=
  [0, 12, 16, 20, 24, 32, 48, 60, 64, 66, 68, 72, 75, 76, 84, 90, 92]

private def hosotaniChain1 : List ℤ :=
  [92, 96, 102, 108, 112, 120, 126, 136, 140, 144, 152, 156, 165, 168, 174, 184, 188]

private def hosotaniChain2 : List ℤ :=
  [188, 192, 196, 204, 212, 216, 228, 232, 240, 246, 252, 255, 256, 260, 264, 270, 272]

private def hosotaniChain3 : List ℤ :=
  [272, 282, 288, 300, 304, 306, 308, 312, 316, 324, 332, 336, 345, 348, 352, 354, 360]

private lemma hosotani_chain0_chk :
    chainBernsteinOk hosotaniPairs hosotaniChain0 = true := by
  decide +kernel

private lemma hosotani_chain1_chk :
    chainBernsteinOk hosotaniPairs hosotaniChain1 = true := by
  decide +kernel

private lemma hosotani_chain2_chk :
    chainBernsteinOk hosotaniPairs hosotaniChain2 = true := by
  decide +kernel

private lemma hosotani_chain3_chk :
    chainBernsteinOk hosotaniPairs hosotaniChain3 = true := by
  decide +kernel

private lemma hosotaniRedSum_ge_03 (u : ℝ) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    (-410671 / 360000 : ℝ) ≤ hosotaniRedSum u := by
  by_cases h1 : u ≤ (92 : ℝ) / 120
  · exact hosotani_chain_nonneg 0 12
      [16, 20, 24, 32, 48, 60, 64, 66, 68, 72, 75, 76, 84, 90, 92] 92
      hosotani_chain0_chk rfl u (by linarith) h1
  · by_cases h2 : u ≤ (188 : ℝ) / 120
    · exact hosotani_chain_nonneg 92 96
        [102, 108, 112, 120, 126, 136, 140, 144, 152, 156, 165, 168, 174, 184, 188] 188
        hosotani_chain1_chk rfl u (le_of_not_ge h1) h2
    · by_cases h3 : u ≤ (272 : ℝ) / 120
      · exact hosotani_chain_nonneg 188 192
          [196, 204, 212, 216, 228, 232, 240, 246, 252, 255, 256, 260, 264, 270, 272] 272
          hosotani_chain2_chk rfl u (le_of_not_ge h2) h3
      · exact hosotani_chain_nonneg 272 282
          [288, 300, 304, 306, 308, 312, 316, 324, 332, 336, 345, 348, 352, 354, 360] 360
          hosotani_chain3_chk rfl u (le_of_not_ge h3) (by linarith)

private lemma hosotaniRedSum_add_three_int (u : ℝ) (k : ℤ) :
    hosotaniRedSum (u + 3 * (k : ℝ)) = hosotaniRedSum u := by
  unfold hosotaniRedSum
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  have hqb : (q_B r : ℝ) = (qBZ r : ℝ) / 3 := by
    exact_mod_cast w_B_props.2.2.2.2.2.2.2 r
  rw [hqb, show (z30ShiftQ r : ℝ) + (u + 3 * (k : ℝ)) * ((qBZ r : ℝ) / 3) =
      ((z30ShiftQ r : ℝ) + u * ((qBZ r : ℝ) / 3)) + ((k * qBZ r : ℤ) : ℝ) by push_cast; ring,
    bernoulliB4Per_add_int]

private lemma hosotaniRedSum_global_ge (u : ℝ) :
    (-410671 / 360000 : ℝ) ≤ hosotaniRedSum u := by
  let k : ℤ := Int.floor (u / 3)
  let u0 : ℝ := u - 3 * (k : ℝ)
  have hk_le : (k : ℝ) ≤ u / 3 := Int.floor_le (u / 3)
  have hk_lt : u / 3 < (k : ℝ) + 1 := Int.lt_floor_add_one (u / 3)
  have hu0_lo : 0 ≤ u0 := by dsimp only [u0]; linarith
  have hu0_hi : u0 ≤ 3 := by dsimp only [u0]; linarith
  have hu_eq : u = u0 + 3 * (k : ℝ) := by dsimp only [u0]; ring
  rw [hu_eq, hosotaniRedSum_add_three_int]
  exact hosotaniRedSum_ge_03 u0 hu0_lo hu0_hi

private lemma hosotani_local_polys_chk :
    intervalAccZ hosotaniPairs 72 75 =
      (true, -18978914304, -356078592, 168521472, 5785344, 419904) ∧
    intervalAccZ hosotaniPairs 75 76 =
      (true, -19160266176, 0, 20932992, -276480, 5184) := by
  decide +kernel

private noncomputable def hosotaniPolyL (w : ℝ) : ℝ :=
  -410671 / 360000 + (1346 / 75) * w ^ 2 + (256 / 9) * w ^ 3 + 64 * w ^ 4

private noncomputable def hosotaniPolyR (w : ℝ) : ℝ :=
  -410671 / 360000 + (1346 / 75) * w ^ 2 - (256 / 9) * w ^ 3 + 64 * w ^ 4

private lemma hosotaniRedSum_eq_polyL (u : ℝ) (hlo : 3 / 5 ≤ u) (hhi : u ≤ 5 / 8) :
    hosotaniRedSum u = hosotaniPolyL (u - 5 / 8) := by
  let t : ℝ := (120 * u - 72) / 3
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hu_eq : u = (((72 : ℤ) : ℝ) + ((75 - 72 : ℤ) : ℝ) * t) / 120 := by
    dsimp only [t]; push_cast; ring
  have hfold := intervalAccZ_foldl_eq hosotaniPairs 72 75 0 0 0 0 0
    (-18978914304) (-356078592) 168521472 5785344 419904 t ht0 ht1
    hosotani_local_polys_chk.1
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at hfold
  rw [← hu_eq, ← hosotaniRedSum_eq_pairs u] at hfold
  have ht_w : t = 1 + 40 * (u - 5 / 8) := by dsimp only [t]; ring
  rw [ht_w] at hfold
  have hscale : 360 ^ 4 * hosotaniRedSum u = 360 ^ 4 * hosotaniPolyL (u - 5 / 8) := by
    rw [← hfold]
    unfold hosotaniPolyL
    push_cast; ring
  linarith

private lemma hosotaniRedSum_eq_polyR (u : ℝ) (hlo : 5 / 8 ≤ u) (hhi : u ≤ 19 / 30) :
    hosotaniRedSum u = hosotaniPolyR (u - 5 / 8) := by
  let t : ℝ := 120 * u - 75
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hu_eq : u = (((75 : ℤ) : ℝ) + ((76 - 75 : ℤ) : ℝ) * t) / 120 := by
    dsimp only [t]; push_cast; ring
  have hfold := intervalAccZ_foldl_eq hosotaniPairs 75 76 0 0 0 0 0
    (-19160266176) 0 20932992 (-276480) 5184 t ht0 ht1
    hosotani_local_polys_chk.2
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at hfold
  rw [← hu_eq, ← hosotaniRedSum_eq_pairs u] at hfold
  have ht_w : t = 120 * (u - 5 / 8) := by dsimp only [t]; ring
  rw [ht_w] at hfold
  have hscale : 360 ^ 4 * hosotaniRedSum u = 360 ^ 4 * hosotaniPolyR (u - 5 / 8) := by
    rw [← hfold]
    unfold hosotaniPolyR
    push_cast; ring
  linarith

private noncomputable def hosotaniVL (a : ℝ) : ℝ :=
  -(410671 / 720000) * Real.pi ^ 2 +
    (673 / 300) * (a - 5 * Real.pi / 4) ^ 2 +
    (16 / (9 * Real.pi)) * (a - 5 * Real.pi / 4) ^ 3 +
    (2 / Real.pi ^ 2) * (a - 5 * Real.pi / 4) ^ 4

private noncomputable def hosotaniVR (a : ℝ) : ℝ :=
  -(410671 / 720000) * Real.pi ^ 2 +
    (673 / 300) * (a - 5 * Real.pi / 4) ^ 2 -
    (16 / (9 * Real.pi)) * (a - 5 * Real.pi / 4) ^ 3 +
    (2 / Real.pi ^ 2) * (a - 5 * Real.pi / 4) ^ 4

private noncomputable def hosotaniVL' (a : ℝ) : ℝ :=
  (673 / 150) * (a - 5 * Real.pi / 4) +
    (16 / (3 * Real.pi)) * (a - 5 * Real.pi / 4) ^ 2 +
    (8 / Real.pi ^ 2) * (a - 5 * Real.pi / 4) ^ 3

private noncomputable def hosotaniVR' (a : ℝ) : ℝ :=
  (673 / 150) * (a - 5 * Real.pi / 4) -
    (16 / (3 * Real.pi)) * (a - 5 * Real.pi / 4) ^ 2 +
    (8 / Real.pi ^ 2) * (a - 5 * Real.pi / 4) ^ 3

private lemma hosotaniV4D_eq_VL (a : ℝ) (hlo : 6 * Real.pi / 5 ≤ a) (hhi : a ≤ 5 * Real.pi / 4) :
    hosotaniV4D a = hosotaniVL a := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hu_lo : 3 / 5 ≤ a / (2 * Real.pi) := by
    rw [le_div_iff₀ hpi2]; linarith
  have hu_hi : a / (2 * Real.pi) ≤ 5 / 8 := by
    rw [div_le_iff₀ hpi2]; linarith
  unfold hosotaniV4D
  rw [hosotaniRedSum_eq_polyL _ hu_lo hu_hi]
  have hw : a / (2 * Real.pi) - 5 / 8 = (a - 5 * Real.pi / 4) / (2 * Real.pi) := by
    field_simp [hpi.ne']; ring
  rw [hw]
  unfold hosotaniPolyL hosotaniVL
  field_simp [hpi.ne']; ring

private lemma hosotaniV4D_eq_VR (a : ℝ) (hlo : 5 * Real.pi / 4 ≤ a) (hhi : a ≤ 19 * Real.pi / 15) :
    hosotaniV4D a = hosotaniVR a := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hu_lo : 5 / 8 ≤ a / (2 * Real.pi) := by
    rw [le_div_iff₀ hpi2]; linarith
  have hu_hi : a / (2 * Real.pi) ≤ 19 / 30 := by
    rw [div_le_iff₀ hpi2]; linarith
  unfold hosotaniV4D
  rw [hosotaniRedSum_eq_polyR _ hu_lo hu_hi]
  have hw : a / (2 * Real.pi) - 5 / 8 = (a - 5 * Real.pi / 4) / (2 * Real.pi) := by
    field_simp [hpi.ne']; ring
  rw [hw]
  unfold hosotaniPolyR hosotaniVR
  field_simp [hpi.ne']; ring

private lemma hosotaniVL_hasDerivAt (a : ℝ) : HasDerivAt hosotaniVL (hosotaniVL' a) a := by
  have hs : HasDerivAt (fun x : ℝ => x - 5 * Real.pi / 4) 1 a :=
    (hasDerivAt_id a).sub_const (5 * Real.pi / 4)
  have h2 := (hs.pow 2).const_mul (673 / 300 : ℝ)
  have h3 := (hs.pow 3).const_mul (16 / (9 * Real.pi))
  have h4 := (hs.pow 4).const_mul (2 / Real.pi ^ 2)
  have h02 := (hasDerivAt_const a (-(410671 / 720000) * Real.pi ^ 2)).add h2
  have hsum := (h02.add h3).add h4
  refine hsum.congr_deriv ?_
  unfold hosotaniVL'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma hosotaniVR_hasDerivAt (a : ℝ) : HasDerivAt hosotaniVR (hosotaniVR' a) a := by
  have hs : HasDerivAt (fun x : ℝ => x - 5 * Real.pi / 4) 1 a :=
    (hasDerivAt_id a).sub_const (5 * Real.pi / 4)
  have h2 := (hs.pow 2).const_mul (673 / 300 : ℝ)
  have h3 := (hs.pow 3).const_mul (16 / (9 * Real.pi))
  have h4 := (hs.pow 4).const_mul (2 / Real.pi ^ 2)
  have h02 := (hasDerivAt_const a (-(410671 / 720000) * Real.pi ^ 2)).add h2
  have hsum := (h02.sub h3).add h4
  refine hsum.congr_deriv ?_
  unfold hosotaniVR'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma hosotaniVL'_hasDerivAt_star :
    HasDerivAt hosotaniVL' (673 / 150) (5 * Real.pi / 4) := by
  have hs : HasDerivAt (fun x : ℝ => x - 5 * Real.pi / 4) 1 (5 * Real.pi / 4) :=
    (hasDerivAt_id _).sub_const (5 * Real.pi / 4)
  have h1 := hs.const_mul (673 / 150 : ℝ)
  have h2 := (hs.pow 2).const_mul (16 / (3 * Real.pi))
  have h3 := (hs.pow 3).const_mul (8 / Real.pi ^ 2)
  have hsum := (h1.add h2).add h3
  refine hsum.congr_deriv ?_
  simp

private lemma hosotaniVR'_hasDerivAt_star :
    HasDerivAt hosotaniVR' (673 / 150) (5 * Real.pi / 4) := by
  have hs : HasDerivAt (fun x : ℝ => x - 5 * Real.pi / 4) 1 (5 * Real.pi / 4) :=
    (hasDerivAt_id _).sub_const (5 * Real.pi / 4)
  have h1 := hs.const_mul (673 / 150 : ℝ)
  have h2 := (hs.pow 2).const_mul (16 / (3 * Real.pi))
  have h3 := (hs.pow 3).const_mul (8 / Real.pi ^ 2)
  have hsum := (h1.sub h2).add h3
  refine hsum.congr_deriv ?_
  simp

private lemma hosotaniV4D_hasDerivAt_star :
    HasDerivAt hosotaniV4D 0 (5 * Real.pi / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL0 : hosotaniVL' (5 * Real.pi / 4) = 0 := by simp [hosotaniVL']
  have hR0 : hosotaniVR' (5 * Real.pi / 4) = 0 := by simp [hosotaniVR']
  have hL : HasDerivWithinAt hosotaniV4D 0 (Set.Icc (6 * Real.pi / 5) (5 * Real.pi / 4))
      (5 * Real.pi / 4) := by
    have hd := (hosotaniVL_hasDerivAt (5 * Real.pi / 4)).hasDerivWithinAt
      (s := Set.Icc (6 * Real.pi / 5) (5 * Real.pi / 4))
    rw [hL0] at hd
    exact hd.congr_of_mem (fun y hy => hosotaniV4D_eq_VL y hy.1 hy.2)
      ⟨by linarith, le_rfl⟩
  have hR : HasDerivWithinAt hosotaniV4D 0 (Set.Icc (5 * Real.pi / 4) (19 * Real.pi / 15))
      (5 * Real.pi / 4) := by
    have hd := (hosotaniVR_hasDerivAt (5 * Real.pi / 4)).hasDerivWithinAt
      (s := Set.Icc (5 * Real.pi / 4) (19 * Real.pi / 15))
    rw [hR0] at hd
    exact hd.congr_of_mem (fun y hy => hosotaniV4D_eq_VR y hy.1 hy.2)
      ⟨le_rfl, by linarith⟩
  have hU := hL.union hR
  rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hU
  exact hU.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma hosotaniV4D_hasSecondDerivAt_star :
    HasDerivAt (deriv hosotaniV4D) (673 / 150) (5 * Real.pi / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let l : ℝ := 121 * Real.pi / 100
  let r : ℝ := 151 * Real.pi / 120
  have hl_gt : 6 * Real.pi / 5 < l := by dsimp only [l]; linarith
  have hl_lt : l < 5 * Real.pi / 4 := by dsimp only [l]; linarith
  have hr_gt : 5 * Real.pi / 4 < r := by dsimp only [r]; linarith
  have hr_lt : r < 19 * Real.pi / 15 := by dsimp only [r]; linarith
  have hderiv_star : deriv hosotaniV4D (5 * Real.pi / 4) = 0 :=
    hosotaniV4D_hasDerivAt_star.deriv
  have hderiv_eqL : ∀ y ∈ Set.Icc l (5 * Real.pi / 4), deriv hosotaniV4D y = hosotaniVL' y := by
    intro y hy
    rcases lt_or_eq_of_le hy.2 with hlt | rfl
    · have hmem : Set.Ioo (6 * Real.pi / 5) (5 * Real.pi / 4) ∈ nhds y :=
        Ioo_mem_nhds (lt_of_lt_of_le hl_gt hy.1) hlt
      have heq : hosotaniV4D =ᶠ[nhds y] hosotaniVL := by
        filter_upwards [hmem] with z hz
        exact hosotaniV4D_eq_VL z hz.1.le hz.2.le
      exact (heq.hasDerivAt_iff.mpr (hosotaniVL_hasDerivAt y)).deriv
    · rw [hderiv_star]; simp [hosotaniVL']
  have hderiv_eqR : ∀ y ∈ Set.Icc (5 * Real.pi / 4) r, deriv hosotaniV4D y = hosotaniVR' y := by
    intro y hy
    rcases lt_or_eq_of_le hy.1 with hlt | rfl
    · have hmem : Set.Ioo (5 * Real.pi / 4) (19 * Real.pi / 15) ∈ nhds y :=
        Ioo_mem_nhds hlt (lt_of_le_of_lt hy.2 hr_lt)
      have heq : hosotaniV4D =ᶠ[nhds y] hosotaniVR := by
        filter_upwards [hmem] with z hz
        exact hosotaniV4D_eq_VR z hz.1.le hz.2.le
      exact (heq.hasDerivAt_iff.mpr (hosotaniVR_hasDerivAt y)).deriv
    · rw [hderiv_star]; simp [hosotaniVR']
  have hL : HasDerivWithinAt (deriv hosotaniV4D) (673 / 150) (Set.Icc l (5 * Real.pi / 4))
      (5 * Real.pi / 4) :=
    (hosotaniVL'_hasDerivAt_star.hasDerivWithinAt).congr_of_mem hderiv_eqL ⟨hl_lt.le, le_rfl⟩
  have hR : HasDerivWithinAt (deriv hosotaniV4D) (673 / 150) (Set.Icc (5 * Real.pi / 4) r)
      (5 * Real.pi / 4) :=
    (hosotaniVR'_hasDerivAt_star.hasDerivWithinAt).congr_of_mem hderiv_eqR ⟨le_rfl, hr_gt.le⟩
  have hU := hL.union hR
  rw [Set.Icc_union_Icc_eq_Icc hl_lt.le hr_gt.le] at hU
  exact hU.hasDerivAt (Icc_mem_nhds hl_lt hr_gt)

/-- **Theorem 2.2 (`Z_{30}` Hosotani Wilson-Line Global Minimum `a_* = 5 * pi / 4` & `m_W / M_c = 3/8`, `W4-5`, `shape, not a result`):**
1. Exact SM Cartan norms along `w_B = hT3L - hY`: `||w_B||^2 = 4/3`, `||hT3L||^2 = 1/2`, `||hY||^2 = 5/6`,
   `||hQ||^2 = 4/3`, and `||hT3L||^2 / ||hQ||^2 = 3/8` (exact weak mixing ratio `sin^2 theta_W`).
2. `a_* = 5 * pi / 4` (`u_* = 5 / 8`) is the certified **global minimum** of the full `240`-root
   `4D B_4` Hosotani potential `hosotaniV4D a` over all `a : ℝ`, with exact value
   `-(410671 / 720000) * pi^2`, vanishing first derivative `HasDerivAt hosotaniV4D 0 (5 * pi / 4)`,
   and strictly positive curvature `HasDerivAt (deriv hosotaniV4D) (673 / 150) (5 * pi / 4)`.
3. At the global minimum `a_* = 5 * pi / 4`, `m_W / M_c = 3 / 8` (`O(1)` compactification scale) and
   `higgsToWRatioCoeff (673 / 150) = 5384 / (225 * pi) ∈ (759/100, 763/100)`. -/
theorem hosotani_Z30_minimum_and_mw_over_mc :
    (pairQ w_B w_B = 4 / 3 ∧
      pairQ hT3L hT3L = 1 / 2 ∧
      pairQ hY hY = 5 / 6 ∧
      pairQ hQ hQ = 4 / 3 ∧
      pairQ hT3L hT3L / pairQ hQ hQ = 3 / 8) ∧
    (hosotaniV4D (5 * Real.pi / 4) = (Real.pi ^ 2 / 2) * (-410671 / 360000) ∧
      (∀ a : ℝ, hosotaniV4D (5 * Real.pi / 4) ≤ hosotaniV4D a) ∧
      HasDerivAt hosotaniV4D 0 (5 * Real.pi / 4) ∧
      HasDerivAt (deriv hosotaniV4D) (673 / 150) (5 * Real.pi / 4) ∧
      (0 : ℝ) < 673 / 150) ∧
    (mWOverMc (5 * Real.pi / 4) = 3 / 8 ∧
      higgsToWRatioCoeff (673 / 150) = 5384 / (225 * Real.pi) ∧
      759 / 100 < higgsToWRatioCoeff (673 / 150) ∧
      higgsToWRatioCoeff (673 / 150) < 763 / 100) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases w_B_props with ⟨_, hpB, hpL, hpY, hpQ, hsin, _, _⟩
  have hstar_div : (5 * Real.pi / 4) / (2 * Real.pi) = 5 / 8 := by
    field_simp [hpi.ne']; ring
  have hval_star : hosotaniV4D (5 * Real.pi / 4) = (Real.pi ^ 2 / 2) * (-410671 / 360000) := by
    unfold hosotaniV4D
    rw [hstar_div, hosotaniRedSum_eq_polyR (5 / 8) (by norm_num) (by norm_num)]
    unfold hosotaniPolyR
    ring
  have hmin : ∀ a : ℝ, hosotaniV4D (5 * Real.pi / 4) ≤ hosotaniV4D a := by
    intro a
    rw [hval_star]
    unfold hosotaniV4D
    exact mul_le_mul_of_nonneg_left (hosotaniRedSum_global_ge _) (by positivity)
  have hmw : mWOverMc (5 * Real.pi / 4) = 3 / 8 := by
    unfold mWOverMc fracReal
    rw [hstar_div]
    have hfl : Int.floor ((5 / 8 : ℝ)) = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    norm_num
  have hch : higgsToWRatioCoeff (673 / 150) = 5384 / (225 * Real.pi) := by
    unfold higgsToWRatioCoeff
    field_simp [hpi.ne']; ring
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hch_lo : 759 / 100 < higgsToWRatioCoeff (673 / 150) := by
    rw [hch, lt_div_iff₀ (by positivity)]
    nlinarith
  have hch_hi : higgsToWRatioCoeff (673 / 150) < 763 / 100 := by
    rw [hch, div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨⟨hpB, hpL, hpY, hpQ, hsin⟩,
    ⟨hval_star, hmin, hosotaniV4D_hasDerivAt_star, hosotaniV4D_hasSecondDerivAt_star, by norm_num⟩,
    ⟨hmw, hch, hch_lo, hch_hi⟩⟩


/-! ## §3 `w_0 * CP` Crystal Leptogenesis (`theta_QCD = 0` with `epsilon_1 != 0`), `R6` `O(eps^4)` Scaling, and `Z_6 x Z_6` `thetaDT` Mediator -/

/-- Exact cancellation-free Covi-Roulet-Vissani `1`-loop self-energy + vertex kernel
`f(x) = sqrt(x) * (1 - (1 + x) * log(1 + 1/x) + 1/(1 - x))`. -/
noncomputable def crvLoopF (x : ℝ) : ℝ :=
  Real.sqrt x * (1 - (1 + x) * Real.log (1 + 1 / x) + 1 / (1 - x))

/-- Heavy-neutrino Covi-Roulet-Vissani CP asymmetry `epsilon_i` in the Takagi mass eigenbasis
`h = Y_nu * U_R`, `H = h^H * h`:
`epsilon_i = (1 / (8 * pi * H_ii)) * sum_{j != i} Im[(H_ij)^2] * crvLoopF((M_j / M_i)^2)`. -/
noncomputable def crvEpsilon (h : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let H := hᴴ * h
  (1 / (8 * Real.pi * (H i i).re)) *
    ∑ j : Fin 3, if j = i then 0 else ((H i j) ^ 2).im * crvLoopF ((M j / M i) ^ 2)

/-- Effective decay neutrino mass `tilde_m_i = (h^H * h)_{ii} / M_i` controlling Boltzmann washout `K_i`. -/
noncomputable def tildeM (h : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ((hᴴ * h) i i).re / M i

/-- Type-I seesaw light neutrino Majorana matrix `-h * diag(M_i^{-1}) * h^T`. -/
noncomputable def seesawLight (h : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  -h * Matrix.diagonal (fun i => ((M i)⁻¹ : ℂ)) * hᵀ

private noncomputable def crvLogLo (t : ℝ) : ℝ :=
  Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)

private noncomputable def crvLogHi (t : ℝ) : ℝ :=
  (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t)

private lemma crvLogLo_hasDerivAt {t : ℝ} (ht : -1 < t) :
    HasDerivAt crvLogLo (t ^ 4 / (1 + t)) t := by
  have hpos : (1 : ℝ) + t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa [one_div] using h1.log hpos
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)
      (1 - t + t ^ 2 - t ^ 3) t := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa [div_eq_mul_inv] using ((hid.pow 2).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      simpa [div_eq_mul_inv] using ((hid.pow 3).div_const 3).congr_deriv (by ring)
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
      simpa [div_eq_mul_inv] using ((hid.pow 4).div_const 4).congr_deriv (by ring)
    exact ((hid.sub h2).add h3).sub h4
  refine (hlog.sub hpoly).congr_deriv ?_
  field_simp [hpos]; ring

private lemma crvLogHi_hasDerivAt {t : ℝ} (ht : -1 < t) :
    HasDerivAt crvLogHi (t ^ 3 / (1 + t)) t := by
  have hpos : (1 : ℝ) + t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa [one_div] using h1.log hpos
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa [div_eq_mul_inv] using ((hid.pow 2).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      simpa [div_eq_mul_inv] using ((hid.pow 3).div_const 3).congr_deriv (by ring)
    exact (hid.sub h2).add h3
  refine (hpoly.sub hlog).congr_deriv ?_
  field_simp [hpos]; ring

private lemma real_log_one_add_bounds {t : ℝ} (ht : 0 < t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 < Real.log (1 + t) ∧
    Real.log (1 + t) < t - t ^ 2 / 2 + t ^ 3 / 3 := by
  have hmonoLo : StrictMonoOn crvLogLo (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x hx
      have hgt : -1 < x := by have := Set.mem_Ici.mp hx; linarith
      exact (crvLogLo_hasDerivAt hgt).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(crvLogLo_hasDerivAt (by linarith)).deriv]
      positivity
  have hmonoHi : StrictMonoOn crvLogHi (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x hx
      have hgt : -1 < x := by have := Set.mem_Ici.mp hx; linarith
      exact (crvLogHi_hasDerivAt hgt).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      rw [(crvLogHi_hasDerivAt (by linarith)).deriv]
      positivity
  have h0Lo : crvLogLo 0 = 0 := by norm_num [crvLogLo]
  have h0Hi : crvLogHi 0 = 0 := by norm_num [crvLogHi]
  have hgtLo : 0 < crvLogLo t := by
    rw [← h0Lo]
    exact hmonoLo Set.self_mem_Ici (Set.mem_Ici.mpr ht.le) ht
  have hgtHi : 0 < crvLogHi t := by
    rw [← h0Hi]
    exact hmonoHi Set.self_mem_Ici (Set.mem_Ici.mpr ht.le) ht
  unfold crvLogLo at hgtLo
  unfold crvLogHi at hgtHi
  exact ⟨by linarith, by linarith⟩

private lemma crvLoopF_exact_bounds {x : ℝ} (hx : 4 ≤ x) :
    -(2 : ℝ) / Real.sqrt x ≤ crvLoopF x ∧
    crvLoopF x < -(3 / 2) / Real.sqrt x ∧
    |crvLoopF x + 3 / (2 * Real.sqrt x)| ≤ 2 / (x * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have h1x : 1 - x ≠ 0 := by linarith
  have ht : 0 < 1 / x := by positivity
  have hlog := real_log_one_add_bounds ht
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hid_hi : 1 - (1 + x) * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3) + 1 / (1 - x) + 3 / (2 * x) =
      (-5 * x ^ 2 - 3 * x + 2) / (6 * x ^ 3 * (x - 1)) := by
    field_simp [hx0.ne', hx1, h1x]; ring
  have hid_lo : 1 - (1 + x) * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3 - (1 / x) ^ 4 / 4) +
      1 / (1 - x) + 3 / (2 * x) = (-10 * x ^ 3 - 3 * x ^ 2 + 4 * x - 3) / (12 * x ^ 4 * (x - 1)) := by
    field_simp [hx0.ne', hx1, h1x]; ring
  have hmul_lo : 1 - (1 + x) * Real.log (1 + 1 / x) + 1 / (1 - x) + 3 / (2 * x) <
      (-10 * x ^ 3 - 3 * x ^ 2 + 4 * x - 3) / (12 * x ^ 4 * (x - 1)) := by
    have := mul_lt_mul_of_pos_left hlog.1 (show (0 : ℝ) < 1 + x by linarith)
    linarith [hid_lo]
  have hneg_num : -10 * x ^ 3 - 3 * x ^ 2 + 4 * x - 3 < 0 := by
    have hid : -10 * x ^ 3 - 3 * x ^ 2 + 4 * x - 3 =
        -(10 * (x - 4) ^ 3 + 123 * (x - 4) ^ 2 + 500 * (x - 4) + 675) := by ring
    have hx4 : 0 ≤ x - 4 := sub_nonneg.mpr hx
    rw [hid]
    nlinarith
  have hx1_pos : 0 < x - 1 := by linarith only [hx]
  have hden12 : 0 < 12 * x ^ 4 * (x - 1) := by positivity
  have hup_neg : 1 - (1 + x) * Real.log (1 + 1 / x) + 1 / (1 - x) + 3 / (2 * x) < 0 :=
    lt_trans hmul_lo (div_neg_of_neg_of_pos hneg_num hden12)
  have hmul_hi : (-5 * x ^ 2 - 3 * x + 2) / (6 * x ^ 3 * (x - 1)) <
      1 - (1 + x) * Real.log (1 + 1 / x) + 1 / (1 - x) + 3 / (2 * x) := by
    have := mul_lt_mul_of_pos_left hlog.2 (show (0 : ℝ) < 1 + x by linarith)
    linarith [hid_hi]
  have hden6 : 0 < 6 * x ^ 3 * (x - 1) := by positivity
  have hlo_diff : -2 / x ^ 2 ≤ (-5 * x ^ 2 - 3 * x + 2) / (6 * x ^ 3 * (x - 1)) := by
    rw [← sub_nonneg]
    have hdiff : (-5 * x ^ 2 - 3 * x + 2) / (6 * x ^ 3 * (x - 1)) - (-2 / x ^ 2) =
        (7 * (x - 4) ^ 2 + 41 * (x - 4) + 54) / (6 * x ^ 3 * (x - 1)) := by
      field_simp [hx0.ne', hx1]; ring
    rw [hdiff]
    have hx4 : 0 ≤ x - 4 := sub_nonneg.mpr hx
    exact div_nonneg (by nlinarith) hden6.le
  have hlo_ineq : -2 / x ^ 2 < 1 - (1 + x) * Real.log (1 + 1 / x) + 1 / (1 - x) + 3 / (2 * x) :=
    lt_of_le_of_lt hlo_diff hmul_hi
  have hsq_rhs : Real.sqrt x * (3 / (2 * x)) = 3 / (2 * Real.sqrt x) := by
    have hcalc : Real.sqrt x * (3 / (2 * x)) = 3 * Real.sqrt x / (2 * Real.sqrt x ^ 2) := by
      rw [hsq2]; ring
    rw [hcalc]
    field_simp [hsq_pos.ne']
  have hsq_err : Real.sqrt x * (-2 / x ^ 2) = -(2 / (x * Real.sqrt x)) := by
    have hcalc : Real.sqrt x * (-2 / x ^ 2) = -(2 * Real.sqrt x) / (x * Real.sqrt x ^ 2) := by
      rw [hsq2]; ring
    rw [hcalc]
    field_simp [hx0.ne', hsq_pos.ne']
  have hshift_lt : crvLoopF x + 3 / (2 * Real.sqrt x) < 0 := by
    unfold crvLoopF
    rw [← hsq_rhs, ← mul_add]
    exact mul_neg_of_pos_of_neg hsq_pos hup_neg
  have hshift_gt : -(2 / (x * Real.sqrt x)) < crvLoopF x + 3 / (2 * Real.sqrt x) := by
    unfold crvLoopF
    rw [← hsq_rhs, ← hsq_err, ← mul_add]
    exact mul_lt_mul_of_pos_left hlo_ineq hsq_pos
  have habs : |crvLoopF x + 3 / (2 * Real.sqrt x)| ≤ 2 / (x * Real.sqrt x) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hcmp : 2 / (x * Real.sqrt x) ≤ (1 / 2) / Real.sqrt x := by
    rw [div_le_div_iff₀ (mul_pos hx0 hsq_pos) hsq_pos]
    nlinarith
  have hlow : -(2 : ℝ) / Real.sqrt x ≤ crvLoopF x := by
    have h1 : -(2 / (x * Real.sqrt x)) - 3 / (2 * Real.sqrt x) ≤ crvLoopF x := by linarith
    have h2 : -(2 : ℝ) / Real.sqrt x = -((1 / 2) / Real.sqrt x) - 3 / (2 * Real.sqrt x) := by ring
    linarith
  have hlt : crvLoopF x < -(3 / 2) / Real.sqrt x := by
    have h3 : -(3 / 2) / Real.sqrt x = -(3 / (2 * Real.sqrt x)) := by ring
    linarith
  exact ⟨hlow, hlt, habs⟩

private lemma crvLoopF_at_4_and_16 :
    (-29 / 32 ≤ crvLoopF 4 ∧ crvLoopF 4 ≤ -459 / 512) ∧
    (-5981 / 15360 ≤ crvLoopF 16 ∧ crvLoopF 16 ≤ -382529 / 983040) := by
  have h4log := real_log_one_add_bounds (show (0 : ℝ) < 1 / 4 by norm_num)
  have h16log := real_log_one_add_bounds (show (0 : ℝ) < 1 / 16 by norm_num)
  norm_num at h4log h16log
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf4 : crvLoopF 4 = 2 * (1 - 5 * Real.log (5 / 4) - 1 / 3) := by
    unfold crvLoopF; rw [hsq4]; norm_num; ring
  have hf16 : crvLoopF 16 = 4 * (1 - 17 * Real.log (17 / 16) - 1 / 15) := by
    unfold crvLoopF; rw [hsq16]; norm_num; ring
  constructor <;> constructor <;> linarith

/-- `1`-step `E_8` Dirac neutrino Yukawa basis matrices `yukawa3 (hU_z5 k) 0 1` (`nu - nu^c`). -/
def Y1_nuBasis (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := yukawa3 (hU_z5 k) 0 1

/-- `2`-step `A_2^{(7,8)}`-dressed `E_8` Dirac neutrino Yukawa basis matrices `twoStepA2Mat (hU_z5 k) 0 1`. -/
def Y2_nuBasis (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := twoStepA2Mat (hU_z5 k) 0 1

/-- General `1+2`-step complex Dirac neutrino Yukawa matrix `Y_nu` on `copy1..3`. -/
def yukawaNuC (c1 c2 : ℝ) (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ k : Fin 3, v k • ((c1 : ℂ) • (Y1_nuBasis k).map (Int.cast : ℤ → ℂ) +
    (c2 : ℂ) • (Y2_nuBasis k).map (Int.cast : ℤ → ℂ))

/-- Explicit hand-chosen `3 x 3` `w_0 * CP`-invariant complex symmetric heavy Majorana matrix
witness `M_R` (`det = 64 > 0`, eigenvalues `2, 4, 8`; chosen as an algebraic witness, not derived
from `e8Roots`). -/
def M_R_w0CP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-5 * Complex.I, 0, -3;
     0,               4,  0;
    -3,               0,  5 * Complex.I]

/-- Exact Gaussian-rational unitary Autonne-Takagi matrix `U_R` satisfying
`U_R^T * M_R_w0CP * U_R = diag(2, 4, 8)` and `P_w0_C * U_R = U_R^* * diag(1, -1, -1)`. -/
noncomputable def U_R_w0CP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 + Complex.I) / 2, 0,  (1 + Complex.I) / 2;
     0,                   1,  0;
     (1 - Complex.I) / 2, 0, -(1 - Complex.I) / 2]

/-- Exact heavy Majorana mass spectrum `(M_1, M_2, M_3) = (2, 4, 8)` of `M_R_w0CP`. -/
def M_R_w0CP_spec : Fin 3 → ℝ := ![2, 4, 8]

private def twoStepKeyL (h2 h1 r1 r2 : Fin 8 → ℤ) : ℤ :=
  if h2 + (h1 + r1) = -r2 then
    if rootKey32 (h1 + r1) ∈ rootKeys240 then
      epsTits h1 r1 * epsTits h2 (h1 + r1) * cRoot8 r2
    else 0
  else 0

private def twoStepA2MatL_fast (h : Fin 8 → ℤ) (cL cR : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    (((copyAt i.castSucc).filter (isSpecies cL)).map fun r1 =>
      (((copyAt j.castSucc).filter (isSpecies cR)).map fun r2 =>
        (a2_78_Roots6.map fun a =>
          twoStepKeyL h a r1 r2 + twoStepKeyL a h r1 r2).sum).sum).sum

private lemma copyAt_mem_e8_L (i : Fin 4) {r : Fin 8 → ℤ} (hr : r ∈ copyAt i) :
    r ∈ e8Roots := by
  fin_cases i <;> exact (List.mem_filter.mp hr).1

private lemma a2_78_mem_e8_L {a : Fin 8 → ℤ} (ha : a ∈ a2_78_Roots6) :
    a ∈ e8Roots :=
  (List.mem_filter.mp (List.mem_filter.mp ha).1).1

private lemma twoStepKeyL_eq_root {h2 h1 r1 r2 : Fin 8 → ℤ}
    (hh1 : h1 ∈ e8Roots) (hr1 : r1 ∈ e8Roots) :
    twoStepKeyL h2 h1 r1 r2 = twoStepCoeffRoot h2 h1 r1 r2 := by
  have hb1 := rootList_bounds h1 hh1
  have hbr1 := rootList_bounds r1 hr1
  have hbd : ∀ m : Fin 8, -16 ≤ (h1 + r1) m ∧ (h1 + r1) m < 16 := fun m => by
    have h1m := hb1 m; have h2m := hbr1 m; simp; omega
  simp only [twoStepKeyL, twoStepCoeffRoot, mem_rootList_iff_key hbd]

private lemma twoStepA2Mat_eq_fast_L {h : Fin 8 → ℤ} (hh : h ∈ e8Roots) (cL cR : ℕ) :
    twoStepA2MatL_fast h cL cR = twoStepA2Mat h cL cR := by
  ext i j
  simp only [twoStepA2MatL_fast, twoStepA2Mat, Matrix.of_apply]
  congr 1; refine List.map_congr_left fun r1 hr1 => ?_
  have hr1_mem := copyAt_mem_e8_L i.castSucc (List.mem_filter.mp hr1).1
  congr 1; refine List.map_congr_left fun r2 _ => ?_
  congr 1; refine List.map_congr_left fun a ha => ?_
  rw [twoStepKeyL_eq_root (a2_78_mem_e8_L ha) hr1_mem, twoStepKeyL_eq_root hh hr1_mem]

private lemma hU_mem_e8_chk : ∀ k : Fin 3, hU_z5 k ∈ e8Roots := by
  decide +kernel

private lemma Y1_nuBasis_chk :
    (∀ k : Fin 3, Y1_nuBasis k = -Y1_uBasis k) ∧
    (Y1_uBasis 0 = !![0, 1, 0; -1, 0, 0; 0, 0, 0] ∧
     Y1_uBasis 1 = !![0, 0, 0; 0, 0, -1; 0, 1, 0] ∧
     Y1_uBasis 2 = !![0, 0, 1; 0, 0, 0; -1, 0, 0]) ∧
    (P_w0 * (Y1_uBasis 0)ᵀ * P_w0 = Y1_uBasis 1 ∧
     P_w0 * (Y1_uBasis 1)ᵀ * P_w0 = Y1_uBasis 0 ∧
     P_w0 * (Y1_uBasis 2)ᵀ * P_w0 = Y1_uBasis 2) := by
  decide +kernel

private lemma Y2_nuBasis_fast_chk :
    (∀ k : Fin 3, twoStepA2MatL_fast (hU_z5 k) 0 1 = -twoStepA2MatL_fast (hU_z5 k) 8 5) ∧
    (P_w0 * (twoStepA2MatL_fast (hU_z5 0) 8 5)ᵀ * P_w0 = twoStepA2MatL_fast (hU_z5 1) 8 5 ∧
     P_w0 * (twoStepA2MatL_fast (hU_z5 1) 8 5)ᵀ * P_w0 = twoStepA2MatL_fast (hU_z5 0) 8 5 ∧
     P_w0 * (twoStepA2MatL_fast (hU_z5 2) 8 5)ᵀ * P_w0 = twoStepA2MatL_fast (hU_z5 2) 8 5) := by
  decide +kernel

private lemma Y2_nuBasis_eq_neg :
    (∀ k : Fin 3, Y2_nuBasis k = -Y2_uBasis k) ∧
    (P_w0 * (Y2_uBasis 0)ᵀ * P_w0 = Y2_uBasis 1 ∧
     P_w0 * (Y2_uBasis 1)ᵀ * P_w0 = Y2_uBasis 0 ∧
     P_w0 * (Y2_uBasis 2)ᵀ * P_w0 = Y2_uBasis 2) := by
  have heq0 : ∀ k : Fin 3, Y2_nuBasis k = -Y2_uBasis k := fun k => by
    unfold Y2_nuBasis Y2_uBasis
    rw [← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk k) 0 1,
      ← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk k) 8 5,
      Y2_nuBasis_fast_chk.1 k]
  have hp0 : P_w0 * (Y2_uBasis 0)ᵀ * P_w0 = Y2_uBasis 1 := by
    unfold Y2_uBasis
    rw [← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 0) 8 5,
      ← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 1) 8 5]
    exact Y2_nuBasis_fast_chk.2.1
  have hp1 : P_w0 * (Y2_uBasis 1)ᵀ * P_w0 = Y2_uBasis 0 := by
    unfold Y2_uBasis
    rw [← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 1) 8 5,
      ← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 0) 8 5]
    exact Y2_nuBasis_fast_chk.2.2.1
  have hp2 : P_w0 * (Y2_uBasis 2)ᵀ * P_w0 = Y2_uBasis 2 := by
    unfold Y2_uBasis
    rw [← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 2) 8 5]
    exact Y2_nuBasis_fast_chk.2.2.2
  exact ⟨heq0, hp0, hp1, hp2⟩

private lemma Y2_uBasis_vals_chk :
    Y2_uBasis 0 = !![-2, 0, -1; 0, 2, -1; -1, -1, 0] ∧
    Y2_uBasis 1 = !![0, 1, -1; 1, 2, 0; -1, 0, -2] ∧
    Y2_uBasis 2 = !![2, 1, 0; 1, 0, -1; 0, -1, 2] := by
  have hk0 : twoStepA2MatL_fast (hU_z5 0) 8 5 = !![-2, 0, -1; 0, 2, -1; -1, -1, 0] ∧
      twoStepA2MatL_fast (hU_z5 1) 8 5 = !![0, 1, -1; 1, 2, 0; -1, 0, -2] ∧
      twoStepA2MatL_fast (hU_z5 2) 8 5 = !![2, 1, 0; 1, 0, -1; 0, -1, 2] := by
    decide +kernel
  unfold Y2_uBasis
  rw [← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 0) 8 5,
    ← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 1) 8 5,
    ← twoStepA2Mat_eq_fast_L (hU_mem_e8_chk 2) 8 5]
  exact hk0

private lemma yukawaNuC_eq_neg_yukawaUpC (c1 c2 : ℝ) (v : Fin 3 → ℂ) :
    yukawaNuC c1 c2 v = -yukawaUpC c1 c2 v := by
  unfold yukawaNuC yukawaUpC
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Y1_nuBasis_chk.1 k, Y2_nuBasis_eq_neg.1 k,
    intCast_matrix_neg_gen (R := ℂ), intCast_matrix_neg_gen (R := ℂ)]
  simp only [smul_neg, smul_add]
  abel

private lemma P_w0_props_L :
    P_w0 * P_w0 = 1 ∧ P_w0ᵀ = P_w0 ∧ P_w0.det = 1 := by
  decide

private lemma P_w0_C_props :
    P_w0_C * P_w0_C = 1 ∧ P_w0_Cᵀ = P_w0_C ∧ P_w0_Cᴴ = P_w0_C ∧
    P_w0_C.map (starRingEnd ℂ) = P_w0_C := by
  have h2 : P_w0_C * P_w0_C = 1 := by
    unfold P_w0_C
    rw [← intCast_matrix_mul_gen (R := ℂ), P_w0_props_L.1]
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply]
  have ht : P_w0_Cᵀ = P_w0_C := by
    unfold P_w0_C
    rw [← intCast_matrix_trans_gen (R := ℂ), P_w0_props_L.2.1]
  have hm : P_w0_C.map (starRingEnd ℂ) = P_w0_C := by
    ext i j; simp [P_w0_C]
  have hh : P_w0_Cᴴ = P_w0_C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P_w0_C, P_w0, Matrix.conjTranspose_apply]
  exact ⟨h2, ht, hh, hm⟩

private lemma yukawaUpC_w0CP (c1 c2 : ℝ) (v : Fin 3 → ℂ)
    (hsym : v 1 = star (v 0)) (hreal2 : (v 2).im = 0) :
    let Y := yukawaUpC c1 c2 v
    P_w0_C * Yᵀ * P_w0_C = Y.map (starRingEnd ℂ) ∧ Y.det.im = 0 := by
  intro Y
  have hcast_P : ∀ (M N : Matrix (Fin 3) (Fin 3) ℤ),
      P_w0 * Mᵀ * P_w0 = N →
      P_w0_C * (M.map (Int.cast : ℤ → ℂ))ᵀ * P_w0_C = N.map (Int.cast : ℤ → ℂ) := by
    intro M N hEq
    unfold P_w0_C
    rw [← intCast_matrix_trans_gen (R := ℂ) M, ← intCast_matrix_mul_gen (R := ℂ),
      ← intCast_matrix_mul_gen (R := ℂ), hEq]
  let Mu : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k =>
    (c1 : ℂ) • (Y1_uBasis k).map (Int.cast : ℤ → ℂ) +
    (c2 : ℂ) • (Y2_uBasis k).map (Int.cast : ℤ → ℂ)
  have hMu_conj : ∀ k : Fin 3, (Mu k).map (starRingEnd ℂ) = Mu k := by
    intro k; ext i j
    simp [Mu, Complex.conj_ofReal]
  have hMu_entry : ∀ (k i j : Fin 3), starRingEnd ℂ (Mu k i j) = Mu k i j := fun k i j => by
    have := congrFun (congrFun (hMu_conj k) i) j
    simpa [Matrix.map_apply] using this
  have hP0 : P_w0_C * (Mu 0)ᵀ * P_w0_C = Mu 1 := by
    simp only [Mu, Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [hcast_P _ _ Y1_nuBasis_chk.2.2.1, hcast_P _ _ Y2_nuBasis_eq_neg.2.1]
  have hP1 : P_w0_C * (Mu 1)ᵀ * P_w0_C = Mu 0 := by
    simp only [Mu, Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [hcast_P _ _ Y1_nuBasis_chk.2.2.2.1, hcast_P _ _ Y2_nuBasis_eq_neg.2.2.1]
  have hP2 : P_w0_C * (Mu 2)ᵀ * P_w0_C = Mu 2 := by
    simp only [Mu, Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [hcast_P _ _ Y1_nuBasis_chk.2.2.2.2, hcast_P _ _ Y2_nuBasis_eq_neg.2.2.2]
  have hd2 : starRingEnd ℂ (v 2) = v 2 := Complex.conj_eq_iff_im.mpr hreal2
  have hd0 : starRingEnd ℂ (v 0) = v 1 := hsym.symm
  have hd1 : starRingEnd ℂ (v 1) = v 0 := by rw [hsym]; exact star_star (v 0)
  have hY_eq : Y = v 0 • Mu 0 + v 1 • Mu 1 + v 2 • Mu 2 := by
    simp [Y, yukawaUpC, Mu, Fin.sum_univ_three]
  have hPYT : P_w0_C * Yᵀ * P_w0_C = Y.map (starRingEnd ℂ) := by
    rw [hY_eq]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [hP0, hP1, hP2]
    ext i j
    simp [hd0, hd1, hd2, hMu_entry]
    ring
  have hdet_conj : starRingEnd ℂ (Y.det) = Y.det := by
    calc starRingEnd ℂ (Y.det)
        = ((starRingEnd ℂ).mapMatrix Y).det := RingHom.map_det (starRingEnd ℂ) Y
      _ = (Y.map (starRingEnd ℂ)).det := rfl
      _ = (P_w0_C * Yᵀ * P_w0_C).det := by rw [← hPYT]
      _ = (P_w0_C * P_w0_C).det * Yᵀ.det := by simp [Matrix.det_mul]; ring
      _ = Y.det := by rw [P_w0_C_props.1, Matrix.det_one, one_mul, Matrix.det_transpose]
  exact ⟨hPYT, Complex.conj_eq_iff_im.mp hdet_conj⟩

private lemma yukawaNuC_w0CP (c1 c2 : ℝ) (v : Fin 3 → ℂ)
    (hsym : v 1 = star (v 0)) (hreal2 : (v 2).im = 0) :
    let Ynu := yukawaNuC c1 c2 v
    P_w0_C * Ynuᵀ * P_w0_C = Ynu.map (starRingEnd ℂ) ∧ Ynu.det.im = 0 := by
  intro Ynu
  rcases yukawaUpC_w0CP c1 c2 v hsym hreal2 with ⟨hP, hdet⟩
  have hYn : Ynu = -yukawaUpC c1 c2 v := yukawaNuC_eq_neg_yukawaUpC c1 c2 v
  have hPnu : P_w0_C * Ynuᵀ * P_w0_C = Ynu.map (starRingEnd ℂ) := by
    rw [hYn, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, hP]
    ext i j; simp
  have hdet_nu : Ynu.det.im = 0 := by
    rw [hYn, Matrix.det_neg, Fintype.card_fin]
    have hpow : (-1 : ℂ) ^ 3 = -1 := by norm_num
    rw [hpow]
    simp [hdet]
  exact ⟨hPnu, hdet_nu⟩

private lemma M_R_and_U_R_w0CP_props :
    (M_R_w0CPᵀ = M_R_w0CP ∧
     P_w0_C * M_R_w0CPᵀ * P_w0_C = M_R_w0CP.map (starRingEnd ℂ) ∧
     M_R_w0CP.det = 64 ∧ M_R_w0CP.det.im = 0 ∧ 0 < M_R_w0CP.det.re) ∧
    (U_R_w0CPᴴ * U_R_w0CP = 1 ∧
     U_R_w0CP * U_R_w0CPᴴ = 1 ∧
     U_R_w0CPᵀ * M_R_w0CP * U_R_w0CP = Matrix.diagonal (fun i => (M_R_w0CP_spec i : ℂ)) ∧
     P_w0_C * U_R_w0CP = U_R_w0CP.map (starRingEnd ℂ) *
       Matrix.diagonal (fun i => ((![(1 : ℤ), -1, -1] i : ℤ) : ℂ))) := by
  have hmT : M_R_w0CPᵀ = M_R_w0CP := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M_R_w0CP]
  have hmP : P_w0_C * M_R_w0CPᵀ * P_w0_C = M_R_w0CP.map (starRingEnd ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> (simp [M_R_w0CP, P_w0_C, P_w0, Matrix.mul_apply, Fin.sum_univ_three]))
  have hmDet : M_R_w0CP.det = 64 := by
    rw [Matrix.det_fin_three]
    simp [M_R_w0CP]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  have hmIm : M_R_w0CP.det.im = 0 := by rw [hmDet]; norm_num
  have hmRe : 0 < M_R_w0CP.det.re := by rw [hmDet]; norm_num
  have hp : (1 + Complex.I) / 2 = ⟨1 / 2, 1 / 2⟩ :=
    (div_eq_iff (by norm_num)).mpr (by apply Complex.ext <;> simp)
  have hm : (1 - Complex.I) / 2 = ⟨1 / 2, -(1 / 2)⟩ :=
    (div_eq_iff (by norm_num)).mpr (by apply Complex.ext <;> simp)
  have hU_eq : U_R_w0CP =
      !![⟨1 / 2, 1 / 2⟩,   0,  ⟨1 / 2, 1 / 2⟩;
         0,                1,  0;
         ⟨1 / 2, -(1 / 2)⟩, 0, -⟨1 / 2, -(1 / 2)⟩] := by
    unfold U_R_w0CP; rw [neg_div, hp, hm]
  have hu1 : U_R_w0CPᴴ * U_R_w0CP = 1 := by
    rw [hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num))
  have hu2 : U_R_w0CP * U_R_w0CPᴴ = 1 := by
    rw [hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num))
  have htak : U_R_w0CPᵀ * M_R_w0CP * U_R_w0CP =
      Matrix.diagonal (fun i => (M_R_w0CP_spec i : ℂ)) := by
    rw [hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        (simp [M_R_w0CP, M_R_w0CP_spec, Matrix.mul_apply, Matrix.diagonal,
          Fin.sum_univ_three]; try norm_num))
  have hPU : P_w0_C * U_R_w0CP = U_R_w0CP.map (starRingEnd ℂ) *
      Matrix.diagonal (fun i => ((![(1 : ℤ), -1, -1] i : ℤ) : ℂ)) := by
    rw [hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        simp [P_w0_C, P_w0, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three])
  exact ⟨⟨hmT, hmP, hmDet, hmIm, hmRe⟩, ⟨hu1, hu2, htak, hPU⟩⟩

private lemma w0CP_1step_skew_nogo (c1 : ℝ) (v : Fin 3 → ℂ)
    (hsym : v 1 = star (v 0)) (hreal2 : (v 2).im = 0)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℤ)
    (hs_unit : ∀ i : Fin 3, s i = 1 ∨ s i = -1)
    (hPU : P_w0_C * U = U.map (starRingEnd ℂ) *
      Matrix.diagonal (fun i => ((s i : ℤ) : ℂ)))
    (M : Fin 3 → ℝ) (i : Fin 3) :
    let Y1 := yukawaNuC c1 0 v
    Y1ᵀ = -Y1 ∧
    P_w0_C * Y1ᵀ * P_w0_C = Y1.map (starRingEnd ℂ) ∧
    Y1.det = 0 ∧
    crvEpsilon (Y1 * U) M i = 0 := by
  intro Y1
  have hskew : Y1ᵀ = -Y1 := by
    have hY1_sym : ∀ k : Fin 3, (Y1_nuBasis k)ᵀ = -Y1_nuBasis k := by
      intro k
      rw [Y1_nuBasis_chk.1 k, Matrix.transpose_neg]
      rcases Y1_nuBasis_chk.2.1 with ⟨h0, h1, h2⟩
      fin_cases k
      · dsimp; rw [h0]; ext a b; fin_cases a <;> fin_cases b <;> decide
      · dsimp; rw [h1]; ext a b; fin_cases a <;> fin_cases b <;> decide
      · dsimp; rw [h2]; ext a b; fin_cases a <;> fin_cases b <;> decide
    unfold Y1 yukawaNuC
    simp only [Matrix.transpose_sum, Matrix.transpose_smul,
      Complex.ofReal_zero, zero_smul, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← intCast_matrix_trans_gen (R := ℂ), hY1_sym k, intCast_matrix_neg_gen (R := ℂ)]
    simp [smul_neg]
  rcases yukawaNuC_w0CP c1 0 v hsym hreal2 with ⟨hPY1, _⟩
  have hdet0 : Y1.det = 0 := by
    have hneg : Y1.det = -Y1.det := by
      calc Y1.det = Y1ᵀ.det := Matrix.det_transpose Y1 |>.symm
        _ = (-Y1).det := by rw [hskew]
        _ = -Y1.det := by rw [Matrix.det_neg, Fintype.card_fin]; ring
    have h2 : (2 : ℂ) * Y1.det = 0 := by
      calc (2 : ℂ) * Y1.det = Y1.det + Y1.det := by ring
        _ = Y1.det + (-Y1.det) := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hP_Y1 : P_w0_C * Y1 * P_w0_C = -(Y1.map (starRingEnd ℂ)) := by
    calc P_w0_C * Y1 * P_w0_C = -(P_w0_C * (-Y1) * P_w0_C) := by simp
      _ = -(P_w0_C * Y1ᵀ * P_w0_C) := by rw [← hskew]
      _ = -(Y1.map (starRingEnd ℂ)) := by rw [hPY1]
  have hY1_conj : Y1ᴴ = -(Y1.map (starRingEnd ℂ)) := by
    ext a b
    have hba : Y1 b a = -Y1 a b := by
      have hT := congrFun (congrFun hskew a) b
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using hT
    simp [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.map_apply, hba]
  have hP_Y1dag : P_w0_C * Y1ᴴ * P_w0_C = Y1 := by
    calc P_w0_C * Y1ᴴ * P_w0_C
        = P_w0_C * (-(Y1.map (starRingEnd ℂ))) * P_w0_C := by rw [hY1_conj]
      _ = -((P_w0_C * Y1 * P_w0_C).map (starRingEnd ℂ)) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.map_mul, Matrix.map_mul,
            P_w0_C_props.2.2.2]
      _ = -((-(Y1.map (starRingEnd ℂ))).map (starRingEnd ℂ)) := by rw [hP_Y1]
      _ = Y1 := by
          ext a b; simp
  have hY1dag_map : (Y1ᴴ).map (starRingEnd ℂ) = Y1ᵀ := by
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hP_H0 : P_w0_C * (Y1ᴴ * Y1) * P_w0_C = (Y1ᴴ * Y1).map (starRingEnd ℂ) := by
    calc P_w0_C * (Y1ᴴ * Y1) * P_w0_C
        = (P_w0_C * Y1ᴴ * P_w0_C) * (P_w0_C * Y1 * P_w0_C) := by
            calc P_w0_C * (Y1ᴴ * Y1) * P_w0_C
                = P_w0_C * Y1ᴴ * 1 * Y1 * P_w0_C := by simp [Matrix.mul_assoc]
              _ = P_w0_C * Y1ᴴ * (P_w0_C * P_w0_C) * Y1 * P_w0_C := by rw [P_w0_C_props.1]
              _ = (P_w0_C * Y1ᴴ * P_w0_C) * (P_w0_C * Y1 * P_w0_C) := by simp only [Matrix.mul_assoc]
      _ = Y1 * (-(Y1.map (starRingEnd ℂ))) := by rw [hP_Y1dag, hP_Y1]
      _ = (-Y1) * (Y1.map (starRingEnd ℂ)) := by simp
      _ = (Y1ᴴ).map (starRingEnd ℂ) * (Y1.map (starRingEnd ℂ)) := by
            rw [hY1dag_map, hskew]
      _ = (Y1ᴴ * Y1).map (starRingEnd ℂ) := by rw [Matrix.map_mul]
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun k => ((s k : ℤ) : ℂ)
  have hD_self : Dᴴ = D := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [D]
    · simp [D, hab, Ne.symm hab]
  have hD_sq : D * D = 1 := by
    ext a b
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rcases hs_unit a with hs1 | hs1 <;> simp [hs1]
    · simp [hab]
  have hUdagP : Uᴴ * P_w0_C = D * (Uᴴ).map (starRingEnd ℂ) := by
    have hconj := congrArg Matrix.conjTranspose hPU
    rw [Matrix.conjTranspose_mul, P_w0_C_props.2.2.1, Matrix.conjTranspose_mul, hD_self] at hconj
    have hconj' : D * (U.map (starRingEnd ℂ))ᴴ = Uᴴ * P_w0_C := hconj.symm
    have hmap : (U.map (starRingEnd ℂ))ᴴ = (Uᴴ).map (starRingEnd ℂ) := by
      ext a b; simp [Matrix.conjTranspose_apply]
    exact hconj'.symm.trans (congrArg (D * ·) hmap)
  let H := (Y1 * U)ᴴ * (Y1 * U)
  have hH_conj : H.map (starRingEnd ℂ) = D * H * D := by
    have hH_eq : H = Uᴴ * (Y1ᴴ * Y1) * U := by
      simp only [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hPU_star : P_w0_C * U.map (starRingEnd ℂ) = U * D := by
      calc P_w0_C * U.map (starRingEnd ℂ)
          = P_w0_C * ((U.map (starRingEnd ℂ) * D) * D) := by
              rw [Matrix.mul_assoc, hD_sq, Matrix.mul_one]
        _ = P_w0_C * ((P_w0_C * U) * D) := by rw [← hPU]
        _ = (P_w0_C * P_w0_C) * (U * D) := by simp only [Matrix.mul_assoc]
        _ = U * D := by rw [P_w0_C_props.1, Matrix.one_mul]
    have hD_Udag : D * (Uᴴ).map (starRingEnd ℂ) * P_w0_C = Uᴴ := by
      calc D * (Uᴴ).map (starRingEnd ℂ) * P_w0_C
          = (Uᴴ * P_w0_C) * P_w0_C := by rw [← hUdagP]
        _ = Uᴴ * (P_w0_C * P_w0_C) := by simp only [Matrix.mul_assoc]
        _ = Uᴴ := by rw [P_w0_C_props.1, Matrix.mul_one]
    have hPU_map : P_w0_C * U.map (starRingEnd ℂ) = U * D := hPU_star
    calc H.map (starRingEnd ℂ)
        = (Uᴴ).map (starRingEnd ℂ) * (Y1ᴴ * Y1).map (starRingEnd ℂ) * U.map (starRingEnd ℂ) := by
            rw [hH_eq, Matrix.map_mul, Matrix.map_mul]
      _ = (D * D) * (Uᴴ).map (starRingEnd ℂ) * (P_w0_C * (Y1ᴴ * Y1) * P_w0_C) *
            U.map (starRingEnd ℂ) := by
            rw [hD_sq, Matrix.one_mul, hP_H0]
      _ = D * (D * (Uᴴ).map (starRingEnd ℂ) * P_w0_C) * (Y1ᴴ * Y1) *
            (P_w0_C * U.map (starRingEnd ℂ)) := by
            simp only [Matrix.mul_assoc]
      _ = D * Uᴴ * (Y1ᴴ * Y1) * (U * D) := by
            rw [hD_Udag, hPU_map]
      _ = D * H * D := by
            rw [hH_eq]; simp only [Matrix.mul_assoc]
  have him_sq_zero : ∀ a b : Fin 3, ((H a b) ^ 2).im = 0 := by
    intro a b
    have hEntry := congrFun (congrFun hH_conj a) b
    simp only [Matrix.map_apply, Matrix.mul_apply, D, Matrix.diagonal_apply, Fin.sum_univ_three] at hEntry
    have hstar : starRingEnd ℂ (H a b) = ((s a : ℤ) : ℂ) * H a b * ((s b : ℤ) : ℂ) := by
      rw [hEntry]
      fin_cases a <;> fin_cases b <;> simp
    rcases hs_unit a with ha1 | ha1 <;> rcases hs_unit b with hb1 | hb1
    · have hconj : starRingEnd ℂ (H a b) = H a b := by rw [hstar, ha1, hb1]; simp
      have him := Complex.conj_eq_iff_im.mp hconj
      simp [pow_two, Complex.mul_im, him]
    · have hconj : starRingEnd ℂ (H a b) = -H a b := by rw [hstar, ha1, hb1]; simp
      have hre : (H a b).re = 0 := by
        have := congrArg Complex.re hconj
        simp at this; linarith
      simp [pow_two, Complex.mul_im, hre]
    · have hconj : starRingEnd ℂ (H a b) = -H a b := by rw [hstar, ha1, hb1]; simp
      have hre : (H a b).re = 0 := by
        have := congrArg Complex.re hconj
        simp at this; linarith
      simp [pow_two, Complex.mul_im, hre]
    · have hconj : starRingEnd ℂ (H a b) = H a b := by rw [hstar, ha1, hb1]; simp
      have him := Complex.conj_eq_iff_im.mp hconj
      simp [pow_two, Complex.mul_im, him]
  have heps0 : crvEpsilon (Y1 * U) M i = 0 := by
    unfold crvEpsilon
    have hsum0 : (∑ j : Fin 3, if j = i then (0 : ℝ) else
        (((H i j) ^ 2).im) * crvLoopF ((M j / M i) ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · rfl
      · simp [him_sq_zero i j]
    change (1 / (8 * Real.pi * (H i i).re)) *
      (∑ j : Fin 3, if j = i then 0 else ((H i j) ^ 2).im * crvLoopF ((M j / M i) ^ 2)) = 0
    rw [hsum0, mul_zero]
  exact ⟨hskew, hPY1, hdet0, heps0⟩

private def mkCMatL (A B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ⟨A i j, B i j⟩

private lemma mkCMatL_conjTranspose (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (mkCMatL A B)ᴴ = mkCMatL Aᵀ (-Bᵀ) := by
  ext i j
  apply Complex.ext <;> simp [mkCMatL, Matrix.conjTranspose_apply, Complex.conj_re, Complex.conj_im]

private lemma mkCMatL_mul (A B C D : Matrix (Fin 3) (Fin 3) ℝ) :
    mkCMatL A B * mkCMatL C D = mkCMatL (A * C - B * D) (A * D + B * C) := by
  ext i j
  apply Complex.ext
  · simp [mkCMatL, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [mkCMatL, Matrix.mul_apply, Fin.sum_univ_three]; ring

private def Yu2_unit_re (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2 * c + 2, 3 * c + 1, -2 * c + 2;
     -c + 1,     4 * c,     -3 * c - 1;
     -2 * c - 2, c - 1,     -2 * c + 2]

private def Yu2_unit_im (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2 * s, s,      0;
     -3 * s, 0,      s;
      0,    -3 * s,  2 * s]

private def U2_re : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0,  1;
     0, 2,  0;
     1, 0, -1]

private def U2_im : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 1, 0, 1;
      0, 0, 0;
     -1, 0, 1]

private lemma yukawaNuC_unit_eq (c s : ℝ) :
    let v : Fin 3 → ℂ := ![⟨c, s⟩, ⟨c, -s⟩, 1]
    (4 : ℂ) • (yukawaNuC 1 (1 / 2) v * U_R_w0CP) =
      -(mkCMatL (Yu2_unit_re c * U2_re - Yu2_unit_im s * U2_im)
                (Yu2_unit_re c * U2_im + Yu2_unit_im s * U2_re)) := by
  intro v
  rcases Y1_nuBasis_chk with ⟨_, ⟨h10, h11, h12⟩, _⟩
  rcases Y2_uBasis_vals_chk with ⟨h20, h21, h22⟩
  have h2Y : (2 : ℂ) • yukawaUpC 1 (1 / 2) v = mkCMatL (Yu2_unit_re c) (Yu2_unit_im s) := by
    unfold yukawaUpC
    rw [Fin.sum_univ_three, h10, h11, h12, h20, h21, h22]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        (simp [v, mkCMatL, Yu2_unit_re, Yu2_unit_im]; try norm_num; try ring))
  have h2U : (2 : ℂ) • U_R_w0CP = mkCMatL U2_re U2_im := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> (simp [U_R_w0CP, mkCMatL, U2_re, U2_im]; try norm_num))
  rw [yukawaNuC_eq_neg_yukawaUpC, neg_mul, smul_neg]
  congr 1
  calc (4 : ℂ) • (yukawaUpC 1 (1 / 2) v * U_R_w0CP)
      = ((2 : ℂ) • yukawaUpC 1 (1 / 2) v) * ((2 : ℂ) • U_R_w0CP) := by
          rw [smul_mul_smul_comm]; norm_num
    _ = mkCMatL (Yu2_unit_re c) (Yu2_unit_im s) * mkCMatL U2_re U2_im := by
          rw [h2Y, h2U]
    _ = _ := mkCMatL_mul _ _ _ _

private lemma H16_unit_formulas (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let v : Fin 3 → ℂ := ![⟨c, s⟩, ⟨c, -s⟩, 1]
    let H := (yukawaNuC 1 (1 / 2) v * U_R_w0CP)ᴴ * (yukawaNuC 1 (1 / 2) v * U_R_w0CP)
    16 * (H 0 0).re = (72 - 24 * c + 16 * c ^ 2) + s * (-8 - 72 * c) ∧
    256 * ((H 0 1) ^ 2).im =
      (1024 + 2816 * c + 4352 * c ^ 2 - 3072 * c ^ 3 - 3072 * c ^ 4) +
        s * (-1024 - 1792 * c - 768 * c ^ 2 - 4608 * c ^ 3) ∧
    256 * ((H 0 2) ^ 2).im = -256 * (1 - c) ^ 2 * (1 + 2 * c) * (2 + 7 * c) ∧
    256 * ((H 1 2) ^ 2).im =
      (-1024 - 2816 * c - 4352 * c ^ 2 + 3072 * c ^ 3 + 3072 * c ^ 4) +
        s * (-1024 - 1792 * c - 768 * c ^ 2 - 4608 * c ^ 3) := by
  intro v H
  let h := yukawaNuC 1 (1 / 2) v * U_R_w0CP
  let R := Yu2_unit_re c * U2_re - Yu2_unit_im s * U2_im
  let I := Yu2_unit_re c * U2_im + Yu2_unit_im s * U2_re
  have hh4 : (4 : ℂ) • h = -(mkCMatL R I) := yukawaNuC_unit_eq c s
  have h16H : (16 : ℂ) • H = mkCMatL (Rᵀ * R + Iᵀ * I) (Rᵀ * I - Iᵀ * R) := by
    calc (16 : ℂ) • H
        = ((4 : ℂ) • h)ᴴ * ((4 : ℂ) • h) := by
            simp only [H, h, Matrix.conjTranspose_smul, Complex.star_def, smul_mul_smul_comm]
            congr 1; simp only [map_ofNat]; norm_num
      _ = (-(mkCMatL R I))ᴴ * (-(mkCMatL R I)) := by rw [hh4]
      _ = (mkCMatL R I)ᴴ * mkCMatL R I := by simp
      _ = mkCMatL Rᵀ (-Iᵀ) * mkCMatL R I := by rw [mkCMatL_conjTranspose]
      _ = mkCMatL (Rᵀ * R - (-Iᵀ) * I) (Rᵀ * I + (-Iᵀ) * R) := mkCMatL_mul _ _ _ _
      _ = mkCMatL (Rᵀ * R + Iᵀ * I) (Rᵀ * I - Iᵀ * R) := by simp [sub_eq_add_neg]
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hre00 : (Rᵀ * R + Iᵀ * I) 0 0 =
      (72 - 24 * c + 16 * c ^ 2) + s * (-8 - 72 * c) := by
    simp only [R, I, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_three, Yu2_unit_re, Yu2_unit_im, U2_re, U2_im]
    norm_num; ring_nf; try rw [hs2]; ring
  have hre01 : (Rᵀ * R + Iᵀ * I) 0 1 = -8 + 24 * c - 48 * c ^ 2 + 24 * s + 48 * c * s := by
    simp only [R, I, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_three, Yu2_unit_re, Yu2_unit_im, U2_re, U2_im]
    norm_num; ring_nf; try rw [hs2]; ring
  have him01 : (Rᵀ * I - Iᵀ * R) 0 1 = -16 - 8 * c - 8 * c ^ 2 + 16 * s + 40 * c * s := by
    simp only [R, I, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_three, Yu2_unit_re, Yu2_unit_im, U2_re, U2_im]
    norm_num; ring_nf; try rw [hs2]; ring
  have hre02 : (Rᵀ * R + Iᵀ * I) 0 2 = 16 * (1 - c) * (1 + 2 * c) := by
    simp only [R, I, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_three, Yu2_unit_re, Yu2_unit_im, U2_re, U2_im]
    norm_num; ring_nf; try rw [hs2]; ring
  have him02 : (Rᵀ * I - Iᵀ * R) 0 2 = -8 * (1 - c) * (2 + 7 * c) := by
    simp only [R, I, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_three, Yu2_unit_re, Yu2_unit_im, U2_re, U2_im]
    norm_num; ring_nf; try rw [hs2]; ring
  have hre12 : (Rᵀ * R + Iᵀ * I) 1 2 = 16 + 8 * c + 8 * c ^ 2 + 16 * s + 40 * c * s := by
    simp only [R, I, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_three, Yu2_unit_re, Yu2_unit_im, U2_re, U2_im]
    norm_num; ring_nf; try rw [hs2]; ring
  have him12 : (Rᵀ * I - Iᵀ * R) 1 2 = -8 + 24 * c - 48 * c ^ 2 - 24 * s - 48 * c * s := by
    simp only [R, I, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_three, Yu2_unit_re, Yu2_unit_im, U2_re, U2_im]
    norm_num; ring_nf; try rw [hs2]; ring
  have hentry : ∀ a b : Fin 3,
      (16 : ℝ) * (H a b).re = (Rᵀ * R + Iᵀ * I) a b ∧
      (16 : ℝ) * (H a b).im = (Rᵀ * I - Iᵀ * R) a b := by
    intro a b
    have hE := congrFun (congrFun h16H a) b
    simp only [Matrix.smul_apply, smul_eq_mul, mkCMatL, Matrix.of_apply] at hE
    constructor
    · simpa [Complex.mul_re] using congrArg Complex.re hE
    · simpa [Complex.mul_im] using congrArg Complex.im hE
  have hsq_im : ∀ a b : Fin 3,
      256 * ((H a b) ^ 2).im = 2 * ((Rᵀ * R + Iᵀ * I) a b) * ((Rᵀ * I - Iᵀ * R) a b) := by
    intro a b
    rcases hentry a b with ⟨hr, hi⟩
    have him : ((H a b) ^ 2).im = 2 * (H a b).re * (H a b).im := by
      simp [pow_two, Complex.mul_im]; ring
    rw [him]
    calc 256 * (2 * (H a b).re * (H a b).im)
        = 2 * (16 * (H a b).re) * (16 * (H a b).im) := by ring
      _ = 2 * (Rᵀ * R + Iᵀ * I) a b * (Rᵀ * I - Iᵀ * R) a b := by rw [hr, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hentry 0 0).1, hre00]
  · rw [hsq_im 0 1, hre01, him01]
    ring_nf
    try rw [hs2]
    ring
  · rw [hsq_im 0 2, hre02, him02]
    ring
  · rw [hsq_im 1 2, hre12, him12]
    ring_nf
    try rw [hs2]
    ring

private lemma z5_trig_algebra_L :
    let c5 := Real.cos (2 * Real.pi / 5)
    let s5 := Real.sin (2 * Real.pi / 5)
    z5Root = (c5 : ℂ) + (s5 : ℂ) * Complex.I ∧
    c5 ^ 2 + s5 ^ 2 = 1 ∧
    4 * c5 ^ 2 + 2 * c5 - 1 = 0 ∧
    3 / 10 < c5 ∧ c5 < 31 / 100 ∧
    95 / 100 < s5 ∧ s5 < 96 / 100 := by
  intro c5 s5
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz : z5Root = (c5 : ℂ) + (s5 : ℂ) * Complex.I := by
    unfold z5Root; rw [Complex.exp_ofReal_mul_I]
  have hcs : c5 ^ 2 + s5 ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
  have hpi_lt : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d2]
  have hs5_pos : 0 < s5 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc5_pos : 0 < c5 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hz5_ne1 : z5Root ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    rw [hz] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.one_re] at hre
    have hlt1 : c5 < 1 := by nlinarith
    linarith
  have hz5_pow5 : z5Root ^ 5 = 1 := by
    unfold z5Root
    rw [← Complex.exp_nat_mul]
    have hexp : ((5 : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
        ((1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  have hz5_poly : z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1 = 0 := by
    have hfac : (z5Root - 1) * (z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1) =
        z5Root ^ 5 - 1 := by ring
    rw [hz5_pow5, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz5_ne1)
  let w : ℂ := (c5 : ℂ) - (s5 : ℂ) * Complex.I
  have hz_inv : z5Root * w = 1 := by
    rw [hz]
    apply Complex.ext
    · simp only [w, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im,
        Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re]
      linear_combination hcs
    · simp only [w, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.mul_re,
        Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im]
      ring
  have hmul_w2 := congrArg (· * w ^ 2) hz5_poly
  simp only [zero_mul] at hmul_w2
  have hw_eq : (z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1) * w ^ 2 =
      ((4 * c5 ^ 2 + 2 * c5 - 1 : ℝ) : ℂ) := by
    calc (z5Root ^ 4 + z5Root ^ 3 + z5Root ^ 2 + z5Root + 1) * w ^ 2
        = z5Root ^ 2 * (z5Root * w) ^ 2 + z5Root * (z5Root * w) ^ 2 + (z5Root * w) ^ 2 +
            (z5Root * w) * w + w ^ 2 := by ring
      _ = z5Root ^ 2 + z5Root + 1 + w + w ^ 2 := by rw [hz_inv]; ring
      _ = ((4 * c5 ^ 2 + 2 * c5 - 1 : ℝ) : ℂ) := by
          rw [hz, pow_two, pow_two]
          apply Complex.ext
          · simp only [w, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
              Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.one_re]
            linear_combination -2 * hcs
          · simp only [w, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
              Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.one_im]
            ring
  rw [hw_eq] at hmul_w2
  have hquad : 4 * c5 ^ 2 + 2 * c5 - 1 = 0 := Complex.ofReal_eq_zero.mp hmul_w2
  have hc_lo : 3 / 10 < c5 := by nlinarith
  have hc_hi : c5 < 31 / 100 := by nlinarith
  have hs_lo : 95 / 100 < s5 := by nlinarith
  have hs_hi : s5 < 96 / 100 := by nlinarith
  exact ⟨hz, hcs, hquad, hc_lo, hc_hi, hs_lo, hs_hi⟩

private lemma z30_trig_bounds_L :
    let c30 := Real.cos (2 * Real.pi / 30)
    let s30 := Real.sin (2 * Real.pi / 30)
    z30Root = (c30 : ℂ) + (s30 : ℂ) * Complex.I ∧
    c30 ^ 2 + s30 ^ 2 = 1 ∧
    97 / 100 < c30 ∧ c30 < 1 ∧ 0 < s30 ∧ s30 < 21 / 100 := by
  intro c30 s30
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hz : z30Root = (c30 : ℂ) + (s30 : ℂ) * Complex.I := by
    unfold z30Root; rw [Complex.exp_ofReal_mul_I]
  have hcs : c30 ^ 2 + s30 ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi / 30)
  have hs30_pos : 0 < s30 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs30_hi : s30 < 21 / 100 := by
    have hlt := Real.sin_lt (show (0 : ℝ) < 2 * Real.pi / 30 by linarith)
    linarith
  have hsin_half : Real.sin (Real.pi / 30) < 21 / 200 := by
    have hlt := Real.sin_lt (show (0 : ℝ) < Real.pi / 30 by linarith)
    linarith
  have hsin_half_nn : 0 ≤ Real.sin (Real.pi / 30) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  have hcos_dbl : c30 = 1 - 2 * Real.sin (Real.pi / 30) ^ 2 := by
    have h2 : c30 = Real.cos (2 * (Real.pi / 30)) := by dsimp only [c30]; congr 1; ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 30)]
  have hc30_gt : 97 / 100 < c30 := by nlinarith
  have hc30_lt1 : c30 < 1 := by
    have hc_le : c30 ≤ 1 := Real.cos_le_one _
    nlinarith
  exact ⟨hz, hcs, hc30_gt, hc30_lt1, hs30_pos, hs30_hi⟩

private lemma gauss_H_exact :
    let Ynu := yukawaNuC 1 (1 / 2) v_d_gauss
    let h := Ynu * U_R_w0CP
    let H := hᴴ * h
    H 0 0 = 16 ∧ H 1 1 = 24 ∧ H 2 2 = 40 ∧
    ((H 0 1) ^ 2).im = 64 ∧ ((H 0 2) ^ 2).im = -120 ∧ ((H 1 2) ^ 2).im = -560 ∧
    crvEpsilon h M_R_w0CP_spec 0 < 0 := by
  intro Ynu h H
  rcases Y1_nuBasis_chk with ⟨_, ⟨h10, h11, h12⟩, _⟩
  rcases Y2_uBasis_vals_chk with ⟨h20, h21, h22⟩
  have hYu : yukawaUpC 1 (1 / 2) v_d_gauss =
      !![ 2 - 2 * Complex.I,  3 + Complex.I,      2;
          1 - 3 * Complex.I,  2,                 -3 + Complex.I;
         -4,                 -1 - 3 * Complex.I,  2 + 2 * Complex.I] := by
    unfold yukawaUpC v_d_gauss
    rw [Fin.sum_univ_three, h10, h11, h12, h20, h21, h22]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> (simp; try norm_num))
  have hp : (1 + Complex.I) / 2 = ⟨1 / 2, 1 / 2⟩ :=
    (div_eq_iff (by norm_num)).mpr (by apply Complex.ext <;> simp)
  have hm : (1 - Complex.I) / 2 = ⟨1 / 2, -(1 / 2)⟩ :=
    (div_eq_iff (by norm_num)).mpr (by apply Complex.ext <;> simp)
  have hU_eq : U_R_w0CP =
      !![⟨1 / 2, 1 / 2⟩,    0,  ⟨1 / 2, 1 / 2⟩;
         0,                 1,  0;
         ⟨1 / 2, -(1 / 2)⟩, 0, -⟨1 / 2, -(1 / 2)⟩] := by
    unfold U_R_w0CP; rw [neg_div, hp, hm]
  have hh_eq : h =
      !![-3 + Complex.I,     -3 - Complex.I,     -1 - Complex.I;
         -1 - Complex.I,     -2,                 -3 + 3 * Complex.I;
          2 * Complex.I,      1 + 3 * Complex.I,  4 + 2 * Complex.I] := by
    have hy : Ynu = -yukawaUpC 1 (1 / 2) v_d_gauss := yukawaNuC_eq_neg_yukawaUpC _ _ _
    dsimp only [h]
    rw [hy, hYu, hU_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> (simp [Matrix.mul_apply, Fin.sum_univ_three]; try norm_num))
  have hh00 : H 0 0 = 16 := by
    dsimp only [H]; rw [hh_eq]; apply Complex.ext <;>
      (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num)
  have hh11 : H 1 1 = 24 := by
    dsimp only [H]; rw [hh_eq]; apply Complex.ext <;>
      (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num)
  have hh22 : H 2 2 = 40 := by
    dsimp only [H]; rw [hh_eq]; apply Complex.ext <;>
      (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num)
  have hh01 : H 0 1 = 16 + 2 * Complex.I := by
    dsimp only [H]; rw [hh_eq]; apply Complex.ext <;>
      (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num)
  have hh02 : H 0 2 = 6 - 10 * Complex.I := by
    dsimp only [H]; rw [hh_eq]; apply Complex.ext <;>
      (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num)
  have hh12 : H 1 2 = 20 - 14 * Complex.I := by
    dsimp only [H]; rw [hh_eq]; apply Complex.ext <;>
      (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]; try norm_num)
  have him01 : ((H 0 1) ^ 2).im = 64 := by rw [hh01]; simp [pow_two]; norm_num
  have him02 : ((H 0 2) ^ 2).im = -120 := by rw [hh02]; simp [pow_two]; norm_num
  have him12 : ((H 1 2) ^ 2).im = -560 := by rw [hh12]; simp [pow_two]; norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf4 := crvLoopF_at_4_and_16.1
  have hf16 := crvLoopF_at_4_and_16.2
  have heps : crvEpsilon h M_R_w0CP_spec 0 < 0 := by
    unfold crvEpsilon
    dsimp only
    rw [Fin.sum_univ_three]
    change (1 / (8 * Real.pi * (H 0 0).re)) *
      (0 + (((H 0 1) ^ 2).im * crvLoopF ((M_R_w0CP_spec 1 / M_R_w0CP_spec 0) ^ 2)) +
        (((H 0 2) ^ 2).im * crvLoopF ((M_R_w0CP_spec 2 / M_R_w0CP_spec 0) ^ 2))) < 0
    have hm1 : (M_R_w0CP_spec 1 / M_R_w0CP_spec 0) ^ 2 = 4 := by norm_num [M_R_w0CP_spec]
    have hm2 : (M_R_w0CP_spec 2 / M_R_w0CP_spec 0) ^ 2 = 16 := by norm_num [M_R_w0CP_spec]
    have hh00re : (H 0 0).re = 16 := by rw [hh00]; simp
    rw [hm1, hm2, him01, him02, hh00re]
    have hnum_neg : 0 + 64 * crvLoopF 4 + -120 * crvLoopF 16 < 0 := by
      linarith only [hf4.2, hf16.1]
    exact mul_neg_of_pos_of_neg (by positivity) hnum_neg
  exact ⟨hh00, hh11, hh22, him01, him02, him12, heps⟩

private lemma z5_H_bounds :
    let Ynu := yukawaNuC 1 (1 / 2) v_d_z5
    let h := Ynu * U_R_w0CP
    let H := hᴴ * h
    0 < (H 0 0).re ∧ 0 < ((H 0 1) ^ 2).im ∧ ((H 0 2) ^ 2).im < 0 ∧ ((H 1 2) ^ 2).im < 0 ∧
    (M_R_w0CP_spec 0 / M_R_w0CP_spec 1) * ((H 0 1) ^ 2).im +
      (M_R_w0CP_spec 0 / M_R_w0CP_spec 2) * ((H 0 2) ^ 2).im > 0 ∧
    crvEpsilon h M_R_w0CP_spec 0 < 0 := by
  intro Ynu h H
  rcases z5_trig_algebra_L with ⟨hz5, hcs, hquad, hc_lo, hc_hi, hs_lo, hs_hi⟩
  set c5 := Real.cos (2 * Real.pi / 5)
  set s5 := Real.sin (2 * Real.pi / 5)
  have hv5 : v_d_z5 = ![⟨c5, s5⟩, ⟨c5, -s5⟩, 1] := by
    unfold v_d_z5
    have hstar : star z5Root = ⟨c5, -s5⟩ := by
      rw [hz5]; apply Complex.ext <;> simp
    have hzs : z5Root = ⟨c5, s5⟩ := by
      rw [hz5]; apply Complex.ext <;> simp
    rw [hstar, hzs]
  have hF := H16_unit_formulas c5 s5 hcs
  dsimp only at hF
  rw [← hv5] at hF
  rcases hF with ⟨h00, h01, h02, h12⟩
  have hc2 : c5 ^ 2 = (1 - 2 * c5) / 4 := by linarith only [hquad]
  have hc3 : c5 ^ 3 = (4 * c5 - 1) / 8 := by
    calc c5 ^ 3 = c5 * c5 ^ 2 := by ring
      _ = c5 * ((1 - 2 * c5) / 4) := by rw [hc2]
      _ = (c5 - 2 * c5 ^ 2) / 4 := by ring
      _ = (c5 - 2 * ((1 - 2 * c5) / 4)) / 4 := by rw [hc2]
      _ = (4 * c5 - 1) / 8 := by ring
  have hc4 : c5 ^ 4 = (1 - 3 * c5) / 8 := by
    calc c5 ^ 4 = c5 * c5 ^ 3 := by ring
      _ = c5 * ((4 * c5 - 1) / 8) := by rw [hc3]
      _ = (4 * c5 ^ 2 - c5) / 8 := by ring
      _ = (4 * ((1 - 2 * c5) / 4) - c5) / 8 := by rw [hc2]
      _ = (1 - 3 * c5) / 8 := by ring
  have h00_lin : 16 * (H 0 0).re = (76 - 32 * c5) + s5 * (-8 - 72 * c5) := by
    rw [h00, hc2]; ring
  have h01_lin : 256 * ((H 0 1) ^ 2).im = (2112 + 256 * c5) + s5 * (-640 - 3712 * c5) := by
    rw [h01, hc2, hc3, hc4]; ring
  have h02_lin : 256 * ((H 0 2) ^ 2).im = -1120 + 960 * c5 := by
    rw [h02]; ring_nf; rw [hc2, hc3, hc4]; ring
  have h12_lin : 256 * ((H 1 2) ^ 2).im = (-2112 - 256 * c5) + s5 * (-640 - 3712 * c5) := by
    rw [h12, hc2, hc3, hc4]; ring
  have hh00_pos : 0 < (H 0 0).re := by
    have hm := mul_pos (show 0 < 32 + 72 * s5 by linarith only [hs_lo])
      (show 0 < 31 / 100 - c5 by linarith only [hc_hi])
    have hexp : (76 - 32 * c5) + s5 * (-8 - 72 * c5) =
        (32 + 72 * s5) * (31 / 100 - c5) + (3032 / 100) * (96 / 100 - s5) +
        369728 / 10000 := by ring
    linarith only [h00_lin, hm, hexp, hs_hi]
  have him01_gt : 472 < 256 * ((H 0 1) ^ 2).im := by
    have hm := mul_pos (show 0 < 3712 * s5 - 256 by linarith only [hs_lo])
      (show 0 < 31 / 100 - c5 by linarith only [hc_hi])
    have hexp : (2112 + 256 * c5) + s5 * (-640 - 3712 * c5) =
        (3712 * s5 - 256) * (31 / 100 - c5) + (179072 / 100) * (96 / 100 - s5) +
        4722688 / 10000 := by ring
    linarith only [h01_lin, hm, hexp, hs_hi]
  have him01_pos : 0 < ((H 0 1) ^ 2).im := by linarith only [him01_gt]
  have him02_lo : -832 < 256 * ((H 0 2) ^ 2).im := by linarith only [h02_lin, hc_lo]
  have him02_hi : 256 * ((H 0 2) ^ 2).im < -822 := by linarith only [h02_lin, hc_hi]
  have him02_neg : ((H 0 2) ^ 2).im < 0 := by linarith only [him02_hi]
  have him12_neg : ((H 1 2) ^ 2).im < 0 := by
    have hm := mul_pos (show 0 < s5 by linarith only [hs_lo])
      (show 0 < 640 + 3712 * c5 by linarith only [hc_lo])
    have hexp : (-2112 - 256 * c5) + s5 * (-640 - 3712 * c5) =
        -(2112 + 256 * c5) - s5 * (640 + 3712 * c5) := by ring
    linarith only [h12_lin, hm, hexp, hc_lo]
  have hdi_pos : 0 < (M_R_w0CP_spec 0 / M_R_w0CP_spec 1) * ((H 0 1) ^ 2).im +
      (M_R_w0CP_spec 0 / M_R_w0CP_spec 2) * ((H 0 2) ^ 2).im := by
    have hm01 : M_R_w0CP_spec 0 / M_R_w0CP_spec 1 = 1 / 2 := by norm_num [M_R_w0CP_spec]
    have hm02 : M_R_w0CP_spec 0 / M_R_w0CP_spec 2 = 1 / 4 := by norm_num [M_R_w0CP_spec]
    rw [hm01, hm02]
    linarith only [him01_gt, him02_lo]
  have hf4 := crvLoopF_at_4_and_16.1
  have hf16 := crvLoopF_at_4_and_16.2
  have heps : crvEpsilon h M_R_w0CP_spec 0 < 0 := by
    unfold crvEpsilon
    dsimp only
    rw [Fin.sum_univ_three]
    change (1 / (8 * Real.pi * (H 0 0).re)) *
      (0 + (((H 0 1) ^ 2).im * crvLoopF ((M_R_w0CP_spec 1 / M_R_w0CP_spec 0) ^ 2)) +
        (((H 0 2) ^ 2).im * crvLoopF ((M_R_w0CP_spec 2 / M_R_w0CP_spec 0) ^ 2))) < 0
    have hm1 : (M_R_w0CP_spec 1 / M_R_w0CP_spec 0) ^ 2 = 4 := by norm_num [M_R_w0CP_spec]
    have hm2 : (M_R_w0CP_spec 2 / M_R_w0CP_spec 0) ^ 2 = 16 := by norm_num [M_R_w0CP_spec]
    rw [hm1, hm2]
    have hprod1 : 256 * (((H 0 1) ^ 2).im * crvLoopF 4) ≤ 472 * (-459 / 512) := by
      have h1 : 0 ≤ (256 * ((H 0 1) ^ 2).im - 472) * (-crvLoopF 4) :=
        mul_nonneg (by linarith only [him01_gt]) (by linarith only [hf4.2])
      have hexp : (256 * ((H 0 1) ^ 2).im - 472) * (-crvLoopF 4) =
          472 * crvLoopF 4 - 256 * (((H 0 1) ^ 2).im * crvLoopF 4) := by ring
      linarith only [h1, hexp, hf4.2]
    have hprod2 : 256 * (((H 0 2) ^ 2).im * crvLoopF 16) ≤ (-832) * (-5981 / 15360) := by
      have h1 : 0 ≤ (832 + 256 * ((H 0 2) ^ 2).im) * (-crvLoopF 16) :=
        mul_nonneg (by linarith only [him02_lo]) (by linarith only [hf16.2])
      have hexp : (832 + 256 * ((H 0 2) ^ 2).im) * (-crvLoopF 16) =
          (-832) * crvLoopF 16 - 256 * (((H 0 2) ^ 2).im * crvLoopF 16) := by ring
      linarith only [h1, hexp, hf16.1]
    have hnum_neg : 0 + ((H 0 1) ^ 2).im * crvLoopF 4 + ((H 0 2) ^ 2).im * crvLoopF 16 < 0 := by
      linarith only [hprod1, hprod2]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact mul_neg_of_pos_of_neg (by positivity) hnum_neg
  exact ⟨hh00_pos, him01_pos, him02_neg, him12_neg, hdi_pos, heps⟩

private lemma z30_H_bounds :
    let Ynu := yukawaNuC 1 (1 / 2) v_d_z30
    let h := Ynu * U_R_w0CP
    let H := hᴴ * h
    0 < (H 0 0).re ∧ 0 < ((H 0 1) ^ 2).im ∧ ((H 0 2) ^ 2).im < 0 ∧ ((H 1 2) ^ 2).im < 0 ∧
    (M_R_w0CP_spec 0 / M_R_w0CP_spec 1) * ((H 0 1) ^ 2).im +
      (M_R_w0CP_spec 0 / M_R_w0CP_spec 2) * ((H 0 2) ^ 2).im > 0 ∧
    crvEpsilon h M_R_w0CP_spec 0 < 0 := by
  intro Ynu h H
  rcases z30_trig_bounds_L with ⟨hz30, hcs, hc_lo, hc_lt1, hs_pos, hs_hi⟩
  set c30 := Real.cos (2 * Real.pi / 30)
  set s30 := Real.sin (2 * Real.pi / 30)
  let vpos : Fin 3 → ℂ := ![⟨c30, s30⟩, ⟨c30, -s30⟩, 1]
  have hv30 : v_d_z30 = -vpos := by
    unfold v_d_z30 vpos
    have hzs : z30Root = ⟨c30, s30⟩ := by rw [hz30]; apply Complex.ext <;> simp
    have hstar : star z30Root = ⟨c30, -s30⟩ := by rw [hz30]; apply Complex.ext <;> simp
    ext i; fin_cases i
    · simp [hzs]
    · simp [hstar]
    · simp
  have hY_neg : Ynu = -(yukawaNuC 1 (1 / 2) vpos) := by
    dsimp only [Ynu]
    rw [hv30]
    unfold yukawaNuC
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.neg_apply, neg_smul, smul_add]
    abel
  have hh_eq : h = -(yukawaNuC 1 (1 / 2) vpos * U_R_w0CP) := by
    dsimp only [h]; rw [hY_neg, neg_mul]
  have hH_eq : H = (yukawaNuC 1 (1 / 2) vpos * U_R_w0CP)ᴴ *
      (yukawaNuC 1 (1 / 2) vpos * U_R_w0CP) := by
    dsimp only [H]; rw [hh_eq, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg]
  have hF := H16_unit_formulas c30 s30 hcs
  dsimp only at hF
  rw [← hH_eq] at hF
  rcases hF with ⟨h00, h01, h02, h12⟩
  set d : ℝ := 1 - c30
  have hd_pos : 0 < d := sub_pos.mpr hc_lt1
  have hd_hi : d < 3 / 100 := by dsimp only [d]; linarith only [hc_lo]
  have hc_eq : c30 = 1 - d := by dsimp only [d]; ring
  have h01_shift : 1024 + 2816 * c30 + 4352 * c30 ^ 2 - 3072 * c30 ^ 3 - 3072 * c30 ^ 4 =
      2048 + 9984 * d - 23296 * d ^ 2 + 15360 * d ^ 3 - 3072 * d ^ 4 := by
    rw [hc_eq]; ring
  have hp1_gt : 2027 < 1024 + 2816 * c30 + 4352 * c30 ^ 2 - 3072 * c30 ^ 3 - 3072 * c30 ^ 4 := by
    rw [h01_shift]
    have hd2 : d ^ 2 < 9 / 10000 := by nlinarith only [hd_pos, hd_hi]
    have hd2_pos : 0 < d ^ 2 := by positivity
    have hd4 : d ^ 4 < 81 / 100000000 := by
      have hm := mul_pos (show 0 < 9 / 10000 - d ^ 2 by linarith only [hd2])
        (show 0 < 9 / 10000 + d ^ 2 by linarith only [hd2_pos])
      have hexp : (9 / 10000 - d ^ 2) * (9 / 10000 + d ^ 2) = 81 / 100000000 - d ^ 4 := by ring
      linarith only [hm, hexp]
    have hd3 : 0 < d ^ 3 := by positivity
    linarith only [hd_pos, hd_hi, hd2, hd3, hd4]
  have hq1_lo : -8192 ≤ -1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3 := by
    have hc2 : c30 ^ 2 ≤ 1 := by nlinarith only [hc_lo, hc_lt1]
    have hc3 : c30 ^ 3 ≤ 1 := by
      have hm := mul_nonneg (show 0 ≤ c30 by linarith only [hc_lo])
        (show 0 ≤ 1 - c30 ^ 2 by linarith only [hc2])
      have hexp : c30 * (1 - c30 ^ 2) = c30 - c30 ^ 3 := by ring
      linarith only [hm, hexp, hc_lt1]
    linarith only [hc_lt1, hc2, hc3]
  have hq1_neg : -1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3 < 0 := by
    have hc_pos : 0 < c30 := by linarith only [hc_lo]
    have hc2_pos : 0 < c30 ^ 2 := by positivity
    have hc3_pos : 0 < c30 ^ 3 := by positivity
    linarith only [hc_pos, hc2_pos, hc3_pos]
  have hh00_pos : 0 < (H 0 0).re := by
    have hsq : 0 ≤ (c30 - 3 / 4) ^ 2 := sq_nonneg _
    have hm : 0 < s30 * (1 - c30) := mul_pos hs_pos (by linarith only [hc_lt1])
    have hexp : (72 - 24 * c30 + 16 * c30 ^ 2) + s30 * (-8 - 72 * c30) =
        16 * (c30 - 3 / 4) ^ 2 + 72 * (s30 * (1 - c30)) + 80 * (21 / 100 - s30) +
        (63 - 168 / 10) := by ring
    linarith only [h00, hsq, hm, hexp, hs_hi]
  have him01_gt : 306 < 256 * ((H 0 1) ^ 2).im := by
    have hm := mul_nonneg hs_pos.le (by linarith only [hq1_lo] :
        0 ≤ (-1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3) + 8192)
    have hexp : s30 * ((-1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3) + 8192) =
        s30 * (-1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3) + 8192 * s30 := by ring
    linarith only [h01, hp1_gt, hm, hexp, hs_hi]
  have him01_pos : 0 < ((H 0 1) ^ 2).im := by linarith only [him01_gt]
  have him02_neg : ((H 0 2) ^ 2).im < 0 := by
    have hfac1 : 0 < (1 - c30) ^ 2 := sq_pos_of_pos (sub_pos.mpr hc_lt1)
    have hfac2 : 0 < 1 + 2 * c30 := by linarith only [hc_lo]
    have hfac3 : 0 < 2 + 7 * c30 := by linarith only [hc_lo]
    have hprod_pos : 0 < (1 - c30) ^ 2 * (1 + 2 * c30) * (2 + 7 * c30) :=
      mul_pos (mul_pos hfac1 hfac2) hfac3
    have h02' : 256 * ((H 0 2) ^ 2).im =
        -256 * ((1 - c30) ^ 2 * (1 + 2 * c30) * (2 + 7 * c30)) := by rw [h02]; ring
    linarith only [h02', hprod_pos]
  have him02_lo : -7 < 256 * ((H 0 2) ^ 2).im := by
    have h1mc_pos : 0 < 1 - c30 := by linarith only [hc_lt1]
    have hfac1 : (1 - c30) ^ 2 < 9 / 10000 := by nlinarith only [hc_lo, h1mc_pos]
    have hfac2 : 0 < 1 + 2 * c30 ∧ 1 + 2 * c30 < 3 :=
      ⟨by linarith only [hc_lo], by linarith only [hc_lt1]⟩
    have hfac3 : 0 < 2 + 7 * c30 ∧ 2 + 7 * c30 < 9 :=
      ⟨by linarith only [hc_lo], by linarith only [hc_lt1]⟩
    have h23_lt : (1 + 2 * c30) * (2 + 7 * c30) < 27 := by
      have hm1 := mul_pos (show 0 < 3 - (1 + 2 * c30) by linarith only [hfac2.2]) hfac3.1
      have hm2 := mul_pos (show (0 : ℝ) < 3 by norm_num)
        (show 0 < 9 - (2 + 7 * c30) by linarith only [hfac3.2])
      have hexp : (3 - (1 + 2 * c30)) * (2 + 7 * c30) + 3 * (9 - (2 + 7 * c30)) =
          27 - (1 + 2 * c30) * (2 + 7 * c30) := by ring
      linarith only [hm1, hm2, hexp]
    have h23_pos : 0 < (1 + 2 * c30) * (2 + 7 * c30) := mul_pos hfac2.1 hfac3.1
    have hprod_lt : (1 - c30) ^ 2 * ((1 + 2 * c30) * (2 + 7 * c30)) < (9 / 10000) * 27 := by
      have hm1 := mul_pos (show 0 < 9 / 10000 - (1 - c30) ^ 2 by linarith only [hfac1]) h23_pos
      have hm2 := mul_pos (show (0 : ℝ) < 9 / 10000 by norm_num)
        (show 0 < 27 - (1 + 2 * c30) * (2 + 7 * c30) by linarith only [h23_lt])
      have hexp : (9 / 10000 - (1 - c30) ^ 2) * ((1 + 2 * c30) * (2 + 7 * c30)) +
          (9 / 10000) * (27 - (1 + 2 * c30) * (2 + 7 * c30)) =
          (9 / 10000) * 27 - (1 - c30) ^ 2 * ((1 + 2 * c30) * (2 + 7 * c30)) := by ring
      linarith only [hm1, hm2, hexp]
    have h02' : 256 * ((H 0 2) ^ 2).im =
        -256 * ((1 - c30) ^ 2 * ((1 + 2 * c30) * (2 + 7 * c30))) := by rw [h02]; ring
    linarith only [h02', hprod_lt]
  have him12_neg : ((H 1 2) ^ 2).im < 0 := by
    have hm := mul_pos hs_pos (by linarith only [hq1_neg] :
        0 < -(-1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3))
    have hexp : s30 * (-(-1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3)) =
        -(s30 * (-1024 - 1792 * c30 - 768 * c30 ^ 2 - 4608 * c30 ^ 3)) := by ring
    linarith only [h12, hp1_gt, hm, hexp]
  have hdi_pos : 0 < (M_R_w0CP_spec 0 / M_R_w0CP_spec 1) * ((H 0 1) ^ 2).im +
      (M_R_w0CP_spec 0 / M_R_w0CP_spec 2) * ((H 0 2) ^ 2).im := by
    have hm01 : M_R_w0CP_spec 0 / M_R_w0CP_spec 1 = 1 / 2 := by norm_num [M_R_w0CP_spec]
    have hm02 : M_R_w0CP_spec 0 / M_R_w0CP_spec 2 = 1 / 4 := by norm_num [M_R_w0CP_spec]
    rw [hm01, hm02]
    linarith only [him01_gt, him02_lo]
  have hf4 := crvLoopF_at_4_and_16.1
  have hf16 := crvLoopF_at_4_and_16.2
  have heps : crvEpsilon h M_R_w0CP_spec 0 < 0 := by
    unfold crvEpsilon
    dsimp only
    rw [Fin.sum_univ_three]
    change (1 / (8 * Real.pi * (H 0 0).re)) *
      (0 + (((H 0 1) ^ 2).im * crvLoopF ((M_R_w0CP_spec 1 / M_R_w0CP_spec 0) ^ 2)) +
        (((H 0 2) ^ 2).im * crvLoopF ((M_R_w0CP_spec 2 / M_R_w0CP_spec 0) ^ 2))) < 0
    have hm1 : (M_R_w0CP_spec 1 / M_R_w0CP_spec 0) ^ 2 = 4 := by norm_num [M_R_w0CP_spec]
    have hm2 : (M_R_w0CP_spec 2 / M_R_w0CP_spec 0) ^ 2 = 16 := by norm_num [M_R_w0CP_spec]
    rw [hm1, hm2]
    have hprod1 : 256 * (((H 0 1) ^ 2).im * crvLoopF 4) ≤ 306 * (-459 / 512) := by
      have h1 : 0 ≤ (256 * ((H 0 1) ^ 2).im - 306) * (-crvLoopF 4) :=
        mul_nonneg (by linarith only [him01_gt]) (by linarith only [hf4.2])
      have hexp : (256 * ((H 0 1) ^ 2).im - 306) * (-crvLoopF 4) =
          306 * crvLoopF 4 - 256 * (((H 0 1) ^ 2).im * crvLoopF 4) := by ring
      linarith only [h1, hexp, hf4.2]
    have hprod2 : 256 * (((H 0 2) ^ 2).im * crvLoopF 16) ≤ (-7) * (-5981 / 15360) := by
      have h1 : 0 ≤ (7 + 256 * ((H 0 2) ^ 2).im) * (-crvLoopF 16) :=
        mul_nonneg (by linarith only [him02_lo]) (by linarith only [hf16.2])
      have hexp : (7 + 256 * ((H 0 2) ^ 2).im) * (-crvLoopF 16) =
          (-7) * crvLoopF 16 - 256 * (((H 0 2) ^ 2).im * crvLoopF 16) := by ring
      linarith only [h1, hexp, hf16.1]
    have hnum_neg : 0 + ((H 0 1) ^ 2).im * crvLoopF 4 + ((H 0 2) ^ 2).im * crvLoopF 16 < 0 := by
      linarith only [hprod1, hprod2]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact mul_neg_of_pos_of_neg (by positivity) hnum_neg
  exact ⟨hh00_pos, him01_pos, him02_neg, him12_neg, hdi_pos, heps⟩

/-- **Theorem 3.1 (`w_0 * CP` Crystal Leptogenesis Survival: `theta_QCD = 0` YET `epsilon_1 != 0`, `W4-6`, `CRY-460`, `shape, not a result`):**
1. Exact analytic bounds for `crvLoopF x` on `[4, infinity)`: `-(2 / sqrt x) ≤ crvLoopF x < -(3 / 2) / sqrt x`
   and `|crvLoopF x + 3 / (2 * sqrt x)| ≤ 2 / (x * sqrt x)`, plus certified boxes at `x = 4` and `x = 16`.
2. Exact `E_8` neutrino Yukawa matrices `yukawaNuC c1 c2 v = -yukawaUpC c1 c2 v` paired with the
   hand-chosen `3 x 3` `w_0 * CP`-invariant complex symmetric matrix witness `M_R_w0CP` (`det = 64 > 0`,
   Takagi eigenvalues `2, 4, 8`; chosen as an algebraic witness, not derived from `e8Roots`).
3. **Exact `1`-step no-go:** whenever `Y_nu = yukawaNuC c1 0 v` (`1`-step skew) and `v` is `w_0 * CP`-symmetric,
   in any `P_w0`-eigenbasis Takagi matrix `U` (`P_w0_C * U = U^* * diag(+-1)`), `crvEpsilon (Y1 * U) M i = 0` identically.
4. **Exact `1+2`-step `w_0 * CP` survival:** on all three complex `w_0 * CP`-invariant `E_8` witnesses
   (`v_d_gauss`, `v_d_z5`, `v_d_z30`, used for both `yukawaDownC` and `yukawaNuC`) paired with real
   `v_u_witness` for `yukawaUpC`, Strong CP vanishes at tree level (`(Yu * Yd).det.im = 0`,
   `Yd.det.im = 0`, `Ynu.det.im = 0`, `M_R_w0CP.det.im = 0`), YET all three off-diagonal `Im(H_{ij}^2)` are
   strictly nonzero and `crvEpsilon (Ynu * U_R_w0CP) ![2, 4, 8] 0 < 0` strictly! -/
theorem w0CP_1step_nogo_and_12step_leptogenesis_survival :
    ((∀ x : ℝ, 4 ≤ x →
        -(2 : ℝ) / Real.sqrt x ≤ crvLoopF x ∧
        crvLoopF x < -(3 / 2) / Real.sqrt x ∧
        |crvLoopF x + 3 / (2 * Real.sqrt x)| ≤ 2 / (x * Real.sqrt x)) ∧
      (-29 / 32 ≤ crvLoopF 4 ∧ crvLoopF 4 ≤ -459 / 512) ∧
      (-5981 / 15360 ≤ crvLoopF 16 ∧ crvLoopF 16 ≤ -382529 / 983040)) ∧
    ((∀ c1 c2 : ℝ, ∀ v : Fin 3 → ℂ, yukawaNuC c1 c2 v = -yukawaUpC c1 c2 v) ∧
      (M_R_w0CPᵀ = M_R_w0CP ∧
       P_w0_C * M_R_w0CPᵀ * P_w0_C = M_R_w0CP.map (starRingEnd ℂ) ∧
       M_R_w0CP.det = 64 ∧ M_R_w0CP.det.im = 0 ∧ 0 < M_R_w0CP.det.re) ∧
      (U_R_w0CPᴴ * U_R_w0CP = 1 ∧
       U_R_w0CP * U_R_w0CPᴴ = 1 ∧
       U_R_w0CPᵀ * M_R_w0CP * U_R_w0CP = Matrix.diagonal (fun i => (M_R_w0CP_spec i : ℂ)) ∧
       P_w0_C * U_R_w0CP = U_R_w0CP.map (starRingEnd ℂ) *
         Matrix.diagonal (fun i => ((![(1 : ℤ), -1, -1] i : ℤ) : ℂ)))) ∧
    (∀ (c1 : ℝ) (v : Fin 3 → ℂ), v 1 = star (v 0) → (v 2).im = 0 →
      ∀ (U : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin 3 → ℤ),
        (∀ i : Fin 3, s i = 1 ∨ s i = -1) →
        P_w0_C * U = U.map (starRingEnd ℂ) * Matrix.diagonal (fun i => ((s i : ℤ) : ℂ)) →
        ∀ (M : Fin 3 → ℝ) (i : Fin 3),
          let Y1 := yukawaNuC c1 0 v
          Y1ᵀ = -Y1 ∧ P_w0_C * Y1ᵀ * P_w0_C = Y1.map (starRingEnd ℂ) ∧
          Y1.det = 0 ∧ crvEpsilon (Y1 * U) M i = 0) ∧
    (let Yu := yukawaUpC 1 (1 / 2) v_u_witness
     (let Yd := yukawaDownC 1 (1 / 2) v_d_gauss
      let Ynu := yukawaNuC 1 (1 / 2) v_d_gauss
      let h := Ynu * U_R_w0CP
      let H := hᴴ * h
      (Yu * Yd).det.im = 0 ∧ Yd.det.im = 0 ∧ Ynu.det.im = 0 ∧
      P_w0_C * Ynuᵀ * P_w0_C = Ynu.map (starRingEnd ℂ) ∧
      (H 0 0).re = 16 ∧ ((H 0 1) ^ 2).im = 64 ∧ ((H 0 2) ^ 2).im = -120 ∧
      ((H 1 2) ^ 2).im = -560 ∧ crvEpsilon h M_R_w0CP_spec 0 < 0) ∧
     (let Yd := yukawaDownC 1 (1 / 2) v_d_z5
      let Ynu := yukawaNuC 1 (1 / 2) v_d_z5
      let h := Ynu * U_R_w0CP
      let H := hᴴ * h
      (Yu * Yd).det.im = 0 ∧ Yd.det.im = 0 ∧ Ynu.det.im = 0 ∧
      P_w0_C * Ynuᵀ * P_w0_C = Ynu.map (starRingEnd ℂ) ∧
      0 < (H 0 0).re ∧ 0 < ((H 0 1) ^ 2).im ∧ ((H 0 2) ^ 2).im < 0 ∧
      ((H 1 2) ^ 2).im < 0 ∧ crvEpsilon h M_R_w0CP_spec 0 < 0) ∧
     (let Yd := yukawaDownC 1 (1 / 2) v_d_z30
      let Ynu := yukawaNuC 1 (1 / 2) v_d_z30
      let h := Ynu * U_R_w0CP
      let H := hᴴ * h
      (Yu * Yd).det.im = 0 ∧ Yd.det.im = 0 ∧ Ynu.det.im = 0 ∧
      P_w0_C * Ynuᵀ * P_w0_C = Ynu.map (starRingEnd ℂ) ∧
      0 < (H 0 0).re ∧ 0 < ((H 0 1) ^ 2).im ∧ ((H 0 2) ^ 2).im < 0 ∧
      ((H 1 2) ^ 2).im < 0 ∧ crvEpsilon h M_R_w0CP_spec 0 < 0)) := by
  have hu_real : ∀ k : Fin 3, (v_u_witness k).im = 0 := by
    intro k; fin_cases k <;> simp [v_u_witness]
  have hg_sym : v_d_gauss 1 = star (v_d_gauss 0) := by
    apply Complex.ext <;> simp [v_d_gauss]
  have hg_r2 : (v_d_gauss 2).im = 0 := by simp [v_d_gauss]
  have hz5_sym : v_d_z5 1 = star (v_d_z5 0) := by simp [v_d_z5]
  have hz5_r2 : (v_d_z5 2).im = 0 := by simp [v_d_z5]
  have hz30_sym : v_d_z30 1 = star (v_d_z30 0) := by simp [v_d_z30]
  have hz30_r2 : (v_d_z30 2).im = 0 := by simp [v_d_z30]
  rcases crystal_nelson_barr_real_det_theorem 1 (1 / 2) v_u_witness v_d_gauss
      hu_real hg_sym hg_r2 with ⟨_, _, _, hgd_det, hgud_det⟩
  rcases crystal_nelson_barr_real_det_theorem 1 (1 / 2) v_u_witness v_d_z5
      hu_real hz5_sym hz5_r2 with ⟨_, _, _, hz5d_det, hz5ud_det⟩
  rcases crystal_nelson_barr_real_det_theorem 1 (1 / 2) v_u_witness v_d_z30
      hu_real hz30_sym hz30_r2 with ⟨_, _, _, hz30d_det, hz30ud_det⟩
  rcases yukawaNuC_w0CP 1 (1 / 2) v_d_gauss hg_sym hg_r2 with ⟨hgPnu, hgdet_nu⟩
  rcases yukawaNuC_w0CP 1 (1 / 2) v_d_z5 hz5_sym hz5_r2 with ⟨hz5Pnu, hz5det_nu⟩
  rcases yukawaNuC_w0CP 1 (1 / 2) v_d_z30 hz30_sym hz30_r2 with ⟨hz30Pnu, hz30det_nu⟩
  rcases gauss_H_exact with ⟨hg00, _, _, hg01, hg02, hg12, hgeps⟩
  rcases z5_H_bounds with ⟨hz5_00, hz5_01, hz5_02, hz5_12, _, hz5_eps⟩
  rcases z30_H_bounds with ⟨hz30_00, hz30_01, hz30_02, hz30_12, _, hz30_eps⟩
  refine ⟨⟨fun _ hx => crvLoopF_exact_bounds hx, crvLoopF_at_4_and_16.1, crvLoopF_at_4_and_16.2⟩,
    ⟨yukawaNuC_eq_neg_yukawaUpC, M_R_and_U_R_w0CP_props.1, M_R_and_U_R_w0CP_props.2⟩,
    fun c1 v hsym hr2 U s hs_u hPU M i => w0CP_1step_skew_nogo c1 v hsym hr2 U s hs_u hPU M i,
    ⟨?_, ?_, ?_⟩⟩
  · refine ⟨hgud_det, hgd_det, hgdet_nu, hgPnu, ?_, hg01, hg02, hg12, hgeps⟩
    rw [hg00]; simp
  · exact ⟨hz5ud_det, hz5d_det, hz5det_nu, hz5Pnu, hz5_00, hz5_01, hz5_02, hz5_12, hz5_eps⟩
  · exact ⟨hz30ud_det, hz30d_det, hz30det_nu, hz30Pnu, hz30_00, hz30_01, hz30_02, hz30_12, hz30_eps⟩

/-! ### `R6` Steep Hierarchy: `eps`-Invariant Seesaw/Washout & Exact `O(eps^4)` Davidson-Ibarra Scaling (`W4-6`) -/

/-- `R6` Froggatt-Nielsen-scaled Yukawa matrix `h0 * diag(eps^2, eps, 1)`. -/
noncomputable def r6Dirac (h0 : Matrix (Fin 3) (Fin 3) ℂ) (eps : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  h0 * Matrix.diagonal ![((eps ^ 2 : ℝ) : ℂ), (eps : ℂ), 1]

/-- `R6` hierarchical Majorana mass spectrum `(M_0 * eps^4, M_1 * eps^2, M_2)`. -/
noncomputable def r6Mass (M : Fin 3 → ℝ) (eps : ℝ) : Fin 3 → ℝ :=
  ![M 0 * eps ^ 4, M 1 * eps ^ 2, M 2]

/-- Leading `O(eps^4)` Davidson-Ibarra CP asymmetry coefficient `C_DI` for `R6`. -/
noncomputable def davidsonIbarraCoeff (H0 : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ) : ℝ :=
  (-(3 / 2 : ℝ) / (8 * Real.pi * (H0 0 0).re)) *
    ((M 0 / M 1) * ((H0 0 1) ^ 2).im + (M 0 / M 2) * ((H0 0 2) ^ 2).im)

/-- Exact `O(eps^8)` Taylor remainder coefficient `B_err` for `R6`. -/
noncomputable def davidsonIbarraErr (H0 : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ) : ℝ :=
  (2 * (M 0 / M 1) ^ 3 * |((H0 0 1) ^ 2).im| + 2 * (M 0 / M 2) ^ 3 * |((H0 0 2) ^ 2).im|) /
    (8 * Real.pi * (H0 0 0).re)

/-- **Theorem 3.2 (`R6` `eps`-Invariant Washout & `O(eps^4)` Davidson-Ibarra Scaling, `W4-6`, `CRY-460`, `shape, not a result`):**
1. For ANY `h0 : Matrix (Fin 3) (Fin 3) ℂ`, ANY positive `M : Fin 3 → ℝ` with `2 * M 0 ≤ M 1` and
   `2 * M 0 ≤ M 2`, `(h0^H * h0 0 0).re > 0`, and ANY `eps ∈ (0, 1]`:
   - Both the light seesaw matrix `seesawLight` and the effective washout neutrino mass `tildeM _ _ 0`
     are **identically invariant** in `eps` (hence `K_1 = tilde_m_1 / m_light` is `eps`-invariant);
   - `crvEpsilon (r6Dirac h0 eps) (r6Mass M eps) 0 = davidsonIbarraCoeff (h0^H * h0) M * eps^4 + O(eps^8)`
     with certified bound `≤ davidsonIbarraErr (h0^H * h0) M * eps^8`.
2. Instantiated on all three `w_0 * CP` `E_8` Takagi witnesses (`v_d_gauss`, `v_d_z5`, `v_d_z30`) with
   `M_R_w0CP_spec = ![2, 4, 8]`, `davidsonIbarraCoeff < 0` strictly (nonzero `O(eps^4)` scaling). -/
theorem R6_davidson_ibarra_quartic_scaling :
    (∀ (h0 : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ),
      0 < M 0 → 2 * M 0 ≤ M 1 → 2 * M 0 ≤ M 2 → 0 < ((h0ᴴ * h0) 0 0).re →
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
        seesawLight (r6Dirac h0 eps) (r6Mass M eps) = seesawLight h0 M ∧
        tildeM (r6Dirac h0 eps) (r6Mass M eps) 0 = tildeM h0 M 0 ∧
        |crvEpsilon (r6Dirac h0 eps) (r6Mass M eps) 0 -
            davidsonIbarraCoeff (h0ᴴ * h0) M * eps ^ 4| ≤
          davidsonIbarraErr (h0ᴴ * h0) M * eps ^ 8) ∧
    (davidsonIbarraCoeff
        ((yukawaNuC 1 (1 / 2) v_d_gauss * U_R_w0CP)ᴴ *
          (yukawaNuC 1 (1 / 2) v_d_gauss * U_R_w0CP)) M_R_w0CP_spec < 0 ∧
     davidsonIbarraCoeff
        ((yukawaNuC 1 (1 / 2) v_d_z5 * U_R_w0CP)ᴴ *
          (yukawaNuC 1 (1 / 2) v_d_z5 * U_R_w0CP)) M_R_w0CP_spec < 0 ∧
     davidsonIbarraCoeff
        ((yukawaNuC 1 (1 / 2) v_d_z30 * U_R_w0CP)ᴴ *
          (yukawaNuC 1 (1 / 2) v_d_z30 * U_R_w0CP)) M_R_w0CP_spec < 0) := by
  have hgen : ∀ (h0 : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ),
      0 < M 0 → 2 * M 0 ≤ M 1 → 2 * M 0 ≤ M 2 → 0 < ((h0ᴴ * h0) 0 0).re →
      ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
        seesawLight (r6Dirac h0 eps) (r6Mass M eps) = seesawLight h0 M ∧
        tildeM (r6Dirac h0 eps) (r6Mass M eps) 0 = tildeM h0 M 0 ∧
        |crvEpsilon (r6Dirac h0 eps) (r6Mass M eps) 0 -
            davidsonIbarraCoeff (h0ᴴ * h0) M * eps ^ 4| ≤
          davidsonIbarraErr (h0ᴴ * h0) M * eps ^ 8 := by
    intro h0 M hM0 hM1 hM2 hH00 eps heps0 heps1
    have hM1_pos : 0 < M 1 := by linarith
    have hM2_pos : 0 < M 2 := by linarith
    let D : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.diagonal ![((eps ^ 2 : ℝ) : ℂ), (eps : ℂ), 1]
    have hD_self : Dᴴ = D := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal]
    have hD_trans : Dᵀ = D := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal]
    have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps0.ne'
    have hM0C : (M 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0.ne'
    have hM1C : (M 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM1_pos.ne'
    have hM2C : (M 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM2_pos.ne'
    have hseesaw_diag : D * Matrix.diagonal (fun i => ((r6Mass M eps i)⁻¹ : ℂ)) * Dᵀ =
        Matrix.diagonal (fun i => ((M i)⁻¹ : ℂ)) := by
      rw [hD_trans]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [D, r6Mass, Matrix.diagonal_mul_diagonal]
        fin_cases i
        · simp
          have h4 : ((eps : ℂ) ^ 4)⁻¹ * ((eps : ℂ) ^ 2 * (eps : ℂ) ^ 2) = 1 := by
            rw [show (eps : ℂ) ^ 2 * (eps : ℂ) ^ 2 = (eps : ℂ) ^ 4 by ring,
              inv_mul_cancel₀ (pow_ne_zero 4 hepsC)]
          calc (eps : ℂ) ^ 2 * (((eps : ℂ) ^ 4)⁻¹ * (M 0 : ℂ)⁻¹) * (eps : ℂ) ^ 2
              = (((eps : ℂ) ^ 4)⁻¹ * ((eps : ℂ) ^ 2 * (eps : ℂ) ^ 2)) * (M 0 : ℂ)⁻¹ := by ring
            _ = (M 0 : ℂ)⁻¹ := by rw [h4, one_mul]
        · simp
          have h2 : ((eps : ℂ) ^ 2)⁻¹ * ((eps : ℂ) * (eps : ℂ)) = 1 := by
            rw [show (eps : ℂ) * (eps : ℂ) = (eps : ℂ) ^ 2 by ring,
              inv_mul_cancel₀ (pow_ne_zero 2 hepsC)]
          calc (eps : ℂ) * (((eps : ℂ) ^ 2)⁻¹ * (M 1 : ℂ)⁻¹) * (eps : ℂ)
              = (((eps : ℂ) ^ 2)⁻¹ * ((eps : ℂ) * (eps : ℂ))) * (M 1 : ℂ)⁻¹ := by ring
            _ = (M 1 : ℂ)⁻¹ := by rw [h2, one_mul]
        · simp
      · simp [D, Matrix.diagonal_mul_diagonal, hij]
    have hseesaw : seesawLight (r6Dirac h0 eps) (r6Mass M eps) = seesawLight h0 M := by
      unfold seesawLight r6Dirac
      calc -(h0 * D) * Matrix.diagonal (fun i => ((r6Mass M eps i)⁻¹ : ℂ)) * (h0 * D)ᵀ
          = -(h0 * (D * Matrix.diagonal (fun i => ((r6Mass M eps i)⁻¹ : ℂ)) * Dᵀ) * h0ᵀ) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc, Matrix.neg_mul]
        _ = -(h0 * Matrix.diagonal (fun i => ((M i)⁻¹ : ℂ)) * h0ᵀ) := by
              rw [hseesaw_diag]
        _ = -h0 * Matrix.diagonal (fun i => ((M i)⁻¹ : ℂ)) * h0ᵀ := by
              simp only [Matrix.neg_mul]
    set H0 := h0ᴴ * h0
    set Heps := (r6Dirac h0 eps)ᴴ * r6Dirac h0 eps
    have hHeps_eq : Heps = D * H0 * D := by
      have hr6 : r6Dirac h0 eps = h0 * D := rfl
      dsimp only [Heps, H0]
      rw [hr6, Matrix.conjTranspose_mul, hD_self]
      simp only [Matrix.mul_assoc]
    have hHe00 : Heps 0 0 = ((eps ^ 4 : ℝ) : ℂ) * H0 0 0 := by
      rw [hHeps_eq]
      simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
      push_cast; ring
    have hHe01 : Heps 0 1 = ((eps ^ 3 : ℝ) : ℂ) * H0 0 1 := by
      rw [hHeps_eq]
      simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
      push_cast; ring
    have hHe02 : Heps 0 2 = ((eps ^ 2 : ℝ) : ℂ) * H0 0 2 := by
      rw [hHeps_eq]
      simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
      push_cast; ring
    have hHe00_re : (Heps 0 0).re = eps ^ 4 * (H0 0 0).re := by
      rw [hHe00, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hHe01_im : ((Heps 0 1) ^ 2).im = eps ^ 6 * ((H0 0 1) ^ 2).im := by
      rw [hHe01, mul_pow, show (((eps ^ 3 : ℝ) : ℂ) ^ 2) = ((eps ^ 6 : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hHe02_im : ((Heps 0 2) ^ 2).im = eps ^ 4 * ((H0 0 2) ^ 2).im := by
      rw [hHe02, mul_pow, show (((eps ^ 2 : ℝ) : ℂ) ^ 2) = ((eps ^ 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have htilde : tildeM (r6Dirac h0 eps) (r6Mass M eps) 0 = tildeM h0 M 0 := by
      unfold tildeM
      change (Heps 0 0).re / r6Mass M eps 0 = (H0 0 0).re / M 0
      rw [hHe00_re]
      simp only [r6Mass, Matrix.cons_val_zero]
      field_simp [heps0.ne', hM0.ne']
    set x1 : ℝ := (r6Mass M eps 1 / r6Mass M eps 0) ^ 2
    set x2 : ℝ := (r6Mass M eps 2 / r6Mass M eps 0) ^ 2
    have hx1_eq : x1 = (M 1 / (M 0 * eps ^ 2)) ^ 2 := by
      dsimp only [x1, r6Mass]
      congr 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [heps0.ne', hM0.ne']
    have hx2_eq : x2 = (M 2 / (M 0 * eps ^ 4)) ^ 2 := by
      dsimp only [x2, r6Mass]
      congr 1
    have heps2_le : eps ^ 2 ≤ 1 := by nlinarith
    have heps4_le : eps ^ 4 ≤ 1 := by nlinarith
    have hx1_ge4 : 4 ≤ x1 := by
      rw [hx1_eq]
      have hge2 : 2 ≤ M 1 / (M 0 * eps ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hx2_ge4 : 4 ≤ x2 := by
      rw [hx2_eq]
      have hge2 : 2 ≤ M 2 / (M 0 * eps ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hsq1 : Real.sqrt x1 = M 1 / (M 0 * eps ^ 2) := by
      rw [hx1_eq, Real.sqrt_sq (by positivity)]
    have hsq2 : Real.sqrt x2 = M 2 / (M 0 * eps ^ 4) := by
      rw [hx2_eq, Real.sqrt_sq (by positivity)]
    have hb1 := (crvLoopF_exact_bounds hx1_ge4).2.2
    have hb2 := (crvLoopF_exact_bounds hx2_ge4).2.2
    rw [hsq1] at hb1
    rw [hsq2] at hb2
    have hf1_eq : 3 / (2 * (M 1 / (M 0 * eps ^ 2))) = (3 / 2 : ℝ) * (M 0 / M 1) * eps ^ 2 := by
      field_simp [hM0.ne', hM1_pos.ne', heps0.ne']
    have hf2_eq : 3 / (2 * (M 2 / (M 0 * eps ^ 4))) = (3 / 2 : ℝ) * (M 0 / M 2) * eps ^ 4 := by
      field_simp [hM0.ne', hM2_pos.ne', heps0.ne']
    have herr1_eq : 2 / (x1 * (M 1 / (M 0 * eps ^ 2))) = 2 * (M 0 / M 1) ^ 3 * eps ^ 6 := by
      rw [hx1_eq]; field_simp [hM0.ne', hM1_pos.ne', heps0.ne']
    have herr2_eq : 2 / (x2 * (M 2 / (M 0 * eps ^ 4))) = 2 * (M 0 / M 2) ^ 3 * eps ^ 12 := by
      rw [hx2_eq]; field_simp [hM0.ne', hM2_pos.ne', heps0.ne']
    rw [hf1_eq, herr1_eq] at hb1
    rw [hf2_eq, herr2_eq] at hb2
    have hpi : 0 < Real.pi := Real.pi_pos
    set d0 : ℝ := 8 * Real.pi * (H0 0 0).re
    have hd0_pos : 0 < d0 := by positivity
    have hdiff : crvEpsilon (r6Dirac h0 eps) (r6Mass M eps) 0 -
        davidsonIbarraCoeff H0 M * eps ^ 4 =
        (eps ^ 2 * ((H0 0 1) ^ 2).im / d0) * (crvLoopF x1 + (3 / 2 : ℝ) * (M 0 / M 1) * eps ^ 2) +
        (((H0 0 2) ^ 2).im / d0) * (crvLoopF x2 + (3 / 2 : ℝ) * (M 0 / M 2) * eps ^ 4) := by
      unfold crvEpsilon davidsonIbarraCoeff
      dsimp only
      rw [Fin.sum_univ_three]
      change (1 / (8 * Real.pi * (Heps 0 0).re)) *
          (0 + ((Heps 0 1) ^ 2).im * crvLoopF x1 + ((Heps 0 2) ^ 2).im * crvLoopF x2) -
          (-(3 / 2 : ℝ) / (8 * Real.pi * (H0 0 0).re)) *
            ((M 0 / M 1) * ((H0 0 1) ^ 2).im + (M 0 / M 2) * ((H0 0 2) ^ 2).im) * eps ^ 4 = _
      rw [hHe00_re, hHe01_im, hHe02_im]
      dsimp only [d0]
      field_simp [heps0.ne', hpi.ne', hH00.ne']
      ring
    have heps12 : eps ^ 12 ≤ eps ^ 8 := by
      have h4 : eps ^ 4 ≤ 1 := heps4_le
      have h8 : 0 ≤ eps ^ 8 := by positivity
      calc eps ^ 12 = eps ^ 8 * eps ^ 4 := by ring
        _ ≤ eps ^ 8 * 1 := mul_le_mul_of_nonneg_left h4 h8
        _ = eps ^ 8 := mul_one _
    have htri : |crvEpsilon (r6Dirac h0 eps) (r6Mass M eps) 0 -
        davidsonIbarraCoeff H0 M * eps ^ 4| ≤
        davidsonIbarraErr H0 M * eps ^ 8 := by
      rw [hdiff]
      calc |(eps ^ 2 * ((H0 0 1) ^ 2).im / d0) *
              (crvLoopF x1 + (3 / 2 : ℝ) * (M 0 / M 1) * eps ^ 2) +
            (((H0 0 2) ^ 2).im / d0) *
              (crvLoopF x2 + (3 / 2 : ℝ) * (M 0 / M 2) * eps ^ 4)|
          ≤ |(eps ^ 2 * ((H0 0 1) ^ 2).im / d0) *
              (crvLoopF x1 + (3 / 2 : ℝ) * (M 0 / M 1) * eps ^ 2)| +
            |(((H0 0 2) ^ 2).im / d0) *
              (crvLoopF x2 + (3 / 2 : ℝ) * (M 0 / M 2) * eps ^ 4)| := abs_add_le _ _
        _ = (eps ^ 2 * |((H0 0 1) ^ 2).im| / d0) *
              |crvLoopF x1 + (3 / 2 : ℝ) * (M 0 / M 1) * eps ^ 2| +
            (|((H0 0 2) ^ 2).im| / d0) *
              |crvLoopF x2 + (3 / 2 : ℝ) * (M 0 / M 2) * eps ^ 4| := by
              rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul,
                abs_of_pos hd0_pos, abs_of_pos (show 0 < eps ^ 2 by positivity)]
        _ ≤ (eps ^ 2 * |((H0 0 1) ^ 2).im| / d0) * (2 * (M 0 / M 1) ^ 3 * eps ^ 6) +
            (|((H0 0 2) ^ 2).im| / d0) * (2 * (M 0 / M 2) ^ 3 * eps ^ 12) := by
              refine add_le_add
                (mul_le_mul_of_nonneg_left hb1 (by positivity))
                (mul_le_mul_of_nonneg_left hb2 (by positivity))
        _ ≤ (eps ^ 2 * |((H0 0 1) ^ 2).im| / d0) * (2 * (M 0 / M 1) ^ 3 * eps ^ 6) +
            (|((H0 0 2) ^ 2).im| / d0) * (2 * (M 0 / M 2) ^ 3 * eps ^ 8) := by
              refine add_le_add le_rfl
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left heps12 (by positivity)) (by positivity))
        _ = davidsonIbarraErr H0 M * eps ^ 8 := by
              unfold davidsonIbarraErr
              dsimp only [d0]
              ring
    exact ⟨hseesaw, htilde, htri⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg_di : davidsonIbarraCoeff
      ((yukawaNuC 1 (1 / 2) v_d_gauss * U_R_w0CP)ᴴ *
        (yukawaNuC 1 (1 / 2) v_d_gauss * U_R_w0CP)) M_R_w0CP_spec < 0 := by
    rcases gauss_H_exact with ⟨h00, _, _, h01, h02, _, _⟩
    unfold davidsonIbarraCoeff
    rw [h00, h01, h02]
    have hsum_pos : 0 < (M_R_w0CP_spec 0 / M_R_w0CP_spec 1) * 64 +
        (M_R_w0CP_spec 0 / M_R_w0CP_spec 2) * (-120) := by
      norm_num [M_R_w0CP_spec]
    have hcoef_neg : -(3 / 2 : ℝ) / (8 * Real.pi * (16 : ℂ).re) < 0 := by
      have h16re : ((16 : ℂ).re) = 16 := by norm_num
      rw [h16re]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact mul_neg_of_neg_of_pos hcoef_neg hsum_pos
  have hz5_di : davidsonIbarraCoeff
      ((yukawaNuC 1 (1 / 2) v_d_z5 * U_R_w0CP)ᴴ *
        (yukawaNuC 1 (1 / 2) v_d_z5 * U_R_w0CP)) M_R_w0CP_spec < 0 := by
    rcases z5_H_bounds with ⟨h00, _, _, _, hsum_pos, _⟩
    unfold davidsonIbarraCoeff
    exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by norm_num) (by positivity)) hsum_pos
  have hz30_di : davidsonIbarraCoeff
      ((yukawaNuC 1 (1 / 2) v_d_z30 * U_R_w0CP)ᴴ *
        (yukawaNuC 1 (1 / 2) v_d_z30 * U_R_w0CP)) M_R_w0CP_spec < 0 := by
    rcases z30_H_bounds with ⟨h00, _, _, _, hsum_pos, _⟩
    unfold davidsonIbarraCoeff
    exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by norm_num) (by positivity)) hsum_pos
  exact ⟨hgen, ⟨hg_di, hz5_di, hz30_di⟩⟩

/-! ### `Z_6 x Z_6` `thetaDT` (`A_3(+4)(4, 3, 2)`) Heavy Mediator & Exclusive `copy2` (`L_2`) `nu^c_4` Decay (`W4-6`) -/

/-- Exact `E_8` highest root `thetaDT = E8Storeys.θ = ![2, 3, 4, 6, 5, 4, 3, 2]` in `A_3(+4)` (`(4, 0)`). -/
def thetaDT : Fin 8 → ℤ := θ

/-- Unique light neutrino doublet root `nu_2 = ![1, 2, 2, 3, 2, 1, 1, 0]` in `copy2` (`copyAt 1`). -/
def nu2_copy2 : Fin 8 → ℤ := ![1, 2, 2, 3, 2, 1, 1, 0]

/-- Boolean selector for lepton doublet `L = (nu, e)` (`isSpecies 0 r || isSpecies 2 r`). -/
def isLeptonDoublet (r : Fin 8 → ℤ) : Bool := isSpecies 0 r || isSpecies 2 r

private lemma thetaDT_props_chk :
    thetaDT ∈ a3FamPos4Roots3 ∧
    rootKey32 thetaDT ∈ rootKeys240 ∧
    EdgeAxes.c1 thetaDT = 0 ∧ EdgeAxes.c2 thetaDT = 0 ∧
    EdgeAxes.twoT3 thetaDT = 0 ∧ EdgeAxes.sixY thetaDT = 0 ∧
    z6Grade thetaDT = 4 ∧ wDTGrade thetaDT = 0 ∧
    z6Grade huDT = 4 ∧ wDTGrade huDT = 0 ∧
    z6Grade hdDT = 4 ∧ wDTGrade hdDT = 0 ∧
    z6Grade Physics.Particles.ThreeGenerations.r_nu4 = 3 ∧ wDTGrade Physics.Particles.ThreeGenerations.r_nu4 = 5 := by
  decide +kernel

private lemma z6x6_lepton_doublet_grades_chk :
    (∀ r ∈ copyAt 0, isLeptonDoublet r = true → z6Grade r = 1 ∧ wDTGrade r = 0) ∧
    (∀ r ∈ copyAt 1, isLeptonDoublet r = true → z6Grade r = 1 ∧ wDTGrade r = 1) ∧
    (∀ r ∈ copyAt 2, isLeptonDoublet r = true → z6Grade r = 1 ∧ wDTGrade r = 4) := by
  decide +kernel

private lemma z6x6_nu4_decay_selection_chk :
    (∀ r ∈ copyAt 0, r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT ≠ 0) ∧
    (∀ r ∈ copyAt 2, r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT ≠ 0) ∧
    (∀ r ∈ copyAt 1, (r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT = 0 ↔ r = nu2_copy2)) ∧
    (nu2_copy2 ∈ copyAt 1 ∧ isSpecies 0 nu2_copy2 = true ∧
     rootKey32 (nu2_copy2 + huDT) ∈ rootKeys240 ∧
     rootKey32 (Physics.Particles.ThreeGenerations.r_nu4 + thetaDT) ∈ rootKeys240 ∧
     twoStepKeyL thetaDT huDT nu2_copy2 Physics.Particles.ThreeGenerations.r_nu4 ≠ 0) ∧
    (∀ r ∈ copyAt 0, -r + hdDT ≠ Physics.Particles.ThreeGenerations.r_nu4) ∧
    (∀ r ∈ copyAt 2, -r + hdDT ≠ Physics.Particles.ThreeGenerations.r_nu4) ∧
    (∀ r ∈ copyAt 1, (-r + hdDT = Physics.Particles.ThreeGenerations.r_nu4 ↔ r = nu2_copy2)) := by
  decide +kernel

/-- **Theorem 3.3 (`Z_6 x Z_6` `thetaDT` Heavy Mediator & Exclusive `copy2` (`L_2`) `nu^c_4` Decay, `W4-6`, `shape, not a result`):**
1. `thetaDT = ![2, 3, 4, 6, 5, 4, 3, 2]` (`A_3(+4)(4, 3, 2)`) is an SM-neutral `E_8` root sitting in
   the exact same `Z_6 x Z_6` `W = (1, 1, 1, 1, 3)` sector `(4, 0)` as `huDT` and `hdDT`, while
   `r_nu4` sits in `(3, 5)`.
2. All `L_i` (`isLeptonDoublet`) carry `z6Grade = 1` and distinct `wDTGrade = (0, 1, 4)` across
   `copyAt 0, 1, 2` (`copy1, copy2, copy3`), so `k_1` forbids `1`-step `nu^c_4 -> L_i + H_u`
   `z6Grade r = 1`, `z6Grade huDT = 4`, `z6Grade r_nu4 = 3`, so the standalone modular check
   `(1 + 4) % 6 = 5 != 3` witnesses that the `1`-step channel `L_i + H_u -> nu^c_4` is `Z_6`-forbidden.
3. Both the `2`-step `thetaDT` channel `r + r_nu4 + huDT + thetaDT = 0` and the `1`-step channel
   `-r + hdDT = r_nu4` fail across ALL roots of `copyAt 0` (`copy1`) and `copyAt 2` (`copy3`),
   and succeed **uniquely** on `nu2_copy2 ∈ copyAt 1` (`copy2`, `1`-based `L_2`) with certified `E_8`
   intermediate `nu2_copy2 + huDT ∈ e8Roots`, `r_nu4 + thetaDT ∈ e8Roots`, and nonzero Chevalley
   coefficient `twoStepCoeffRoot thetaDT huDT nu2_copy2 r_nu4 != 0`. -/
theorem Z6xZ6_thetaDT_exclusive_copy2_nu4_decay :
    (thetaDT ∈ a3FamPos4Roots3 ∧ thetaDT ∈ e8Roots ∧
      EdgeAxes.c1 thetaDT = 0 ∧ EdgeAxes.c2 thetaDT = 0 ∧
      EdgeAxes.twoT3 thetaDT = 0 ∧ EdgeAxes.sixY thetaDT = 0 ∧
      z6Grade thetaDT = 4 ∧ wDTGrade thetaDT = 0 ∧
      z6Grade huDT = 4 ∧ wDTGrade huDT = 0 ∧
      z6Grade hdDT = 4 ∧ wDTGrade hdDT = 0 ∧
      z6Grade Physics.Particles.ThreeGenerations.r_nu4 = 3 ∧ wDTGrade Physics.Particles.ThreeGenerations.r_nu4 = 5) ∧
    ((∀ r ∈ copyAt 0, isLeptonDoublet r = true → z6Grade r = 1 ∧ wDTGrade r = 0) ∧
      (∀ r ∈ copyAt 1, isLeptonDoublet r = true → z6Grade r = 1 ∧ wDTGrade r = 1) ∧
      (∀ r ∈ copyAt 2, isLeptonDoublet r = true → z6Grade r = 1 ∧ wDTGrade r = 4) ∧
      ((1 + 4 : ℤ) % 6 ≠ 3)) ∧
    ((∀ r ∈ copyAt 0, r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT ≠ 0) ∧
      (∀ r ∈ copyAt 2, r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT ≠ 0) ∧
      (∀ r ∈ copyAt 1, (r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT = 0 ↔ r = nu2_copy2)) ∧
      nu2_copy2 ∈ copyAt 1 ∧ isSpecies 0 nu2_copy2 = true ∧
      nu2_copy2 + huDT ∈ e8Roots ∧ Physics.Particles.ThreeGenerations.r_nu4 + thetaDT ∈ e8Roots ∧
      twoStepCoeffRoot thetaDT huDT nu2_copy2 Physics.Particles.ThreeGenerations.r_nu4 ≠ 0) ∧
    ((∀ r ∈ copyAt 0, -r + hdDT ≠ Physics.Particles.ThreeGenerations.r_nu4) ∧
      (∀ r ∈ copyAt 2, -r + hdDT ≠ Physics.Particles.ThreeGenerations.r_nu4) ∧
      (∀ r ∈ copyAt 1, (-r + hdDT = Physics.Particles.ThreeGenerations.r_nu4 ↔ r = nu2_copy2))) := by
  rcases thetaDT_props_chk with ⟨ha3, htk, hc1, hc2, ht3, hy, hzk, hwk, hzhu, hwhu, hzhd, hwhd, hz4, hw4⟩
  have htheta_e8 : thetaDT ∈ e8Roots :=
    (List.mem_filter.mp (List.mem_filter.mp ha3).1).1
  rcases z6x6_nu4_decay_selection_chk with
    ⟨h0_2, h2_2, h1_2, ⟨hnu2_c, hnu2_sp, hk_int1, hk_int2, hcoeff⟩, h0_1, h2_1, h1_1⟩
  have hnu2_e8 : nu2_copy2 ∈ e8Roots := copyAt_mem_e8_L 1 hnu2_c
  have hhu_e8 : huDT ∈ e8Roots := by decide +kernel
  have hnu4_e8 : Physics.Particles.ThreeGenerations.r_nu4 ∈ e8Roots := by decide +kernel
  have hint1_e8 : nu2_copy2 + huDT ∈ e8Roots := by
    have hb1 := rootList_bounds nu2_copy2 hnu2_e8
    have hb2 := rootList_bounds huDT hhu_e8
    have hbd : ∀ m : Fin 8, -16 ≤ (nu2_copy2 + huDT) m ∧ (nu2_copy2 + huDT) m < 16 := fun m => by
      have h1m := hb1 m; have h2m := hb2 m; simp; omega
    exact (mem_rootList_iff_key hbd).mpr hk_int1
  have hint2_e8 : Physics.Particles.ThreeGenerations.r_nu4 + thetaDT ∈ e8Roots := by
    have hb1 := rootList_bounds Physics.Particles.ThreeGenerations.r_nu4 hnu4_e8
    have hb2 := rootList_bounds thetaDT htheta_e8
    have hbd : ∀ m : Fin 8,
        -16 ≤ (Physics.Particles.ThreeGenerations.r_nu4 + thetaDT) m ∧ (Physics.Particles.ThreeGenerations.r_nu4 + thetaDT) m < 16 :=
      fun m => by have h1m := hb1 m; have h2m := hb2 m; simp; omega
    exact (mem_rootList_iff_key hbd).mpr hk_int2
  have hcoeff_real : twoStepCoeffRoot thetaDT huDT nu2_copy2 Physics.Particles.ThreeGenerations.r_nu4 ≠ 0 := by
    rw [← twoStepKeyL_eq_root hhu_e8 hnu2_e8]
    exact hcoeff
  refine ⟨⟨ha3, htheta_e8, hc1, hc2, ht3, hy, hzk, hwk, hzhu, hwhu, hzhd, hwhd, hz4, hw4⟩,
    ⟨z6x6_lepton_doublet_grades_chk.1, z6x6_lepton_doublet_grades_chk.2.1,
      z6x6_lepton_doublet_grades_chk.2.2, by omega⟩,
    ⟨h0_2, h2_2, h1_2, hnu2_c, hnu2_sp, hint1_e8, hint2_e8, hcoeff_real⟩,
    ⟨h0_1, h2_1, h1_1⟩⟩


/-! ## §4 Unified Master Headline Theorem (`CRY-069`, `CRY-087`, `CRY-082`, `CRY-134`, `CRY-460`) -/

/-- **Unified Master Headline Theorem (`E_{11}`/`E_{12}` Shift, `4D` Trace Obstruction, Dynamical
Orbifold Casimir & Hosotani `m_W / M_c = 3/8`, and `w_0 * CP` Crystal Leptogenesis, `shape, not a result`):**
Bundles all certified results from §§1-3 with standard axioms only:
1. Exact DeWitt isometries for `E_{10}..E_{13}` (`det Phi_n = 1/3, 2/3, 1, 4/3`, unimodular at `E_{12}`),
   `l = 0` gravitomagnetic `g_{0i}` root splits (`10` in `E_{11}` `A_{10}`, `3` in `E_{12}` `A_3`
   orthogonal to `E_8`), and the `4D` isotropic Schwarzschild trace obstruction (`omegaTrace 1 (1/2) 0 = 1 != 0`,
   cancelled iff `gamma = -1/7` in `7D` or `alpha = 2` in `4D`).
2. Dynamical `1D B_4` Casimir instability of unbroken `E_8` (`E_per(Z_3) < E_per(N = 4) < E_per(K3 Z_5)
   < E_per(SU(5) x SU(5)) < E_per(Z_1) = 8`, flipping sign under antiperiodic BCs) and the exact
   `Z_{30}` Hosotani global minimum `a_* = 5 * pi / 4` yielding `m_W / M_c = 3 / 8` and `C_H = 5384 / (225 * pi)`.
3. `w_0 * CP` crystal leptogenesis (`1`-step no-go vs `1+2`-step `theta_QCD = 0` & `crvEpsilon < 0`
   on Gaussian, `Z_5`, and `Z_{30}`), `R6` `eps`-invariant washout & `O(eps^4)` Davidson-Ibarra scaling,
   and `Z_6 x Z_6` `thetaDT` exclusive `copy2` (`L_2`) `nu^c_4` decay. -/
theorem E11E12_ShiftTraceObstruction_OrbifoldCasimir_And_W0CPLeptogenesis :
    ((∀ n ∈ ([10, 11, 12, 13] : List ℕ),
        (dewittPhi n)ᵀ * dewittMetric n * dewittPhi n = (cartanE n).map (Int.cast : ℤ → ℚ)) ∧
      (dewittPhi 12).det = 1 ∧
      (a10PosRoots55.filter fun v => decide (v 10 = 1)).length = 10 ∧
      (a3PosRoots6_E12.filter fun v => decide (v 11 = 1)).length = 3 ∧
      omegaTrace 1 (1 / 2) 0 = 1 ∧
      (∀ γ : ℚ, omegaTrace 1 (1 / 2) γ = 0 ↔ γ = -1 / 7) ∧
      (∀ α : ℚ, omegaTrace α (1 / 2) 0 = 0 ↔ α = 2)) ∧
    ((orbifoldCasimirPer kacZ3 < orbifoldCasimirPer kacN4 ∧
        orbifoldCasimirPer kacN4 < orbifoldCasimirPer kacZ5_K3 ∧
        orbifoldCasimirPer kacZ5_K3 < orbifoldCasimirPer kacZ5_SU5 ∧
        orbifoldCasimirPer kacZ5_SU5 < orbifoldCasimirPer kacZ1 ∧
        orbifoldCasimirAP kacZ1 < orbifoldCasimirAP kacZ5_K3 ∧
        orbifoldCasimirAP kacZ1 < orbifoldCasimirAP kacZ5_SU5) ∧
      (∀ a : ℝ, hosotaniV4D (5 * Real.pi / 4) ≤ hosotaniV4D a) ∧
      HasDerivAt hosotaniV4D 0 (5 * Real.pi / 4) ∧
      HasDerivAt (deriv hosotaniV4D) (673 / 150) (5 * Real.pi / 4) ∧
      mWOverMc (5 * Real.pi / 4) = 3 / 8 ∧
      higgsToWRatioCoeff (673 / 150) = 5384 / (225 * Real.pi)) ∧
    ((∀ (c1 : ℝ) (v : Fin 3 → ℂ), v 1 = star (v 0) → (v 2).im = 0 →
        ∀ (M : Fin 3 → ℝ) (i : Fin 3), crvEpsilon (yukawaNuC c1 0 v * U_R_w0CP) M i = 0) ∧
      ((yukawaUpC 1 (1 / 2) v_u_witness * yukawaDownC 1 (1 / 2) v_d_z5).det.im = 0 ∧
        crvEpsilon (yukawaNuC 1 (1 / 2) v_d_z5 * U_R_w0CP) M_R_w0CP_spec 0 < 0) ∧
      ((yukawaUpC 1 (1 / 2) v_u_witness * yukawaDownC 1 (1 / 2) v_d_z30).det.im = 0 ∧
        crvEpsilon (yukawaNuC 1 (1 / 2) v_d_z30 * U_R_w0CP) M_R_w0CP_spec 0 < 0) ∧
      (∀ (h0 : Matrix (Fin 3) (Fin 3) ℂ) (M : Fin 3 → ℝ),
        0 < M 0 → 2 * M 0 ≤ M 1 → 2 * M 0 ≤ M 2 → 0 < ((h0ᴴ * h0) 0 0).re →
        ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
          seesawLight (r6Dirac h0 eps) (r6Mass M eps) = seesawLight h0 M ∧
          tildeM (r6Dirac h0 eps) (r6Mass M eps) 0 = tildeM h0 M 0 ∧
          |crvEpsilon (r6Dirac h0 eps) (r6Mass M eps) 0 -
              davidsonIbarraCoeff (h0ᴴ * h0) M * eps ^ 4| ≤
            davidsonIbarraErr (h0ᴴ * h0) M * eps ^ 8) ∧
      ((∀ r ∈ copyAt 0, r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT ≠ 0) ∧
        (∀ r ∈ copyAt 2, r + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT ≠ 0) ∧
        nu2_copy2 + Physics.Particles.ThreeGenerations.r_nu4 + huDT + thetaDT = 0 ∧
        nu2_copy2 ∈ copyAt 1 ∧
        twoStepCoeffRoot thetaDT huDT nu2_copy2 Physics.Particles.ThreeGenerations.r_nu4 ≠ 0)) := by
  rcases dewitt_isometries_and_dets with ⟨hiso, ⟨_, _, hd12, _⟩, _⟩
  rcases E11_E12_l0_gravitomagnetic_shift_and_omegaT_split with
    ⟨⟨_, _, h10, _, _⟩, ⟨_, _, h3, _⟩, _⟩
  rcases schwarzschild_4d_trace_obstruction with ⟨⟨hobs, _⟩, hgam, halp, _⟩
  rcases E8_dynamical_orbifold_casimir_instability with
    ⟨_, ⟨_, _, _, _, _, hp1, hp2, hp3, hp4⟩, _, ⟨_, _, _, _, _, ha1, _, _, ha4⟩⟩
  rcases hosotani_Z30_minimum_and_mw_over_mc with ⟨_, ⟨_, hmin, hd1, hd2, _⟩, ⟨hmw, hch, _, _⟩⟩
  rcases w0CP_1step_nogo_and_12step_leptogenesis_survival with
    ⟨_, ⟨_, _, hPU_R⟩, hnogo, ⟨_, hz5, hz30⟩⟩
  rcases R6_davidson_ibarra_quartic_scaling with ⟨hr6, _⟩
  rcases Z6xZ6_thetaDT_exclusive_copy2_nu4_decay with
    ⟨_, _, ⟨h0, h2, h1, hnu2, _, _, _, hcoeff⟩, _⟩
  have hunit : ∀ i : Fin 3, (![(1 : ℤ), -1, -1] i) = 1 ∨ (![(1 : ℤ), -1, -1] i) = -1 := by
    intro i; fin_cases i <;> simp
  refine ⟨⟨hiso, hd12, h10, h3, hobs, hgam, halp⟩,
    ⟨⟨hp1, hp2, hp3, hp4, ha1, ha4⟩, hmin, hd1, hd2, hmw, hch⟩,
    ⟨fun c1 v hs hr2 M i => (hnogo c1 v hs hr2 U_R_w0CP _ hunit hPU_R.2.2.2 M i).2.2.2,
      ⟨hz5.1, hz5.2.2.2.2.2.2.2.2⟩,
      ⟨hz30.1, hz30.2.2.2.2.2.2.2.2⟩,
      hr6,
      ⟨h0, h2, (h1 nu2_copy2 hnu2).mpr rfl, hnu2, hcoeff⟩⟩⟩

#print axioms E11E12_ShiftTraceObstruction_OrbifoldCasimir_And_W0CPLeptogenesis

end Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
