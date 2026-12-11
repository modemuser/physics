import Mathlib
import Physics.Particles.ThreeGenerations
import Physics.Particles.WeinbergAngle

/-!
# Strong CP (`theta_QCD = 0`, `CRY-355`): Real Chevalley `CP` Involution and Unique `U(1)_{v5}` Peccei-Quinn Symmetry

**Records:** CRY-436
**Shows:**
- Proves the main results (chevalley_involution_universal, skew4_det_eq_pfaffian_sq, real_mass_det_theta_zero, E8_PQ_higgs_triple_props, U1_v5_PQ_uniqueness, StrongCP_RealChevalleyCP_And_UniqueU1v5_PecceiQuinn) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.StrongCP

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.Particles.StandardModelBase
open Physics.Particles.ThreeGenerations
open Physics.Particles.WeinbergAngle

/-! ## §4 Strong CP (`theta_QCD = 0`), Chevalley Reality Involution, and Unique `U(1)_{v5}` PQ Symmetry (`CRY-355`, BG §3B) -/

/-- Chevalley reality sign `(-1)^{sum a_i}` on `E_8` root lattice vectors (`-cRoot8 a`). -/
def chevalleyEta (a : Fin 8 → ℤ) : ℤ :=
  if (∑ i : Fin 8, a i) % 2 = 0 then 1 else -1

/-- Upper-triangular cocycle sign `(-1)^{B_up(a, b)}` matching `epsTits`. -/
def eps_up (a b : Fin 8 → ℤ) : ℤ :=
  if B_up a b % 2 = 0 then 1 else -1

/-- Universal Chevalley reality involution theorem across ALL `a b : Fin 8 → ℤ` (instant, zero root-pair loops).
Because both `TitsShift.B8` and `B_up` are bilinear in `(a, b)`, `(-a, -b)` gives identically the same integer! -/
theorem chevalley_involution_universal (a b : Fin 8 → ℤ) :
    TitsShift.B8 (-a) (-b) = TitsShift.B8 a b ∧
    B_up (-a) (-b) = B_up a b ∧
    epsTits (-a) (-b) = epsTits a b ∧
    eps_up (-a) (-b) = eps_up a b ∧
    chevalleyEta (-a) = chevalleyEta a ∧
    cRoot8 (-a) = cRoot8 a ∧
    chevalleyEta a * chevalleyEta b * epsTits (-a) (-b) = epsTits a b * chevalleyEta (a + b) := by
  have hB8 : TitsShift.B8 (-a) (-b) = TitsShift.B8 a b := by
    simp [TitsShift.B8]
  have hBup : B_up (-a) (-b) = B_up a b := by
    simp only [B_up, Pi.neg_apply, neg_mul, mul_neg, neg_neg]
  have heps : epsTits (-a) (-b) = epsTits a b := by
    unfold epsTits; rw [hB8]
  have heps_up : eps_up (-a) (-b) = eps_up a b := by
    unfold eps_up; rw [hBup]
  have hsum_neg : (∑ i : Fin 8, (-a) i) = -(∑ i : Fin 8, a i) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  have hmod_neg : ∀ x : ℤ, (-x) % 2 = 0 ↔ x % 2 = 0 := by intro x; omega
  have heta_neg : chevalleyEta (-a) = chevalleyEta a := by
    unfold chevalleyEta
    rw [hsum_neg]
    simp only [hmod_neg]
  have hc_neg : cRoot8 (-a) = cRoot8 a := by
    unfold cRoot8
    rw [hsum_neg]
    simp only [hmod_neg]
  have heta_mul : chevalleyEta a * chevalleyEta b = chevalleyEta (a + b) := by
    have hsum_add : (∑ i : Fin 8, (a + b) i) = (∑ i : Fin 8, a i) + ∑ i : Fin 8, b i := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    unfold chevalleyEta
    rw [hsum_add]
    have ha2 : (∑ i : Fin 8, a i) % 2 = 0 ∨ (∑ i : Fin 8, a i) % 2 = 1 := by omega
    have hb2 : (∑ i : Fin 8, b i) % 2 = 0 ∨ (∑ i : Fin 8, b i) % 2 = 1 := by omega
    rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
    · have hab0 : ((∑ i : Fin 8, a i) + ∑ i : Fin 8, b i) % 2 = 0 := by omega
      simp [ha0, hb0, hab0]
    · have hab1 : ((∑ i : Fin 8, a i) + ∑ i : Fin 8, b i) % 2 ≠ 0 := by omega
      simp [ha0, hb1, hab1]
    · have hab1 : ((∑ i : Fin 8, a i) + ∑ i : Fin 8, b i) % 2 ≠ 0 := by omega
      simp [ha1, hb0, hab1]
    · have hab0 : ((∑ i : Fin 8, a i) + ∑ i : Fin 8, b i) % 2 = 0 := by omega
      simp [ha1, hb1, hab0]
  have hcoc : chevalleyEta a * chevalleyEta b * epsTits (-a) (-b) = epsTits a b * chevalleyEta (a + b) := by
    rw [heps, ← heta_mul, mul_comm]
  exact ⟨hB8, hBup, heps, heps_up, heta_neg, hc_neg, hcoc⟩

/-- Real `4 x 4` Pfaffian (`pfaffian4 A ^ 2 = A.det` for skew-symmetric `A`). -/
def pfaffian4 {R : Type*} [Ring R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

theorem skew4_det_eq_pfaffian_sq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i : Fin 4, A i i = 0)
    (hskew : ∀ i j : Fin 4, A j i = -A i j) :
    A.det = pfaffian4 A ^ 2 := by
  have h00 : A 0 0 = 0 := hdiag 0
  have h11 : A 1 1 = 0 := hdiag 1
  have h22 : A 2 2 = 0 := hdiag 2
  have h33 : A 3 3 = 0 := hdiag 3
  have h10 : A 1 0 = -A 0 1 := hskew 0 1
  have h20 : A 2 0 = -A 0 2 := hskew 0 2
  have h30 : A 3 0 = -A 0 3 := hskew 0 3
  have h21 : A 2 1 = -A 1 2 := hskew 1 2
  have h31 : A 3 1 = -A 1 3 := hskew 1 3
  have h32 : A 3 2 = -A 2 3 := hskew 2 3
  rw [det_fin_four, pfaffian4, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

theorem real_mass_det_theta_zero (M_u M_d : Matrix (Fin 3) (Fin 3) ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    let MC := fun M : Matrix (Fin 3) (Fin 3) ℝ => M.map (Complex.ofReal : ℝ → ℂ)
    let AC := A.map (Complex.ofReal : ℝ → ℂ)
    ((MC M_u).det * (MC M_d).det).im = 0 ∧
    (0 < M_u.det * M_d.det → Complex.arg ((MC M_u).det * (MC M_d).det) = 0) ∧
    (M_u.det * M_d.det < 0 → Complex.arg ((MC M_u).det * (MC M_d).det) = Real.pi) ∧
    (AC.det = ((pfaffian4 A ^ 2 : ℝ) : ℂ) ∧ 0 ≤ pfaffian4 A ^ 2 ∧
      Complex.arg AC.det = 0) := by
  intro MC AC
  have hdet3 : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (MC M).det = ((M.det : ℝ) : ℂ) := by
    intro M
    simp only [MC, Matrix.det_fin_three, Matrix.map_apply]
    push_cast; ring
  have hprod : (MC M_u).det * (MC M_d).det = ((M_u.det * M_d.det : ℝ) : ℂ) := by
    rw [hdet3 M_u, hdet3 M_d]
    push_cast; ring
  have hdiag : ∀ i : Fin 4, A i i = 0 := by
    intro i
    have hi := congrFun (congrFun hA i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
    linarith
  have hskew : ∀ i j : Fin 4, A j i = -A i j := by
    intro i j
    exact congrFun (congrFun hA i) j
  have hAdet : A.det = pfaffian4 A ^ 2 := skew4_det_eq_pfaffian_sq A hdiag hskew
  have hACdet : AC.det = ((pfaffian4 A ^ 2 : ℝ) : ℂ) := by
    have h4 : AC.det = ((A.det : ℝ) : ℂ) := by
      simp only [AC, det_fin_four, Matrix.map_apply]
      push_cast; ring
    rw [h4, hAdet]
  refine ⟨by rw [hprod, Complex.ofReal_im], fun hp => ?_, fun hn => ?_,
    hACdet, sq_nonneg _, ?_⟩
  · rw [hprod]; exact Complex.arg_ofReal_of_nonneg hp.le
  · rw [hprod]; exact Complex.arg_ofReal_of_neg hn
  · rw [hACdet]; exact Complex.arg_ofReal_of_nonneg (sq_nonneg _)

/-! ### Exact `4`-Wire PQ `U(1)_{v5}` Higgs Triple and Uniqueness (`CRY-355`, `BG §3B`) -/

def hu_12 : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, 0]
def hd_13 : Fin 8 → ℤ := ![-1, -1, -2, -3, -3, -2, -1, -1]
def phi_4 : Fin 8 → ℤ := ![ 2,  3,  4,  6,  5,  4,  2, 1]

theorem E8_PQ_higgs_triple_props :
    hu_12 ∈ e8Roots ∧ hd_13 ∈ e8Roots ∧ phi_4 ∈ e8Roots ∧
    hu_12 + hd_13 + phi_4 = 0 ∧
    (pair8 omega6 hu_12 = -2 ∧ pair8 omega6 hd_13 = -2 ∧ pair8 omega6 phi_4 = 4 ∧
      pair8 omega6 hu_12 + pair8 omega6 hd_13 + pair8 omega6 phi_4 = 0) ∧
    (qT3L hu_12 = -1 / 2 ∧ qY hu_12 = 1 / 2 ∧
     qT3L hd_13 = 1 / 2 ∧ qY hd_13 = -1 / 2 ∧
     qT3L phi_4 = 0 ∧ qY phi_4 = 0) := by
  have hr : hu_12 ∈ e8Roots ∧ hd_13 ∈ e8Roots ∧ phi_4 ∈ e8Roots ∧ hu_12 + hd_13 + phi_4 = 0 := by
    decide +kernel
  have hv : hu_12 5 = -2 ∧ hd_13 5 = -2 ∧ phi_4 5 = 4 := by decide +kernel
  have hT_z : EdgeAxes.twoT3 hu_12 = -1 ∧ EdgeAxes.twoT3 hd_13 = 1 ∧ EdgeAxes.twoT3 phi_4 = 0 := by
    decide +kernel
  have hY_z : EdgeAxes.sixY hu_12 = 3 ∧ EdgeAxes.sixY hd_13 = -3 ∧ EdgeAxes.sixY phi_4 = 0 := by
    decide +kernel
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ?_, ?_⟩
  · rw [pair8_omega6_eq, pair8_omega6_eq, pair8_omega6_eq, hv.1, hv.2.1, hv.2.2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [qT3L_eq_EdgeAxes, qT3L_eq_EdgeAxes, qT3L_eq_EdgeAxes,
      qY_eq_EdgeAxes, qY_eq_EdgeAxes, qY_eq_EdgeAxes,
      hT_z.1, hT_z.2.1, hT_z.2.2, hY_z.1, hY_z.2.1, hY_z.2.2]
    norm_num

/-- Uniqueness of `U(1)_{v5}` among all additive charges blind within `copy1` and generation-universal across `copy1..3`:
every such `φ : (Fin 8 → ℤ) →+ ℝ` vanishes identically on `Roof.node 0..4, 6, 7`, forcing `φ r = r 5 * φ (Roof.node 5)`. -/
theorem U1_v5_PQ_uniqueness (φ : (Fin 8 → ℤ) →+ ℝ) (c : ℝ)
    (hc1 : ∀ r ∈ EdgeAxes.copy1, φ r = c)
    (hc2 : ∀ r ∈ EdgeAxes.copy2, φ r = c)
    (hc3 : ∀ r ∈ EdgeAxes.copy3, φ r = c) :
    (∀ k : Fin 8, k ≠ 5 → φ (Roof.node k) = 0) ∧
    (∀ r : Fin 8 → ℤ, φ r = (r 5 : ℝ) * φ (Roof.node 5)) := by
  let w0a : Fin 8 → ℤ := ![1, 0, 1, 1, 1, 1, 0, 0]
  let w0b : Fin 8 → ℤ := ![0, 0, 1, 1, 1, 1, 0, 0]
  let w1a : Fin 8 → ℤ := ![0, 1, 0, 1, 1, 1, 0, 0]
  let w1b : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0]
  let w2a : Fin 8 → ℤ := ![0, 0, 1, 1, 1, 1, 0, 0]
  let w2b : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0]
  let w3a : Fin 8 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0]
  let w3b : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 1, 0, 0]
  let w4a : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 1, 0, 0]
  let w4b : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 0, 0]
  let w6a : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 1, 0]
  let w7a : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 1, 1, 1]
  have hmem :
      w0a ∈ EdgeAxes.copy1 ∧ w0b ∈ EdgeAxes.copy1 ∧
      w1a ∈ EdgeAxes.copy1 ∧ w1b ∈ EdgeAxes.copy1 ∧
      w2a ∈ EdgeAxes.copy1 ∧ w2b ∈ EdgeAxes.copy1 ∧
      w3a ∈ EdgeAxes.copy1 ∧ w3b ∈ EdgeAxes.copy1 ∧
      w4a ∈ EdgeAxes.copy1 ∧ w4b ∈ EdgeAxes.copy1 ∧
      w6a ∈ EdgeAxes.copy2 ∧ w7a ∈ EdgeAxes.copy3 := by decide +kernel
  have hdiff :
      w0a - w0b = Roof.node 0 ∧ w1a - w1b = Roof.node 1 ∧
      w2a - w2b = Roof.node 2 ∧ w3a - w3b = Roof.node 3 ∧
      w4a - w4b = Roof.node 4 ∧ w6a - w4b = Roof.node 6 ∧
      w7a - w6a = Roof.node 7 := by decide +kernel
  have hzero_k : ∀ k : Fin 8, k ≠ 5 → φ (Roof.node k) = 0 := by
    intro k hk
    have kill : ∀ a b : Fin 8 → ℤ, φ a = c → φ b = c → φ (a - b) = 0 := by
      intro a b ha hb; rw [map_sub, ha, hb, sub_self]
    fin_cases k
    · change φ (Roof.node 0) = 0; rw [← hdiff.1]; exact kill _ _ (hc1 _ hmem.1) (hc1 _ hmem.2.1)
    · change φ (Roof.node 1) = 0; rw [← hdiff.2.1]; exact kill _ _ (hc1 _ hmem.2.2.1) (hc1 _ hmem.2.2.2.1)
    · change φ (Roof.node 2) = 0; rw [← hdiff.2.2.1]; exact kill _ _ (hc1 _ hmem.2.2.2.2.1) (hc1 _ hmem.2.2.2.2.2.1)
    · change φ (Roof.node 3) = 0; rw [← hdiff.2.2.2.1]; exact kill _ _ (hc1 _ hmem.2.2.2.2.2.2.1) (hc1 _ hmem.2.2.2.2.2.2.2.1)
    · change φ (Roof.node 4) = 0; rw [← hdiff.2.2.2.2.1]; exact kill _ _ (hc1 _ hmem.2.2.2.2.2.2.2.2.1) (hc1 _ hmem.2.2.2.2.2.2.2.2.2.1)
    · exact absurd rfl hk
    · change φ (Roof.node 6) = 0; rw [← hdiff.2.2.2.2.2.1]; exact kill _ _ (hc2 _ hmem.2.2.2.2.2.2.2.2.2.2.1) (hc1 _ hmem.2.2.2.2.2.2.2.2.2.1)
    · change φ (Roof.node 7) = 0; rw [← hdiff.2.2.2.2.2.2]; exact kill _ _ (hc3 _ hmem.2.2.2.2.2.2.2.2.2.2.2) (hc2 _ hmem.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨hzero_k, fun r => ?_⟩
  have hr_sum : r = ∑ k : Fin 8, r k • Roof.node k := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Roof.node, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i
      (fun k _ hk => by simp [if_neg (Ne.symm hk)])
      (fun hi => (hi (Finset.mem_univ i)).elim), if_pos rfl]
  conv_lhs => rw [hr_sum, map_sum]
  rw [Finset.sum_eq_single (5 : Fin 8)]
  · rw [map_zsmul, zsmul_eq_mul]
  · intro k _ hk
    rw [map_zsmul, hzero_k k hk, smul_zero]
  · intro h5; exact (h5 (Finset.mem_univ (5 : Fin 8))).elim

/-- **Headline Theorem 4 (`StrongCP_RealChevalleyCP_And_UniqueU1v5_PecceiQuinn`, `CRY-355`, `shape, not a result`):**
Proves Chevalley reality involution on `B8`, `B_up`, `epsTits`,
`eps_up`, `cRoot8`, `chevalleyEta`; real mass-matrix `theta_QCD = 0` (`Im det = 0`, `arg = 0` or `π`) and nonnegative
`4 x 4` Majorana/skew Pfaffian square determinant; exact `4`-wire PQ Higgs triple `hu_12 + hd_13 + phi_4 = 0`,
uniqueness of `U(1)_{v5}` among copy-universal blind charges, and nonzero mixed PQ-QCD anomaly `2` per copy (`6` across
`3` copies; global PQ shift symmetry distinguished from gauged `U(1)` role per Hostile Read BG). -/
theorem StrongCP_RealChevalleyCP_And_UniqueU1v5_PecceiQuinn :
    (∀ a b : Fin 8 → ℤ,
      epsTits (-a) (-b) = epsTits a b ∧
      eps_up (-a) (-b) = eps_up a b ∧
      chevalleyEta (-a) = chevalleyEta a ∧
      cRoot8 (-a) = cRoot8 a ∧
      chevalleyEta a * chevalleyEta b * epsTits (-a) (-b) = epsTits a b * chevalleyEta (a + b)) ∧
    (∀ (M_u M_d : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ), Aᵀ = -A →
      let MC := fun M : Matrix (Fin 3) (Fin 3) ℝ => M.map (Complex.ofReal : ℝ → ℂ)
      let AC := A.map (Complex.ofReal : ℝ → ℂ)
      ((MC M_u).det * (MC M_d).det).im = 0 ∧
      (0 < M_u.det * M_d.det → Complex.arg ((MC M_u).det * (MC M_d).det) = 0) ∧
      (M_u.det * M_d.det < 0 → Complex.arg ((MC M_u).det * (MC M_d).det) = Real.pi) ∧
      (AC.det = ((pfaffian4 A ^ 2 : ℝ) : ℂ) ∧ 0 ≤ pfaffian4 A ^ 2 ∧ Complex.arg AC.det = 0)) ∧
    (hu_12 ∈ e8Roots ∧ hd_13 ∈ e8Roots ∧ phi_4 ∈ e8Roots ∧ hu_12 + hd_13 + phi_4 = 0 ∧
      pair8 omega6 hu_12 = -2 ∧ pair8 omega6 hd_13 = -2 ∧ pair8 omega6 phi_4 = 4 ∧
      qY hu_12 = 1 / 2 ∧ qY hd_13 = -1 / 2 ∧ qT3L phi_4 = 0 ∧ qY phi_4 = 0) ∧
    (∀ (φ : (Fin 8 → ℤ) →+ ℝ) (c : ℝ),
      (∀ r ∈ EdgeAxes.copy1, φ r = c) →
      (∀ r ∈ EdgeAxes.copy2, φ r = c) →
      (∀ r ∈ EdgeAxes.copy3, φ r = c) →
      ∀ r : Fin 8 → ℤ, φ r = (pair8 omega6 r : ℝ) * φ (Roof.node 5)) ∧
    (((EdgeAxes.copy1.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).map
        (fun r => (pair8 omega6 r : ℚ) / 6)).sum = 2 ∧
     ((copyList3.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).map
        (fun r => (pair8 omega6 r : ℚ) / 6)).sum = 6 ∧
     ((copyList4.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).map
        (fun r => (pair8 omega6 r : ℚ) / 6)).sum = 0 ∧
     (copyList3.map fun r => (pair8 omega6 r : ℚ) * qEM r ^ 2).sum = 16 ∧
     (copyList4.map fun r => (pair8 omega6 r : ℚ) * qEM r ^ 2).sum = 0 ∧
     (copyList3.map fun r => (pair8 omega6 r : ℚ) * qEM r ^ 2).sum /
       ((copyList3.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).map
          (fun r => (pair8 omega6 r : ℚ) / 6)).sum = 8 / 3) := by
  have h1 : ∀ a b : Fin 8 → ℤ,
      epsTits (-a) (-b) = epsTits a b ∧ eps_up (-a) (-b) = eps_up a b ∧
      chevalleyEta (-a) = chevalleyEta a ∧ cRoot8 (-a) = cRoot8 a ∧
      chevalleyEta a * chevalleyEta b * epsTits (-a) (-b) = epsTits a b * chevalleyEta (a + b) := by
    intro a b
    rcases chevalley_involution_universal a b with ⟨_, _, ha, hb, hc, hd, he⟩
    exact ⟨ha, hb, hc, hd, he⟩
  rcases E8_PQ_higgs_triple_props with ⟨hp1, hp2, hp3, hp4, ⟨hq1, hq2, hq3, _⟩, ⟨_, hsm2, _, hsm4, hsm5, hsm6⟩⟩
  have ha1 : ((EdgeAxes.copy1.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).map (fun r => r 5)).sum = 12 := by
    decide +kernel
  have ha3 : ((copyList3.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).map (fun r => r 5)).sum = 36 := by
    decide +kernel
  have ha4 : ((copyList4.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).map (fun r => r 5)).sum = 0 := by
    decide +kernel
  have hem3 : (copyList3.map fun r => r 5 * sixQ r ^ 2).sum = 576 := by
    decide +kernel
  have hem4 : (copyList4.map fun r => r 5 * sixQ r ^ 2).sum = 0 := by
    decide +kernel
  have hdiv6 : ∀ L : List (Fin 8 → ℤ),
      (L.map fun r => (pair8 omega6 r : ℚ) / 6).sum =
        (((L.map fun r => r 5).sum : ℤ) : ℚ) / 6 := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, pair8_omega6_eq]
      push_cast; ring
  have hdiv36 : ∀ L : List (Fin 8 → ℤ),
      (L.map fun r => (pair8 omega6 r : ℚ) * qEM r ^ 2).sum =
        (((L.map fun r => r 5 * sixQ r ^ 2).sum : ℤ) : ℚ) / 36 := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, pair8_omega6_eq, qEM_eq_sixQ]
      push_cast; ring
  refine ⟨h1, fun M_u M_d A hA => real_mass_det_theta_zero M_u M_d A hA,
    ⟨hp1, hp2, hp3, hp4, hq1, hq2, hq3, hsm2, hsm4, hsm5, hsm6⟩, ?_, ?_⟩
  · intro φ c hc1 hc2 hc3 r
    rw [pair8_omega6_eq]
    exact (U1_v5_PQ_uniqueness φ c hc1 hc2 hc3).2 r
  · simp only [hdiv6, hdiv36, ha1, ha3, ha4, hem3, hem4]
    norm_num



/-! ## Axiom verification -/

#print axioms StrongCP_RealChevalleyCP_And_UniqueU1v5_PecceiQuinn

end Physics.Particles.StrongCP
