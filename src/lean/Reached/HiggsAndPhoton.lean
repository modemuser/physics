import Mathlib
import Physics.SpaceTime.Core
import Reached.DiscreteMaxwellFCC
import Physics.SpaceTime.PauliAndOscillator
import Physics.Particles.WeinbergAngle

/-!
# The Higgs (`CRY-156`), The Photon (`CRY-151`), and Custodial `m_W / m_Z = cos(theta_W)`

**Records:** CRY-156, CRY-436, CRY-457
**Shows:**
- Proves the main results (E8_ewDoublet40_higgs24_lep16_census, Q_ew_kills_vH, M2_EW_eq, M2_EW_spectrum_and_custodial_rho, copy1_BMinusL_GJ_minus_three, HiggsEWSB_24Roots_MasslessPhoton_And_CustodialRhoOne, fin4_cases, e8 Roots norm Sq two) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DarkEnergyHiggsGenerationsAndQuantumDarwinism, Reached/HiggsAndPhoton, Reached/Photon] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.HiggsAndPhoton

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.Core
open Reached.DiscreteMaxwellFCC
open Physics.SpaceTime.PauliAndOscillator
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle

/-! ## §3 Higgs Doublets (`40 = 24 + 16`), Electroweak Symmetry Breaking, Massless Photon, Custodial `rho = 1`, and Georgi-Jarlskog `-3` (`CRY-156`, `CRY-151`, `CRY-352`, BG §3B note 3) -/

/-- All `40` `(1, 2, +-1/2)` electroweak doublet roots in `E_8`: color-blind (`c1 = c2 = 0`), `|T3L| = 1/2`, `|Y| = 1/2`. -/
def ewDoublet40 : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r =>
    decide (pair8 r (Roof.node 0) = 0 ∧ pair8 r (Roof.node 2) = 0 ∧
      (EdgeAxes.twoT3 r = 1 ∨ EdgeAxes.twoT3 r = -1) ∧
      (EdgeAxes.sixY r = 3 ∨ EdgeAxes.sixY r = -3))

/-- The `24` boson-like `(10, 6)` Higgs doublet roots inside `ewDoublet40` (`8` in `Slab 7`, `16` in `Slab 8`). -/
def higgs24 : List (Fin 8 → ℤ) :=
  ewDoublet40.filter fun r => decide ((r 5, r 6, r 7) ∈ tensTriples)

/-- The `16` chiral/mirror lepton doublet roots inside `ewDoublet40` (`4 x 16 + 4 x 16bar`). -/
def lep16 : List (Fin 8 → ℤ) :=
  ewDoublet40.filter fun r => decide (r ∈ copyList4 ∨ -r ∈ copyList4)

/-- The `6` upper `H^+` components (`T_{3L} = +1/2, Y = +1/2`) of the `6` `Y = +1/2` Higgs doublets in `E_8`. -/
def higgs24Pos6 : List (Fin 8 → ℤ) :=
  higgs24.filter fun r => decide (EdgeAxes.twoT3 r = 1 ∧ EdgeAxes.sixY r = 3)

theorem E8_ewDoublet40_higgs24_lep16_census :
    ewDoublet40.length = 40 ∧ higgs24.length = 24 ∧ lep16.length = 16 ∧
    (∀ r ∈ ewDoublet40, r ∈ higgs24 ↔ r ∉ lep16) ∧
    (∀ r ∈ ewDoublet40, qT3L r = 1 / 2 ∨ qT3L r = -1 / 2) ∧
    (∀ r ∈ ewDoublet40, qY r = 1 / 2 ∨ qY r = -1 / 2) ∧
    (higgs24.filter fun r => decide (r 6 ≠ 0 ∧ r 7 = 0)).length = 8 ∧
    (higgs24.filter fun r => decide (r 7 ≠ 0)).length = 16 ∧
    (∀ r ∈ higgs24, (r 6 ≠ 0 ∧ r 7 = 0 → r ∈ Slab 7) ∧ (r 7 ≠ 0 → r ∈ Slab 8)) ∧
    higgs24Pos6.length = 6 ∧
    (∀ r_up ∈ higgs24Pos6,
      let r_dn := r_up - Roof.node 1
      r_dn ∈ higgs24 ∧ EdgeAxes.twoT3 r_dn = -1 ∧ EdgeAxes.sixY r_dn = 3 ∧
      qEM r_up = 1 ∧ qEM r_dn = 0 ∧
      r_up + Roof.node 1 ∉ e8Roots ∧ r_dn - Roof.node 1 ∉ e8Roots ∧
      cRoot8 (Roof.node 1) * epsTits (-Roof.node 1) r_up * epsTits (Roof.node 1) r_dn = 1) := by
  have h40 : ewDoublet40.length = 40 := by decide +kernel
  have h24 : higgs24.length = 24 := by decide +kernel
  have h16 : lep16.length = 16 := by decide +kernel
  have hdisj : ∀ r ∈ ewDoublet40, r ∈ higgs24 ↔ r ∉ lep16 := by decide +kernel
  have hT_z : ∀ r ∈ ewDoublet40, EdgeAxes.twoT3 r = 1 ∨ EdgeAxes.twoT3 r = -1 := by decide +kernel
  have hY_z : ∀ r ∈ ewDoublet40, EdgeAxes.sixY r = 3 ∨ EdgeAxes.sixY r = -3 := by decide +kernel
  have hs7_len : (higgs24.filter fun r => decide (r 6 ≠ 0 ∧ r 7 = 0)).length = 8 := by decide +kernel
  have hs8_len : (higgs24.filter fun r => decide (r 7 ≠ 0)).length = 16 := by decide +kernel
  have hroot24 : ∀ r ∈ higgs24, r ∈ e8Roots := by decide +kernel
  have hp6_len : higgs24Pos6.length = 6 := by decide +kernel
  have hp6_prop : ∀ r_up ∈ higgs24Pos6,
      let r_dn := r_up - Roof.node 1
      r_dn ∈ higgs24 ∧ EdgeAxes.twoT3 r_dn = -1 ∧ EdgeAxes.sixY r_dn = 3 ∧
      EdgeAxes.twoT3 r_up = 1 ∧ EdgeAxes.sixY r_up = 3 ∧
      r_up + Roof.node 1 ∉ e8Roots ∧ r_dn - Roof.node 1 ∉ e8Roots ∧
      cRoot8 (Roof.node 1) * epsTits (-Roof.node 1) r_up * epsTits (Roof.node 1) r_dn = 1 := by
    decide +kernel
  refine ⟨h40, h24, h16, hdisj, ?_, ?_, hs7_len, hs8_len, ?_, hp6_len, ?_⟩
  · intro r hr
    rcases hT_z r hr with h | h <;> [left; right] <;>
      rw [qT3L_eq_EdgeAxes, h] <;> norm_num
  · intro r hr
    rcases hY_z r hr with h | h <;> [left; right] <;>
      rw [qY_eq_EdgeAxes, h] <;> norm_num
  · intro r hr
    have hroot : IsRoot E8 r := (mem_e8Roots_iff_isRoot r).mp (hroot24 r hr)
    refine ⟨?_, ?_⟩
    · rintro ⟨hr6, hr7⟩
      have hst7 : r ∈ Storey 7 := by
        refine ⟨hroot, fun j hj => ?_⟩
        have hj7 : j = 7 := by ext; omega
        subst hj7; exact hr7
      exact (mem_slab_iff 6 r).mpr ⟨hst7, hr6⟩
    · intro hr7
      have hst8 : r ∈ Storey 8 := ⟨hroot, fun j hj => by omega⟩
      exact (mem_slab_iff 7 r).mpr ⟨hst8, hr7⟩
  · intro r_up hru
    rcases hp6_prop r_up hru with ⟨hdn, htdn, hydn, htup, hyup, ha, hs, heps⟩
    have hqu : qEM r_up = 1 := by
      rw [qEM_eq_sixQ, sixQ, htup, hyup]; norm_num
    have hqd : qEM (r_up - Roof.node 1) = 0 := by
      rw [qEM_eq_sixQ, sixQ, htdn, hydn]; norm_num
    exact ⟨hdn, htdn, hydn, hqu, hqd, ha, hs, heps⟩

/-! ### Exact `ℂ^2` Higgs Doublet EWSB, Massless Photon, and Custodial `rho = 1` -/

/-- Exact `SU(2)_L x U(1)_Y` electroweak doublet generators `(T_1, T_2, T_3, Y)` on `ℂ^2`. -/
noncomputable def T_ew : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (1 / 2 : ℂ) • !![0, 1; 1, 0]
  | 1 => (1 / 2 : ℂ) • !![0, -Complex.I; Complex.I, 0]
  | 2 => (1 / 2 : ℂ) • !![1, 0; 0, -1]
  | 3 => (1 / 2 : ℂ) • !![1, 0; 0, 1]

/-- Electric charge operator `Q = T_3 + Y` on `ℂ^2`: diagonal `(1, 0)`. -/
noncomputable def Q_ew : Matrix (Fin 2) (Fin 2) ℂ := T_ew 2 + T_ew 3

/-- Neutral Higgs vacuum expectation vector `vH v = ![0, v]` in `ℂ^2`. -/
def vH (v : ℝ) : Fin 2 → ℂ := ![0, (v : ℂ)]

/-- Coupling vector `![g, g, g, g']` on `Fin 4`. -/
def gVec (g gp : ℝ) : Fin 4 → ℝ := ![g, g, g, gp]

/-- Electroweak gauge-boson mass-squared matrix `M^2_{ab} = (1/2) Re ⟨vH | {g_a T_a, g_b T_b} | vH⟩`. -/
noncomputable def M2_EW (g gp v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    (1 / 2 : ℝ) *
      (cInner (vH v) ((gVec g gp a : ℂ) • T_ew a *ᵥ ((gVec g gp b : ℂ) • T_ew b *ᵥ vH v)) +
       cInner (vH v) ((gVec g gp b : ℂ) • T_ew b *ᵥ ((gVec g gp a : ℂ) • T_ew a *ᵥ vH v))).re

def A_vec (g gp : ℝ) : Fin 4 → ℝ := ![0, 0, gp, g]
def Z_vec (g gp : ℝ) : Fin 4 → ℝ := ![0, 0, g, -gp]

theorem Q_ew_kills_vH (v : ℝ) : Q_ew = !![1, 0; 0, 0] ∧ Q_ew *ᵥ vH v = 0 := by
  have hQ : Q_ew = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_ew, T_ew, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  refine ⟨hQ, ?_⟩
  rw [hQ]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, vH, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]

theorem M2_EW_eq (g gp v : ℝ) :
    M2_EW g gp v = (v ^ 2 / 4 : ℝ) •
      !![g ^ 2, 0, 0, 0;
         0, g ^ 2, 0, 0;
         0, 0, g ^ 2, -g * gp;
         0, 0, -g * gp, gp ^ 2] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [M2_EW, cInner, vH, T_ew, gVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      Complex.I_sq] <;>
    ring

theorem M2_EW_spectrum_and_custodial_rho (g gp v : ℝ) :
    let eW1 : Fin 4 → ℝ := ![1, 0, 0, 0]
    let eW2 : Fin 4 → ℝ := ![0, 1, 0, 0]
    let mW2 : ℝ := g ^ 2 * v ^ 2 / 4
    let mZ2 : ℝ := (g ^ 2 + gp ^ 2) * v ^ 2 / 4
    let cos2 : ℝ := g ^ 2 / (g ^ 2 + gp ^ 2)
    M2_EW g gp v *ᵥ eW1 = mW2 • eW1 ∧
    M2_EW g gp v *ᵥ eW2 = mW2 • eW2 ∧
    M2_EW g gp v *ᵥ A_vec g gp = 0 ∧
    M2_EW g gp v *ᵥ Z_vec g gp = mZ2 • Z_vec g gp ∧
    A_vec g gp ⬝ᵥ Z_vec g gp = 0 ∧
    (0 < g → 0 < gp → v ≠ 0 →
      mW2 / (mZ2 * cos2) = 1 ∧
      Real.sqrt mW2 / Real.sqrt mZ2 = Real.sqrt cos2 ∧
      (gp ^ 2 / g ^ 2 = 3 / 5 → cos2 = 5 / 8 ∧ Real.sqrt mW2 / Real.sqrt mZ2 = Real.sqrt (5 / 8))) := by
  intro eW1 eW2 mW2 mZ2 cos2
  have hw1 : M2_EW g gp v *ᵥ eW1 = mW2 • eW1 := by
    rw [M2_EW_eq]
    ext i; fin_cases i <;>
      simp [eW1, mW2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> ring
  have hw2 : M2_EW g gp v *ᵥ eW2 = mW2 • eW2 := by
    rw [M2_EW_eq]
    ext i; fin_cases i <;>
      simp [eW2, mW2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> ring
  have hA : M2_EW g gp v *ᵥ A_vec g gp = 0 := by
    rw [M2_EW_eq]
    ext i; fin_cases i <;>
      simp [A_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> ring
  have hZ : M2_EW g gp v *ᵥ Z_vec g gp = mZ2 • Z_vec g gp := by
    rw [M2_EW_eq]
    ext i; fin_cases i <;>
      simp [Z_vec, mZ2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> ring
  have horth : A_vec g gp ⬝ᵥ Z_vec g gp = 0 := by
    simp [A_vec, Z_vec, dotProduct, Fin.sum_univ_four]; ring
  refine ⟨hw1, hw2, hA, hZ, horth, fun hg hgp hv => ?_⟩
  have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
  have hgp2 : 0 < gp ^ 2 := sq_pos_of_pos hgp
  have hsum_pos : 0 < g ^ 2 + gp ^ 2 := by linarith
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hcos_pos : 0 < cos2 := div_pos hg2 hsum_pos
  have hmZ_pos : 0 < mZ2 := by dsimp only [mZ2]; positivity
  have hmW_nonneg : 0 ≤ mW2 := by dsimp only [mW2]; positivity
  have hrho : mW2 / (mZ2 * cos2) = 1 := by
    dsimp only [mW2, mZ2, cos2]
    field_simp [hsum_pos.ne', hg2.ne', hv2.ne']
  have hsqrt : Real.sqrt mW2 / Real.sqrt mZ2 = Real.sqrt cos2 := by
    have hmW_eq : mW2 = mZ2 * cos2 := by
      rw [← one_mul (mZ2 * cos2), ← hrho, div_mul_cancel₀ _ (mul_pos hmZ_pos hcos_pos).ne']
    rw [hmW_eq, Real.sqrt_mul hmZ_pos.le, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr hmZ_pos)]
  refine ⟨hrho, hsqrt, fun hratio => ?_⟩
  have hcos58 : cos2 = 5 / 8 := by
    dsimp only [cos2]
    have hgp_eq : gp ^ 2 = (3 / 5 : ℝ) * g ^ 2 := by
      calc gp ^ 2 = (gp ^ 2 / g ^ 2) * g ^ 2 := by field_simp [hg2.ne']
      _ = (3 / 5 : ℝ) * g ^ 2 := by rw [hratio]
    rw [hgp_eq]
    field_simp [hg2.ne']
    norm_num
  exact ⟨hcos58, by rw [hsqrt, hcos58]⟩

/-- `copy1` `(B - L)` Georgi-Jarlskog ratio `-3` between left-handed charged leptons (`isSpecies 2`)
and down quarks (`isSpecies 6`), matching the `SO(10)` `126bar` Yukawa channel (`E10_RealRoot_SO10_126_WeylDescent`). -/
theorem copy1_BMinusL_GJ_minus_three :
    (∀ r ∈ EdgeAxes.copy1, isSpecies 2 r = true → qBL r = -1 ∧ qBLhalf r = -1 / 2) ∧
    (∀ r ∈ EdgeAxes.copy1, isSpecies 6 r = true → qBL r = 1 / 3 ∧ qBLhalf r = 1 / 6) ∧
    (∀ r_e ∈ EdgeAxes.copy1, ∀ r_d ∈ EdgeAxes.copy1,
      isSpecies 2 r_e = true → isSpecies 6 r_d = true → qBL r_e / qBL r_d = -3) := by
  have he : ∀ r ∈ EdgeAxes.copy1, isSpecies 2 r = true → EdgeAxes.hml3 r = -3 := by decide +kernel
  have hd : ∀ r ∈ EdgeAxes.copy1, isSpecies 6 r = true → EdgeAxes.hml3 r = 1 := by decide +kernel
  have hbl_eq : ∀ r : Fin 8 → ℤ, qBL r = (EdgeAxes.hml3 r : ℚ) / 3 := fun r =>
    (pairQ_charges_eq r).2.2.1
  have heQ : ∀ r ∈ EdgeAxes.copy1, isSpecies 2 r = true → qBL r = -1 ∧ qBLhalf r = -1 / 2 := by
    intro r hr hs
    have h1 : qBL r = -1 := by rw [hbl_eq, he r hr hs]; norm_num
    exact ⟨h1, by rw [qBLhalf_eq, h1]⟩
  have hdQ : ∀ r ∈ EdgeAxes.copy1, isSpecies 6 r = true → qBL r = 1 / 3 ∧ qBLhalf r = 1 / 6 := by
    intro r hr hs
    have h1 : qBL r = 1 / 3 := by rw [hbl_eq, hd r hr hs]; norm_num
    exact ⟨h1, by rw [qBLhalf_eq, h1]; norm_num⟩
  refine ⟨heQ, hdQ, fun r_e hre r_d hrd hse hsd => ?_⟩
  rw [(heQ r_e hre hse).1, (hdQ r_d hrd hsd).1]
  norm_num

/-- **Headline Theorem 3 (`HiggsEWSB_24Roots_MasslessPhoton_And_CustodialRhoOne`, `CRY-156`, `CRY-151`, `CRY-352`, `shape, not a result`):**
Proves `40 = 24 + 16` `(1, 2, +-1/2)`
census (`8` in `Slab 7` + `16` in `Slab 8`), exact `6` `Y = +1/2` Higgs doublets, exact `ℂ^2` EWSB mass matrix with
massless photon `A_vec`, custodial `rho = 1` (`m_W / m_Z = sqrt(5/8)` at `gp^2/g^2 = 3/5`), links to `FCC12` transverse
`2` TT photon modes and `H_HO` bosonic mode quantization, and `copy1` `(B - L)` GJ ratio `-3`. -/
theorem HiggsEWSB_24Roots_MasslessPhoton_And_CustodialRhoOne :
    (ewDoublet40.length = 40 ∧ higgs24.length = 24 ∧ lep16.length = 16 ∧
      (∀ r ∈ ewDoublet40, r ∈ higgs24 ↔ r ∉ lep16) ∧
      (higgs24.filter fun r => decide (r 6 ≠ 0 ∧ r 7 = 0)).length = 8 ∧
      (higgs24.filter fun r => decide (r 7 ≠ 0)).length = 16 ∧
      (∀ r ∈ higgs24, (r 6 ≠ 0 ∧ r 7 = 0 → r ∈ Slab 7) ∧ (r 7 ≠ 0 → r ∈ Slab 8)) ∧
      higgs24Pos6.length = 6 ∧
      (∀ r_up ∈ higgs24Pos6,
        let r_dn := r_up - Roof.node 1
        r_dn ∈ higgs24 ∧ qEM r_up = 1 ∧ qEM r_dn = 0 ∧
        r_up + Roof.node 1 ∉ e8Roots ∧ r_dn - Roof.node 1 ∉ e8Roots ∧
        cRoot8 (Roof.node 1) * epsTits (-Roof.node 1) r_up * epsTits (Roof.node 1) r_dn = 1)) ∧
    (∀ v : ℝ, Q_ew *ᵥ vH v = 0) ∧
    (∀ (g gp v : ℝ),
      M2_EW g gp v = (v ^ 2 / 4 : ℝ) •
        !![g ^ 2, 0, 0, 0; 0, g ^ 2, 0, 0; 0, 0, g ^ 2, -g * gp; 0, 0, -g * gp, gp ^ 2] ∧
      M2_EW g gp v *ᵥ A_vec g gp = 0 ∧
      M2_EW g gp v *ᵥ Z_vec g gp = ((g ^ 2 + gp ^ 2) * v ^ 2 / 4 : ℝ) • Z_vec g gp ∧
      A_vec g gp ⬝ᵥ Z_vec g gp = 0) ∧
    (∀ (g gp v : ℝ), 0 < g → 0 < gp → v ≠ 0 →
      (g ^ 2 * v ^ 2 / 4) / (((g ^ 2 + gp ^ 2) * v ^ 2 / 4) * (g ^ 2 / (g ^ 2 + gp ^ 2))) = 1 ∧
      Real.sqrt (g ^ 2 * v ^ 2 / 4) / Real.sqrt ((g ^ 2 + gp ^ 2) * v ^ 2 / 4) =
        Real.sqrt (g ^ 2 / (g ^ 2 + gp ^ 2)) ∧
      (gp ^ 2 / g ^ 2 = 3 / 5 →
        g ^ 2 / (g ^ 2 + gp ^ 2) = 5 / 8 ∧
        Real.sqrt (g ^ 2 * v ^ 2 / 4) / Real.sqrt ((g ^ 2 + gp ^ 2) * v ^ 2 / 4) = Real.sqrt (5 / 8))) ∧
    ((∀ {R : Type} [CommRing R] (A : FCC12 → Fin 12 → R) (φ : FCC12 → R) (x : FCC12)
        {e1 e2 e3 : Fin 12}, IsFccTri e1 e2 e3 →
        curlTriFCC (fun u e => A u e + d0FCC φ u e) x e1 e2 e3 = curlTriFCC A x e1 e2 e3) ∧
      (∀ k : ℚ,
        curlA3Mat 0 0 k *ᵥ ePlus5 = k • eCross5 ∧
        curlA3Mat 0 0 k *ᵥ eCross5 = (-k) • ePlus5 ∧
        curlA3Mat 0 0 k *ᵥ eLong5 = 0) ∧
      (∀ (ω : ℝ) (n : ℕ),
        H_HO ω (fockKet n) = ((ω * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • fockKet n ∧
        ω * (((n + 1 : ℕ) : ℝ) + 1 / 2) - ω * ((n : ℝ) + 1 / 2) = ω)) ∧
    (∀ r_e ∈ EdgeAxes.copy1, ∀ r_d ∈ EdgeAxes.copy1,
      isSpecies 2 r_e = true → isSpecies 6 r_d = true → qBL r_e / qBL r_d = -3) := by
  rcases E8_ewDoublet40_higgs24_lep16_census with
    ⟨h40, h24, h16, hdisj, _, _, hs7, hs8, hslabs, hp6, hp6p⟩
  rcases CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes with ⟨hMaxw, _, hTT⟩
  have hHO := CleanCrystal_HarmonicOscillator_BosonicFockLadder_And_Cl10FermionicOscillator.2.1
  refine ⟨⟨h40, h24, h16, hdisj, hs7, hs8, hslabs, hp6, ?_⟩, fun v => (Q_ew_kills_vH v).2,
    fun g gp v => ?_, fun g gp v hg hgp hv => ?_, ⟨hMaxw.2.2.2.1, ?_, ?_⟩, copy1_BMinusL_GJ_minus_three.2.2⟩
  · intro r_up hru
    rcases hp6p r_up hru with ⟨hdn, _, _, hqu, hqd, ha, hs, heps⟩
    exact ⟨hdn, hqu, hqd, ha, hs, heps⟩
  · rcases M2_EW_spectrum_and_custodial_rho g gp v with ⟨_, _, hA, hZ, _⟩
    exact ⟨M2_EW_eq g gp v, hA, hZ, (M2_EW_spectrum_and_custodial_rho g gp v).2.2.2.2.1⟩
  · exact (M2_EW_spectrum_and_custodial_rho g gp v).2.2.2.2.2 hg hgp hv
  · intro k
    rcases hTT k with ⟨_, _, ⟨he1, he2, _⟩, _, hl, _, _⟩
    exact ⟨he1, he2, hl⟩
  · intro ω n
    exact ⟨(hHO ω).2.2.2.1 n, (hHO ω).2.2.2.2.1 n⟩



/-! ## §4 Exact `E_8` Yang-Mills Higgs Quartic Potential, Cartan `4/5 + 6/5` Split, `36`-Pair Two-Higgs Classification, & Flavon Portal (`shape, not a result`) -/

/-! ### §4.1 `E_8` Chevalley Root Signs, Cocycle Identities, and Complex Norm Helpers -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma e8Roots_normSq_two : ∀ r ∈ e8Roots, pair8 r r = 2 := by
  decide +kernel

private lemma e8Roots_neg : ∀ r ∈ e8Roots, -r ∈ e8Roots := by
  decide +kernel

private lemma zero_not_mem_e8Roots : (0 : Fin 8 → ℤ) ∉ e8Roots := by
  decide +kernel

private lemma cRoot8_neg (a : Fin 8 → ℤ) : cRoot8 (-a) = cRoot8 a := by
  unfold cRoot8
  have hs : (∑ i : Fin 8, (-a) i) = -(∑ i : Fin 8, a i) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  have hiff : (-(∑ i : Fin 8, a i)) % 2 = 0 ↔ (∑ i : Fin 8, a i) % 2 = 0 := by omega
  simp only [hs, hiff]

private lemma cRoot8_sq (a : Fin 8 → ℤ) : cRoot8 a * cRoot8 a = 1 := by
  unfold cRoot8
  split_ifs <;> norm_num

private lemma cRoot8_add (a b : Fin 8 → ℤ) : cRoot8 (a + b) = -(cRoot8 a * cRoot8 b) := by
  unfold cRoot8
  have hs : ∑ i : Fin 8, (a + b) i = (∑ i : Fin 8, a i) + (∑ i : Fin 8, b i) := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [hs]
  set sa := ∑ i : Fin 8, a i
  set sb := ∑ i : Fin 8, b i
  by_cases ha : sa % 2 = 0 <;> by_cases hb : sb % 2 = 0
  · have hab : (sa + sb) % 2 = 0 := by omega
    simp only [ha, hb, hab, ite_true]
    norm_num
  · have hab : (sa + sb) % 2 ≠ 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false]
    norm_num
  · have hab : (sa + sb) % 2 ≠ 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false]
    norm_num
  · have hab : (sa + sb) % 2 = 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false]
    norm_num

private lemma epsTits_neg_neg (a b : Fin 8 → ℤ) : epsTits (-a) (-b) = epsTits a b := by
  have hB : TitsShift.B8 (-a) (-b) = TitsShift.B8 a b := by
    simp only [TitsShift.B8, Pi.neg_apply]; ring
  unfold epsTits; rw [hB]

private lemma epsTits_skew_of_add_mem {a b : Fin 8 → ℤ}
    (ha : a ∈ e8Roots) (hb : b ∈ e8Roots) (hab : a + b ∈ e8Roots) :
    epsTits b a = -epsTits a b := by
  have hqa : q8 a = 2 := (pair8_self a).symm.trans (e8Roots_normSq_two a ha)
  have hqb : q8 b = 2 := (pair8_self b).symm.trans (e8Roots_normSq_two b hb)
  have hqab : q8 (a + b) = 2 := (pair8_self (a + b)).symm.trans (e8Roots_normSq_two (a + b) hab)
  have hadd := q8_add a b
  have hpair : pair8 a b = -1 := by linarith
  have hmod := TitsShift.B8_add_comm_mod2 a b
  rw [hpair] at hmod
  have hne : ((-1 : ℤ) : ZMod 2) ≠ 0 := by decide
  by_cases ha2 : TitsShift.B8 a b % 2 = 0 <;> by_cases hb2 : TitsShift.B8 b a % 2 = 0
  · exfalso
    have hd : (2 : ℤ) ∣ TitsShift.B8 a b + TitsShift.B8 b a :=
      ⟨TitsShift.B8 a b / 2 + TitsShift.B8 b a / 2, by omega⟩
    exact hne (hmod.symm.trans (TitsShift.zmod2_int_even hd))
  · unfold epsTits
    simp only [ha2, hb2, ite_true, ite_false]
  · unfold epsTits
    simp only [ha2, hb2, ite_true, ite_false]
    norm_num
  · exfalso
    have hd : (2 : ℤ) ∣ TitsShift.B8 a b + TitsShift.B8 b a :=
      ⟨TitsShift.B8 a b / 2 + TitsShift.B8 b a / 2 + 1, by omega⟩
    exact hne (hmod.symm.trans (TitsShift.zmod2_int_even hd))

private lemma e8Roots_add_self_not_mem {a : Fin 8 → ℤ} (ha : a ∈ e8Roots) : a + a ∉ e8Roots := by
  intro haa
  have hqa : q8 a = 2 := (pair8_self a).symm.trans (e8Roots_normSq_two a ha)
  have hpaa : pair8 a a = 2 := e8Roots_normSq_two a ha
  have hq2a : q8 (a + a) = 2 := (pair8_self (a + a)).symm.trans (e8Roots_normSq_two (a + a) haa)
  have hadd := q8_add a a
  linarith

private lemma e8Roots_ne_neg {a : Fin 8 → ℤ} (ha : a ∈ e8Roots) : a ≠ -a := by
  intro h
  have h0 : a + a = 0 := by
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    omega
  have hp0 : pair8 (a + a) (a + a) = 0 := by
    rw [h0]; simp [pair8]
  have hqa : q8 a = 2 := (pair8_self a).symm.trans (e8Roots_normSq_two a ha)
  have hq2a : q8 (a + a) = 8 := by rw [q8_add, pair8_self, hqa]; ring
  rw [pair8_self, hq2a] at hp0
  omega

private lemma star_mul_self_C (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private lemma mul_star_self_C (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_C]

private lemma normSq_real_add_I (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-! ### §4.2 Exact `E_8` Chevalley Lie Algebra `E8AlgElem`, Polarization, and Yang-Mills Quartic -/

/-- Element `∑ i, h i • H_i + ∑ (r, c) ∈ terms, c • E_r` of the complexified `E_8` Chevalley Lie algebra. -/
structure E8AlgElem where
  h : Fin 8 → ℂ
  terms : List ((Fin 8 → ℤ) × ℂ)

/-- Zero element of `E8AlgElem`. -/
def e8Zero : E8AlgElem where
  h := 0
  terms := []

/-- Root-pair bracket `[ca • E_a, cb • E_b]` when `a + b ∈ e8Roots`. -/
def e8RootPairBracket (a : Fin 8 → ℤ) (ca : ℂ) (b : Fin 8 → ℤ) (cb : ℂ) : List ((Fin 8 → ℤ) × ℂ) :=
  if a + b ∈ e8Roots then [(a + b, (epsTits a b : ℂ) * ca * cb)] else []

/-- Exact `E_8` Chevalley Lie bracket `[X, Y]` with `[E_a, E_{-a}] = cRoot8 a • H_a` and `[E_a, E_b] = epsTits a b • E_{a+b}` (bilinearity, skew-symmetry, and `dag`-compatibility are proved in §4.2; Jacobi identity is not separately formalized here). -/
def e8Bracket (X Y : E8AlgElem) : E8AlgElem where
  h i := (X.terms.map fun p =>
    (Y.terms.map fun q =>
      if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) * (p.1 i : ℂ) else 0).sum).sum
  terms :=
    (Y.terms.map fun q =>
      (q.1, (∑ i : Fin 8, X.h i * ((E8lit *ᵥ q.1) i : ℂ)) * q.2)) ++
    (X.terms.map fun p =>
      (p.1, -(∑ i : Fin 8, Y.h i * ((E8lit *ᵥ p.1) i : ℂ)) * p.2)) ++
    (X.terms.flatMap fun p => Y.terms.flatMap fun q => e8RootPairBracket p.1 p.2 q.1 q.2)

/-- Exact Chevalley Hermitian conjugation `E_a^dag = cRoot8 a • E_{-a}`, `H_i^dag = H_i`. -/
def e8Dag (X : E8AlgElem) : E8AlgElem where
  h i := star (X.h i)
  terms := X.terms.map fun p => (-p.1, (cRoot8 p.1 : ℂ) * star p.2)

/-- Addition in `E8AlgElem`. -/
def e8Add (X Y : E8AlgElem) : E8AlgElem where
  h := X.h + Y.h
  terms := X.terms ++ Y.terms

/-- Complex scalar multiplication in `E8AlgElem`. -/
def e8Smul (c : ℂ) (X : E8AlgElem) : E8AlgElem where
  h := c • X.h
  terms := X.terms.map fun p => (p.1, c * p.2)

/-- Negation in `E8AlgElem`. -/
def e8Neg (X : E8AlgElem) : E8AlgElem := e8Smul (-1) X

/-- Subtraction in `E8AlgElem`. -/
def e8Sub (X Y : E8AlgElem) : E8AlgElem := e8Add X (e8Neg Y)

/-- Exact `E_8` Killing-normalized bilinear form `B(X, Y)` (`B(H_i, H_j) = E8lit i j`, `B(E_a, E_{-a}) = cRoot8 a`; symmetry, bilinearity, and `dag`-compatibility are proved in §4.2; general ad-invariance is not separately formalized here). -/
def e8KillingB (X Y : E8AlgElem) : ℂ :=
  (∑ i : Fin 8, X.h i * ∑ j : Fin 8, (E8lit i j : ℂ) * Y.h j) +
  (X.terms.map fun p =>
    (Y.terms.map fun q =>
      if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) else 0).sum).sum

/-- Net coefficient of root `r` in `X.terms`. -/
def e8Coeff (X : E8AlgElem) (r : Fin 8 → ℤ) : ℂ :=
  (X.terms.map fun p => if p.1 = r then p.2 else 0).sum

/-- Equivalence of `E8AlgElem`s having identical Cartan parts and net root coefficients. -/
def E8Eq (X Y : E8AlgElem) : Prop :=
  X.h = Y.h ∧ ∀ r : Fin 8 → ℤ, e8Coeff X r = e8Coeff Y r

/-- Root-validity predicate ensuring all root terms lie in `e8Roots`. -/
def ValidE8Roots (X : E8AlgElem) : Prop :=
  ∀ p ∈ X.terms, p.1 ∈ e8Roots

/-- First Hermitian component `Phi_1 = (1/2)(H + H^dag)` of a complex scalar field `H`. -/
noncomputable def e8Phi1 (H : E8AlgElem) : E8AlgElem :=
  e8Smul (1 / 2 : ℂ) (e8Add H (e8Dag H))

/-- Second Hermitian component `Phi_2 = (1/(2i))(H - H^dag)` of a complex scalar field `H`. -/
noncomputable def e8Phi2 (H : E8AlgElem) : E8AlgElem :=
  e8Smul (1 / (2 * Complex.I)) (e8Sub H (e8Dag H))

/-- Unordered distinct pairs `{(a_i, a_j) | i < j}` of elements from a list. -/
def pairsSym {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ pairsSym xs

/-- Exact `E_8` Yang-Mills quartic potential `-g^2 ∑_{a < b} Re B([Phi_a, Phi_b], [Phi_a, Phi_b])`. -/
def V_YM_planes (g : ℝ) (L : List E8AlgElem) : ℝ :=
  -g ^ 2 * ((pairsSym L).map fun p => (e8KillingB (e8Bracket p.1 p.2) (e8Bracket p.1 p.2)).re).sum

private lemma E8Eq.refl (X : E8AlgElem) : E8Eq X X := ⟨rfl, fun _ => rfl⟩
private lemma E8Eq.symm {X Y : E8AlgElem} (h : E8Eq X Y) : E8Eq Y X := ⟨h.1.symm, fun r => (h.2 r).symm⟩
private lemma E8Eq.trans {X Y Z : E8AlgElem} (h1 : E8Eq X Y) (h2 : E8Eq Y Z) : E8Eq X Z :=
  ⟨h1.1.trans h2.1, fun r => (h1.2 r).trans (h2.2 r)⟩

private lemma valid_e8Dag {X : E8AlgElem} (hX : ValidE8Roots X) : ValidE8Roots (e8Dag X) := by
  intro p hp
  simp only [e8Dag, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact e8Roots_neg q.1 (hX q hq)

private lemma e8Dag_dag (X : E8AlgElem) : e8Dag (e8Dag X) = X := by
  cases X with
  | mk h terms =>
    simp only [e8Dag, List.map_map]
    congr 1
    · ext i; simp
    · induction terms with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, Function.comp_apply] at ih ⊢
        refine congrArg₂ List.cons ?_ ih
        ext
        · simp
        · simp only [cRoot8_neg, star_mul', star_star]
          have hc : ((cRoot8 p.1 : ℂ) * ((cRoot8 p.1 : ℂ) * p.2)) = p.2 := by
            have hsq : ((cRoot8 p.1 : ℂ) * (cRoot8 p.1 : ℂ)) = 1 := by
              exact_mod_cast cRoot8_sq p.1
            calc (cRoot8 p.1 : ℂ) * ((cRoot8 p.1 : ℂ) * p.2)
                = ((cRoot8 p.1 : ℂ) * (cRoot8 p.1 : ℂ)) * p.2 := by ring
              _ = p.2 := by rw [hsq, one_mul]
          simpa only [Complex.star_def, map_intCast] using hc

private lemma list_sum_comm {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → ℂ) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
    (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l2 with
    | nil => simp
    | cons b bs ih2 =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih2]
      ring

private lemma list_sum_map_congr {α : Type*} (l : List α) (f g : α → ℂ)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private lemma list_sum_map_smul {α : Type*} (c : ℂ) (l : List α) (f : α → ℂ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_neg {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_star_sum {α : Type*} (l : List α) (f : α → ℂ) :
    star (l.map f).sum = (l.map fun x => star (f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, star_add, ih]

private lemma e8Coeff_zero (r : Fin 8 → ℤ) : e8Coeff e8Zero r = 0 := by
  simp [e8Coeff, e8Zero]

private lemma e8Coeff_add (X Y : E8AlgElem) (r : Fin 8 → ℤ) :
    e8Coeff (e8Add X Y) r = e8Coeff X r + e8Coeff Y r := by
  simp [e8Coeff, e8Add, List.map_append, List.sum_append]

private lemma e8Coeff_smul (c : ℂ) (X : E8AlgElem) (r : Fin 8 → ℤ) :
    e8Coeff (e8Smul c X) r = c * e8Coeff X r := by
  simp only [e8Coeff, e8Smul, List.map_map, Function.comp_def]
  rw [← list_sum_map_smul c X.terms]
  refine list_sum_map_congr X.terms _ _ fun p _ => ?_
  by_cases hp : p.1 = r
  · simp only [hp, ite_true]
  · simp only [hp, ite_false, mul_zero]

private lemma e8Coeff_neg (X : E8AlgElem) (r : Fin 8 → ℤ) :
    e8Coeff (e8Neg X) r = -e8Coeff X r := by
  unfold e8Neg; rw [e8Coeff_smul]; ring

private lemma e8Coeff_sub (X Y : E8AlgElem) (r : Fin 8 → ℤ) :
    e8Coeff (e8Sub X Y) r = e8Coeff X r - e8Coeff Y r := by
  unfold e8Sub; rw [e8Coeff_add, e8Coeff_neg]; ring

private lemma e8Coeff_dag (X : E8AlgElem) (r : Fin 8 → ℤ) :
    e8Coeff (e8Dag X) r = (cRoot8 r : ℂ) * star (e8Coeff X (-r)) := by
  simp only [e8Coeff, e8Dag, List.map_map, Function.comp_def, list_star_sum,
    ← list_sum_map_smul]
  refine list_sum_map_congr X.terms _ _ fun p _ => ?_
  have heq : (-p.1 = r) ↔ (p.1 = -r) :=
    ⟨fun h => by rw [← neg_neg p.1, h], fun h => by rw [h, neg_neg]⟩
  split_ifs with h1 h2 h2
  · have hp : p.1 = -r := h2
    rw [hp, cRoot8_neg]
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · simp

private lemma list_sum_rootPair_eq (t : List ((Fin 8 → ℤ) × ℂ)) (a : Fin 8 → ℤ) (c : ℂ) :
    (t.map fun q => if a = -q.1 then c * q.2 * (cRoot8 a : ℂ) else 0).sum =
      c * (cRoot8 a : ℂ) * (t.map fun q => if q.1 = -a then q.2 else 0).sum := by
  rw [← list_sum_map_smul]
  refine list_sum_map_congr t _ _ fun q _ => ?_
  have heq : (a = -q.1) ↔ (q.1 = -a) :=
    ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · ring

private lemma e8KillingB_eq_coeff (X Y : E8AlgElem) :
    e8KillingB X Y =
      (∑ i : Fin 8, X.h i * ∑ j : Fin 8, (E8lit i j : ℂ) * Y.h j) +
      (X.terms.map fun p => p.2 * (cRoot8 p.1 : ℂ) * e8Coeff Y (-p.1)).sum := by
  unfold e8KillingB e8Coeff
  congr 1
  exact list_sum_map_congr X.terms _ _ fun p _ => list_sum_rootPair_eq Y.terms p.1 p.2

private lemma e8KillingB_symm (X Y : E8AlgElem) : e8KillingB X Y = e8KillingB Y X := by
  unfold e8KillingB
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : E8lit i j = E8lit j i := by
      have hs := congrFun (congrFun (by decide : E8litᵀ = E8lit) j) i
      simpa [Matrix.transpose_apply] using hs
    rw [hij]
    ring
  · rw [list_sum_comm]
    refine list_sum_map_congr Y.terms _ _ fun q _ => list_sum_map_congr X.terms _ _ fun p _ => ?_
    have heq : (p.1 = -q.1) ↔ (q.1 = -p.1) :=
      ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
    split_ifs with h1 h2 h2
    · rw [h1, cRoot8_neg]; ring
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · rfl

private lemma e8KillingB_congr_right {X Y Y' : E8AlgElem} (h : E8Eq Y Y') :
    e8KillingB X Y = e8KillingB X Y' := by
  rw [e8KillingB_eq_coeff, e8KillingB_eq_coeff, h.1]
  congr 1
  refine list_sum_map_congr X.terms _ _ fun p _ => ?_
  rw [h.2 (-p.1)]

private lemma e8KillingB_congr_left {X X' Y : E8AlgElem} (h : E8Eq X X') :
    e8KillingB X Y = e8KillingB X' Y := by
  rw [e8KillingB_symm X Y, e8KillingB_congr_right h, e8KillingB_symm]

private lemma e8KillingB_congr {X X' Y Y' : E8AlgElem} (hX : E8Eq X X') (hY : E8Eq Y Y') :
    e8KillingB X Y = e8KillingB X' Y' :=
  (e8KillingB_congr_left hX).trans (e8KillingB_congr_right hY)

private lemma e8KillingB_add_left (X1 X2 Y : E8AlgElem) :
    e8KillingB (e8Add X1 X2) Y = e8KillingB X1 Y + e8KillingB X2 Y := by
  simp only [e8KillingB, e8Add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    List.map_append, List.sum_append]
  ring

private lemma e8KillingB_add_right (X Y1 Y2 : E8AlgElem) :
    e8KillingB X (e8Add Y1 Y2) = e8KillingB X Y1 + e8KillingB X Y2 := by
  rw [e8KillingB_symm, e8KillingB_add_left, e8KillingB_symm X Y1, e8KillingB_symm X Y2]

private lemma e8KillingB_smul_left (c : ℂ) (X Y : E8AlgElem) :
    e8KillingB (e8Smul c X) Y = c * e8KillingB X Y := by
  simp only [e8KillingB, e8Smul, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ i : Fin 8, (c * X.h i) * ∑ j : Fin 8, (E8lit i j : ℂ) * Y.h j) =
      c * ∑ i : Fin 8, X.h i * ∑ j : Fin 8, (E8lit i j : ℂ) * Y.h j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ((X.terms.map fun p => (p.1, c * p.2)).map fun p =>
      (Y.terms.map fun q => if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) else 0).sum).sum =
      c * (X.terms.map fun p =>
        (Y.terms.map fun q => if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) else 0).sum).sum := by
    simp only [List.map_map, Function.comp_def]
    rw [← list_sum_map_smul]
    refine list_sum_map_congr X.terms _ _ fun p _ => ?_
    rw [← list_sum_map_smul]
    refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
    split_ifs <;> ring
  rw [h1, h2, mul_add]

private lemma e8KillingB_smul_right (c : ℂ) (X Y : E8AlgElem) :
    e8KillingB X (e8Smul c Y) = c * e8KillingB X Y := by
  rw [e8KillingB_symm, e8KillingB_smul_left, e8KillingB_symm]

private lemma e8KillingB_neg_left (X Y : E8AlgElem) :
    e8KillingB (e8Neg X) Y = -e8KillingB X Y := by
  unfold e8Neg; rw [e8KillingB_smul_left]; ring

private lemma e8KillingB_neg_right (X Y : E8AlgElem) :
    e8KillingB X (e8Neg Y) = -e8KillingB X Y := by
  unfold e8Neg; rw [e8KillingB_smul_right]; ring

private lemma e8KillingB_sub_left (X1 X2 Y : E8AlgElem) :
    e8KillingB (e8Sub X1 X2) Y = e8KillingB X1 Y - e8KillingB X2 Y := by
  unfold e8Sub; rw [e8KillingB_add_left, e8KillingB_neg_left]; ring

private lemma e8KillingB_sub_right (X Y1 Y2 : E8AlgElem) :
    e8KillingB X (e8Sub Y1 Y2) = e8KillingB X Y1 - e8KillingB X Y2 := by
  unfold e8Sub; rw [e8KillingB_add_right, e8KillingB_neg_right]; ring

private lemma e8KillingB_zero_left (Y : E8AlgElem) : e8KillingB e8Zero Y = 0 := by
  simp [e8KillingB, e8Zero]

private lemma e8KillingB_zero_right (X : E8AlgElem) : e8KillingB X e8Zero = 0 := by
  rw [e8KillingB_symm, e8KillingB_zero_left]

private lemma list_sum_cartan_coeff (t : List ((Fin 8 → ℤ) × ℂ)) (h : Fin 8 → ℂ) (r : Fin 8 → ℤ) :
    ((t.map fun q => (q.1, (∑ i : Fin 8, h i * ((E8lit *ᵥ q.1) i : ℂ)) * q.2)).map
      fun p => if p.1 = r then p.2 else 0).sum =
      (∑ i : Fin 8, h i * ((E8lit *ᵥ r) i : ℂ)) * (t.map fun q => if q.1 = r then q.2 else 0).sum := by
  simp only [List.map_map, Function.comp_def]
  rw [← list_sum_map_smul]
  refine list_sum_map_congr t _ _ fun q _ => ?_
  by_cases hq : q.1 = r
  · simp only [hq, ite_true]
  · simp only [hq, ite_false, mul_zero]

private lemma list_sum_cartan_neg_coeff (t : List ((Fin 8 → ℤ) × ℂ)) (h : Fin 8 → ℂ) (r : Fin 8 → ℤ) :
    ((t.map fun p => (p.1, -(∑ i : Fin 8, h i * ((E8lit *ᵥ p.1) i : ℂ)) * p.2)).map
      fun s => if s.1 = r then s.2 else 0).sum =
      -(∑ i : Fin 8, h i * ((E8lit *ᵥ r) i : ℂ)) * (t.map fun p => if p.1 = r then p.2 else 0).sum := by
  simp only [List.map_map, Function.comp_def]
  rw [← list_sum_map_smul]
  refine list_sum_map_congr t _ _ fun p _ => ?_
  by_cases hp : p.1 = r
  · simp only [hp, ite_true]
  · simp only [hp, ite_false, mul_zero]

private lemma list_sum_rootPair_coeff (tX tY : List ((Fin 8 → ℤ) × ℂ)) (r : Fin 8 → ℤ) :
    ((tX.flatMap fun p => tY.flatMap fun q => e8RootPairBracket p.1 p.2 q.1 q.2).map
      fun s => if s.1 = r then s.2 else 0).sum =
      (tX.map fun p => (tY.map fun q =>
        if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum := by
  induction tX with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    clear ih
    induction tY with
    | nil => simp
    | cons q qs ih2 =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih2]
      congr 1
      unfold e8RootPairBracket
      by_cases hmem : p.1 + q.1 ∈ e8Roots
      · simp only [hmem, ite_true, true_and, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      · simp only [hmem, ite_false, false_and, List.map_nil, List.sum_nil]

private lemma e8Coeff_bracket (X Y : E8AlgElem) (r : Fin 8 → ℤ) :
    e8Coeff (e8Bracket X Y) r =
      (∑ i : Fin 8, X.h i * ((E8lit *ᵥ r) i : ℂ)) * e8Coeff Y r -
      (∑ i : Fin 8, Y.h i * ((E8lit *ᵥ r) i : ℂ)) * e8Coeff X r +
      (X.terms.map fun p => (Y.terms.map fun q =>
        if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum := by
  unfold e8Coeff e8Bracket
  simp only [List.map_append, List.sum_append, add_assoc]
  rw [list_sum_cartan_coeff, list_sum_cartan_neg_coeff, list_sum_rootPair_coeff]
  ring

private lemma e8Bracket_add_left (X1 X2 Y : E8AlgElem) :
    E8Eq (e8Bracket (e8Add X1 X2) Y) (e8Add (e8Bracket X1 Y) (e8Bracket X2 Y)) := by
  constructor
  · ext i
    simp only [e8Bracket, e8Add, Pi.add_apply, List.map_append, List.sum_append]
  · intro r
    rw [e8Coeff_add, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_add]
    simp only [e8Add, Pi.add_apply, add_mul, Finset.sum_add_distrib, List.map_append, List.sum_append]
    ring

private lemma e8Bracket_add_right (X Y1 Y2 : E8AlgElem) :
    E8Eq (e8Bracket X (e8Add Y1 Y2)) (e8Add (e8Bracket X Y1) (e8Bracket X Y2)) := by
  constructor
  · ext i
    simp only [e8Bracket, e8Add, Pi.add_apply]
    rw [← list_sum_map_add]
    refine list_sum_map_congr X.terms _ _ fun p _ => ?_
    simp only [List.map_append, List.sum_append]
  · intro r
    rw [e8Coeff_add, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_add]
    simp only [e8Add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsum : (X.terms.map fun p => ((Y1.terms ++ Y2.terms).map fun q =>
        if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum =
        (X.terms.map fun p => (Y1.terms.map fun q =>
          if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum +
        (X.terms.map fun p => (Y2.terms.map fun q =>
          if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum := by
      rw [← list_sum_map_add]
      refine list_sum_map_congr X.terms _ _ fun p _ => ?_
      simp only [List.map_append, List.sum_append]
    rw [hsum]; ring

private lemma e8Bracket_smul_left (c : ℂ) (X Y : E8AlgElem) :
    E8Eq (e8Bracket (e8Smul c X) Y) (e8Smul c (e8Bracket X Y)) := by
  constructor
  · ext i
    simp only [e8Bracket, e8Smul, Pi.smul_apply, smul_eq_mul, List.map_map, Function.comp_def]
    rw [← list_sum_map_smul]
    refine list_sum_map_congr X.terms _ _ fun p _ => ?_
    rw [← list_sum_map_smul]
    refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
    split_ifs <;> ring
  · intro r
    rw [e8Coeff_smul, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_smul]
    simp only [e8Smul, Pi.smul_apply, smul_eq_mul]
    have hL1 : (∑ i : Fin 8, (c * X.h i) * ((E8lit *ᵥ r) i : ℂ)) =
        c * ∑ i : Fin 8, X.h i * ((E8lit *ᵥ r) i : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have ht3 : ((X.terms.map fun p => (p.1, c * p.2)).map fun p => (Y.terms.map fun q =>
        if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum =
        c * (X.terms.map fun p => (Y.terms.map fun q =>
          if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum := by
      simp only [List.map_map, Function.comp_def]
      rw [← list_sum_map_smul]
      refine list_sum_map_congr X.terms _ _ fun p _ => ?_
      rw [← list_sum_map_smul]
      refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
      split_ifs <;> ring
    rw [hL1, ht3]; ring

private lemma e8Bracket_smul_right (c : ℂ) (X Y : E8AlgElem) :
    E8Eq (e8Bracket X (e8Smul c Y)) (e8Smul c (e8Bracket X Y)) := by
  constructor
  · ext i
    simp only [e8Bracket, e8Smul, Pi.smul_apply, smul_eq_mul, List.map_map, Function.comp_def]
    rw [← list_sum_map_smul]
    refine list_sum_map_congr X.terms _ _ fun p _ => ?_
    rw [← list_sum_map_smul]
    refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
    split_ifs <;> ring
  · intro r
    rw [e8Coeff_smul, e8Coeff_bracket, e8Coeff_bracket, e8Coeff_smul]
    simp only [e8Smul, Pi.smul_apply, smul_eq_mul]
    have hR2 : (∑ i : Fin 8, (c * Y.h i) * ((E8lit *ᵥ r) i : ℂ)) =
        c * ∑ i : Fin 8, Y.h i * ((E8lit *ᵥ r) i : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have ht3 : (X.terms.map fun p => ((Y.terms.map fun q => (q.1, c * q.2)).map fun q =>
        if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum =
        c * (X.terms.map fun p => (Y.terms.map fun q =>
          if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum := by
      rw [← list_sum_map_smul]
      refine list_sum_map_congr X.terms _ _ fun p _ => ?_
      simp only [List.map_map, Function.comp_def]
      rw [← list_sum_map_smul]
      refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
      split_ifs <;> ring
    rw [hR2, ht3]; ring

private lemma E8Eq_add {X1 X2 Y1 Y2 : E8AlgElem} (h1 : E8Eq X1 X2) (h2 : E8Eq Y1 Y2) :
    E8Eq (e8Add X1 Y1) (e8Add X2 Y2) :=
  ⟨by ext i; simp only [e8Add, Pi.add_apply, congrFun h1.1 i, congrFun h2.1 i],
   fun r => by rw [e8Coeff_add, e8Coeff_add, h1.2 r, h2.2 r]⟩

private lemma E8Eq_smul {c : ℂ} {X1 X2 : E8AlgElem} (h : E8Eq X1 X2) :
    E8Eq (e8Smul c X1) (e8Smul c X2) :=
  ⟨by ext i; simp only [e8Smul, Pi.smul_apply, smul_eq_mul, congrFun h.1 i],
   fun r => by rw [e8Coeff_smul, e8Coeff_smul, h.2 r]⟩

private lemma E8Eq_smul_smul (a b : ℂ) (X : E8AlgElem) :
    E8Eq (e8Smul a (e8Smul b X)) (e8Smul (a * b) X) :=
  ⟨by ext i; simp only [e8Smul, Pi.smul_apply, smul_eq_mul]; ring,
   fun r => by rw [e8Coeff_smul, e8Coeff_smul, e8Coeff_smul]; ring⟩

private lemma E8Eq_neg {X1 X2 : E8AlgElem} (h : E8Eq X1 X2) :
    E8Eq (e8Neg X1) (e8Neg X2) := E8Eq_smul h

private lemma E8Eq_sub {X1 X2 Y1 Y2 : E8AlgElem} (h1 : E8Eq X1 X2) (h2 : E8Eq Y1 Y2) :
    E8Eq (e8Sub X1 Y1) (e8Sub X2 Y2) := E8Eq_add h1 (E8Eq_neg h2)

private lemma e8Bracket_neg_left (X Y : E8AlgElem) :
    E8Eq (e8Bracket (e8Neg X) Y) (e8Neg (e8Bracket X Y)) :=
  e8Bracket_smul_left (-1) X Y

private lemma e8Bracket_neg_right (X Y : E8AlgElem) :
    E8Eq (e8Bracket X (e8Neg Y)) (e8Neg (e8Bracket X Y)) :=
  e8Bracket_smul_right (-1) X Y

private lemma e8Bracket_sub_left (X1 X2 Y : E8AlgElem) :
    E8Eq (e8Bracket (e8Sub X1 X2) Y) (e8Sub (e8Bracket X1 Y) (e8Bracket X2 Y)) :=
  (e8Bracket_add_left X1 (e8Neg X2) Y).trans (E8Eq_add (E8Eq.refl _) (e8Bracket_neg_left X2 Y))

private lemma e8Bracket_sub_right (X Y1 Y2 : E8AlgElem) :
    E8Eq (e8Bracket X (e8Sub Y1 Y2)) (e8Sub (e8Bracket X Y1) (e8Bracket X Y2)) :=
  (e8Bracket_add_right X Y1 (e8Neg Y2)).trans (E8Eq_add (E8Eq.refl _) (e8Bracket_neg_right X Y2))

private lemma list_starRingEnd_sum {α : Type*} (l : List α) (f : α → ℂ) :
    starRingEnd ℂ (l.map f).sum = (l.map fun x => starRingEnd ℂ (f x)).sum :=
  list_star_sum l f

private lemma e8Bracket_skew {X Y : E8AlgElem} (hX : ValidE8Roots X) (hY : ValidE8Roots Y) :
    E8Eq (e8Bracket X Y) (e8Neg (e8Bracket Y X)) := by
  constructor
  · ext i
    simp only [e8Neg, e8Smul, Pi.smul_apply, smul_eq_mul, e8Bracket]
    rw [list_sum_comm Y.terms X.terms, ← list_sum_map_smul]
    refine list_sum_map_congr X.terms _ _ fun p _ => ?_
    rw [← list_sum_map_smul]
    refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
    have heq : (p.1 = -q.1) ↔ (q.1 = -p.1) :=
      ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
    split_ifs with h1 h2 h2
    · rw [h1, cRoot8_neg]; simp only [Pi.neg_apply, Int.cast_neg]; ring
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · ring
  · intro r
    rw [e8Coeff_neg, e8Coeff_bracket, e8Coeff_bracket]
    have hsum : (X.terms.map fun p => (Y.terms.map fun q =>
        if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum =
        -(Y.terms.map fun q => (X.terms.map fun p =>
          if q.1 + p.1 ∈ e8Roots ∧ q.1 + p.1 = r then (epsTits q.1 p.1 : ℂ) * q.2 * p.2 else 0).sum).sum := by
      rw [list_sum_comm Y.terms X.terms, ← list_sum_map_neg]
      refine list_sum_map_congr X.terms _ _ fun p hp => ?_
      rw [← list_sum_map_neg]
      refine list_sum_map_congr Y.terms _ _ fun q hq => ?_
      have hcomm : p.1 + q.1 = q.1 + p.1 := add_comm p.1 q.1
      split_ifs with h1 h2 h2
      · have hsk : epsTits q.1 p.1 = -epsTits p.1 q.1 :=
          epsTits_skew_of_add_mem (hX p hp) (hY q hq) h1.1
        rw [hsk]; push_cast; ring
      · exact absurd (by rwa [← hcomm]) h2
      · exact absurd (by rwa [hcomm]) h1
      · ring
    rw [hsum]; ring

private lemma e8Bracket_self_zero {X : E8AlgElem} (hX : ValidE8Roots X) :
    E8Eq (e8Bracket X X) e8Zero := by
  have hsk := e8Bracket_skew hX hX
  constructor
  · ext i
    have hi := congrFun hsk.1 i
    simp only [e8Neg, e8Smul, Pi.smul_apply, smul_eq_mul, e8Zero, Pi.zero_apply] at hi ⊢
    linear_combination (1 / 2 : ℂ) * hi
  · intro r
    have hr := hsk.2 r
    rw [e8Coeff_neg] at hr
    rw [e8Coeff_zero]
    linear_combination (1 / 2 : ℂ) * hr

private lemma e8Bracket_dag (X Y : E8AlgElem) :
    E8Eq (e8Dag (e8Bracket X Y)) (e8Neg (e8Bracket (e8Dag X) (e8Dag Y))) := by
  constructor
  · ext i
    simp only [e8Dag, e8Neg, e8Smul, Pi.smul_apply, smul_eq_mul, e8Bracket, List.map_map,
      Function.comp_def]
    rw [list_star_sum, ← list_sum_map_smul]
    refine list_sum_map_congr X.terms _ _ fun p _ => ?_
    rw [list_star_sum, ← list_sum_map_smul]
    refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
    have heq : (p.1 = -q.1) ↔ (-p.1 = -(-q.1)) :=
      ⟨fun h => by rw [h], fun h => by simpa using congrArg Neg.neg h⟩
    split_ifs with h1 h2 h2
    · simp only [h1, neg_neg, cRoot8_neg, Complex.star_def, Pi.neg_apply, Int.cast_neg,
        map_mul, map_neg, map_intCast]
      have hc : ((cRoot8 q.1 : ℂ) * (cRoot8 q.1 : ℂ)) = 1 := by exact_mod_cast cRoot8_sq q.1
      have hhc : ((cRoot8 q.1 : ℂ) ^ 3) = (cRoot8 q.1 : ℂ) := by
        calc ((cRoot8 q.1 : ℂ) ^ 3) = ((cRoot8 q.1 : ℂ) * (cRoot8 q.1 : ℂ)) * (cRoot8 q.1 : ℂ) := by ring
          _ = (cRoot8 q.1 : ℂ) := by rw [hc, one_mul]
      have hgoal : -(starRingEnd ℂ p.2 * starRingEnd ℂ q.2 * (cRoot8 q.1 : ℂ) * (q.1 i : ℂ)) =
          -((cRoot8 q.1 : ℂ) ^ 3 * starRingEnd ℂ p.2 * starRingEnd ℂ q.2 * (q.1 i : ℂ)) := by
        rw [hhc]; ring
      calc starRingEnd ℂ p.2 * starRingEnd ℂ q.2 * (cRoot8 q.1 : ℂ) * -(q.1 i : ℂ)
          = -(starRingEnd ℂ p.2 * starRingEnd ℂ q.2 * (cRoot8 q.1 : ℂ) * (q.1 i : ℂ)) := by ring
        _ = -((cRoot8 q.1 : ℂ) ^ 3 * starRingEnd ℂ p.2 * starRingEnd ℂ q.2 * (q.1 i : ℂ)) := hgoal
        _ = (-1 : ℂ) * ((cRoot8 q.1 : ℂ) * starRingEnd ℂ p.2 * ((cRoot8 q.1 : ℂ) * starRingEnd ℂ q.2) *
              (cRoot8 q.1 : ℂ) * (q.1 i : ℂ)) := by ring
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h2) h1
    · simp
  · intro r
    rw [e8Coeff_dag, e8Coeff_neg, e8Coeff_bracket, e8Coeff_bracket]
    simp only [Complex.star_def, map_add, map_sub, map_mul, map_sum, map_intCast]
    have hmul_c : (cRoot8 r : ℂ) * (∑ i : Fin 8, starRingEnd ℂ (X.h i) * (-(E8lit *ᵥ r) i : ℂ)) *
        starRingEnd ℂ (e8Coeff Y (-r)) =
        -(∑ i : Fin 8, starRingEnd ℂ (X.h i) * ((E8lit *ᵥ r) i : ℂ)) * e8Coeff (e8Dag Y) r := by
      rw [e8Coeff_dag]
      simp only [Complex.star_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib,
        mul_neg, neg_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hmul_c2 : (cRoot8 r : ℂ) * (∑ i : Fin 8, starRingEnd ℂ (Y.h i) * (-(E8lit *ᵥ r) i : ℂ)) *
        starRingEnd ℂ (e8Coeff X (-r)) =
        -(∑ i : Fin 8, starRingEnd ℂ (Y.h i) * ((E8lit *ᵥ r) i : ℂ)) * e8Coeff (e8Dag X) r := by
      rw [e8Coeff_dag]
      simp only [Complex.star_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib,
        mul_neg, neg_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hEr : ∀ (h : Fin 8 → ℂ), (∑ i : Fin 8, starRingEnd ℂ (h i) * ((E8lit *ᵥ (-r)) i : ℂ)) =
        ∑ i : Fin 8, starRingEnd ℂ (h i) * (-(E8lit *ᵥ r) i : ℂ) := by
      intro h; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg]
    have hE1 : ((cRoot8 r : ℂ) * ((∑ i : Fin 8, starRingEnd ℂ (X.h i) * ((E8lit *ᵥ (-r)) i : ℂ)) *
        starRingEnd ℂ (e8Coeff Y (-r)))) =
        -(∑ i : Fin 8, (e8Dag X).h i * ((E8lit *ᵥ r) i : ℂ)) * e8Coeff (e8Dag Y) r := by
      rw [hEr, ← mul_assoc, hmul_c]
      simp [e8Dag]
    have hE2 : ((cRoot8 r : ℂ) * ((∑ i : Fin 8, starRingEnd ℂ (Y.h i) * ((E8lit *ᵥ (-r)) i : ℂ)) *
        starRingEnd ℂ (e8Coeff X (-r)))) =
        -(∑ i : Fin 8, (e8Dag Y).h i * ((E8lit *ᵥ r) i : ℂ)) * e8Coeff (e8Dag X) r := by
      rw [hEr, ← mul_assoc, hmul_c2]
      simp [e8Dag]
    have hE3 : (cRoot8 r : ℂ) * (starRingEnd ℂ) (X.terms.map fun p => (Y.terms.map fun q =>
        if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = -r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum =
        -((e8Dag X).terms.map fun p => ((e8Dag Y).terms.map fun q =>
          if p.1 + q.1 ∈ e8Roots ∧ p.1 + q.1 = r then (epsTits p.1 q.1 : ℂ) * p.2 * q.2 else 0).sum).sum := by
      simp only [e8Dag, List.map_map, Function.comp_def]
      rw [list_starRingEnd_sum, ← list_sum_map_smul, ← list_sum_map_neg]
      refine list_sum_map_congr X.terms _ _ fun p _ => ?_
      rw [list_starRingEnd_sum, ← list_sum_map_smul, ← list_sum_map_neg]
      refine list_sum_map_congr Y.terms _ _ fun q _ => ?_
      have heq : (p.1 + q.1 = -r) ↔ (-p.1 + -q.1 = r) := by
        constructor <;> intro h <;> ext i <;>
          have hi := congrFun h i <;> simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢ <;> omega
      have hnegsum : -(p.1 + q.1) = -p.1 + -q.1 := by ext i; simp; ring
      have hmem_iff : (p.1 + q.1 ∈ e8Roots) ↔ (-p.1 + -q.1 ∈ e8Roots) := by
        constructor
        · intro h; rw [← hnegsum]; exact e8Roots_neg _ h
        · intro h
          have h2 : -(-p.1 + -q.1) = p.1 + q.1 := by ext i; simp; ring
          rw [← h2]; exact e8Roots_neg _ h
      split_ifs with h1 h2 h2
      · have hcr : cRoot8 r = -(cRoot8 p.1 * cRoot8 q.1) := by
          have hr_eq : r = -(p.1 + q.1) := by rw [h1.2, neg_neg]
          rw [hr_eq, cRoot8_neg, cRoot8_add]
        rw [hcr, epsTits_neg_neg]
        simp only [Complex.star_def, map_mul, map_intCast]
        push_cast; ring
      · exact absurd ⟨hmem_iff.mp h1.1, heq.mp h1.2⟩ h2
      · exact absurd ⟨hmem_iff.mpr h2.1, heq.mpr h2.2⟩ h1
      · simp
    rw [mul_add, mul_sub, hE1, hE2, hE3]
    ring

private lemma E8Eq_neg_neg (X : E8AlgElem) : E8Eq (e8Neg (e8Neg X)) X := by
  constructor
  · ext i; simp only [e8Neg, e8Smul, Pi.smul_apply, smul_eq_mul]; ring
  · intro r; rw [e8Coeff_neg, e8Coeff_neg]; ring

private lemma e8Phi_self_sq (H : E8AlgElem) (hH : ValidE8Roots H) :
    e8KillingB (e8Bracket (e8Phi1 H) (e8Phi2 H)) (e8Bracket (e8Phi1 H) (e8Phi2 H)) =
      -(1 / 4 : ℂ) * e8KillingB (e8Bracket H (e8Dag H)) (e8Bracket H (e8Dag H)) := by
  have hdH : ValidE8Roots (e8Dag H) := valid_e8Dag hH
  have h11 : E8Eq (e8Bracket H H) e8Zero := e8Bracket_self_zero hH
  have h22 : E8Eq (e8Bracket (e8Dag H) (e8Dag H)) e8Zero := e8Bracket_self_zero hdH
  have h21 : E8Eq (e8Bracket (e8Dag H) H) (e8Neg (e8Bracket H (e8Dag H))) := e8Bracket_skew hdH hH
  have hraw : E8Eq (e8Bracket (e8Add H (e8Dag H)) (e8Sub H (e8Dag H)))
      (e8Smul (-2 : ℂ) (e8Bracket H (e8Dag H))) := by
    have hsplit : E8Eq (e8Bracket (e8Add H (e8Dag H)) (e8Sub H (e8Dag H)))
        (e8Add (e8Sub (e8Bracket H H) (e8Bracket H (e8Dag H)))
          (e8Sub (e8Bracket (e8Dag H) H) (e8Bracket (e8Dag H) (e8Dag H)))) :=
      (e8Bracket_add_left H (e8Dag H) (e8Sub H (e8Dag H))).trans
        (E8Eq_add (e8Bracket_sub_right H H (e8Dag H)) (e8Bracket_sub_right (e8Dag H) H (e8Dag H)))
    refine hsplit.trans ?_
    constructor
    · ext i
      have hi11 := congrFun h11.1 i
      have hi22 := congrFun h22.1 i
      have hi21 := congrFun h21.1 i
      simp only [e8Add, e8Sub, e8Neg, e8Smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        e8Zero, Pi.zero_apply] at hi11 hi22 hi21 ⊢
      rw [hi11, hi22, hi21]; ring
    · intro r
      have hr11 := h11.2 r; rw [e8Coeff_zero] at hr11
      have hr22 := h22.2 r; rw [e8Coeff_zero] at hr22
      have hr21 := h21.2 r; rw [e8Coeff_neg] at hr21
      rw [e8Coeff_add, e8Coeff_sub, e8Coeff_sub, e8Coeff_smul, hr11, hr22, hr21]; ring
  have hphi : E8Eq (e8Bracket (e8Phi1 H) (e8Phi2 H))
      (e8Smul (Complex.I / 2) (e8Bracket H (e8Dag H))) := by
    unfold e8Phi1 e8Phi2
    refine (e8Bracket_smul_left (1 / 2 : ℂ) (e8Add H (e8Dag H))
      (e8Smul (1 / (2 * Complex.I)) (e8Sub H (e8Dag H)))).trans ?_
    refine (E8Eq_smul (e8Bracket_smul_right (1 / (2 * Complex.I)) (e8Add H (e8Dag H)) (e8Sub H (e8Dag H)))).trans ?_
    refine (E8Eq_smul_smul (1 / 2 : ℂ) (1 / (2 * Complex.I)) _).trans ?_
    refine (E8Eq_smul hraw).trans ?_
    refine (E8Eq_smul_smul ((1 / 2 : ℂ) * (1 / (2 * Complex.I))) (-2 : ℂ) _).trans ?_
    have hcoeff : ((1 / 2 : ℂ) * (1 / (2 * Complex.I))) * (-2 : ℂ) = Complex.I / 2 := by
      calc ((1 / 2 : ℂ) * (1 / (2 * Complex.I))) * (-2 : ℂ)
          = (-1 / 2 : ℂ) / Complex.I := by ring
        _ = ((Complex.I * Complex.I) / 2) / Complex.I := by rw [Complex.I_mul_I]
        _ = Complex.I / 2 := by field_simp [Complex.I_ne_zero]
    rw [hcoeff]
    exact E8Eq.refl _
  rw [e8KillingB_congr hphi hphi, e8KillingB_smul_left, e8KillingB_smul_right]
  have hI2 : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4 : ℂ) := by
    calc (Complex.I / 2) * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
      _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [← mul_assoc, hI2]

private lemma e8Phi_cross_sum (H1 H2 : E8AlgElem) :
    e8KillingB (e8Bracket (e8Phi1 H1) (e8Phi1 H2)) (e8Bracket (e8Phi1 H1) (e8Phi1 H2)) +
    e8KillingB (e8Bracket (e8Phi1 H1) (e8Phi2 H2)) (e8Bracket (e8Phi1 H1) (e8Phi2 H2)) +
    e8KillingB (e8Bracket (e8Phi2 H1) (e8Phi1 H2)) (e8Bracket (e8Phi2 H1) (e8Phi1 H2)) +
    e8KillingB (e8Bracket (e8Phi2 H1) (e8Phi2 H2)) (e8Bracket (e8Phi2 H1) (e8Phi2 H2)) =
      -(1 / 2 : ℂ) * (e8KillingB (e8Bracket H1 H2) (e8Dag (e8Bracket H1 H2)) +
        e8KillingB (e8Bracket H1 (e8Dag H2)) (e8Dag (e8Bracket H1 (e8Dag H2)))) := by
  set A := e8Bracket H1 H2
  set B := e8Bracket H1 (e8Dag H2)
  have hdag12 : E8Eq (e8Bracket (e8Dag H1) (e8Dag H2)) (e8Neg (e8Dag A)) :=
    (E8Eq_neg_neg _).symm.trans (E8Eq_neg (e8Bracket_dag H1 H2).symm)
  have hdag1d2 : E8Eq (e8Bracket (e8Dag H1) H2) (e8Neg (e8Dag B)) := by
    have h0 := e8Bracket_dag H1 (e8Dag H2)
    rw [e8Dag_dag] at h0
    exact (E8Eq_neg_neg _).symm.trans (E8Eq_neg h0.symm)
  have hexp_11 : E8Eq (e8Bracket (e8Phi1 H1) (e8Phi1 H2))
      (e8Smul (1 / 4 : ℂ) (e8Add (e8Add A B) (e8Add (e8Neg (e8Dag B)) (e8Neg (e8Dag A))))) := by
    unfold e8Phi1
    refine (e8Bracket_smul_left (1 / 2 : ℂ) (e8Add H1 (e8Dag H1)) (e8Smul (1 / 2 : ℂ) (e8Add H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul (e8Bracket_smul_right (1 / 2 : ℂ) (e8Add H1 (e8Dag H1)) (e8Add H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul_smul (1 / 2 : ℂ) (1 / 2 : ℂ) (e8Bracket (e8Add H1 (e8Dag H1)) (e8Add H2 (e8Dag H2)))).trans ?_
    have hcoeff : ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (1 / 4 : ℂ) := by norm_num
    rw [hcoeff]
    refine E8Eq_smul ?_
    refine (e8Bracket_add_left H1 (e8Dag H1) (e8Add H2 (e8Dag H2))).trans ?_
    exact E8Eq_add (e8Bracket_add_right H1 H2 (e8Dag H2))
      ((e8Bracket_add_right (e8Dag H1) H2 (e8Dag H2)).trans (E8Eq_add hdag1d2 hdag12))
  have hexp_12 : E8Eq (e8Bracket (e8Phi1 H1) (e8Phi2 H2))
      (e8Smul (1 / (4 * Complex.I)) (e8Add (e8Sub A B) (e8Sub (e8Neg (e8Dag B)) (e8Neg (e8Dag A))))) := by
    unfold e8Phi1 e8Phi2
    refine (e8Bracket_smul_left (1 / 2 : ℂ) (e8Add H1 (e8Dag H1))
      (e8Smul (1 / (2 * Complex.I)) (e8Sub H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul (e8Bracket_smul_right (1 / (2 * Complex.I)) (e8Add H1 (e8Dag H1)) (e8Sub H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul_smul (1 / 2 : ℂ) (1 / (2 * Complex.I))
      (e8Bracket (e8Add H1 (e8Dag H1)) (e8Sub H2 (e8Dag H2)))).trans ?_
    have hcoeff : ((1 / 2 : ℂ) * (1 / (2 * Complex.I))) = (1 / (4 * Complex.I)) := by ring
    rw [hcoeff]
    refine E8Eq_smul ?_
    refine (e8Bracket_add_left H1 (e8Dag H1) (e8Sub H2 (e8Dag H2))).trans ?_
    exact E8Eq_add (e8Bracket_sub_right H1 H2 (e8Dag H2))
      ((e8Bracket_sub_right (e8Dag H1) H2 (e8Dag H2)).trans (E8Eq_sub hdag1d2 hdag12))
  have hexp_21 : E8Eq (e8Bracket (e8Phi2 H1) (e8Phi1 H2))
      (e8Smul (1 / (4 * Complex.I)) (e8Sub (e8Add A B) (e8Add (e8Neg (e8Dag B)) (e8Neg (e8Dag A))))) := by
    unfold e8Phi1 e8Phi2
    refine (e8Bracket_smul_left (1 / (2 * Complex.I)) (e8Sub H1 (e8Dag H1))
      (e8Smul (1 / 2 : ℂ) (e8Add H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul (e8Bracket_smul_right (1 / 2 : ℂ) (e8Sub H1 (e8Dag H1)) (e8Add H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul_smul (1 / (2 * Complex.I)) (1 / 2 : ℂ)
      (e8Bracket (e8Sub H1 (e8Dag H1)) (e8Add H2 (e8Dag H2)))).trans ?_
    have hcoeff : ((1 / (2 * Complex.I)) * (1 / 2 : ℂ)) = (1 / (4 * Complex.I)) := by ring
    rw [hcoeff]
    refine E8Eq_smul ?_
    refine (e8Bracket_sub_left H1 (e8Dag H1) (e8Add H2 (e8Dag H2))).trans ?_
    exact E8Eq_sub (e8Bracket_add_right H1 H2 (e8Dag H2))
      ((e8Bracket_add_right (e8Dag H1) H2 (e8Dag H2)).trans (E8Eq_add hdag1d2 hdag12))
  have hexp_22 : E8Eq (e8Bracket (e8Phi2 H1) (e8Phi2 H2))
      (e8Smul (-(1 / 4 : ℂ)) (e8Sub (e8Sub A B) (e8Sub (e8Neg (e8Dag B)) (e8Neg (e8Dag A))))) := by
    unfold e8Phi2
    refine (e8Bracket_smul_left (1 / (2 * Complex.I)) (e8Sub H1 (e8Dag H1))
      (e8Smul (1 / (2 * Complex.I)) (e8Sub H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul (e8Bracket_smul_right (1 / (2 * Complex.I)) (e8Sub H1 (e8Dag H1)) (e8Sub H2 (e8Dag H2)))).trans ?_
    refine (E8Eq_smul_smul (1 / (2 * Complex.I)) (1 / (2 * Complex.I))
      (e8Bracket (e8Sub H1 (e8Dag H1)) (e8Sub H2 (e8Dag H2)))).trans ?_
    have hcoeff : ((1 / (2 * Complex.I)) * (1 / (2 * Complex.I))) = -(1 / 4 : ℂ) := by
      calc (1 / (2 * Complex.I)) * (1 / (2 * Complex.I))
          = 1 / (4 * (Complex.I * Complex.I)) := by ring
        _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hcoeff]
    refine E8Eq_smul ?_
    refine (e8Bracket_sub_left H1 (e8Dag H1) (e8Sub H2 (e8Dag H2))).trans ?_
    exact E8Eq_sub (e8Bracket_sub_right H1 H2 (e8Dag H2))
      ((e8Bracket_sub_right (e8Dag H1) H2 (e8Dag H2)).trans (E8Eq_sub hdag1d2 hdag12))
  have hcI : (1 / (4 * Complex.I)) * (1 / (4 * Complex.I)) = -(1 / 16 : ℂ) := by
    calc (1 / (4 * Complex.I)) * (1 / (4 * Complex.I))
        = 1 / (16 * (Complex.I * Complex.I)) := by ring
      _ = -(1 / 16 : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [e8KillingB_congr hexp_11 hexp_11, e8KillingB_congr hexp_12 hexp_12,
    e8KillingB_congr hexp_21 hexp_21, e8KillingB_congr hexp_22 hexp_22]
  simp only [e8KillingB_smul_left, e8KillingB_smul_right, e8KillingB_add_left,
    e8KillingB_add_right, e8KillingB_sub_left, e8KillingB_sub_right,
    e8KillingB_neg_left, e8KillingB_neg_right, mul_add, mul_sub, neg_mul, mul_neg]
  simp_rw [← mul_assoc, hcI]
  rw [e8KillingB_symm (e8Dag A) A, e8KillingB_symm B A, e8KillingB_symm (e8Dag B) A,
    e8KillingB_symm (e8Dag A) B, e8KillingB_symm (e8Dag B) B, e8KillingB_symm (e8Dag A) (e8Dag B)]
  ring

private lemma V_YM_1plane_eq (g : ℝ) (H : E8AlgElem) (hH : ValidE8Roots H) :
    V_YM_planes g [e8Phi1 H, e8Phi2 H] =
      (g ^ 2 / 4 : ℝ) * (e8KillingB (e8Bracket H (e8Dag H)) (e8Bracket H (e8Dag H))).re := by
  simp only [V_YM_planes, pairsSym, List.map_cons, List.map_nil, List.map_append, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]
  rw [e8Phi_self_sq H hH]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  ring

private lemma V_YM_2plane_eq (g : ℝ) (H1 H2 : E8AlgElem) (h1 : ValidE8Roots H1) (h2 : ValidE8Roots H2) :
    V_YM_planes g [e8Phi1 H1, e8Phi2 H1, e8Phi1 H2, e8Phi2 H2] =
      (g ^ 2 / 4 : ℝ) *
        ((e8KillingB (e8Bracket H1 (e8Dag H1)) (e8Bracket H1 (e8Dag H1))).re +
         (e8KillingB (e8Bracket H2 (e8Dag H2)) (e8Bracket H2 (e8Dag H2))).re +
         2 * (e8KillingB (e8Bracket H1 H2) (e8Dag (e8Bracket H1 H2))).re +
         2 * (e8KillingB (e8Bracket H1 (e8Dag H2)) (e8Dag (e8Bracket H1 (e8Dag H2)))).re) := by
  simp only [V_YM_planes, pairsSym, List.map_cons, List.map_nil, List.map_append, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]
  have hs1 := congrArg Complex.re (e8Phi_self_sq H1 h1)
  have hs2 := congrArg Complex.re (e8Phi_self_sq H2 h2)
  have hcr := congrArg Complex.re (e8Phi_cross_sum H1 H2)
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    zero_div, neg_zero, zero_mul, sub_zero] at hs1 hs2 hcr
  refine Eq.trans ?_ (by
    ring : -g ^ 2 * (-(1 / 4 : ℝ) *
      ((e8KillingB (e8Bracket H1 (e8Dag H1)) (e8Bracket H1 (e8Dag H1))).re +
       (e8KillingB (e8Bracket H2 (e8Dag H2)) (e8Bracket H2 (e8Dag H2))).re +
       2 * (e8KillingB (e8Bracket H1 H2) (e8Dag (e8Bracket H1 H2))).re +
       2 * (e8KillingB (e8Bracket H1 (e8Dag H2)) (e8Dag (e8Bracket H1 (e8Dag H2)))).re)) = _)
  congr 1
  linarith

private lemma V_YM_3plane_eq (g : ℝ) (H1 H2 H3 : E8AlgElem)
    (h1 : ValidE8Roots H1) (h2 : ValidE8Roots H2) (h3 : ValidE8Roots H3) :
    V_YM_planes g [e8Phi1 H1, e8Phi2 H1, e8Phi1 H2, e8Phi2 H2, e8Phi1 H3, e8Phi2 H3] =
      (g ^ 2 / 4 : ℝ) *
        ((e8KillingB (e8Bracket H1 (e8Dag H1)) (e8Bracket H1 (e8Dag H1))).re +
         (e8KillingB (e8Bracket H2 (e8Dag H2)) (e8Bracket H2 (e8Dag H2))).re +
         (e8KillingB (e8Bracket H3 (e8Dag H3)) (e8Bracket H3 (e8Dag H3))).re +
         2 * (e8KillingB (e8Bracket H1 H2) (e8Dag (e8Bracket H1 H2))).re +
         2 * (e8KillingB (e8Bracket H1 (e8Dag H2)) (e8Dag (e8Bracket H1 (e8Dag H2)))).re +
         2 * (e8KillingB (e8Bracket H1 H3) (e8Dag (e8Bracket H1 H3))).re +
         2 * (e8KillingB (e8Bracket H1 (e8Dag H3)) (e8Dag (e8Bracket H1 (e8Dag H3)))).re +
         2 * (e8KillingB (e8Bracket H2 H3) (e8Dag (e8Bracket H2 H3))).re +
         2 * (e8KillingB (e8Bracket H2 (e8Dag H3)) (e8Dag (e8Bracket H2 (e8Dag H3)))).re) := by
  simp only [V_YM_planes, pairsSym, List.map_cons, List.map_nil, List.map_append, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]
  have hs1 := congrArg Complex.re (e8Phi_self_sq H1 h1)
  have hs2 := congrArg Complex.re (e8Phi_self_sq H2 h2)
  have hs3 := congrArg Complex.re (e8Phi_self_sq H3 h3)
  have hc12 := congrArg Complex.re (e8Phi_cross_sum H1 H2)
  have hc13 := congrArg Complex.re (e8Phi_cross_sum H1 H3)
  have hc23 := congrArg Complex.re (e8Phi_cross_sum H2 H3)
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    zero_div, neg_zero, zero_mul, sub_zero] at hs1 hs2 hs3 hc12 hc13 hc23
  refine Eq.trans ?_ (by
    ring : -g ^ 2 * (-(1 / 4 : ℝ) *
      ((e8KillingB (e8Bracket H1 (e8Dag H1)) (e8Bracket H1 (e8Dag H1))).re +
       (e8KillingB (e8Bracket H2 (e8Dag H2)) (e8Bracket H2 (e8Dag H2))).re +
       (e8KillingB (e8Bracket H3 (e8Dag H3)) (e8Bracket H3 (e8Dag H3))).re +
       2 * (e8KillingB (e8Bracket H1 H2) (e8Dag (e8Bracket H1 H2))).re +
       2 * (e8KillingB (e8Bracket H1 (e8Dag H2)) (e8Dag (e8Bracket H1 (e8Dag H2)))).re +
       2 * (e8KillingB (e8Bracket H1 H3) (e8Dag (e8Bracket H1 H3))).re +
       2 * (e8KillingB (e8Bracket H1 (e8Dag H3)) (e8Dag (e8Bracket H1 (e8Dag H3)))).re +
       2 * (e8KillingB (e8Bracket H2 H3) (e8Dag (e8Bracket H2 H3))).re +
       2 * (e8KillingB (e8Bracket H2 (e8Dag H3)) (e8Dag (e8Bracket H2 (e8Dag H3)))).re)) = _)
  congr 1
  linarith

/-! ### §4.3 Single-Higgs `V_YM(H)`, Tree-Level EWSB No-Go, `4 x 4` Hessian, and `m_H / m_W`, `m_H / m_Z` -/

/-- Exact `E_8` Chevalley complex Higgs doublet `H = h_up E_{r_up} + s_dn h_dn E_{r_dn}` with
`r_dn = r_up - Roof.node 1` and `s_dn = epsTits (-Roof.node 1) r_up`. -/
def higgsDoubletE8 (r_up : Fin 8 → ℤ) (h_up h_dn : ℂ) : E8AlgElem where
  h := 0
  terms := [(r_up, h_up), (r_up - Roof.node 1, (epsTits (-Roof.node 1) r_up : ℂ) * h_dn)]

/-- `1`-complex-plane Yang-Mills quartic potential `V_YM(H)` evaluated on `[Phi_1, Phi_2]`. -/
noncomputable def V_YM_1plane (g : ℝ) (H : E8AlgElem) : ℝ :=
  V_YM_planes g [e8Phi1 H, e8Phi2 H]

/-- Canonical real parameterization `((x0 + i x1)/sqrt 2, ((v + x2) + i x3)/sqrt 2)` around `<H^0> = v/sqrt 2`,
giving kinetic normalization `(1/2) sum (d x_j)^2` and `|H|^2 = ((x0)^2 + (x1)^2 + (v + x2)^2 + (x3)^2) / 2`. -/
noncomputable def higgsRealDoublet (v : ℝ) (x : Fin 4 → ℝ) (r_up : Fin 8 → ℤ) : E8AlgElem :=
  higgsDoubletE8 r_up
    (((x 0 / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((x 1 / Real.sqrt 2 : ℝ) : ℂ))
    ((((v + x 2) / Real.sqrt 2 : ℝ) : ℂ) + Complex.I * ((x 3 / Real.sqrt 2 : ℝ) : ℂ))

/-- Standard-convention scalar potential `-(lam * v^2) |H|^2 + lam |H|^4` in canonical real coordinates `x : Fin 4 → ℝ`. -/
noncomputable def V_SM_doublet (lam v : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  let normSq := ((x 0) ^ 2 + (x 1) ^ 2 + (v + x 2) ^ 2 + (x 3) ^ 2) / 2;
  -(lam * v ^ 2) * normSq + lam * normSq ^ 2

private def cPair (u v : Fin 8 → ℂ) : ℂ :=
  ∑ i : Fin 8, u i * ∑ j : Fin 8, (E8lit i j : ℂ) * v j

private lemma cPair_add_left (u1 u2 v : Fin 8 → ℂ) :
    cPair (fun i => u1 i + u2 i) v = cPair u1 v + cPair u2 v := by
  simp only [cPair, add_mul, Finset.sum_add_distrib]

private lemma cPair_add_right (u v1 v2 : Fin 8 → ℂ) :
    cPair u (fun j => v1 j + v2 j) = cPair u v1 + cPair u v2 := by
  simp only [cPair, mul_add, Finset.sum_add_distrib]

private lemma cPair_smul_left (c : ℂ) (u v : Fin 8 → ℂ) :
    cPair (fun i => c * u i) v = c * cPair u v := by
  simp only [cPair, mul_assoc, ← Finset.mul_sum]

private lemma cPair_smul_right (c : ℂ) (u v : Fin 8 → ℂ) :
    cPair u (fun j => c * v j) = c * cPair u v := by
  simp only [cPair, mul_left_comm, ← Finset.mul_sum]

private lemma cPair_int (a b : Fin 8 → ℤ) :
    cPair (fun i => (a i : ℂ)) (fun j => (b j : ℂ)) = (pair8 a b : ℂ) := by
  simp only [cPair, pair8, dotProduct, Matrix.mulVec]; push_cast; rfl

private lemma higgs24Pos6_quartic_data :
    ∀ r_up ∈ higgs24Pos6,
      let r_dn := r_up - Roof.node 1
      let s_dn := epsTits (-Roof.node 1) r_up
      r_up ∈ e8Roots ∧ r_dn ∈ e8Roots ∧
      r_up ≠ r_dn ∧ r_up ≠ -r_dn ∧
      r_up + (-r_up) ∉ e8Roots ∧ r_dn + (-r_dn) ∉ e8Roots ∧
      r_up + (-r_dn) = Roof.node 1 ∧ r_dn + (-r_up) = -Roof.node 1 ∧
      r_up + r_dn ∉ e8Roots ∧
      Roof.node 1 ∈ e8Roots ∧ -Roof.node 1 ∈ e8Roots ∧
      pair8 r_up r_up = 2 ∧ pair8 r_dn r_dn = 2 ∧ pair8 r_up r_dn = 1 ∧
      s_dn * s_dn = 1 ∧
      s_dn * cRoot8 r_dn * epsTits r_up (-r_dn) = 1 ∧
      s_dn * cRoot8 r_up * epsTits r_dn (-r_up) = 1 ∧
      cRoot8 (Roof.node 1) = 1 := by
  decide +kernel

private lemma valid_higgsDoubletE8 {r_up : Fin 8 → ℤ} (hr : r_up ∈ higgs24Pos6) (h_up h_dn : ℂ) :
    ValidE8Roots (higgsDoubletE8 r_up h_up h_dn) := by
  obtain ⟨hru, hrd, _⟩ := higgs24Pos6_quartic_data r_up hr
  intro p hp
  simp only [higgsDoubletE8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

private lemma higgsDoubletE8_normSq {r_up : Fin 8 → ℤ} (hr : r_up ∈ higgs24Pos6) (h_up h_dn : ℂ) :
    e8KillingB (higgsDoubletE8 r_up h_up h_dn) (e8Dag (higgsDoubletE8 r_up h_up h_dn)) =
      ((‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨_, _, hne, _, _, _, _, _, _, _, _, _, _, _, hs2, _, _, _⟩ := higgs24Pos6_quartic_data r_up hr
  set r_dn := r_up - Roof.node 1
  set s_dn := epsTits (-Roof.node 1) r_up
  simp only [e8KillingB, higgsDoubletE8, e8Dag, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    neg_neg, ite_true, Complex.star_def, map_mul, map_intCast]
  split_ifs with ha hb hb
  · exact absurd ha hne
  · exact absurd ha hne
  · exact absurd hb hne.symm
  · simp only [add_zero, zero_add]
    have hcu : ((cRoot8 r_up : ℂ) * (cRoot8 r_up : ℂ)) = 1 := by exact_mod_cast cRoot8_sq r_up
    have hcd : ((cRoot8 r_dn : ℂ) * (cRoot8 r_dn : ℂ)) = 1 := by exact_mod_cast cRoot8_sq r_dn
    have hsd : ((s_dn : ℂ) * (s_dn : ℂ)) = 1 := by exact_mod_cast hs2
    have hu : h_up * starRingEnd ℂ h_up = ((‖h_up‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.star_def] using mul_star_self_C h_up
    have hd : h_dn * starRingEnd ℂ h_dn = ((‖h_dn‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.star_def] using mul_star_self_C h_dn
    calc h_up * ((cRoot8 r_up : ℂ) * starRingEnd ℂ h_up) * (cRoot8 r_up : ℂ) +
          (s_dn : ℂ) * h_dn * ((cRoot8 r_dn : ℂ) * ((s_dn : ℂ) * starRingEnd ℂ h_dn)) * (cRoot8 r_dn : ℂ)
        = ((cRoot8 r_up : ℂ) * (cRoot8 r_up : ℂ)) * (h_up * starRingEnd ℂ h_up) +
          ((s_dn : ℂ) * (s_dn : ℂ)) * ((cRoot8 r_dn : ℂ) * (cRoot8 r_dn : ℂ)) * (h_dn * starRingEnd ℂ h_dn) := by ring
      _ = ((‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2 : ℝ) : ℂ) := by rw [hcu, hcd, hsd, hu, hd]; push_cast; ring

private lemma higgsDoubletE8_comm_eq {r_up : Fin 8 → ℤ} (hr : r_up ∈ higgs24Pos6) (h_up h_dn : ℂ) :
    let r_dn := r_up - Roof.node 1
    let C_exp : E8AlgElem :=
      { h := fun i => ((‖h_up‖ ^ 2 : ℝ) : ℂ) * (r_up i : ℂ) + ((‖h_dn‖ ^ 2 : ℝ) : ℂ) * (r_dn i : ℂ)
        terms := [(Roof.node 1, h_up * star h_dn), (-Roof.node 1, star h_up * h_dn)] }
    E8Eq (e8Bracket (higgsDoubletE8 r_up h_up h_dn) (e8Dag (higgsDoubletE8 r_up h_up h_dn))) C_exp := by
  obtain ⟨_, _, hne, _, huu, hdd, hud, hdu, _, hn1, hmn1, _, _, _, hs2, hc1, hc2, _⟩ :=
    higgs24Pos6_quartic_data r_up hr
  set r_dn := r_up - Roof.node 1
  set s_dn := epsTits (-Roof.node 1) r_up
  have hcu : ((cRoot8 r_up : ℂ) * (cRoot8 r_up : ℂ)) = 1 := by exact_mod_cast cRoot8_sq r_up
  have hcd : ((cRoot8 r_dn : ℂ) * (cRoot8 r_dn : ℂ)) = 1 := by exact_mod_cast cRoot8_sq r_dn
  have hsd : ((s_dn : ℂ) * (s_dn : ℂ)) = 1 := by exact_mod_cast hs2
  have hu : h_up * starRingEnd ℂ h_up = ((‖h_up‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using mul_star_self_C h_up
  have hd : h_dn * starRingEnd ℂ h_dn = ((‖h_dn‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using mul_star_self_C h_dn
  have hc1_C : ((s_dn : ℂ) * (cRoot8 r_dn : ℂ) * (epsTits r_up (-r_dn) : ℂ)) = 1 := by exact_mod_cast hc1
  have hc2_C : ((s_dn : ℂ) * (cRoot8 r_up : ℂ) * (epsTits r_dn (-r_up) : ℂ)) = 1 := by exact_mod_cast hc2
  have hud' : r_up + -(r_up - Roof.node 1) = Roof.node 1 := hud
  have hdu' : r_up - Roof.node 1 + -r_up = -Roof.node 1 := hdu
  have huu' : r_up + -r_up = 0 := add_neg_cancel r_up
  have hdd' : r_up - Roof.node 1 + -(r_up - Roof.node 1) = 0 := add_neg_cancel (r_up - Roof.node 1)
  constructor
  · ext i
    simp only [e8Bracket, higgsDoubletE8, e8Dag, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, neg_neg, ite_true, Complex.star_def, map_mul, map_intCast]
    split_ifs with ha hb hb
    · exact absurd ha hne
    · exact absurd ha hne
    · exact absurd hb hne.symm
    · simp only [add_zero, zero_add]
      calc h_up * ((cRoot8 r_up : ℂ) * starRingEnd ℂ h_up) * (cRoot8 r_up : ℂ) * (r_up i : ℂ) +
            (s_dn : ℂ) * h_dn * ((cRoot8 r_dn : ℂ) * ((s_dn : ℂ) * starRingEnd ℂ h_dn)) * (cRoot8 r_dn : ℂ) * (r_dn i : ℂ)
          = ((cRoot8 r_up : ℂ) * (cRoot8 r_up : ℂ)) * (h_up * starRingEnd ℂ h_up) * (r_up i : ℂ) +
            ((s_dn : ℂ) * (s_dn : ℂ)) * ((cRoot8 r_dn : ℂ) * (cRoot8 r_dn : ℂ)) * (h_dn * starRingEnd ℂ h_dn) * (r_dn i : ℂ) := by ring
        _ = ((‖h_up‖ ^ 2 : ℝ) : ℂ) * (r_up i : ℂ) + ((‖h_dn‖ ^ 2 : ℝ) : ℂ) * (r_dn i : ℂ) := by
            rw [hcu, hcd, hsd, hu, hd]; ring
  · intro r
    rw [e8Coeff_bracket]
    simp only [higgsDoubletE8, e8Dag, Pi.zero_apply, star_zero, zero_mul,
      Finset.sum_const_zero, sub_self, zero_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      huu', hdd', zero_not_mem_e8Roots, hud', hdu', false_and,
      ite_false, e8Coeff, Complex.star_def, map_mul, map_intCast]
    have hneq_n1 : (Roof.node 1 : Fin 8 → ℤ) ≠ -Roof.node 1 := e8Roots_ne_neg hn1
    by_cases hr1 : Roof.node 1 = r
    · subst hr1
      simp [hn1, hneq_n1.symm]
      rw [(neg_sub r_up (Roof.node 1)).symm]
      calc (epsTits r_up (-r_dn) : ℂ) * h_up * ((cRoot8 r_dn : ℂ) * ((s_dn : ℂ) * starRingEnd ℂ h_dn))
          = ((s_dn : ℂ) * (cRoot8 r_dn : ℂ) * (epsTits r_up (-r_dn) : ℂ)) * (h_up * starRingEnd ℂ h_dn) := by ring
        _ = h_up * starRingEnd ℂ h_dn := by rw [hc1_C, one_mul]
    · by_cases hr2 : -Roof.node 1 = r
      · subst hr2
        simp [hmn1, hneq_n1]
        calc (epsTits r_dn (-r_up) : ℂ) * ((s_dn : ℂ) * h_dn) * ((cRoot8 r_up : ℂ) * starRingEnd ℂ h_up)
            = ((s_dn : ℂ) * (cRoot8 r_up : ℂ) * (epsTits r_dn (-r_up) : ℂ)) * (starRingEnd ℂ h_up * h_dn) := by ring
          _ = starRingEnd ℂ h_up * h_dn := by rw [hc2_C, one_mul]
      · simp [hr1, hr2]

private lemma higgsDoubletE8_killing_sq {r_up : Fin 8 → ℤ} (hr : r_up ∈ higgs24Pos6) (h_up h_dn : ℂ) :
    e8KillingB (e8Bracket (higgsDoubletE8 r_up h_up h_dn) (e8Dag (higgsDoubletE8 r_up h_up h_dn)))
      (e8Bracket (higgsDoubletE8 r_up h_up h_dn) (e8Dag (higgsDoubletE8 r_up h_up h_dn))) =
      ((2 * (‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hn1, _, hpuu, hpdd, hpud, _, _, _, hcn1⟩ :=
    higgs24Pos6_quartic_data r_up hr
  set r_dn := r_up - Roof.node 1
  have hcomm := higgsDoubletE8_comm_eq hr h_up h_dn
  rw [e8KillingB_congr hcomm hcomm]
  have hneq_n1 : (Roof.node 1 : Fin 8 → ℤ) ≠ -Roof.node 1 := e8Roots_ne_neg hn1
  have hneq_n1' : (-Roof.node 1 : Fin 8 → ℤ) ≠ Roof.node 1 := hneq_n1.symm
  have hcart :
      cPair (fun i => ((‖h_up‖ ^ 2 : ℝ) : ℂ) * (r_up i : ℂ) + ((‖h_dn‖ ^ 2 : ℝ) : ℂ) * (r_dn i : ℂ))
        (fun j => ((‖h_up‖ ^ 2 : ℝ) : ℂ) * (r_up j : ℂ) + ((‖h_dn‖ ^ 2 : ℝ) : ℂ) * (r_dn j : ℂ)) =
      ((2 * (‖h_up‖ ^ 2) ^ 2 + 2 * ‖h_up‖ ^ 2 * ‖h_dn‖ ^ 2 + 2 * (‖h_dn‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [cPair_add_left, cPair_add_right, cPair_add_right,
      cPair_smul_left, cPair_smul_left, cPair_smul_left, cPair_smul_left,
      cPair_smul_right, cPair_smul_right, cPair_smul_right, cPair_smul_right,
      cPair_int, cPair_int, cPair_int, cPair_int,
      pair8_symm r_dn r_up, hpuu, hpud, hpdd]
    push_cast; ring
  have hroot_sum :
      (List.map (fun p : (Fin 8 → ℤ) × ℂ =>
        (List.map (fun q : (Fin 8 → ℤ) × ℂ =>
          if p.1 = -q.1 then p.2 * q.2 * (cRoot8 p.1 : ℂ) else 0)
          [(Roof.node 1, h_up * star h_dn), (-Roof.node 1, star h_up * h_dn)]).sum)
        [(Roof.node 1, h_up * star h_dn), (-Roof.node 1, star h_up * h_dn)]).sum =
      ((2 * ‖h_up‖ ^ 2 * ‖h_dn‖ ^ 2 : ℝ) : ℂ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      neg_neg, hneq_n1, hneq_n1', ite_true, ite_false, cRoot8_neg, hcn1, Int.cast_one, mul_one]
    have hu := mul_star_self_C h_up
    have hd := star_mul_self_C h_dn
    calc (h_up * star h_dn) * (star h_up * h_dn) + (star h_up * h_dn) * (h_up * star h_dn)
        = 2 * (h_up * star h_up) * (star h_dn * h_dn) := by ring
      _ = ((2 * ‖h_up‖ ^ 2 * ‖h_dn‖ ^ 2 : ℝ) : ℂ) := by rw [hu, hd]; push_cast; ring
  change cPair _ _ + _ = _
  rw [hcart, hroot_sum]
  push_cast; ring

private lemma norm_sq_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma V_YM_1plane_higgsDoublet {r_up : Fin 8 → ℤ} (hr : r_up ∈ higgs24Pos6)
    (g : ℝ) (h_up h_dn : ℂ) :
    V_YM_1plane g (higgsDoubletE8 r_up h_up h_dn) =
      (1 / 2 : ℝ) * g ^ 2 * (‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2) ^ 2 := by
  unfold V_YM_1plane
  rw [V_YM_1plane_eq g _ (valid_higgsDoubletE8 hr h_up h_dn), higgsDoubletE8_killing_sq hr h_up h_dn]
  simp only [Complex.ofReal_re]
  ring

private lemma V_YM_1plane_realDoublet_eq {r_up : Fin 8 → ℤ} (hr : r_up ∈ higgs24Pos6)
    (g v : ℝ) (x : Fin 4 → ℝ) :
    -(g ^ 2 / 2 * v ^ 2) * (((x 0) ^ 2 + (x 1) ^ 2 + (v + x 2) ^ 2 + (x 3) ^ 2) / 2) +
      V_YM_1plane g (higgsRealDoublet v x r_up) =
      V_SM_doublet (g ^ 2 / 2) v x := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold higgsRealDoublet V_SM_doublet
  rw [V_YM_1plane_higgsDoublet hr, norm_sq_add_I_mul, norm_sq_add_I_mul]
  simp only [div_pow, hsq2]
  ring

private lemma V_SM_doublet_expansion (lam v : ℝ) (x : Fin 4 → ℝ) :
    let rho2 : ℝ := (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2
    V_SM_doublet lam v x =
      -(1 / 4 : ℝ) * lam * v ^ 4 +
      lam * v ^ 2 * (x 2) ^ 2 +
      lam * v * x 2 * rho2 +
      (lam / 4 : ℝ) * rho2 ^ 2 := by
  dsimp only [V_SM_doublet]
  ring

private lemma hasDerivAt_quartic_poly (a0 a2 a3 a4 t : ℝ) :
    HasDerivAt (fun s : ℝ => a0 + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4)
      (2 * a2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3) t := by
  have h := (((hasDerivAt_const t a0).add (((hasDerivAt_id' t).pow 2).const_mul a2)).add
    (((hasDerivAt_id' t).pow 3).const_mul a3)).add
    (((hasDerivAt_id' t).pow 4).const_mul a4)
  refine h.congr_deriv ?_
  simp; ring

private lemma hasDerivAt_cubic_poly (b0 b1 b2 b3 t : ℝ) :
    HasDerivAt (fun s : ℝ => b0 + b1 * s + b2 * s ^ 2 + b3 * s ^ 3)
      (b1 + 2 * b2 * t + 3 * b3 * t ^ 2) t := by
  have h := (((hasDerivAt_const t b0).add ((hasDerivAt_id' t).const_mul b1)).add
    (((hasDerivAt_id' t).pow 2).const_mul b2)).add
    (((hasDerivAt_id' t).pow 3).const_mul b3)
  refine h.congr_deriv ?_
  simp; ring

private lemma fin4_update_vals (s : ℝ) :
    Function.update (0 : Fin 4 → ℝ) 0 s 0 = s ∧ Function.update (0 : Fin 4 → ℝ) 0 s 1 = 0 ∧
      Function.update (0 : Fin 4 → ℝ) 0 s 2 = 0 ∧ Function.update (0 : Fin 4 → ℝ) 0 s 3 = 0 ∧
    Function.update (0 : Fin 4 → ℝ) 1 s 0 = 0 ∧ Function.update (0 : Fin 4 → ℝ) 1 s 1 = s ∧
      Function.update (0 : Fin 4 → ℝ) 1 s 2 = 0 ∧ Function.update (0 : Fin 4 → ℝ) 1 s 3 = 0 ∧
    Function.update (0 : Fin 4 → ℝ) 2 s 0 = 0 ∧ Function.update (0 : Fin 4 → ℝ) 2 s 1 = 0 ∧
      Function.update (0 : Fin 4 → ℝ) 2 s 2 = s ∧ Function.update (0 : Fin 4 → ℝ) 2 s 3 = 0 ∧
    Function.update (0 : Fin 4 → ℝ) 3 s 0 = 0 ∧ Function.update (0 : Fin 4 → ℝ) 3 s 1 = 0 ∧
      Function.update (0 : Fin 4 → ℝ) 3 s 2 = 0 ∧ Function.update (0 : Fin 4 → ℝ) 3 s 3 = s := by
  simp [Function.update]

private lemma V_SM_slice_hessian_derivs (lam v : ℝ) (j : Fin 4) :
    ∃ d1 : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => V_SM_doublet lam v (Function.update 0 j s)) (d1 t) t) ∧
      d1 0 = 0 ∧
      HasDerivAt d1 (if j = 2 then 2 * lam * v ^ 2 else 0) 0 := by
  have hfn : ∀ a0 a2 a3 a4 : ℝ,
      (∀ s : ℝ, V_SM_doublet lam v (Function.update 0 j s) = a0 + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) →
      ∃ d1 : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt (fun s : ℝ => V_SM_doublet lam v (Function.update 0 j s)) (d1 t) t) ∧
        d1 0 = 0 ∧ HasDerivAt d1 (2 * a2) 0 := by
    intro a0 a2 a3 a4 heq
    refine ⟨fun t => 2 * a2 * t + 3 * a3 * t ^ 2 + 4 * a4 * t ^ 3, ?_, ?_, ?_⟩
    · intro t
      have heqf : (fun s : ℝ => V_SM_doublet lam v (Function.update 0 j s)) =
          (fun s : ℝ => a0 + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) := funext heq
      rw [heqf]
      exact hasDerivAt_quartic_poly a0 a2 a3 a4 t
    · simp
    · have hc := hasDerivAt_cubic_poly 0 (2 * a2) (3 * a3) (4 * a4) 0
      simpa using hc
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · obtain ⟨d1, hd1, hz, hd2⟩ := hfn (-(1 / 4 : ℝ) * lam * v ^ 4) 0 0 (lam / 4) (fun s => by
      obtain ⟨u0, u1, u2, u3, _⟩ := fin4_update_vals s
      rw [V_SM_doublet_expansion, u0, u1, u2, u3]; ring)
    refine ⟨d1, hd1, hz, ?_⟩
    simpa using hd2
  · obtain ⟨d1, hd1, hz, hd2⟩ := hfn (-(1 / 4 : ℝ) * lam * v ^ 4) 0 0 (lam / 4) (fun s => by
      obtain ⟨_, _, _, _, u0, u1, u2, u3, _⟩ := fin4_update_vals s
      rw [V_SM_doublet_expansion, u0, u1, u2, u3]; ring)
    refine ⟨d1, hd1, hz, ?_⟩
    simpa using hd2
  · obtain ⟨d1, hd1, hz, hd2⟩ := hfn (-(1 / 4 : ℝ) * lam * v ^ 4) (lam * v ^ 2)
        (lam * v) (lam / 4) (fun s => by
      obtain ⟨_, _, _, _, _, _, _, _, u0, u1, u2, u3, _⟩ := fin4_update_vals s
      rw [V_SM_doublet_expansion, u0, u1, u2, u3]; ring)
    refine ⟨d1, hd1, hz, ?_⟩
    simpa [mul_assoc] using hd2
  · obtain ⟨d1, hd1, hz, hd2⟩ := hfn (-(1 / 4 : ℝ) * lam * v ^ 4) 0 0 (lam / 4) (fun s => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, u0, u1, u2, u3⟩ := fin4_update_vals s
      rw [V_SM_doublet_expansion, u0, u1, u2, u3]; ring)
    refine ⟨d1, hd1, hz, ?_⟩
    simpa using hd2

/-- **Single-Higgs `E_8` Yang-Mills Quartic & Mass Ratios (`CRY-156`, `shape, not a result`):**
1. Across ALL `6` `higgs24Pos6` doublets (`r_dn = r_up - Roof.node 1`, `s_dn = epsTits (-Roof.node 1) r_up`),
   `r_up + r_dn ∉ e8Roots`, `r_up - r_dn = Roof.node 1 ∈ e8Roots`,
   `B(H, H^dag) = ‖h_up‖^2 + ‖h_dn‖^2`, `[H, H^dag]` splits into Cartan part
   `‖h_up‖^2 r_up + ‖h_dn‖^2 r_dn` plus `E_{±node 1}` root part,
   `B([H, H^dag], [H, H^dag]) = 2 (‖h_up‖^2 + ‖h_dn‖^2)^2`, and
   `V_YM_1plane g H = (1/2) g^2 (‖h_up‖^2 + ‖h_dn‖^2)^2`.
2. Tree-level EWSB no-go: for all `g, h_up, h_dn`, `0 ≤ V_YM_1plane g H`, and when `0 < g`,
   `V_YM_1plane g H = 0 ↔ h_up = 0 ∧ h_dn = 0`.
3. Adding `-(g^2 / 2 * v^2) |H|^2` on `higgsRealDoublet v x r_up` yields `V_SM_doublet (g^2 / 2) v x`;
   for general `lam, v`, `V_SM_doublet lam v x` expands around `(0, v / Real.sqrt 2)` in canonical real
   coordinates with zero linear terms and purely diagonal quadratic part `lam * v^2 * (x 2)^2`,
   with `HasDerivAt` first derivatives `0` and second derivatives `if j = 2 then 2 * lam * v^2 else 0`
   (`3` massless Goldstones and `1` physical scalar `m_H^2 = 2 * lam * v^2`).
4. For `g ≠ 0`, `v ≠ 0`, `mW2 = g^2 * v^2 / 4`, `mZ2 = (g^2 + (3/5) * g^2) * v^2 / 4`:
   at full `E_8` YM `lam = g^2 / 2`, `mH2 / mW2 = 4`, `Real.sqrt mH2 / Real.sqrt mW2 = 2` (for `0 < g, 0 < v`),
   and `mH2 / mZ2 = 5 / 2`; at SM D-term `lam = g^2 / 5`, `mH2 / mW2 = 8 / 5` and `mH2 / mZ2 = 1`. -/
theorem E8_Higgs_YM_Quartic_And_MassRatios :
    (∀ r_up ∈ higgs24Pos6, ∀ g : ℝ, ∀ h_up h_dn : ℂ,
      let r_dn := r_up - Roof.node 1
      let H := higgsDoubletE8 r_up h_up h_dn
      r_up + r_dn ∉ e8Roots ∧ r_up - r_dn = Roof.node 1 ∧ Roof.node 1 ∈ e8Roots ∧
      e8KillingB H (e8Dag H) = ((‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2 : ℝ) : ℂ) ∧
      E8Eq (e8Bracket H (e8Dag H))
        { h := fun i => ((‖h_up‖ ^ 2 : ℝ) : ℂ) * (r_up i : ℂ) + ((‖h_dn‖ ^ 2 : ℝ) : ℂ) * (r_dn i : ℂ)
          terms := [(Roof.node 1, h_up * star h_dn), (-Roof.node 1, star h_up * h_dn)] } ∧
      e8KillingB (e8Bracket H (e8Dag H)) (e8Bracket H (e8Dag H)) =
        ((2 * (‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2) ^ 2 : ℝ) : ℂ) ∧
      V_YM_1plane g H = (1 / 2 : ℝ) * g ^ 2 * (‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2) ^ 2 ∧
      0 ≤ V_YM_1plane g H ∧
      (0 < g → (V_YM_1plane g H = 0 ↔ h_up = 0 ∧ h_dn = 0))) ∧
    (∀ r_up ∈ higgs24Pos6, ∀ g v : ℝ, ∀ x : Fin 4 → ℝ,
      -(g ^ 2 / 2 * v ^ 2) * (((x 0) ^ 2 + (x 1) ^ 2 + (v + x 2) ^ 2 + (x 3) ^ 2) / 2) +
        V_YM_1plane g (higgsRealDoublet v x r_up) = V_SM_doublet (g ^ 2 / 2) v x) ∧
    (∀ lam v : ℝ, ∀ x : Fin 4 → ℝ,
      V_SM_doublet lam v x =
        -(1 / 4 : ℝ) * lam * v ^ 4 + lam * v ^ 2 * (x 2) ^ 2 +
        lam * v * x 2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) +
        (lam / 4 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) ^ 2) ∧
    (∀ lam v : ℝ, ∀ j : Fin 4, ∃ d1 : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => V_SM_doublet lam v (Function.update 0 j s)) (d1 t) t) ∧
      d1 0 = 0 ∧
      HasDerivAt d1 (if j = 2 then 2 * lam * v ^ 2 else 0) 0) ∧
    (∀ g v : ℝ, g ≠ 0 → v ≠ 0 →
      let mW2 := g ^ 2 * v ^ 2 / 4
      let mZ2 := (g ^ 2 + (3 / 5 : ℝ) * g ^ 2) * v ^ 2 / 4
      let mH2_E8 := 2 * (g ^ 2 / 2) * v ^ 2
      let mH2_SM := 2 * (g ^ 2 / 5) * v ^ 2
      mH2_E8 / mW2 = 4 ∧ mH2_E8 / mZ2 = 5 / 2 ∧
      (0 < g → 0 < v → Real.sqrt mH2_E8 / Real.sqrt mW2 = 2) ∧
      mH2_SM / mW2 = 8 / 5 ∧ mH2_SM / mZ2 = 1) := by
  refine ⟨?_, ?_, V_SM_doublet_expansion, V_SM_slice_hessian_derivs, ?_⟩
  · intro r_up hr g h_up h_dn
    obtain ⟨_, _, _, _, _, _, hud, _, hsum_not, hn1, _⟩ := higgs24Pos6_quartic_data r_up hr
    have hdiff : r_up - (r_up - Roof.node 1) = Roof.node 1 := by ext i; simp
    have hv := V_YM_1plane_higgsDoublet hr g h_up h_dn
    refine ⟨hsum_not, hdiff, hn1, higgsDoubletE8_normSq hr h_up h_dn,
      higgsDoubletE8_comm_eq hr h_up h_dn, higgsDoubletE8_killing_sq hr h_up h_dn, hv, ?_, ?_⟩
    · rw [hv]; positivity
    · intro hg
      rw [hv]
      constructor
      · intro hz
        have hsq0 : (‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2) ^ 2 = 0 := by
          have hg2 : (0 : ℝ) < (1 / 2 : ℝ) * g ^ 2 := by positivity
          exact (mul_eq_zero.mp hz).resolve_left hg2.ne'
        have hsum0 : ‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2 = 0 := sq_eq_zero_iff.mp hsq0
        have hu0 : ‖h_up‖ ^ 2 ≤ 0 := by
          have : 0 ≤ ‖h_dn‖ ^ 2 := sq_nonneg _
          linarith
        have hd0 : ‖h_dn‖ ^ 2 ≤ 0 := by
          have : 0 ≤ ‖h_up‖ ^ 2 := sq_nonneg _
          linarith
        have hnu : ‖h_up‖ = 0 := by nlinarith [sq_nonneg ‖h_up‖]
        have hnd : ‖h_dn‖ = 0 := by nlinarith [sq_nonneg ‖h_dn‖]
        exact ⟨norm_eq_zero.mp hnu, norm_eq_zero.mp hnd⟩
      · rintro ⟨rfl, rfl⟩
        simp
  · intro r_up hr g v x
    exact V_YM_1plane_realDoublet_eq hr g v x
  · intro g v hg hv
    have h4 : (2 * (g ^ 2 / 2) * v ^ 2) / (g ^ 2 * v ^ 2 / 4) = 4 := by
      field_simp [hg, hv]
    have h52 : (2 * (g ^ 2 / 2) * v ^ 2) / ((g ^ 2 + (3 / 5 : ℝ) * g ^ 2) * v ^ 2 / 4) = 5 / 2 := by
      field_simp [hg, hv]; ring
    have h85 : (2 * (g ^ 2 / 5) * v ^ 2) / (g ^ 2 * v ^ 2 / 4) = 8 / 5 := by
      field_simp [hg, hv]; ring
    have h1 : (2 * (g ^ 2 / 5) * v ^ 2) / ((g ^ 2 + (3 / 5 : ℝ) * g ^ 2) * v ^ 2 / 4) = 1 := by
      field_simp [hg, hv]; ring
    refine ⟨h4, h52, ?_, h85, h1⟩
    intro hgp hvp
    have hmh_eq : 2 * (g ^ 2 / 2) * v ^ 2 = (g * v) ^ 2 := by ring
    have hmw_eq : g ^ 2 * v ^ 2 / 4 = (g * v / 2) ^ 2 := by ring
    rw [hmh_eq, hmw_eq, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hgp.ne', hvp.ne']

/-! ### §4.4 Exact Cartan Norm-Squared Decomposition (`4/5 + 6/5 = 2`) Across All `6` Doublets (`CRY-156`) -/

/-- Canonical `D_5`-blind `A_3^{fam}` Cartan direction `omega6` (`pair8 omega6H r = r 5`). -/
def omega6H : Fin 8 → ℤ := ![6, 9, 12, 18, 15, 12, 8, 4]

/-- Rational `Q_{v5}` Cartan vector (`= omega6H`). -/
def hV5 : Fin 8 → ℚ := intToRat8 omega6H

/-- First `SU(3)` family Cartan direction `node 6` (`pairQ hFam1 hFam1 = 2`). -/
def hFam1 : Fin 8 → ℚ := intToRat8 (Roof.node 6)

/-- Second `SU(3)` family Cartan direction `node 6 + 2 • node 7` (`pairQ hFam2 hFam2 = 6`). -/
def hFam2 : Fin 8 → ℚ := intToRat8 (Roof.node 6 + 2 • Roof.node 7)

/-- The `6` mutually orthogonal SM + `U(1)_X` + `A_3^{fam}` Cartan directions orthogonal to `SU(3)_c`. -/
def ewFamCartans6 : Fin 6 → (Fin 8 → ℚ)
  | 0 => hT3L
  | 1 => hY
  | 2 => hX
  | 3 => hV5
  | 4 => hFam1
  | 5 => hFam2

/-- Full `8` mutually orthogonal Cartan directions (`ewFamCartans6` together with `hT3c, hH8c`). -/
def ewFamCartans8 : Fin 8 → (Fin 8 → ℚ)
  | 0 => hT3L
  | 1 => hY
  | 2 => hX
  | 3 => hV5
  | 4 => hFam1
  | 5 => hFam2
  | 6 => hT3c
  | 7 => hH8c

/-- Exact rational Killing norm-squared values `![1/2, 5/6, 5/4, 12, 2, 6, 1/2, 6]` of `ewFamCartans8`. -/
def ewFamNorms8 : Fin 8 → ℚ := ![1 / 2, 5 / 6, 5 / 4, 12, 2, 6, 1 / 2, 6]

/-- Exact orthogonal Cartan norm-squared share `(pairQ h v)^2 / pairQ h h`. -/
def cartanShare (h v : Fin 8 → ℚ) : ℚ := (pairQ h v) ^ 2 / pairQ h h

private def ewFamCartans8Z : Fin 8 → (Fin 8 → ℤ)
  | 0 => ![0, 6, 0, 0, 0, 0, 0, 0]
  | 1 => ![-4, -6, -8, -12, 0, 0, 0, 0]
  | 2 => ![6, 9, 12, 18, 15, 0, 0, 0]
  | 3 => (12 : ℤ) • omega6H
  | 4 => (12 : ℤ) • Roof.node 6
  | 5 => (12 : ℤ) • (Roof.node 6 + 2 • Roof.node 7)
  | 6 => ![6, 0, 0, 0, 0, 0, 0, 0]
  | 7 => ![12, 0, 24, 0, 0, 0, 0, 0]

private lemma ewFamCartans8_eq_Z (a : Fin 8) :
    ewFamCartans8 a = fun i => (ewFamCartans8Z a i : ℚ) / 12 := by
  fin_cases a
  · ext i; (fin_cases i <;> simp [ewFamCartans8, ewFamCartans8Z, hT3L]); norm_num
  · ext i; fin_cases i <;> simp [ewFamCartans8, ewFamCartans8Z, hY, hT3R, hBL2] <;> norm_num
  · ext i; fin_cases i <;> simp [ewFamCartans8, ewFamCartans8Z, hX] <;> norm_num
  · ext i
    simp [ewFamCartans8, ewFamCartans8Z, hV5, intToRat8]
  · ext i
    simp [ewFamCartans8, ewFamCartans8Z, hFam1, intToRat8]
  · ext i
    simp [ewFamCartans8, ewFamCartans8Z, hFam2, intToRat8]
  · ext i; (fin_cases i <;> simp [ewFamCartans8, ewFamCartans8Z, hT3c]); norm_num
  · ext i; (fin_cases i <;> simp [ewFamCartans8, ewFamCartans8Z, hH8c]); norm_num

private lemma pairQ_div12 (u v : Fin 8 → ℤ) :
    pairQ (fun i => (u i : ℚ) / 12) (fun i => (v i : ℚ) / 12) = (pair8 u v : ℚ) / 144 := by
  have h1 : pairQ (fun i => (u i : ℚ) / 12) (fun i => (v i : ℚ) / 12) =
      ((1 / 12 : ℚ) * (1 / 12 : ℚ)) * pairQ (intToRat8 u) (intToRat8 v) := by
    simp only [pairQ, intToRat8, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, pairQ_intToRat8]
  ring

private lemma pair8_ewFamCartans8Z_gram :
    ∀ a b : Fin 8,
      pair8 (ewFamCartans8Z a) (ewFamCartans8Z b) =
        if a = b then (![72, 120, 180, 1728, 288, 864, 72, 864] : Fin 8 → ℤ) a else 0 := by
  decide

private lemma ewFamCartans8_gram (a b : Fin 8) :
    pairQ (ewFamCartans8 a) (ewFamCartans8 b) = if a = b then ewFamNorms8 a else 0 := by
  rw [ewFamCartans8_eq_Z a, ewFamCartans8_eq_Z b, pairQ_div12, pair8_ewFamCartans8Z_gram a b]
  by_cases hab : a = b
  · subst hab
    fin_cases a <;> simp [ewFamNorms8] <;> norm_num
  · simp [hab]

private lemma higgs24Pos6_cartan_int_data :
    ∀ r_up ∈ higgs24Pos6,
      let r_dn := r_up - Roof.node 1
      let f2 := Roof.node 6 + 2 • Roof.node 7
      pair8 r_dn r_dn = 2 ∧
      EdgeAxes.c1 r_dn = 0 ∧ h8cZ r_dn = 0 ∧
      EdgeAxes.twoT3 r_dn = -1 ∧ EdgeAxes.sixY r_dn = 3 ∧ fourX r_dn = 2 ∧
      (pair8 omega6H r_dn = 2 ∨ pair8 omega6H r_dn = -2) ∧
      ((pair8 (Roof.node 6) r_dn = 0 ∧ (pair8 f2 r_dn = 2 ∨ pair8 f2 r_dn = -2)) ∨
       ((pair8 (Roof.node 6) r_dn = 1 ∨ pair8 (Roof.node 6) r_dn = -1) ∧
        (pair8 f2 r_dn = 1 ∨ pair8 f2 r_dn = -1))) ∧
      (12 : ℤ) • r_dn =
        ![0, -6, 0, 0, 6, 0, 0, 0] + (pair8 omega6H r_dn) • omega6H +
        (6 * pair8 (Roof.node 6) r_dn) • Roof.node 6 + (2 * pair8 f2 r_dn) • f2 := by
  decide +kernel

private lemma sm_cartan_combo (i : Fin 8) :
    (-1 : ℚ) * hT3L i + (3 / 5 : ℚ) * hY i + (2 / 5 : ℚ) * hX i =
      (![0, -1 / 2, 0, 0, 1 / 2, 0, 0, 0] : Fin 8 → ℚ) i := by
  fin_cases i <;> simp [hT3L, hY, hT3R, hBL2, hX] <;> norm_num

/-- **Exact `4/5 + 6/5 = 2` Cartan Decomposition Across All `6` `higgs24Pos6` Doublets (`CRY-156`):**
1. The `8` Cartan vectors `ewFamCartans8 = (hT3L, hY, hX, hV5, hFam1, hFam2, hT3c, hH8c)` are mutually
   `pairQ`-orthogonal with exact diagonal norm-squared values `![1/2, 5/6, 5/4, 12, 2, 6, 1/2, 6]`.
2. For EVERY `r_up ∈ higgs24Pos6` (`r_dn = r_up - Roof.node 1`, `v = intToRat8 r_dn`):
   - `pairQ v v = 2`, color shares `cartanShare hT3c v = 0` and `cartanShare hH8c v = 0`,
   - `SU(2)_L` share `cartanShare hT3L v = 1/2`, `U(1)_Y` share `cartanShare hY v = 3/10`,
     and SM gauge projection sum `cartanShare hT3L v + cartanShare hY v = 4/5`,
   - `U(1)_X` share `cartanShare hX v = 1/5`, `A_3^{fam}` shares `cartanShare hV5 v = 1/3` and
     `cartanShare hFam1 v + cartanShare hFam2 v = 2/3` (`sum = 1`),
   - Non-SM remainder `cartanShare hX v + (cartanShare hV5 v + cartanShare hFam1 v + cartanShare hFam2 v) = 6/5`,
     and `4/5 + 6/5 = 2 = pairQ v v`,
   - `v` expands identically over the `6` EW/X/family Cartans:
     `v = ∑ k : Fin 6, (pairQ (ewFamCartans6 k) v / pairQ (ewFamCartans6 k) (ewFamCartans6 k)) • ewFamCartans6 k`.
3. Rational SM D-term ratios: `(1 / 4 : ℚ) * (4 / 5 : ℚ) = 1 / 5` records the Cartan-share arithmetic reading
   for the `SU(2)_L x U(1)_Y` subalgebra (without separately projecting `[H, H^dag]` onto the `4D`
   `{T_1, T_2, T_3, sqrt(6/5) hY}` basis in Lean), giving
   `(2 * (1 / 5 : ℚ)) / (1 / 4 : ℚ) = 8 / 5` and `(2 * (1 / 5 : ℚ)) / ((1 + 3 / 5 : ℚ) / 4) = 1`,
   compared to full `E_8` YM `(1 / 4 : ℚ) * 2 = 1 / 2`, giving `4` and `5 / 2`. -/
theorem E8_Higgs_Cartan_FourFifths_SixFifths_Split :
    (∀ a b : Fin 8, pairQ (ewFamCartans8 a) (ewFamCartans8 b) = if a = b then ewFamNorms8 a else 0) ∧
    (∀ r_up ∈ higgs24Pos6,
      let v := intToRat8 (r_up - Roof.node 1)
      pairQ v v = 2 ∧
      cartanShare hT3c v = 0 ∧ cartanShare hH8c v = 0 ∧
      cartanShare hT3L v = 1 / 2 ∧ cartanShare hY v = 3 / 10 ∧
      cartanShare hT3L v + cartanShare hY v = 4 / 5 ∧
      cartanShare hX v = 1 / 5 ∧
      cartanShare hV5 v = 1 / 3 ∧
      cartanShare hFam1 v + cartanShare hFam2 v = 2 / 3 ∧
      cartanShare hV5 v + cartanShare hFam1 v + cartanShare hFam2 v = 1 ∧
      cartanShare hX v + (cartanShare hV5 v + cartanShare hFam1 v + cartanShare hFam2 v) = 6 / 5 ∧
      (∑ k : Fin 6, cartanShare (ewFamCartans6 k) v) = pairQ v v ∧
      v = ∑ k : Fin 6, (pairQ (ewFamCartans6 k) v / pairQ (ewFamCartans6 k) (ewFamCartans6 k)) • ewFamCartans6 k) ∧
    ((1 / 4 : ℚ) * (4 / 5 : ℚ) = 1 / 5 ∧
     (2 * (1 / 5 : ℚ)) / (1 / 4 : ℚ) = 8 / 5 ∧
     (2 * (1 / 5 : ℚ)) / ((1 + 3 / 5 : ℚ) / 4) = 1 ∧
     (1 / 4 : ℚ) * 2 = 1 / 2 ∧
     (2 * (1 / 2 : ℚ)) / (1 / 4 : ℚ) = 4 ∧
     (2 * (1 / 2 : ℚ)) / ((1 + 3 / 5 : ℚ) / 4) = 5 / 2) := by
  refine ⟨ewFamCartans8_gram, ?_, by norm_num⟩
  intro r_up hr
  obtain ⟨hp2, hc1, hh8, ht3, hy, hx, hpv5, hpfam, hrecon⟩ :=
    higgs24Pos6_cartan_int_data r_up hr
  set r_dn := r_up - Roof.node 1
  set v := intToRat8 r_dn
  have hn0 : pairQ hT3L hT3L = 1 / 2 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 0 0
  have hn1 : pairQ hY hY = 5 / 6 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 1 1
  have hn2 : pairQ hX hX = 5 / 4 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 2 2
  have hn3 : pairQ hV5 hV5 = 12 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 3 3
  have hn4 : pairQ hFam1 hFam1 = 2 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 4 4
  have hn5 : pairQ hFam2 hFam2 = 6 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 5 5
  have hn6 : pairQ hT3c hT3c = 1 / 2 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 6 6
  have hn7 : pairQ hH8c hH8c = 6 := by simpa [ewFamCartans8, ewFamNorms8] using ewFamCartans8_gram 7 7
  obtain ⟨qL, _, _, qY, _, qX, q3c, q8c⟩ := pairQ_charges_eq r_dn
  have hpv : pairQ v v = 2 := by rw [pairQ_intToRat8, hp2]; norm_num
  have hpc1 : pairQ hT3c v = 0 := by rw [q3c, hc1]; norm_num
  have hph8 : pairQ hH8c v = 0 := by rw [q8c, hh8]; norm_num
  have hpt3 : pairQ hT3L v = -1 / 2 := by rw [qL, ht3]; norm_num
  have hpy : pairQ hY v = 1 / 2 := by rw [qY, hy]; norm_num
  have hpx : pairQ hX v = 1 / 2 := by rw [qX, hx]; norm_num
  have hpv5Q : pairQ hV5 v = (pair8 omega6H r_dn : ℚ) := pairQ_intToRat8 omega6H r_dn
  have hpf1Q : pairQ hFam1 v = (pair8 (Roof.node 6) r_dn : ℚ) := pairQ_intToRat8 (Roof.node 6) r_dn
  have hpf2Q : pairQ hFam2 v = (pair8 (Roof.node 6 + 2 • Roof.node 7) r_dn : ℚ) :=
    pairQ_intToRat8 (Roof.node 6 + 2 • Roof.node 7) r_dn
  have hs3c : cartanShare hT3c v = 0 := by simp [cartanShare, hpc1, hn6]
  have hs8c : cartanShare hH8c v = 0 := by simp [cartanShare, hph8, hn7]
  have hsL : cartanShare hT3L v = 1 / 2 := by simp [cartanShare, hpt3, hn0]; norm_num
  have hsY : cartanShare hY v = 3 / 10 := by simp [cartanShare, hpy, hn1]; norm_num
  have hsX : cartanShare hX v = 1 / 5 := by simp [cartanShare, hpx, hn2]; norm_num
  have hsV5 : cartanShare hV5 v = 1 / 3 := by
    simp only [cartanShare, hpv5Q, hn3]
    rcases hpv5 with h | h <;> rw [h] <;> norm_num
  have hsFam : cartanShare hFam1 v + cartanShare hFam2 v = 2 / 3 := by
    simp only [cartanShare, hpf1Q, hpf2Q, hn4, hn5]
    rcases hpfam with ⟨hf1, hf2 | hf2⟩ | ⟨hf1 | hf1, hf2 | hf2⟩ <;>
      rw [hf1, hf2] <;> norm_num
  have hsSum6 : (∑ k : Fin 6, cartanShare (ewFamCartans6 k) v) = pairQ v v := by
    simp only [Fin.sum_univ_six, ewFamCartans6, hsL, hsY, hsX, hsV5]
    linarith
  have hvec : v = ∑ k : Fin 6, (pairQ (ewFamCartans6 k) v / pairQ (ewFamCartans6 k) (ewFamCartans6 k)) • ewFamCartans6 k := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_six, ewFamCartans6,
      hpt3, hpy, hpx, hpv5Q, hpf1Q, hpf2Q, hn0, hn1, hn2, hn3, hn4, hn5]
    have hi : (12 : ℚ) * (r_dn i : ℚ) =
        ((![0, -6, 0, 0, 6, 0, 0, 0] : Fin 8 → ℤ) i : ℚ) +
        (pair8 omega6H r_dn : ℚ) * (omega6H i : ℚ) +
        6 * (pair8 (Roof.node 6) r_dn : ℚ) * (Roof.node 6 i : ℚ) +
        2 * (pair8 (Roof.node 6 + 2 • Roof.node 7) r_dn : ℚ) * ((Roof.node 6 + 2 • Roof.node 7) i : ℚ) := by
      have hzq := congrArg (Int.cast : ℤ → ℚ) (congrFun hrecon i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat] at hzq ⊢
      linarith
    have hbase : ((![0, -6, 0, 0, 6, 0, 0, 0] : Fin 8 → ℤ) i : ℚ) =
        12 * (![0, -1 / 2, 0, 0, 1 / 2, 0, 0, 0] : Fin 8 → ℚ) i := by
      fin_cases i <;> norm_num
    have hsm : (-1 / 2 : ℚ) / (1 / 2 : ℚ) * hT3L i + (1 / 2 : ℚ) / (5 / 6 : ℚ) * hY i +
        (1 / 2 : ℚ) / (5 / 4 : ℚ) * hX i =
        (![0, -1 / 2, 0, 0, 1 / 2, 0, 0, 0] : Fin 8 → ℚ) i := by
      have h1 : (-1 / 2 : ℚ) / (1 / 2 : ℚ) = -1 := by norm_num
      have h2 : (1 / 2 : ℚ) / (5 / 6 : ℚ) = 3 / 5 := by norm_num
      have h3 : (1 / 2 : ℚ) / (5 / 4 : ℚ) = 2 / 5 := by norm_num
      rw [h1, h2, h3]
      exact sm_cartan_combo i
    simp only [v, intToRat8, hV5, hFam1, hFam2]
    calc (r_dn i : ℚ) = ((12 : ℚ) * (r_dn i : ℚ)) / 12 := by ring
      _ = ((![0, -6, 0, 0, 6, 0, 0, 0] : Fin 8 → ℤ) i : ℚ) / 12 +
          (pair8 omega6H r_dn : ℚ) / 12 * (omega6H i : ℚ) +
          (pair8 (Roof.node 6) r_dn : ℚ) / 2 * (Roof.node 6 i : ℚ) +
          (pair8 (Roof.node 6 + 2 • Roof.node 7) r_dn : ℚ) / 6 * ((Roof.node 6 + 2 • Roof.node 7) i : ℚ) := by
            rw [hi]; ring
      _ = (![0, -1 / 2, 0, 0, 1 / 2, 0, 0, 0] : Fin 8 → ℚ) i +
          (pair8 omega6H r_dn : ℚ) / 12 * (omega6H i : ℚ) +
          (pair8 (Roof.node 6) r_dn : ℚ) / 2 * (Roof.node 6 i : ℚ) +
          (pair8 (Roof.node 6 + 2 • Roof.node 7) r_dn : ℚ) / 6 * ((Roof.node 6 + 2 • Roof.node 7) i : ℚ) := by
            rw [hbase]; ring
      _ = _ := by rw [← hsm]
  refine ⟨hpv, hs3c, hs8c, hsL, hsY, ?_, hsX, hsV5, hsFam, ?_, ?_, hsSum6, hvec⟩
  · rw [hsL, hsY]; norm_num
  · rw [add_assoc, hsV5, hsFam]; norm_num
  · rw [hsX, add_assoc (cartanShare hV5 v), hsV5, hsFam]; norm_num

/-! ### §4.5 Exact `36`-Pair Two-Higgs Classification (`24 + 6 + 6`), `M^2_quartic`, & Flavon Portal (`CRY-156`) -/

/-- Neutral `Y = +1/2` Higgs component `hu0 = r_u - Roof.node 1` (`qEM = 0, T_{3L} = -1/2, Y = +1/2`). -/
def hu0Root (r_u : Fin 8 → ℤ) : Fin 8 → ℤ := r_u - Roof.node 1

/-- Neutral `Y = -1/2` conjugate Higgs component `hd0 = -(r_d - Roof.node 1)` (`qEM = 0, T_{3L} = +1/2, Y = -1/2`). -/
def hd0Root (r_d : Fin 8 → ℤ) : Fin 8 → ℤ := -(r_d - Roof.node 1)

/-- Single-root complex scalar field `h E_r` in `E8AlgElem`. -/
def rootFieldE8 (r : Fin 8 → ℤ) (h : ℂ) : E8AlgElem where
  h := 0
  terms := [(r, h)]

/-- All `6 x 6 = 36` ordered pairs `(r_u, r_d)` from `higgs24Pos6`. -/
def twoHiggsPairs36 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  higgs24Pos6.flatMap fun r_u => higgs24Pos6.map fun r_d => (r_u, r_d)

/-- Class 1 (`24` pairs): `pair8 hu0 hd0 = -1`, `hu0 + hd0 ∈ a3Roots12`, `hu0 - hd0 ∉ e8Roots`. -/
def twoHiggsClass1 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  twoHiggsPairs36.filter fun p => decide (pair8 (hu0Root p.1) (hd0Root p.2) = -1)

/-- Class 2 (`6` pairs): `pair8 hu0 hd0 = 0`, neither sum nor diff in `e8Roots`. -/
def twoHiggsClass2 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  twoHiggsPairs36.filter fun p => decide (pair8 (hu0Root p.1) (hd0Root p.2) = 0)

/-- Class 3 (`6` conjugate pairs): `pair8 hu0 hd0 = -2`, `hd0 = -hu0`. -/
def twoHiggsClass3 : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  twoHiggsPairs36.filter fun p => decide (pair8 (hu0Root p.1) (hd0Root p.2) = -2)

/-- Two-Higgs Yang-Mills quartic polynomial `(g^2 / 2) (u^4 + c u^2 d^2 + d^4)` (`Emb A`: `c = pair8 hu0 hd0`, `Emb B`: `c = -pair8 hu0 hd0`). -/
noncomputable def V_twoHiggs_quartic (g c u d : ℝ) : ℝ :=
  (g ^ 2 / 2 : ℝ) * (u ^ 4 + c * u ^ 2 * d ^ 2 + d ^ 4)

/-- `3`-complex-plane Yang-Mills quartic potential `V_YM_planes g [Phi1 H1, Phi2 H1, Phi1 H2, Phi2 H2, Phi1 H3, Phi2 H3]`. -/
noncomputable def V_YM_3plane (g : ℝ) (H1 H2 H3 : E8AlgElem) : ℝ :=
  V_YM_planes g [e8Phi1 H1, e8Phi2 H1, e8Phi1 H2, e8Phi2 H2, e8Phi1 H3, e8Phi2 H3]

/-- `2`-complex-plane Yang-Mills quartic potential `V_YM_planes g [Phi1 H1, Phi2 H1, Phi1 H2, Phi2 H2]`. -/
noncomputable def V_YM_2plane (g : ℝ) (H1 H2 : E8AlgElem) : ℝ :=
  V_YM_planes g [e8Phi1 H1, e8Phi2 H1, e8Phi1 H2, e8Phi2 H2]

/-- Two-Higgs effective potential `m1Sq u^2 + m2Sq d^2 - 2 m12Sq u d + V_twoHiggs_quartic g c u d` (`m1Sq = m_1^2` convention in `phi_u = sqrt 2 u`, so `m1Sq u^2 = (1/2) m_1^2 phi_u^2`). -/
noncomputable def V_2H_eff (g c m1Sq m2Sq m12Sq u d : ℝ) : ℝ :=
  m1Sq * u ^ 2 + m2Sq * d ^ 2 - 2 * m12Sq * u * d + V_twoHiggs_quartic g c u d

/-- Quartic `m_A`-independent `2 x 2` CP-even scalar Hessian piece `g^2 v^2 [[sin^2 beta, (c/2) sin beta cos beta], [(c/2) sin beta cos beta, cos^2 beta]]`. -/
noncomputable def M2_quartic (g v c beta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![g ^ 2 * v ^ 2 * (Real.sin beta) ^ 2, g ^ 2 * v ^ 2 * (c / 2) * Real.sin beta * Real.cos beta],
    ![g ^ 2 * v ^ 2 * (c / 2) * Real.sin beta * Real.cos beta, g ^ 2 * v ^ 2 * (Real.cos beta) ^ 2]]

/-- Concrete flavon-portal neutral up-Higgs root `hu_12` (`(-2, -1, 0)` triple). -/
def hu12Portal : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, 0]

/-- Concrete flavon-portal neutral down-Higgs root `hd_13` (`(-2, -1, -1)` triple). -/
def hd13Portal : Fin 8 → ℤ := ![-1, -1, -2, -3, -3, -2, -1, -1]

/-- Concrete `A_3^{fam}` flavon root `phi_4` (`hu12Portal + hd13Portal + phi4Portal = 0`, `pair8 omega6H phi4Portal = 4`). -/
def phi4Portal : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 2, 1]

private lemma epsTits_sq (a b : Fin 8 → ℤ) : epsTits a b * epsTits a b = 1 := by
  unfold epsTits
  split_ifs <;> norm_num

private lemma E8Eq_dag {X Y : E8AlgElem} (h : E8Eq X Y) : E8Eq (e8Dag X) (e8Dag Y) := by
  constructor
  · ext i; simp only [e8Dag, congrFun h.1 i]
  · intro r; rw [e8Coeff_dag, e8Coeff_dag, h.2 (-r)]

private lemma e8Dag_add (X Y : E8AlgElem) :
    e8Dag (e8Add X Y) = e8Add (e8Dag X) (e8Dag Y) := by
  cases X; cases Y
  simp only [e8Dag, e8Add, List.map_append]
  congr 1
  ext i; simp [Pi.add_apply, star_add]

private lemma valid_rootFieldE8 {a : Fin 8 → ℤ} (ha : a ∈ e8Roots) (h : ℂ) :
    ValidE8Roots (rootFieldE8 a h) := by
  intro p hp
  simp only [rootFieldE8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl; exact ha

private lemma valid_e8Add {X Y : E8AlgElem} (hX : ValidE8Roots X) (hY : ValidE8Roots Y) :
    ValidE8Roots (e8Add X Y) := by
  intro p hp
  simp only [e8Add, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hX p hp
  · exact hY p hp

private lemma rootFieldE8_bracket_self_dag {a : Fin 8 → ℤ} (_ha : a ∈ e8Roots) (h : ℂ) :
    E8Eq (e8Bracket (rootFieldE8 a h) (e8Dag (rootFieldE8 a h)))
      { h := fun i => ((‖h‖ ^ 2 : ℝ) : ℂ) * (a i : ℂ), terms := [] } := by
  have haa : a + (-a) ∉ e8Roots := by
    have hz : a + (-a) = 0 := add_neg_cancel a
    rw [hz]; exact zero_not_mem_e8Roots
  have hca : ((cRoot8 a : ℂ) * (cRoot8 a : ℂ)) = 1 := by exact_mod_cast cRoot8_sq a
  have hh : h * starRingEnd ℂ h = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using mul_star_self_C h
  constructor
  · ext i
    simp only [e8Bracket, rootFieldE8, e8Dag, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, neg_neg, ite_true, Complex.star_def]
    calc h * ((cRoot8 a : ℂ) * starRingEnd ℂ h) * (cRoot8 a : ℂ) * (a i : ℂ)
        = ((cRoot8 a : ℂ) * (cRoot8 a : ℂ)) * (h * starRingEnd ℂ h) * (a i : ℂ) := by ring
      _ = ((‖h‖ ^ 2 : ℝ) : ℂ) * (a i : ℂ) := by rw [hca, hh, one_mul]
  · intro r
    rw [e8Coeff_bracket]
    simp only [rootFieldE8, e8Dag, Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero,
      sub_self, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      haa, false_and, ite_false, e8Coeff]

private lemma rootFieldE8_bracket_dag_zero {a b : Fin 8 → ℤ}
    (hne : a ≠ b) (hdiff : a + (-b) ∉ e8Roots) (h1 h2 : ℂ) :
    E8Eq (e8Bracket (rootFieldE8 a h1) (e8Dag (rootFieldE8 b h2))) e8Zero := by
  constructor
  · ext i
    simp only [e8Bracket, rootFieldE8, e8Dag, e8Zero, Pi.zero_apply, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_neg, hne, ite_false]
  · intro r
    rw [e8Coeff_bracket]
    simp only [rootFieldE8, e8Dag, e8Zero, e8Coeff, Pi.zero_apply, star_zero, zero_mul,
      Finset.sum_const_zero, sub_self, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hdiff, false_and, ite_false]

private lemma rootFieldE8_sum2_comm {a b : Fin 8 → ℤ}
    (ha : a ∈ e8Roots) (hb : b ∈ e8Roots) (hne : a ≠ b)
    (hd1 : a + (-b) ∉ e8Roots) (hd2 : b + (-a) ∉ e8Roots) (h1 h2 : ℂ) :
    E8Eq (e8Bracket (e8Add (rootFieldE8 a h1) (rootFieldE8 b h2))
      (e8Dag (e8Add (rootFieldE8 a h1) (rootFieldE8 b h2))))
      { h := fun i => ((‖h1‖ ^ 2 : ℝ) : ℂ) * (a i : ℂ) + ((‖h2‖ ^ 2 : ℝ) : ℂ) * (b i : ℂ)
        terms := [] } := by
  set H1 := rootFieldE8 a h1
  set H2 := rootFieldE8 b h2
  rw [e8Dag_add]
  refine (e8Bracket_add_left H1 H2 (e8Add (e8Dag H1) (e8Dag H2))).trans ?_
  refine (E8Eq_add (e8Bracket_add_right H1 (e8Dag H1) (e8Dag H2))
    (e8Bracket_add_right H2 (e8Dag H1) (e8Dag H2))).trans ?_
  have h11 := rootFieldE8_bracket_self_dag ha h1
  have h22 := rootFieldE8_bracket_self_dag hb h2
  have h12 := rootFieldE8_bracket_dag_zero hne hd1 h1 h2
  have h21 := rootFieldE8_bracket_dag_zero hne.symm hd2 h2 h1
  have hcomb := E8Eq_add (E8Eq_add h11 h12) (E8Eq_add h21 h22)
  refine hcomb.trans ?_
  constructor
  · ext i; simp [e8Add, e8Zero]
  · intro r; simp [e8Coeff, e8Add, e8Zero]

private lemma rootFieldE8_sum3_comm {a b d : Fin 8 → ℤ}
    (ha : a ∈ e8Roots) (hb : b ∈ e8Roots) (hd : d ∈ e8Roots)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (dab : a + (-b) ∉ e8Roots) (dba : b + (-a) ∉ e8Roots)
    (dad : a + (-d) ∉ e8Roots) (dda : d + (-a) ∉ e8Roots)
    (dbd : b + (-d) ∉ e8Roots) (ddb : d + (-b) ∉ e8Roots)
    (h1 h2 h3 : ℂ) :
    E8Eq (e8Bracket (e8Add (e8Add (rootFieldE8 a h1) (rootFieldE8 b h2)) (rootFieldE8 d h3))
      (e8Dag (e8Add (e8Add (rootFieldE8 a h1) (rootFieldE8 b h2)) (rootFieldE8 d h3))))
      { h := fun i => ((‖h1‖ ^ 2 : ℝ) : ℂ) * (a i : ℂ) + ((‖h2‖ ^ 2 : ℝ) : ℂ) * (b i : ℂ) +
          ((‖h3‖ ^ 2 : ℝ) : ℂ) * (d i : ℂ)
        terms := [] } := by
  set H1 := rootFieldE8 a h1
  set H2 := rootFieldE8 b h2
  set H3 := rootFieldE8 d h3
  rw [e8Dag_add, e8Dag_add]
  have hstep1 := e8Bracket_add_left (e8Add H1 H2) H3 (e8Add (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3))
  have hL : E8Eq (e8Bracket (e8Add H1 H2) (e8Add (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)))
      (e8Add (e8Bracket H1 (e8Add (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)))
        (e8Bracket H2 (e8Add (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)))) :=
    e8Bracket_add_left H1 H2 _
  have hR1 : E8Eq (e8Bracket H1 (e8Add (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)))
      (e8Add (e8Add (e8Bracket H1 (e8Dag H1)) (e8Bracket H1 (e8Dag H2))) (e8Bracket H1 (e8Dag H3))) :=
    (e8Bracket_add_right H1 (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)).trans
      (E8Eq_add (e8Bracket_add_right H1 (e8Dag H1) (e8Dag H2)) (E8Eq.refl _))
  have hR2 : E8Eq (e8Bracket H2 (e8Add (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)))
      (e8Add (e8Add (e8Bracket H2 (e8Dag H1)) (e8Bracket H2 (e8Dag H2))) (e8Bracket H2 (e8Dag H3))) :=
    (e8Bracket_add_right H2 (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)).trans
      (E8Eq_add (e8Bracket_add_right H2 (e8Dag H1) (e8Dag H2)) (E8Eq.refl _))
  have hR3 : E8Eq (e8Bracket H3 (e8Add (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)))
      (e8Add (e8Add (e8Bracket H3 (e8Dag H1)) (e8Bracket H3 (e8Dag H2))) (e8Bracket H3 (e8Dag H3))) :=
    (e8Bracket_add_right H3 (e8Add (e8Dag H1) (e8Dag H2)) (e8Dag H3)).trans
      (E8Eq_add (e8Bracket_add_right H3 (e8Dag H1) (e8Dag H2)) (E8Eq.refl _))
  have h11 := rootFieldE8_bracket_self_dag ha h1
  have h22 := rootFieldE8_bracket_self_dag hb h2
  have h33 := rootFieldE8_bracket_self_dag hd h3
  have h12 := rootFieldE8_bracket_dag_zero hab dab h1 h2
  have h21 := rootFieldE8_bracket_dag_zero hab.symm dba h2 h1
  have h13 := rootFieldE8_bracket_dag_zero had dad h1 h3
  have h31 := rootFieldE8_bracket_dag_zero had.symm dda h3 h1
  have h23 := rootFieldE8_bracket_dag_zero hbd dbd h2 h3
  have h32 := rootFieldE8_bracket_dag_zero hbd.symm ddb h3 h2
  have hall := hstep1.trans (E8Eq_add (hL.trans (E8Eq_add
    (hR1.trans (E8Eq_add (E8Eq_add h11 h12) h13))
    (hR2.trans (E8Eq_add (E8Eq_add h21 h22) h23))))
    (hR3.trans (E8Eq_add (E8Eq_add h31 h32) h33)))
  refine hall.trans ?_
  constructor
  · ext i; simp [e8Add, e8Zero]
  · intro r; simp [e8Coeff, e8Add, e8Zero]

private lemma e8KillingB_cartan2 (c1 c2 : ℝ) (a b : Fin 8 → ℤ) :
    let C : E8AlgElem := { h := fun i => (c1 : ℂ) * (a i : ℂ) + (c2 : ℂ) * (b i : ℂ), terms := [] }
    e8KillingB C C =
      ((c1 ^ 2 * (pair8 a a : ℝ) + 2 * c1 * c2 * (pair8 a b : ℝ) + c2 ^ 2 * (pair8 b b : ℝ) : ℝ) : ℂ) := by
  dsimp only
  simp only [e8KillingB, List.map_nil, List.sum_nil, add_zero]
  change cPair (fun i => (c1 : ℂ) * (a i : ℂ) + (c2 : ℂ) * (b i : ℂ))
      (fun j => (c1 : ℂ) * (a j : ℂ) + (c2 : ℂ) * (b j : ℂ)) = _
  simp only [cPair_add_left, cPair_add_right, cPair_smul_left, cPair_smul_right, cPair_int]
  rw [pair8_symm b a]
  push_cast; ring

private lemma e8KillingB_cartan3 (c1 c2 c3 : ℝ) (a b d : Fin 8 → ℤ) :
    let C : E8AlgElem :=
      { h := fun i => (c1 : ℂ) * (a i : ℂ) + (c2 : ℂ) * (b i : ℂ) + (c3 : ℂ) * (d i : ℂ), terms := [] }
    e8KillingB C C =
      ((c1 ^ 2 * (pair8 a a : ℝ) + c2 ^ 2 * (pair8 b b : ℝ) + c3 ^ 2 * (pair8 d d : ℝ) +
        2 * c1 * c2 * (pair8 a b : ℝ) + 2 * c1 * c3 * (pair8 a d : ℝ) + 2 * c2 * c3 * (pair8 b d : ℝ) : ℝ) : ℂ) := by
  dsimp only
  simp only [e8KillingB, List.map_nil, List.sum_nil, add_zero]
  change cPair (fun i => (c1 : ℂ) * (a i : ℂ) + (c2 : ℂ) * (b i : ℂ) + (c3 : ℂ) * (d i : ℂ))
      (fun j => (c1 : ℂ) * (a j : ℂ) + (c2 : ℂ) * (b j : ℂ) + (c3 : ℂ) * (d j : ℂ)) = _
  simp only [cPair_add_left, cPair_add_right, cPair_smul_left, cPair_smul_right, cPair_int]
  rw [pair8_symm b a, pair8_symm d a, pair8_symm d b]
  push_cast; ring

private lemma e8KillingB_cartan1 (c : ℝ) (a : Fin 8 → ℤ) :
    let C : E8AlgElem := { h := fun i => (c : ℂ) * (a i : ℂ), terms := [] }
    e8KillingB C C = ((c ^ 2 * (pair8 a a : ℝ) : ℝ) : ℂ) := by
  dsimp only
  simp only [e8KillingB, List.map_nil, List.sum_nil, add_zero]
  change cPair (fun i => (c : ℂ) * (a i : ℂ)) (fun j => (c : ℂ) * (a j : ℂ)) = _
  rw [cPair_smul_left, cPair_smul_right, cPair_int]
  push_cast; ring

private lemma e8KillingB_rootField_cross_root {a b : Fin 8 → ℤ}
    (hab : a + b ∈ e8Roots) (h1 h2 : ℂ) :
    e8KillingB (e8Bracket (rootFieldE8 a h1) (rootFieldE8 b h2))
      (e8Dag (e8Bracket (rootFieldE8 a h1) (rootFieldE8 b h2))) =
      ((‖h1‖ ^ 2 * ‖h2‖ ^ 2 : ℝ) : ℂ) := by
  have hne : a ≠ -b := by
    intro h; rw [h, neg_add_cancel] at hab; exact zero_not_mem_e8Roots hab
  have hbr : E8Eq (e8Bracket (rootFieldE8 a h1) (rootFieldE8 b h2))
      { h := 0, terms := [(a + b, (epsTits a b : ℂ) * h1 * h2)] } := by
    constructor
    · ext i
      simp only [e8Bracket, rootFieldE8, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, hne, ite_false, Pi.zero_apply]
    · intro r
      rw [e8Coeff_bracket]
      simp only [rootFieldE8, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_self,
        zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hab, true_and, e8Coeff]
  rw [e8KillingB_congr hbr (E8Eq_dag hbr)]
  simp only [e8KillingB, e8Dag, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_neg,
    ite_true, Complex.star_def, map_mul, map_intCast]
  have heps : ((epsTits a b : ℂ) * (epsTits a b : ℂ)) = 1 := by exact_mod_cast epsTits_sq a b
  have hcr : ((cRoot8 (a + b) : ℂ) * (cRoot8 (a + b) : ℂ)) = 1 := by
    exact_mod_cast cRoot8_sq (a + b)
  have hu : h1 * starRingEnd ℂ h1 = ((‖h1‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using mul_star_self_C h1
  have hd : h2 * starRingEnd ℂ h2 = ((‖h2‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using mul_star_self_C h2
  calc ((epsTits a b : ℂ) * h1 * h2) *
        ((cRoot8 (a + b) : ℂ) * ((epsTits a b : ℂ) * starRingEnd ℂ h1 * starRingEnd ℂ h2)) *
        (cRoot8 (a + b) : ℂ)
      = ((epsTits a b : ℂ) * (epsTits a b : ℂ)) *
        ((cRoot8 (a + b) : ℂ) * (cRoot8 (a + b) : ℂ)) *
        (h1 * starRingEnd ℂ h1) * (h2 * starRingEnd ℂ h2) := by ring
    _ = ((‖h1‖ ^ 2 * ‖h2‖ ^ 2 : ℝ) : ℂ) := by rw [heps, hcr, hu, hd]; push_cast; ring

private lemma e8KillingB_rootField_cross_neg {a : Fin 8 → ℤ} (ha : a ∈ e8Roots) (h1 h2 : ℂ) :
    e8KillingB (e8Bracket (rootFieldE8 a h1) (rootFieldE8 (-a) h2))
      (e8Dag (e8Bracket (rootFieldE8 a h1) (rootFieldE8 (-a) h2))) =
      ((2 * ‖h1‖ ^ 2 * ‖h2‖ ^ 2 : ℝ) : ℂ) := by
  have haa : a + (-a) ∉ e8Roots := by
    have hz : a + (-a) = 0 := add_neg_cancel a
    rw [hz]; exact zero_not_mem_e8Roots
  have hbr : E8Eq (e8Bracket (rootFieldE8 a h1) (rootFieldE8 (-a) h2))
      { h := fun i => h1 * h2 * (cRoot8 a : ℂ) * (a i : ℂ), terms := [] } := by
    constructor
    · ext i
      simp only [e8Bracket, rootFieldE8, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, neg_neg, ite_true]
    · intro r
      rw [e8Coeff_bracket]
      simp only [rootFieldE8, e8Coeff, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_self,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        haa, false_and, ite_false]
  rw [e8KillingB_congr hbr (E8Eq_dag hbr)]
  have hpa : pair8 a a = 2 := e8Roots_normSq_two a ha
  have hca : ((cRoot8 a : ℂ) * (cRoot8 a : ℂ)) = 1 := by exact_mod_cast cRoot8_sq a
  have hu : h1 * starRingEnd ℂ h1 = ((‖h1‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using mul_star_self_C h1
  have hd : h2 * starRingEnd ℂ h2 = ((‖h2‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using mul_star_self_C h2
  simp only [e8KillingB, e8Dag, List.map_nil, List.sum_nil, add_zero, Complex.star_def,
    map_mul, map_intCast]
  change cPair (fun i => h1 * h2 * (cRoot8 a : ℂ) * (a i : ℂ))
      (fun j => starRingEnd ℂ h1 * starRingEnd ℂ h2 * (cRoot8 a : ℂ) * (a j : ℂ)) = _
  rw [cPair_smul_left, cPair_smul_right, cPair_int, hpa]
  calc (h1 * h2 * (cRoot8 a : ℂ)) *
        ((starRingEnd ℂ h1 * starRingEnd ℂ h2 * (cRoot8 a : ℂ)) * ((2 : ℤ) : ℂ))
      = 2 * ((cRoot8 a : ℂ) * (cRoot8 a : ℂ)) * (h1 * starRingEnd ℂ h1) * (h2 * starRingEnd ℂ h2) := by
          push_cast; ring
    _ = ((2 * ‖h1‖ ^ 2 * ‖h2‖ ^ 2 : ℝ) : ℂ) := by rw [hca, hu, hd]; push_cast; ring

private lemma e8KillingB_rootField_cross_zero {a b : Fin 8 → ℤ}
    (hne : a ≠ -b) (hnot : a + b ∉ e8Roots) (h1 h2 : ℂ) :
    e8KillingB (e8Bracket (rootFieldE8 a h1) (rootFieldE8 b h2))
      (e8Dag (e8Bracket (rootFieldE8 a h1) (rootFieldE8 b h2))) = 0 := by
  have hbr : E8Eq (e8Bracket (rootFieldE8 a h1) (rootFieldE8 b h2)) e8Zero := by
    constructor
    · ext i
      simp only [e8Bracket, rootFieldE8, e8Zero, Pi.zero_apply, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hne, ite_false]
    · intro r
      rw [e8Coeff_bracket]
      simp only [rootFieldE8, e8Zero, e8Coeff, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        sub_self, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hnot, false_and, ite_false]
  rw [e8KillingB_congr hbr (E8Eq_dag hbr)]
  simp [e8KillingB, e8Dag, e8Zero]

private lemma twoHiggs_lengths :
    twoHiggsPairs36.length = 36 ∧
    twoHiggsClass1.length = 24 ∧
    twoHiggsClass2.length = 6 ∧
    twoHiggsClass3.length = 6 := by
  decide +kernel

private lemma mem_twoHiggsPairs36_iff (p : (Fin 8 → ℤ) × (Fin 8 → ℤ)) :
    p ∈ twoHiggsPairs36 ↔ p.1 ∈ higgs24Pos6 ∧ p.2 ∈ higgs24Pos6 := by
  simp only [twoHiggsPairs36, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r_u, hru, r_d, hrd, hp⟩
    rw [← hp]
    exact ⟨hru, hrd⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h1, p.2, h2, rfl⟩

private lemma mem_twoHiggsClass1_iff (p : (Fin 8 → ℤ) × (Fin 8 → ℤ)) :
    p ∈ twoHiggsClass1 ↔ p ∈ twoHiggsPairs36 ∧ pair8 (hu0Root p.1) (hd0Root p.2) = -1 := by
  simp only [twoHiggsClass1, List.mem_filter, decide_eq_true_eq]

private lemma mem_twoHiggsClass2_iff (p : (Fin 8 → ℤ) × (Fin 8 → ℤ)) :
    p ∈ twoHiggsClass2 ↔ p ∈ twoHiggsPairs36 ∧ pair8 (hu0Root p.1) (hd0Root p.2) = 0 := by
  simp only [twoHiggsClass2, List.mem_filter, decide_eq_true_eq]

private lemma mem_twoHiggsClass3_iff (p : (Fin 8 → ℤ) × (Fin 8 → ℤ)) :
    p ∈ twoHiggsClass3 ↔ p ∈ twoHiggsPairs36 ∧ pair8 (hu0Root p.1) (hd0Root p.2) = -2 := by
  simp only [twoHiggsClass3, List.mem_filter, decide_eq_true_eq]

private lemma twoHiggs_base_int :
    ∀ r_u ∈ higgs24Pos6, ∀ r_d ∈ higgs24Pos6,
      pair8 (hu0Root r_u) (hd0Root r_d) = -1 ∨
      pair8 (hu0Root r_u) (hd0Root r_d) = 0 ∨
      pair8 (hu0Root r_u) (hd0Root r_d) = -2 := by
  decide +kernel

private lemma twoHiggs_roots_mem :
    ∀ r_u ∈ higgs24Pos6, ∀ r_d ∈ higgs24Pos6,
      hu0Root r_u ∈ e8Roots ∧ hd0Root r_d ∈ e8Roots ∧ hu0Root r_u ≠ hd0Root r_d := by
  decide +kernel

private lemma twoHiggs_diff_not_mem :
    ∀ r_u ∈ higgs24Pos6, ∀ r_d ∈ higgs24Pos6,
      hu0Root r_u + (-hd0Root r_d) ∉ e8Roots ∧
      hd0Root r_d + (-hu0Root r_u) ∉ e8Roots ∧
      hu0Root r_u - hd0Root r_d ∉ e8Roots := by
  decide +kernel

private lemma twoHiggs_cls1_int :
    ∀ r_u ∈ higgs24Pos6, ∀ r_d ∈ higgs24Pos6,
      pair8 (hu0Root r_u) (hd0Root r_d) = -1 →
      hu0Root r_u + hd0Root r_d ∈ a3Roots12 ∧
      hu0Root r_u + hd0Root r_d ∈ e8Roots := by
  decide +kernel

private lemma twoHiggs_cls2_int :
    ∀ r_u ∈ higgs24Pos6, ∀ r_d ∈ higgs24Pos6,
      pair8 (hu0Root r_u) (hd0Root r_d) = 0 →
      hu0Root r_u + hd0Root r_d ∉ e8Roots ∧
      hd0Root r_d ≠ -hu0Root r_u := by
  decide +kernel

private lemma twoHiggs_cls3_int :
    ∀ r_u ∈ higgs24Pos6, ∀ r_d ∈ higgs24Pos6,
      pair8 (hu0Root r_u) (hd0Root r_d) = -2 →
      hd0Root r_d = -hu0Root r_u ∧
      hu0Root r_u + hd0Root r_d ∉ e8Roots := by
  decide +kernel

private lemma twoHiggsPairs36_data :
    twoHiggsPairs36.length = 36 ∧
    twoHiggsClass1.length = 24 ∧
    twoHiggsClass2.length = 6 ∧
    twoHiggsClass3.length = 6 ∧
    (∀ p ∈ twoHiggsPairs36, p ∈ twoHiggsClass1 ∨ p ∈ twoHiggsClass2 ∨ p ∈ twoHiggsClass3) ∧
    (∀ p ∈ twoHiggsPairs36,
      let hu0 := hu0Root p.1
      let hd0 := hd0Root p.2
      hu0 ∈ e8Roots ∧ hd0 ∈ e8Roots ∧
      hu0 ≠ hd0 ∧ hu0 + (-hd0) ∉ e8Roots ∧ hd0 + (-hu0) ∉ e8Roots) ∧
    (∀ p ∈ twoHiggsClass1,
      let hu0 := hu0Root p.1
      let hd0 := hd0Root p.2
      pair8 hu0 hd0 = -1 ∧ hu0 + hd0 ∈ a3Roots12 ∧ hu0 + hd0 ∈ e8Roots ∧ hu0 - hd0 ∉ e8Roots) ∧
    (∀ p ∈ twoHiggsClass2,
      let hu0 := hu0Root p.1
      let hd0 := hd0Root p.2
      pair8 hu0 hd0 = 0 ∧ hu0 + hd0 ∉ e8Roots ∧ hu0 - hd0 ∉ e8Roots ∧ hd0 ≠ -hu0) ∧
    (∀ p ∈ twoHiggsClass3,
      let hu0 := hu0Root p.1
      let hd0 := hd0Root p.2
      pair8 hu0 hd0 = -2 ∧ hd0 = -hu0 ∧ hu0 + hd0 ∉ e8Roots ∧ hu0 - hd0 ∉ e8Roots) := by
  obtain ⟨hl36, hl1, hl2, hl3⟩ := twoHiggs_lengths
  refine ⟨hl36, hl1, hl2, hl3, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := (mem_twoHiggsPairs36_iff p).mp hp
    rcases twoHiggs_base_int p.1 h1 p.2 h2 with h | h | h
    · exact Or.inl ((mem_twoHiggsClass1_iff p).mpr ⟨hp, h⟩)
    · exact Or.inr (Or.inl ((mem_twoHiggsClass2_iff p).mpr ⟨hp, h⟩))
    · exact Or.inr (Or.inr ((mem_twoHiggsClass3_iff p).mpr ⟨hp, h⟩))
  · intro p hp
    obtain ⟨h1, h2⟩ := (mem_twoHiggsPairs36_iff p).mp hp
    obtain ⟨hm1, hm2, hne⟩ := twoHiggs_roots_mem p.1 h1 p.2 h2
    obtain ⟨hd1, hd2, _⟩ := twoHiggs_diff_not_mem p.1 h1 p.2 h2
    exact ⟨hm1, hm2, hne, hd1, hd2⟩
  · intro p hp
    obtain ⟨hp36, hp1⟩ := (mem_twoHiggsClass1_iff p).mp hp
    obtain ⟨h1, h2⟩ := (mem_twoHiggsPairs36_iff p).mp hp36
    obtain ⟨ha3, he8⟩ := twoHiggs_cls1_int p.1 h1 p.2 h2 hp1
    obtain ⟨_, _, hdiff⟩ := twoHiggs_diff_not_mem p.1 h1 p.2 h2
    exact ⟨hp1, ha3, he8, hdiff⟩
  · intro p hp
    obtain ⟨hp36, hp0⟩ := (mem_twoHiggsClass2_iff p).mp hp
    obtain ⟨h1, h2⟩ := (mem_twoHiggsPairs36_iff p).mp hp36
    obtain ⟨hnsum, hneg⟩ := twoHiggs_cls2_int p.1 h1 p.2 h2 hp0
    obtain ⟨_, _, hdiff⟩ := twoHiggs_diff_not_mem p.1 h1 p.2 h2
    exact ⟨hp0, hnsum, hdiff, hneg⟩
  · intro p hp
    obtain ⟨hp36, hp2⟩ := (mem_twoHiggsClass3_iff p).mp hp
    obtain ⟨h1, h2⟩ := (mem_twoHiggsPairs36_iff p).mp hp36
    obtain ⟨hneg, hnsum⟩ := twoHiggs_cls3_int p.1 h1 p.2 h2 hp2
    obtain ⟨_, _, hdiff⟩ := twoHiggs_diff_not_mem p.1 h1 p.2 h2
    exact ⟨hp2, hneg, hnsum, hdiff⟩

private def ruPortal : Fin 8 → ℤ := ![-1, -1, -2, -3, -2, -2, -1, 0]
private def rdPortal : Fin 8 → ℤ := ![1, 2, 2, 3, 3, 2, 1, 1]

private lemma flavonPortal_mems_roots :
    ruPortal ∈ higgs24Pos6 ∧ rdPortal ∈ higgs24Pos6 ∧
    hu0Root ruPortal = hu12Portal ∧ hd0Root rdPortal = hd13Portal ∧
    hu12Portal + hd13Portal + phi4Portal = 0 := by
  decide +kernel

private lemma flavonPortal_roots :
    phi4Portal ∈ a3Roots12 ∧ phi4Portal ∈ e8Roots ∧
    hu12Portal ∈ e8Roots ∧ hd13Portal ∈ e8Roots ∧
    hu12Portal + hd13Portal ∈ e8Roots ∧ hu12Portal + phi4Portal ∈ e8Roots ∧
    hd13Portal + phi4Portal ∈ e8Roots := by
  decide +kernel

private lemma flavonPortal_pairs :
    pair8 omega6H phi4Portal = 4 ∧
    pair8 hu12Portal hd13Portal = -1 ∧
    pair8 hu12Portal phi4Portal = -1 ∧
    pair8 hd13Portal phi4Portal = -1 ∧
    pair8 (hu0Root ruPortal) (hd0Root rdPortal) = -1 := by
  decide +kernel

private lemma flavonPortal_nes :
    hu12Portal ≠ hd13Portal ∧ hu12Portal ≠ phi4Portal ∧ hd13Portal ≠ phi4Portal := by
  decide +kernel

private lemma flavonPortal_diffs :
    hu12Portal + (-hd13Portal) ∉ e8Roots ∧ hd13Portal + (-hu12Portal) ∉ e8Roots ∧
    hu12Portal + (-phi4Portal) ∉ e8Roots ∧ phi4Portal + (-hu12Portal) ∉ e8Roots ∧
    hd13Portal + (-phi4Portal) ∉ e8Roots ∧ phi4Portal + (-hd13Portal) ∉ e8Roots := by
  decide +kernel

private lemma flavonPortal_data :
    ruPortal ∈ higgs24Pos6 ∧ rdPortal ∈ higgs24Pos6 ∧
    (ruPortal, rdPortal) ∈ twoHiggsClass1 ∧
    hu0Root ruPortal = hu12Portal ∧ hd0Root rdPortal = hd13Portal ∧
    hu12Portal + hd13Portal + phi4Portal = 0 ∧
    phi4Portal ∈ a3Roots12 ∧ phi4Portal ∈ e8Roots ∧
    hu12Portal ∈ e8Roots ∧ hd13Portal ∈ e8Roots ∧
    pair8 omega6H phi4Portal = 4 ∧
    pair8 hu12Portal hd13Portal = -1 ∧ pair8 hu12Portal phi4Portal = -1 ∧ pair8 hd13Portal phi4Portal = -1 ∧
    hu12Portal + hd13Portal ∈ e8Roots ∧ hu12Portal + phi4Portal ∈ e8Roots ∧ hd13Portal + phi4Portal ∈ e8Roots ∧
    hu12Portal ≠ hd13Portal ∧ hu12Portal ≠ phi4Portal ∧ hd13Portal ≠ phi4Portal ∧
    hu12Portal + (-hd13Portal) ∉ e8Roots ∧ hd13Portal + (-hu12Portal) ∉ e8Roots ∧
    hu12Portal + (-phi4Portal) ∉ e8Roots ∧ phi4Portal + (-hu12Portal) ∉ e8Roots ∧
    hd13Portal + (-phi4Portal) ∉ e8Roots ∧ phi4Portal + (-hd13Portal) ∉ e8Roots := by
  obtain ⟨hru, hrd, hu, hd, hsum⟩ := flavonPortal_mems_roots
  obtain ⟨hpa3, hpf, hpu, hpd, hsud, hsuf, hsdf⟩ := flavonPortal_roots
  obtain ⟨hom, hpud, hpuf, hpdf, hcls⟩ := flavonPortal_pairs
  obtain ⟨nud, nuf, ndf⟩ := flavonPortal_nes
  obtain ⟨dud, ddu, duf, dfu, ddf, dfd⟩ := flavonPortal_diffs
  have hmem1 : (ruPortal, rdPortal) ∈ twoHiggsClass1 :=
    (mem_twoHiggsClass1_iff (ruPortal, rdPortal)).mpr
      ⟨(mem_twoHiggsPairs36_iff (ruPortal, rdPortal)).mpr ⟨hru, hrd⟩, hcls⟩
  exact ⟨hru, hrd, hmem1, hu, hd, hsum, hpa3, hpf, hpu, hpd, hom, hpud, hpuf, hpdf,
    hsud, hsuf, hsdf, nud, nuf, ndf, dud, ddu, duf, dfu, ddf, dfd⟩

private lemma V_YM_twoRoots_1plane {a b : Fin 8 → ℤ}
    (ha : a ∈ e8Roots) (hb : b ∈ e8Roots) (hne : a ≠ b)
    (hd1 : a + (-b) ∉ e8Roots) (hd2 : b + (-a) ∉ e8Roots) (g : ℝ) (h_u h_d : ℂ) :
    V_YM_1plane g (e8Add (rootFieldE8 a h_u) (rootFieldE8 b h_d)) =
      V_twoHiggs_quartic g (pair8 a b : ℝ) (‖h_u‖) (‖h_d‖) := by
  have hval := valid_e8Add (valid_rootFieldE8 ha h_u) (valid_rootFieldE8 hb h_d)
  have hcomm := rootFieldE8_sum2_comm ha hb hne hd1 hd2 h_u h_d
  unfold V_YM_1plane V_twoHiggs_quartic
  rw [V_YM_1plane_eq g _ hval, e8KillingB_congr hcomm hcomm, e8KillingB_cartan2]
  rw [e8Roots_normSq_two a ha, e8Roots_normSq_two b hb]
  simp only [Complex.ofReal_re]
  push_cast; ring

private lemma V_YM_twoRoots_2plane {a b : Fin 8 → ℤ}
    (ha : a ∈ e8Roots) (hb : b ∈ e8Roots)
    (hd1 : a + (-b) ∉ e8Roots) (hne : a ≠ b) (g : ℝ) (h_u h_d : ℂ) :
    ((b = -a ∧ pair8 a b = -2) ∨ (a + b ∈ e8Roots ∧ pair8 a b = -1) ∨
      (a ≠ -b ∧ a + b ∉ e8Roots ∧ pair8 a b = 0)) →
    V_YM_2plane g (rootFieldE8 a h_u) (rootFieldE8 b h_d) =
      V_twoHiggs_quartic g (-(pair8 a b : ℝ)) (‖h_u‖) (‖h_d‖) := by
  intro hcls
  set Hu := rootFieldE8 a h_u
  set Hd := rootFieldE8 b h_d
  have h11 := rootFieldE8_bracket_self_dag ha h_u
  have h22 := rootFieldE8_bracket_self_dag hb h_d
  have hB11 : e8KillingB (e8Bracket Hu (e8Dag Hu)) (e8Bracket Hu (e8Dag Hu)) =
      ((2 * (‖h_u‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [e8KillingB_congr h11 h11, e8KillingB_cartan1, e8Roots_normSq_two a ha]
    push_cast; ring
  have hB22 : e8KillingB (e8Bracket Hd (e8Dag Hd)) (e8Bracket Hd (e8Dag Hd)) =
      ((2 * (‖h_d‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [e8KillingB_congr h22 h22, e8KillingB_cartan1, e8Roots_normSq_two b hb]
    push_cast; ring
  have h12d := rootFieldE8_bracket_dag_zero hne hd1 h_u h_d
  have hB12d : e8KillingB (e8Bracket Hu (e8Dag Hd)) (e8Dag (e8Bracket Hu (e8Dag Hd))) = 0 := by
    rw [e8KillingB_congr h12d (E8Eq_dag h12d)]
    simp [e8KillingB, e8Dag, e8Zero]
  have hB12 : (e8KillingB (e8Bracket Hu Hd) (e8Dag (e8Bracket Hu Hd))).re =
      -(pair8 a b : ℝ) * ‖h_u‖ ^ 2 * ‖h_d‖ ^ 2 := by
    rcases hcls with ⟨rfl, hp⟩ | ⟨hab, hp⟩ | ⟨hne', hnot, hp⟩
    · rw [e8KillingB_rootField_cross_neg ha h_u h_d, hp, Complex.ofReal_re]; push_cast; ring
    · rw [e8KillingB_rootField_cross_root hab h_u h_d, hp, Complex.ofReal_re]; push_cast; ring
    · rw [e8KillingB_rootField_cross_zero hne' hnot h_u h_d, hp, Complex.zero_re]; push_cast; ring
  unfold V_YM_2plane V_twoHiggs_quartic
  rw [V_YM_2plane_eq g Hu Hd (valid_rootFieldE8 ha h_u) (valid_rootFieldE8 hb h_d),
    hB11, hB22, hB12d, hB12]
  simp only [Complex.ofReal_re, Complex.zero_re]
  ring

private lemma M2_quartic_props (g v c beta : ℝ) :
    Matrix.trace (M2_quartic g v c beta) = g ^ 2 * v ^ 2 ∧
    Matrix.det (M2_quartic g v c beta) =
      g ^ 4 * v ^ 4 * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 * (1 - c ^ 2 / 4) ∧
    dotProduct ![Real.sin beta, Real.cos beta] (M2_quartic g v c beta *ᵥ ![Real.sin beta, Real.cos beta]) =
      g ^ 2 * v ^ 2 * (1 + ((c - 2) / 4 : ℝ) * (Real.sin (2 * beta)) ^ 2) ∧
    (g ≠ 0 → v ≠ 0 →
      dotProduct ![Real.sin beta, Real.cos beta] (M2_quartic g v c beta *ᵥ ![Real.sin beta, Real.cos beta]) /
        (g ^ 2 * v ^ 2 / 4) = 4 + (c - 2) * (Real.sin (2 * beta)) ^ 2) := by
  have h1 : (Real.sin beta) ^ 2 + (Real.cos beta) ^ 2 = 1 := Real.sin_sq_add_cos_sq beta
  have hsin2 : Real.sin (2 * beta) = 2 * Real.sin beta * Real.cos beta := Real.sin_two_mul beta
  have htr : Matrix.trace (M2_quartic g v c beta) = g ^ 2 * v ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, M2_quartic,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (g ^ 2 * v ^ 2) * h1
  have hdet : Matrix.det (M2_quartic g v c beta) =
      g ^ 4 * v ^ 4 * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 * (1 - c ^ 2 / 4) := by
    rw [Matrix.det_fin_two]
    simp [M2_quartic]
    ring
  have hmh : dotProduct ![Real.sin beta, Real.cos beta]
      (M2_quartic g v c beta *ᵥ ![Real.sin beta, Real.cos beta]) =
      g ^ 2 * v ^ 2 * (1 + ((c - 2) / 4 : ℝ) * (Real.sin (2 * beta)) ^ 2) := by
    simp only [M2_quartic, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsin2]
    linear_combination (g ^ 2 * v ^ 2 * ((Real.sin beta) ^ 2 + (Real.cos beta) ^ 2 + 1)) * h1
  refine ⟨htr, hdet, hmh, ?_⟩
  intro hg hv
  rw [hmh]
  field_simp [hg, hv]

private lemma V_2H_eff_decoupling_props (g v c beta m1Sq m2Sq m12Sq : ℝ) :
    (m1Sq * Real.sin beta =
        m12Sq * Real.cos beta - (g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * (Real.sin beta) ^ 2 + c * (Real.cos beta) ^ 2) * Real.sin beta →
      m2Sq * Real.cos beta =
        m12Sq * Real.sin beta - (g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * (Real.cos beta) ^ 2 + c * (Real.sin beta) ^ 2) * Real.cos beta →
      ∀ h : ℝ,
        let s := Real.sin beta
        let co := Real.cos beta
        let k2 : ℝ := s ^ 4 + c * s ^ 2 * co ^ 2 + co ^ 4
        V_2H_eff g c m1Sq m2Sq m12Sq ((v + h) * s / Real.sqrt 2) ((v + h) * co / Real.sqrt 2) =
          -(1 / 8 : ℝ) * g ^ 2 * v ^ 4 * k2 +
          (1 / 2 : ℝ) * (g ^ 2 * v ^ 2 * (1 + ((c - 2) / 4 : ℝ) * (Real.sin (2 * beta)) ^ 2)) * h ^ 2 +
          (1 / 2 : ℝ) * g ^ 2 * v * k2 * h ^ 3 +
          (1 / 8 : ℝ) * g ^ 2 * k2 * h ^ 4) ∧
    (∀ du dd : ℝ,
      let s := Real.sin beta
      let co := Real.cos beta
      let m1q : ℝ := -(g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * s ^ 2 + c * co ^ 2)
      let m2q : ℝ := -(g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * co ^ 2 + c * s ^ 2)
      V_2H_eff g c m1q m2q 0 ((v * s + du) / Real.sqrt 2) ((v * co + dd) / Real.sqrt 2) =
        -(1 / 8 : ℝ) * g ^ 2 * v ^ 4 * (s ^ 4 + c * s ^ 2 * co ^ 2 + co ^ 4) +
        (1 / 2 : ℝ) * dotProduct ![du, dd] (M2_quartic g v c beta *ᵥ ![du, dd]) +
        (1 / 2 : ℝ) * g ^ 2 * v * (s * du ^ 3 + (c / 2) * (co * du ^ 2 * dd + s * du * dd ^ 2) + co * dd ^ 3) +
        (1 / 8 : ℝ) * g ^ 2 * (du ^ 4 + c * du ^ 2 * dd ^ 2 + dd ^ 4)) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (Real.sin beta) ^ 2 + (Real.cos beta) ^ 2 = 1 := Real.sin_sq_add_cos_sq beta
  have hsin2 : Real.sin (2 * beta) = 2 * Real.sin beta * Real.cos beta := Real.sin_two_mul beta
  constructor
  · intro ht1 ht2 h
    dsimp only
    have hms : m1Sq * (Real.sin beta) ^ 2 =
        m12Sq * Real.cos beta * Real.sin beta -
        (g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * (Real.sin beta) ^ 2 + c * (Real.cos beta) ^ 2) * (Real.sin beta) ^ 2 := by
      calc m1Sq * (Real.sin beta) ^ 2 = (m1Sq * Real.sin beta) * Real.sin beta := by ring
        _ = _ := by rw [ht1]; ring
    have hmc : m2Sq * (Real.cos beta) ^ 2 =
        m12Sq * Real.sin beta * Real.cos beta -
        (g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * (Real.cos beta) ^ 2 + c * (Real.sin beta) ^ 2) * (Real.cos beta) ^ 2 := by
      calc m2Sq * (Real.cos beta) ^ 2 = (m2Sq * Real.cos beta) * Real.cos beta := by ring
        _ = _ := by rw [ht2]; ring
    have hk : (Real.sin beta) ^ 4 + c * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 + (Real.cos beta) ^ 4 =
        1 + ((c - 2) / 4 : ℝ) * (Real.sin (2 * beta)) ^ 2 := by
      rw [hsin2]
      linear_combination ((Real.sin beta) ^ 2 + (Real.cos beta) ^ 2 + 1) * h1
    unfold V_2H_eff V_twoHiggs_quartic
    have h2u : (((v + h) * Real.sin beta) / Real.sqrt 2) ^ 2 = (v + h) ^ 2 * (Real.sin beta) ^ 2 / 2 := by
      rw [div_pow, hsq2]; ring
    have h2d : (((v + h) * Real.cos beta) / Real.sqrt 2) ^ 2 = (v + h) ^ 2 * (Real.cos beta) ^ 2 / 2 := by
      rw [div_pow, hsq2]; ring
    have hud : (((v + h) * Real.sin beta) / Real.sqrt 2) * (((v + h) * Real.cos beta) / Real.sqrt 2) =
        (v + h) ^ 2 * (Real.sin beta * Real.cos beta) / 2 := by
      calc (((v + h) * Real.sin beta) / Real.sqrt 2) * (((v + h) * Real.cos beta) / Real.sqrt 2)
          = ((v + h) ^ 2 * (Real.sin beta * Real.cos beta)) / ((Real.sqrt 2) ^ 2) := by ring
        _ = (v + h) ^ 2 * (Real.sin beta * Real.cos beta) / 2 := by rw [hsq2]
    have h4u : (((v + h) * Real.sin beta) / Real.sqrt 2) ^ 4 =
        ((v + h) ^ 2 * (Real.sin beta) ^ 2 / 2) ^ 2 := by
      calc _ = ((((v + h) * Real.sin beta) / Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = _ := by rw [h2u]
    have h4d : (((v + h) * Real.cos beta) / Real.sqrt 2) ^ 4 =
        ((v + h) ^ 2 * (Real.cos beta) ^ 2 / 2) ^ 2 := by
      calc _ = ((((v + h) * Real.cos beta) / Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = _ := by rw [h2d]
    rw [mul_assoc (2 * m12Sq), h4u, h4d, hud, h2u, h2d]
    calc m1Sq * ((v + h) ^ 2 * (Real.sin beta) ^ 2 / 2) +
          m2Sq * ((v + h) ^ 2 * (Real.cos beta) ^ 2 / 2) -
          2 * m12Sq * ((v + h) ^ 2 * (Real.sin beta * Real.cos beta) / 2) +
          g ^ 2 / 2 * (((v + h) ^ 2 * (Real.sin beta) ^ 2 / 2) ^ 2 +
            c * ((v + h) ^ 2 * (Real.sin beta) ^ 2 / 2) * ((v + h) ^ 2 * (Real.cos beta) ^ 2 / 2) +
            ((v + h) ^ 2 * (Real.cos beta) ^ 2 / 2) ^ 2)
        = (v + h) ^ 2 / 2 * (m1Sq * (Real.sin beta) ^ 2 + m2Sq * (Real.cos beta) ^ 2 -
            2 * m12Sq * (Real.sin beta * Real.cos beta)) +
          g ^ 2 / 8 * (v + h) ^ 4 * ((Real.sin beta) ^ 4 + c * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 +
            (Real.cos beta) ^ 4) := by ring
      _ = (v + h) ^ 2 / 2 * (-(g ^ 2 * v ^ 2 / 2) * ((Real.sin beta) ^ 4 +
            c * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 + (Real.cos beta) ^ 4)) +
          g ^ 2 / 8 * (v + h) ^ 4 * ((Real.sin beta) ^ 4 + c * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 +
            (Real.cos beta) ^ 4) := by rw [hms, hmc]; ring
      _ = _ := by rw [hk]; ring
  · intro du dd
    dsimp only
    unfold V_2H_eff V_twoHiggs_quartic M2_quartic
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h2u : ((v * Real.sin beta + du) / Real.sqrt 2) ^ 2 = (v * Real.sin beta + du) ^ 2 / 2 := by
      rw [div_pow, hsq2]
    have h2d : ((v * Real.cos beta + dd) / Real.sqrt 2) ^ 2 = (v * Real.cos beta + dd) ^ 2 / 2 := by
      rw [div_pow, hsq2]
    have h4u : ((v * Real.sin beta + du) / Real.sqrt 2) ^ 4 = ((v * Real.sin beta + du) ^ 2 / 2) ^ 2 := by
      calc _ = (((v * Real.sin beta + du) / Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = _ := by rw [h2u]
    have h4d : ((v * Real.cos beta + dd) / Real.sqrt 2) ^ 4 = ((v * Real.cos beta + dd) ^ 2 / 2) ^ 2 := by
      calc _ = (((v * Real.cos beta + dd) / Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = _ := by rw [h2d]
    rw [h4u, h4d, h2u, h2d]
    ring

private lemma twoHiggs_class1_props :
    ∀ p ∈ twoHiggsClass1, ∀ g : ℝ, ∀ h_u h_d : ℂ,
      let hu0 := hu0Root p.1; let hd0 := hd0Root p.2
      pair8 hu0 hd0 = -1 ∧ hu0 + hd0 ∈ a3Roots12 ∧ hu0 - hd0 ∉ e8Roots ∧
      V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) =
        V_twoHiggs_quartic g (-1) ‖h_u‖ ‖h_d‖ ∧
      V_YM_2plane g (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d) =
        V_twoHiggs_quartic g 1 ‖h_u‖ ‖h_d‖ := by
  intro p hp g h_u h_d
  dsimp only
  obtain ⟨_, _, _, _, _, hbase, hcls1, _, _⟩ := twoHiggsPairs36_data
  obtain ⟨ha, hb, hne, hd1, hd2⟩ := hbase p ((mem_twoHiggsClass1_iff p).mp hp).1
  obtain ⟨hp1, ha3, hsum, hdiff⟩ := hcls1 p hp
  have h1p := V_YM_twoRoots_1plane ha hb hne hd1 hd2 g h_u h_d
  have h2p := V_YM_twoRoots_2plane ha hb hd1 hne g h_u h_d (Or.inr (Or.inl ⟨hsum, hp1⟩))
  rw [hp1] at h1p h2p
  simp only [Int.cast_neg, Int.cast_one, neg_neg] at h1p h2p
  exact ⟨hp1, ha3, hdiff, h1p, h2p⟩

private lemma twoHiggs_class2_props :
    ∀ p ∈ twoHiggsClass2, ∀ g : ℝ, ∀ h_u h_d : ℂ,
      let hu0 := hu0Root p.1; let hd0 := hd0Root p.2
      pair8 hu0 hd0 = 0 ∧ hu0 + hd0 ∉ e8Roots ∧ hu0 - hd0 ∉ e8Roots ∧
      V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) =
        V_twoHiggs_quartic g 0 ‖h_u‖ ‖h_d‖ ∧
      V_YM_2plane g (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d) =
        V_twoHiggs_quartic g 0 ‖h_u‖ ‖h_d‖ := by
  intro p hp g h_u h_d
  dsimp only
  obtain ⟨_, _, _, _, _, hbase, _, hcls2, _⟩ := twoHiggsPairs36_data
  obtain ⟨ha, hb, hne, hd1, hd2⟩ := hbase p ((mem_twoHiggsClass2_iff p).mp hp).1
  obtain ⟨hp0, hnsum, hndiff, hneg⟩ := hcls2 p hp
  have h1p := V_YM_twoRoots_1plane ha hb hne hd1 hd2 g h_u h_d
  have h2p := V_YM_twoRoots_2plane ha hb hd1 hne g h_u h_d
    (Or.inr (Or.inr ⟨fun h => hneg (by rw [h, neg_neg]), hnsum, hp0⟩))
  rw [hp0] at h1p h2p
  simp only [Int.cast_zero, neg_zero] at h1p h2p
  exact ⟨hp0, hnsum, hndiff, h1p, h2p⟩

private lemma twoHiggs_class3_props :
    ∀ p ∈ twoHiggsClass3, ∀ g : ℝ, ∀ h_u h_d : ℂ,
      let hu0 := hu0Root p.1; let hd0 := hd0Root p.2
      pair8 hu0 hd0 = -2 ∧ hd0 = -hu0 ∧
      V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) =
        (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 2 - ‖h_d‖ ^ 2) ^ 2 ∧
      (‖h_u‖ = ‖h_d‖ → V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) = 0) ∧
      V_YM_2plane g (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d) =
        (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 2 + ‖h_d‖ ^ 2) ^ 2 := by
  intro p hp g h_u h_d
  dsimp only
  obtain ⟨_, _, _, _, _, hbase, _, _, hcls3⟩ := twoHiggsPairs36_data
  obtain ⟨ha, hb, hne, hd1, hd2⟩ := hbase p ((mem_twoHiggsClass3_iff p).mp hp).1
  obtain ⟨hp2, hneg, _, _⟩ := hcls3 p hp
  have h1p := V_YM_twoRoots_1plane ha hb hne hd1 hd2 g h_u h_d
  have h2p := V_YM_twoRoots_2plane ha hb hd1 hne g h_u h_d (Or.inl ⟨hneg, hp2⟩)
  rw [hp2] at h1p h2p
  unfold V_twoHiggs_quartic at h1p h2p
  have h1' : V_YM_1plane g (e8Add (rootFieldE8 (hu0Root p.1) h_u) (rootFieldE8 (hd0Root p.2) h_d)) =
      (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 2 - ‖h_d‖ ^ 2) ^ 2 := by
    rw [h1p]; push_cast; ring
  have h2' : V_YM_2plane g (rootFieldE8 (hu0Root p.1) h_u) (rootFieldE8 (hd0Root p.2) h_d) =
      (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 2 + ‖h_d‖ ^ 2) ^ 2 := by
    rw [h2p]; push_cast; ring
  refine ⟨hp2, hneg, h1', ?_, h2'⟩
  intro heq
  rw [h1', heq]; ring

private lemma M2_quartic_neg2_ratio (g v beta : ℝ) (hg : g ≠ 0) (hv : v ≠ 0) :
    dotProduct ![Real.sin beta, Real.cos beta] (M2_quartic g v (-2) beta *ᵥ ![Real.sin beta, Real.cos beta]) /
      (g ^ 2 * v ^ 2 / 4) = 4 * (Real.cos (2 * beta)) ^ 2 := by
  have hmp := (M2_quartic_props g v (-2) beta).2.2.2 hg hv
  have h1 : (Real.sin (2 * beta)) ^ 2 = 1 - (Real.cos (2 * beta)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * beta)]
  rw [hmp, h1]; ring

private lemma real_sos3_eq_zero_iff (x y z : ℝ) :
    (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2 = 0 ↔ x = y ∧ y = z := by
  constructor
  · intro h
    have h12 : (x - y) ^ 2 = 0 := by linarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
    have h23 : (y - z) ^ 2 = 0 := by linarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h12), sub_eq_zero.mp (sq_eq_zero_iff.mp h23)⟩
  · rintro ⟨rfl, rfl⟩; ring

private lemma e8KillingB_rootField_self_sq {r : Fin 8 → ℤ} (hr : r ∈ e8Roots) (z : ℂ) :
    e8KillingB (e8Bracket (rootFieldE8 r z) (e8Dag (rootFieldE8 r z)))
      (e8Bracket (rootFieldE8 r z) (e8Dag (rootFieldE8 r z))) =
      ((2 * (‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hb := rootFieldE8_bracket_self_dag hr z
  rw [e8KillingB_congr hb hb, e8KillingB_cartan1, e8Roots_normSq_two r hr]
  push_cast; ring

private lemma flavonPortal_V3_V1_complex (g : ℝ) (h_u h_d h_f : ℂ) :
    let Hu := rootFieldE8 hu12Portal h_u
    let Hd := rootFieldE8 hd13Portal h_d
    let Hf := rootFieldE8 phi4Portal h_f
    V_YM_3plane g Hu Hd Hf =
      (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 4 + ‖h_d‖ ^ 4 + ‖h_f‖ ^ 4 +
        ‖h_u‖ ^ 2 * ‖h_d‖ ^ 2 + ‖h_u‖ ^ 2 * ‖h_f‖ ^ 2 + ‖h_d‖ ^ 2 * ‖h_f‖ ^ 2) ∧
    0 ≤ V_YM_3plane g Hu Hd Hf ∧
    V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) =
      (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 4 + ‖h_d‖ ^ 4 + ‖h_f‖ ^ 4 -
        ‖h_u‖ ^ 2 * ‖h_d‖ ^ 2 - ‖h_u‖ ^ 2 * ‖h_f‖ ^ 2 - ‖h_d‖ ^ 2 * ‖h_f‖ ^ 2) ∧
    V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) =
      (g ^ 2 / 4 : ℝ) * ((‖h_u‖ ^ 2 - ‖h_d‖ ^ 2) ^ 2 + (‖h_u‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2 +
        (‖h_d‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2) ∧
    0 ≤ V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) ∧
    (g ≠ 0 → (V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) = 0 ↔ ‖h_u‖ = ‖h_d‖ ∧ ‖h_d‖ = ‖h_f‖)) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, hpf, hpu, hpd, _, hpud, hpuf, hpdf,
      hsud, hsuf, hsdf, nud, nuf, ndf, dud, ddu, duf, dfu, ddf, dfd⟩ := flavonPortal_data
  have hB12d : e8KillingB (e8Bracket (rootFieldE8 hu12Portal h_u) (e8Dag (rootFieldE8 hd13Portal h_d)))
      (e8Dag (e8Bracket (rootFieldE8 hu12Portal h_u) (e8Dag (rootFieldE8 hd13Portal h_d)))) = 0 := by
    have h0 := rootFieldE8_bracket_dag_zero nud dud h_u h_d
    rw [e8KillingB_congr h0 (E8Eq_dag h0)]; simp [e8KillingB, e8Dag, e8Zero]
  have hB13d : e8KillingB (e8Bracket (rootFieldE8 hu12Portal h_u) (e8Dag (rootFieldE8 phi4Portal h_f)))
      (e8Dag (e8Bracket (rootFieldE8 hu12Portal h_u) (e8Dag (rootFieldE8 phi4Portal h_f)))) = 0 := by
    have h0 := rootFieldE8_bracket_dag_zero nuf duf h_u h_f
    rw [e8KillingB_congr h0 (E8Eq_dag h0)]; simp [e8KillingB, e8Dag, e8Zero]
  have hB23d : e8KillingB (e8Bracket (rootFieldE8 hd13Portal h_d) (e8Dag (rootFieldE8 phi4Portal h_f)))
      (e8Dag (e8Bracket (rootFieldE8 hd13Portal h_d) (e8Dag (rootFieldE8 phi4Portal h_f)))) = 0 := by
    have h0 := rootFieldE8_bracket_dag_zero ndf ddf h_d h_f
    rw [e8KillingB_congr h0 (E8Eq_dag h0)]; simp [e8KillingB, e8Dag, e8Zero]
  have hv3 : V_YM_3plane g (rootFieldE8 hu12Portal h_u) (rootFieldE8 hd13Portal h_d)
        (rootFieldE8 phi4Portal h_f) =
      (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 4 + ‖h_d‖ ^ 4 + ‖h_f‖ ^ 4 +
        ‖h_u‖ ^ 2 * ‖h_d‖ ^ 2 + ‖h_u‖ ^ 2 * ‖h_f‖ ^ 2 + ‖h_d‖ ^ 2 * ‖h_f‖ ^ 2) := by
    unfold V_YM_3plane
    rw [V_YM_3plane_eq g _ _ _ (valid_rootFieldE8 hpu h_u) (valid_rootFieldE8 hpd h_d)
      (valid_rootFieldE8 hpf h_f)]
    rw [e8KillingB_rootField_self_sq hpu h_u, e8KillingB_rootField_self_sq hpd h_d,
      e8KillingB_rootField_self_sq hpf h_f]
    rw [e8KillingB_rootField_cross_root hsud h_u h_d, e8KillingB_rootField_cross_root hsuf h_u h_f,
      e8KillingB_rootField_cross_root hsdf h_d h_f, hB12d, hB13d, hB23d]
    simp only [Complex.ofReal_re, Complex.zero_re]
    ring
  have hv1 : V_YM_1plane g (e8Add (e8Add (rootFieldE8 hu12Portal h_u)
        (rootFieldE8 hd13Portal h_d)) (rootFieldE8 phi4Portal h_f)) =
      (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 4 + ‖h_d‖ ^ 4 + ‖h_f‖ ^ 4 -
        ‖h_u‖ ^ 2 * ‖h_d‖ ^ 2 - ‖h_u‖ ^ 2 * ‖h_f‖ ^ 2 - ‖h_d‖ ^ 2 * ‖h_f‖ ^ 2) := by
    have hval := valid_e8Add (valid_e8Add (valid_rootFieldE8 hpu h_u) (valid_rootFieldE8 hpd h_d))
      (valid_rootFieldE8 hpf h_f)
    have hcomm := rootFieldE8_sum3_comm hpu hpd hpf nud nuf ndf dud ddu duf dfu ddf dfd h_u h_d h_f
    unfold V_YM_1plane
    rw [V_YM_1plane_eq g _ hval, e8KillingB_congr hcomm hcomm, e8KillingB_cartan3]
    rw [e8Roots_normSq_two _ hpu, e8Roots_normSq_two _ hpd, e8Roots_normSq_two _ hpf,
      hpud, hpuf, hpdf]
    simp only [Complex.ofReal_re]
    push_cast; ring
  have hv1_sos : V_YM_1plane g (e8Add (e8Add (rootFieldE8 hu12Portal h_u)
        (rootFieldE8 hd13Portal h_d)) (rootFieldE8 phi4Portal h_f)) =
      (g ^ 2 / 4 : ℝ) * ((‖h_u‖ ^ 2 - ‖h_d‖ ^ 2) ^ 2 + (‖h_u‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2 +
        (‖h_d‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2) := by
    rw [hv1]; ring
  refine ⟨hv3, ?_, hv1, hv1_sos, ?_, ?_⟩
  · rw [hv3]; positivity
  · rw [hv1_sos]; positivity
  · intro hg
    rw [hv1_sos]
    constructor
    · intro hz
      have hg4 : (0 : ℝ) < g ^ 2 / 4 := by positivity
      have hsum0 : (‖h_u‖ ^ 2 - ‖h_d‖ ^ 2) ^ 2 + (‖h_u‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2 +
          (‖h_d‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hg4.ne'
      obtain ⟨hud_sq, hdf_sq⟩ := (real_sos3_eq_zero_iff (‖h_u‖ ^ 2) (‖h_d‖ ^ 2) (‖h_f‖ ^ 2)).mp hsum0
      exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hud_sq,
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdf_sq⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]; ring

private lemma flavonPortal_V3_V1_real (g u d f : ℝ) :
    let Hu := rootFieldE8 hu12Portal (u : ℂ)
    let Hd := rootFieldE8 hd13Portal (d : ℂ)
    let Hf := rootFieldE8 phi4Portal (f : ℂ)
    V_YM_3plane g Hu Hd Hf =
      (g ^ 2 / 2 : ℝ) * f ^ 4 + (g ^ 2 / 2 : ℝ) * f ^ 2 * (u ^ 2 + d ^ 2) +
        V_twoHiggs_quartic g 1 u d ∧
    V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) =
      (g ^ 2 / 2 : ℝ) * f ^ 4 - (g ^ 2 / 2 : ℝ) * f ^ 2 * (u ^ 2 + d ^ 2) +
        V_twoHiggs_quartic g (-1) u d := by
  dsimp only
  obtain ⟨hv3, _, hv1, _, _, _⟩ := flavonPortal_V3_V1_complex g (u : ℂ) (d : ℂ) (f : ℂ)
  have hnu : ‖(u : ℂ)‖ ^ 2 = u ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]; ring
  have hnd : ‖(d : ℂ)‖ ^ 2 = d ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]; ring
  have hnf : ‖(f : ℂ)‖ ^ 2 = f ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal]; ring
  have hnu4 : ‖(u : ℂ)‖ ^ 4 = u ^ 4 := by
    calc ‖(u : ℂ)‖ ^ 4 = (‖(u : ℂ)‖ ^ 2) ^ 2 := by ring
      _ = u ^ 4 := by rw [hnu]; ring
  have hnd4 : ‖(d : ℂ)‖ ^ 4 = d ^ 4 := by
    calc ‖(d : ℂ)‖ ^ 4 = (‖(d : ℂ)‖ ^ 2) ^ 2 := by ring
      _ = d ^ 4 := by rw [hnd]; ring
  have hnf4 : ‖(f : ℂ)‖ ^ 4 = f ^ 4 := by
    calc ‖(f : ℂ)‖ ^ 4 = (‖(f : ℂ)‖ ^ 2) ^ 2 := by ring
      _ = f ^ 4 := by rw [hnf]; ring
  unfold V_twoHiggs_quartic
  constructor
  · rw [hv3, hnu4, hnd4, hnf4, hnu, hnd, hnf]; ring
  · rw [hv1, hnu4, hnd4, hnf4, hnu, hnd, hnf]; ring

/-- **Exact `36`-Pair Two-Higgs Classification (`24 + 6 + 6`), Decoupling Mass Matrix, & Flavon Portal (`CRY-156`, `shape, not a result`):**
1. The `36 = 6 x 6` pairs `twoHiggsPairs36` from `higgs24Pos6` partition exhaustively into:
   - Class 1 (`24` pairs, `twoHiggsClass1`): `pair8 hu0 hd0 = -1`, `hu0 + hd0 ∈ a3Roots12`, `hu0 - hd0 ∉ e8Roots`,
     with `V_YM_1plane g (H_u + H_d) = V_twoHiggs_quartic g (-1) ‖h_u‖ ‖h_d‖ = (g^2/2)(‖h_u‖^4 - ‖h_u‖^2 ‖h_d‖^2 + ‖h_d‖^4)`
     and `V_YM_2plane g H_u H_d = V_twoHiggs_quartic g 1 ‖h_u‖ ‖h_d‖ = (g^2/2)(‖h_u‖^4 + ‖h_u‖^2 ‖h_d‖^2 + ‖h_d‖^4)`.
   - Class 2 (`6` pairs, `twoHiggsClass2`): `pair8 hu0 hd0 = 0`, neither sum nor diff in `e8Roots`,
     with `V_YM_1plane g (H_u + H_d) = V_YM_2plane g H_u H_d = V_twoHiggs_quartic g 0 ‖h_u‖ ‖h_d‖ = (g^2/2)(‖h_u‖^4 + ‖h_d‖^4)`.
   - Class 3 (`6` conjugate pairs, `twoHiggsClass3`): `pair8 hu0 hd0 = -2`, `hd0 = -hu0`,
     with `V_YM_1plane g (H_u + H_d) = (g^2/2)(‖h_u‖^2 - ‖h_d‖^2)^2` (exact `tan beta = 1` flat valley vanishing when `‖h_u‖ = ‖h_d‖`),
     and `V_YM_2plane g H_u H_d = (g^2/2)(‖h_u‖^2 + ‖h_d‖^2)^2`.
2. Along `(u, d) = (v sin beta / sqrt 2, v cos beta / sqrt 2)` in `V_2H_eff`, `M2_quartic` satisfies
   `Tr(M2_quartic) = g^2 v^2`, `det(M2_quartic) = g^4 v^4 sin^2 beta cos^2 beta (1 - c^2 / 4)`,
   light decoupling projection `m_h^2 = g^2 v^2 (1 + ((c - 2)/4) sin^2(2 beta))`, and for `g ≠ 0, v ≠ 0`:
   `m_h^2 / (g^2 v^2 / 4) = 4 + (c - 2) sin^2(2 beta)` (`4 cos^2(2 beta)` at Class 3 `Emb A` `c = -2`).
3. Concrete `E_8` flavon-portal triple `(hu12Portal, hd13Portal, phi4Portal)` (`hu12Portal + hd13Portal + phi4Portal = 0`,
   `phi4Portal ∈ a3Roots12`, `pair8 omega6H phi4Portal = 4`):
   - `3`-plane: `V_YM_3plane g H_u H_d H_f = (g^2/2)(‖h_u‖^4 + ‖h_d‖^4 + ‖h_f‖^4 + ‖h_u‖^2 ‖h_d‖^2 + ‖h_u‖^2 ‖h_f‖^2 + ‖h_d‖^2 ‖h_f‖^2) ≥ 0`
     (with positive quadratic cross-term `+(1/2) g^2 f^2 (u^2 + d^2)` stabilizing `u = d = 0`);
   - `1`-plane: `V_YM_1plane g (H_u + H_d + H_f) = (g^2/2)(‖h_u‖^4 + ‖h_d‖^4 + ‖h_f‖^4 - ‖h_u‖^2 ‖h_d‖^2 - ‖h_u‖^2 ‖h_f‖^2 - ‖h_d‖^2 ‖h_f‖^2)`
     `= (g^2/4)((‖h_u‖^2 - ‖h_d‖^2)^2 + (‖h_u‖^2 - ‖h_f‖^2)^2 + (‖h_d‖^2 - ‖h_f‖^2)^2) ≥ 0`,
     vanishing (for `g ≠ 0`) iff `‖h_u‖ = ‖h_d‖ ∧ ‖h_d‖ = ‖h_f‖`, and having negative quadratic cross-term
     `-(1/2) g^2 f^2 (u^2 + d^2)` at `u = d = 0` when `f ≠ 0`. -/
theorem E8_TwoHiggs_36Pairs_ThreeClasses_And_FlavonPortal :
    (twoHiggsPairs36.length = 36 ∧
      twoHiggsClass1.length = 24 ∧ twoHiggsClass2.length = 6 ∧ twoHiggsClass3.length = 6 ∧
      (∀ p ∈ twoHiggsPairs36, p ∈ twoHiggsClass1 ∨ p ∈ twoHiggsClass2 ∨ p ∈ twoHiggsClass3) ∧
      (∀ p ∈ twoHiggsClass1, ∀ g : ℝ, ∀ h_u h_d : ℂ,
        let hu0 := hu0Root p.1; let hd0 := hd0Root p.2
        pair8 hu0 hd0 = -1 ∧ hu0 + hd0 ∈ a3Roots12 ∧ hu0 - hd0 ∉ e8Roots ∧
        V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) =
          V_twoHiggs_quartic g (-1) ‖h_u‖ ‖h_d‖ ∧
        V_YM_2plane g (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d) =
          V_twoHiggs_quartic g 1 ‖h_u‖ ‖h_d‖) ∧
      (∀ p ∈ twoHiggsClass2, ∀ g : ℝ, ∀ h_u h_d : ℂ,
        let hu0 := hu0Root p.1; let hd0 := hd0Root p.2
        pair8 hu0 hd0 = 0 ∧ hu0 + hd0 ∉ e8Roots ∧ hu0 - hd0 ∉ e8Roots ∧
        V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) =
          V_twoHiggs_quartic g 0 ‖h_u‖ ‖h_d‖ ∧
        V_YM_2plane g (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d) =
          V_twoHiggs_quartic g 0 ‖h_u‖ ‖h_d‖) ∧
      (∀ p ∈ twoHiggsClass3, ∀ g : ℝ, ∀ h_u h_d : ℂ,
        let hu0 := hu0Root p.1; let hd0 := hd0Root p.2
        pair8 hu0 hd0 = -2 ∧ hd0 = -hu0 ∧
        V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) =
          (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 2 - ‖h_d‖ ^ 2) ^ 2 ∧
        (‖h_u‖ = ‖h_d‖ → V_YM_1plane g (e8Add (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d)) = 0) ∧
        V_YM_2plane g (rootFieldE8 hu0 h_u) (rootFieldE8 hd0 h_d) =
          (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 2 + ‖h_d‖ ^ 2) ^ 2)) ∧
    ((∀ g v c beta : ℝ,
        Matrix.trace (M2_quartic g v c beta) = g ^ 2 * v ^ 2 ∧
        Matrix.det (M2_quartic g v c beta) =
          g ^ 4 * v ^ 4 * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 * (1 - c ^ 2 / 4) ∧
        dotProduct ![Real.sin beta, Real.cos beta] (M2_quartic g v c beta *ᵥ ![Real.sin beta, Real.cos beta]) =
          g ^ 2 * v ^ 2 * (1 + ((c - 2) / 4 : ℝ) * (Real.sin (2 * beta)) ^ 2) ∧
        (g ≠ 0 → v ≠ 0 →
          dotProduct ![Real.sin beta, Real.cos beta] (M2_quartic g v c beta *ᵥ ![Real.sin beta, Real.cos beta]) /
            (g ^ 2 * v ^ 2 / 4) = 4 + (c - 2) * (Real.sin (2 * beta)) ^ 2)) ∧
      (∀ g v beta : ℝ, g ≠ 0 → v ≠ 0 →
        dotProduct ![Real.sin beta, Real.cos beta] (M2_quartic g v (-2) beta *ᵥ ![Real.sin beta, Real.cos beta]) /
          (g ^ 2 * v ^ 2 / 4) = 4 * (Real.cos (2 * beta)) ^ 2) ∧
      (∀ g v c beta m1Sq m2Sq m12Sq : ℝ,
        (m1Sq * Real.sin beta =
            m12Sq * Real.cos beta - (g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * (Real.sin beta) ^ 2 + c * (Real.cos beta) ^ 2) * Real.sin beta →
          m2Sq * Real.cos beta =
            m12Sq * Real.sin beta - (g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * (Real.cos beta) ^ 2 + c * (Real.sin beta) ^ 2) * Real.cos beta →
          ∀ h : ℝ,
            let s := Real.sin beta; let co := Real.cos beta
            let k2 : ℝ := s ^ 4 + c * s ^ 2 * co ^ 2 + co ^ 4
            V_2H_eff g c m1Sq m2Sq m12Sq ((v + h) * s / Real.sqrt 2) ((v + h) * co / Real.sqrt 2) =
              -(1 / 8 : ℝ) * g ^ 2 * v ^ 4 * k2 +
              (1 / 2 : ℝ) * (g ^ 2 * v ^ 2 * (1 + ((c - 2) / 4 : ℝ) * (Real.sin (2 * beta)) ^ 2)) * h ^ 2 +
              (1 / 2 : ℝ) * g ^ 2 * v * k2 * h ^ 3 +
              (1 / 8 : ℝ) * g ^ 2 * k2 * h ^ 4) ∧
        (∀ du dd : ℝ,
          let s := Real.sin beta; let co := Real.cos beta
          let m1q : ℝ := -(g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * s ^ 2 + c * co ^ 2)
          let m2q : ℝ := -(g ^ 2 * v ^ 2 / 4 : ℝ) * (2 * co ^ 2 + c * s ^ 2)
          V_2H_eff g c m1q m2q 0 ((v * s + du) / Real.sqrt 2) ((v * co + dd) / Real.sqrt 2) =
            -(1 / 8 : ℝ) * g ^ 2 * v ^ 4 * (s ^ 4 + c * s ^ 2 * co ^ 2 + co ^ 4) +
            (1 / 2 : ℝ) * dotProduct ![du, dd] (M2_quartic g v c beta *ᵥ ![du, dd]) +
            (1 / 2 : ℝ) * g ^ 2 * v * (s * du ^ 3 + (c / 2) * (co * du ^ 2 * dd + s * du * dd ^ 2) + co * dd ^ 3) +
            (1 / 8 : ℝ) * g ^ 2 * (du ^ 4 + c * du ^ 2 * dd ^ 2 + dd ^ 4)))) ∧
    (hu12Portal + hd13Portal + phi4Portal = 0 ∧
      phi4Portal ∈ a3Roots12 ∧ pair8 omega6H phi4Portal = 4 ∧
      (∀ g : ℝ, ∀ h_u h_d h_f : ℂ,
        let Hu := rootFieldE8 hu12Portal h_u
        let Hd := rootFieldE8 hd13Portal h_d
        let Hf := rootFieldE8 phi4Portal h_f
        V_YM_3plane g Hu Hd Hf =
          (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 4 + ‖h_d‖ ^ 4 + ‖h_f‖ ^ 4 +
            ‖h_u‖ ^ 2 * ‖h_d‖ ^ 2 + ‖h_u‖ ^ 2 * ‖h_f‖ ^ 2 + ‖h_d‖ ^ 2 * ‖h_f‖ ^ 2) ∧
        0 ≤ V_YM_3plane g Hu Hd Hf ∧
        V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) =
          (g ^ 2 / 2 : ℝ) * (‖h_u‖ ^ 4 + ‖h_d‖ ^ 4 + ‖h_f‖ ^ 4 -
            ‖h_u‖ ^ 2 * ‖h_d‖ ^ 2 - ‖h_u‖ ^ 2 * ‖h_f‖ ^ 2 - ‖h_d‖ ^ 2 * ‖h_f‖ ^ 2) ∧
        V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) =
          (g ^ 2 / 4 : ℝ) * ((‖h_u‖ ^ 2 - ‖h_d‖ ^ 2) ^ 2 + (‖h_u‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2 +
            (‖h_d‖ ^ 2 - ‖h_f‖ ^ 2) ^ 2) ∧
        0 ≤ V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) ∧
        (g ≠ 0 → (V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) = 0 ↔ ‖h_u‖ = ‖h_d‖ ∧ ‖h_d‖ = ‖h_f‖))) ∧
      (∀ g u d f : ℝ,
        let Hu := rootFieldE8 hu12Portal (u : ℂ)
        let Hd := rootFieldE8 hd13Portal (d : ℂ)
        let Hf := rootFieldE8 phi4Portal (f : ℂ)
        V_YM_3plane g Hu Hd Hf =
          (g ^ 2 / 2 : ℝ) * f ^ 4 + (g ^ 2 / 2 : ℝ) * f ^ 2 * (u ^ 2 + d ^ 2) +
            V_twoHiggs_quartic g 1 u d ∧
        V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) =
          (g ^ 2 / 2 : ℝ) * f ^ 4 - (g ^ 2 / 2 : ℝ) * f ^ 2 * (u ^ 2 + d ^ 2) +
            V_twoHiggs_quartic g (-1) u d)) := by
  obtain ⟨hl36, hl1, hl2, hl3, hpart, _⟩ := twoHiggsPairs36_data
  obtain ⟨_, _, _, _, _, hsum0, hpa3, _, _, _, hom, _⟩ := flavonPortal_data
  exact ⟨⟨hl36, hl1, hl2, hl3, hpart, twoHiggs_class1_props, twoHiggs_class2_props, twoHiggs_class3_props⟩,
    ⟨M2_quartic_props, M2_quartic_neg2_ratio, V_2H_eff_decoupling_props⟩,
    ⟨hsum0, hpa3, hom, flavonPortal_V3_V1_complex, flavonPortal_V3_V1_real⟩⟩

/-! ### §4.6 Unified Master Bridge D Part D1 Headline Theorem (`CRY-156`, `shape, not a result`) -/

/-- **Master Bridge D Part D1 (`E_8` Higgs Quartic, Cartan `4/5 + 6/5` Split, `36`-Pair Two-Higgs Classification, & Flavon Portal, `CRY-156`, `shape, not a result`):**
Bundles:
1. `E8_Higgs_YM_Quartic_And_MassRatios`: exact `E_8` `V_YM_1plane` (`(1/2) g^2 |H|^4 >= 0`, tree-level
   EWSB no-go `V = 0 ↔ H = 0`), canonical `4 x 4` real expansion around `(0, v/sqrt 2)` with `HasDerivAt`
   along the `4` 1D coordinate axes `Function.update 0 j s` (`diag(0, 0, 2 lam v^2, 0)`, off-diagonal zeros
   from the polynomial expansion `V_SM_doublet_expansion`), and mass ratios `m_H^2 / m_W^2 = 4`, `m_H / m_W = 2`,
   `m_H^2 / m_Z^2 = 5/2` (`lam = g^2/2`) vs `8/5` and `1` (`lam = g^2/5` Cartan-share reading);
2. `E8_Higgs_Cartan_FourFifths_SixFifths_Split`: exact `8D` orthogonal Cartan decomposition
   `4/5` (`1/2 SU(2)_L + 3/10 U(1)_Y`) `+ 6/5` (`1/5 U(1)_X + 1 A_3^{fam}`) `= 2` across all `6` `higgs24Pos6` doublets;
3. `E8_TwoHiggs_36Pairs_ThreeClasses_And_FlavonPortal`: `36 = 24 + 6 + 6` two-Higgs polynomial classification,
   decoupling `M2_quartic` (`Tr = g^2 v^2`, `det`, `m_h^2 / m_W^2 = 4 + (c - 2) sin^2(2 beta)`), and
   concrete flavon portal `(hu12Portal, hd13Portal, phi4Portal)` (`3`-plane stabilizing vs `1`-plane flat valley);
4. Gauge-sector link (`M2_EW_spectrum_and_custodial_rho`): `M2_EW` gives `m_W^2 = g^2 v^2 / 4` and
   `m_Z^2 = (g^2 + gp^2) v^2 / 4`, with `cos^2(theta_W) = 5/8` when `gp^2 / g^2 = 3/5`. -/
theorem E8_Higgs_YM_Quartic_CartanSplit_And_TwoHiggsFlavonPortal :
    (∀ r_up ∈ higgs24Pos6, ∀ g : ℝ, ∀ h_up h_dn : ℂ,
      V_YM_1plane g (higgsDoubletE8 r_up h_up h_dn) = (1 / 2 : ℝ) * g ^ 2 * (‖h_up‖ ^ 2 + ‖h_dn‖ ^ 2) ^ 2 ∧
      0 ≤ V_YM_1plane g (higgsDoubletE8 r_up h_up h_dn) ∧
      (0 < g → (V_YM_1plane g (higgsDoubletE8 r_up h_up h_dn) = 0 ↔ h_up = 0 ∧ h_dn = 0))) ∧
    (∀ lam v : ℝ, ∀ j : Fin 4, ∃ d1 : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => V_SM_doublet lam v (Function.update 0 j s)) (d1 t) t) ∧
      d1 0 = 0 ∧
      HasDerivAt d1 (if j = 2 then 2 * lam * v ^ 2 else 0) 0) ∧
    (∀ g v : ℝ, g ≠ 0 → v ≠ 0 →
      let mW2 := g ^ 2 * v ^ 2 / 4
      let mZ2 := (g ^ 2 + (3 / 5 : ℝ) * g ^ 2) * v ^ 2 / 4
      (2 * (g ^ 2 / 2) * v ^ 2) / mW2 = 4 ∧ (2 * (g ^ 2 / 2) * v ^ 2) / mZ2 = 5 / 2 ∧
      (2 * (g ^ 2 / 5) * v ^ 2) / mW2 = 8 / 5 ∧ (2 * (g ^ 2 / 5) * v ^ 2) / mZ2 = 1) ∧
    (∀ r_up ∈ higgs24Pos6,
      let v := intToRat8 (r_up - Roof.node 1)
      pairQ v v = 2 ∧
      cartanShare hT3L v + cartanShare hY v = 4 / 5 ∧
      cartanShare hX v + (cartanShare hV5 v + cartanShare hFam1 v + cartanShare hFam2 v) = 6 / 5 ∧
      (∑ k : Fin 6, cartanShare (ewFamCartans6 k) v) = pairQ v v) ∧
    (twoHiggsPairs36.length = 36 ∧
      twoHiggsClass1.length = 24 ∧ twoHiggsClass2.length = 6 ∧ twoHiggsClass3.length = 6 ∧
      (∀ g v c beta : ℝ,
        Matrix.trace (M2_quartic g v c beta) = g ^ 2 * v ^ 2 ∧
        Matrix.det (M2_quartic g v c beta) =
          g ^ 4 * v ^ 4 * (Real.sin beta) ^ 2 * (Real.cos beta) ^ 2 * (1 - c ^ 2 / 4) ∧
        (g ≠ 0 → v ≠ 0 →
          dotProduct ![Real.sin beta, Real.cos beta] (M2_quartic g v c beta *ᵥ ![Real.sin beta, Real.cos beta]) /
            (g ^ 2 * v ^ 2 / 4) = 4 + (c - 2) * (Real.sin (2 * beta)) ^ 2)) ∧
      (hu12Portal + hd13Portal + phi4Portal = 0 ∧ phi4Portal ∈ a3Roots12 ∧ pair8 omega6H phi4Portal = 4 ∧
        (∀ g u d f : ℝ,
          let Hu := rootFieldE8 hu12Portal (u : ℂ)
          let Hd := rootFieldE8 hd13Portal (d : ℂ)
          let Hf := rootFieldE8 phi4Portal (f : ℂ)
          V_YM_3plane g Hu Hd Hf =
            (g ^ 2 / 2 : ℝ) * f ^ 4 + (g ^ 2 / 2 : ℝ) * f ^ 2 * (u ^ 2 + d ^ 2) + V_twoHiggs_quartic g 1 u d ∧
          V_YM_1plane g (e8Add (e8Add Hu Hd) Hf) =
            (g ^ 2 / 2 : ℝ) * f ^ 4 - (g ^ 2 / 2 : ℝ) * f ^ 2 * (u ^ 2 + d ^ 2) + V_twoHiggs_quartic g (-1) u d))) ∧
    (∀ g gp v : ℝ,
      M2_EW g gp v *ᵥ ![1, 0, 0, 0] = (g ^ 2 * v ^ 2 / 4) • ![1, 0, 0, 0] ∧
      M2_EW g gp v *ᵥ Z_vec g gp = ((g ^ 2 + gp ^ 2) * v ^ 2 / 4) • Z_vec g gp ∧
      (0 < g → 0 < gp → v ≠ 0 → gp ^ 2 / g ^ 2 = 3 / 5 → g ^ 2 / (g ^ 2 + gp ^ 2) = 5 / 8)) := by
  obtain ⟨hq, _, _, hhess, hrat⟩ := E8_Higgs_YM_Quartic_And_MassRatios
  obtain ⟨_, hsplit, _⟩ := E8_Higgs_Cartan_FourFifths_SixFifths_Split
  obtain ⟨⟨hl36, hl1, hl2, hl3, _⟩, ⟨hm2, _⟩, ⟨hsum, ha3, hom, _, hreal⟩⟩ :=
    E8_TwoHiggs_36Pairs_ThreeClasses_And_FlavonPortal
  refine ⟨?_, hhess, ?_, ?_, ⟨hl36, hl1, hl2, hl3, ?_, ⟨hsum, ha3, hom, hreal⟩⟩, ?_⟩
  · intro r_up hr g h_up h_dn
    obtain ⟨_, _, _, _, _, _, hv, hnn, hz⟩ := hq r_up hr g h_up h_dn
    exact ⟨hv, hnn, hz⟩
  · intro g v hg hv
    obtain ⟨h4, h52, _, h85, h1⟩ := hrat g v hg hv
    exact ⟨h4, h52, h85, h1⟩
  · intro r_up hr
    obtain ⟨hpv, _, _, _, _, hsm, _, _, _, _, hnsm, htot, _⟩ := hsplit r_up hr
    exact ⟨hpv, hsm, hnsm, htot⟩
  · intro g v c beta
    obtain ⟨htr, hdet, _, hmh⟩ := hm2 g v c beta
    exact ⟨htr, hdet, hmh⟩
  · intro g gp v
    obtain ⟨hw1, _, _, hZ, _, hspec⟩ := M2_EW_spectrum_and_custodial_rho g gp v
    refine ⟨hw1, hZ, ?_⟩
    intro hg hgp hv hratio
    exact ((hspec hg hgp hv).2.2 hratio).1

#print axioms E8_Higgs_YM_Quartic_And_MassRatios
#print axioms E8_Higgs_Cartan_FourFifths_SixFifths_Split
#print axioms E8_TwoHiggs_36Pairs_ThreeClasses_And_FlavonPortal
#print axioms E8_Higgs_YM_Quartic_CartanSplit_And_TwoHiggsFlavonPortal

end Reached.HiggsAndPhoton


