import Mathlib
import Physics.SpaceTime.Core
import Reached.LightConeAndLocality
import Reached.PathIntegralAndAharonovBohm
import Physics.SpaceTime.BellAndSpeedLimit

/-!
# Spatial Two-Slit Fringes, Which-Way Erasure, and Three-Slit Sorkin `I_3 = 0` on `FCC12`

**Records:** CRY-161, CRY-429, CRY-432
**Shows:**
- Proves the main results (cInner_self_eq4, cInner_smul_left4, cInner_smul_right4, complex norm sq add4, c Norm Sq add4, fccShiftVec_neg_opp4, fccAdj_symm4, cos_int_mul_pi_sq) on the module's objects.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.MultiSlitInterference

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core
  Reached.LightConeAndLocality
  Reached.PathIntegralAndAharonovBohm
  Physics.SpaceTime.BellAndSpeedLimit

/-! ## Local Complex Inner Product and Lattice Shift Helpers -/

private lemma cInner_self_eq4 {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]


private lemma cInner_smul_left4 {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner (a • u) v = star a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_smul_right4 {n : Type*} [Fintype n] (a : ℂ) (u v : n → ℂ) :
    cInner u (a • v) = a * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring


private lemma complex_norm_sq_add4 (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (star z * w).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma cNormSq_add4 {n : Type*} [Fintype n] (u v : n → ℂ) :
    cNormSq (u + v) = cNormSq u + cNormSq v + 2 * (cInner u v).re := by
  simp only [cNormSq, cInner, Pi.add_apply, complex_norm_sq_add4, Finset.sum_add_distrib,
    ← Finset.mul_sum, Complex.re_sum]


private lemma fccShiftVec_neg_opp4 (e : Fin 12) :
    fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i; fin_cases e <;> fin_cases i <;> decide

private lemma fccAdj_symm4 {x y : FCC12} (h : fccAdj x y) : fccAdj y x := by
  rcases h with ⟨e, rfl⟩
  exact ⟨fccOpp12 e, by rw [add_assoc, fccShiftVec_neg_opp4, add_neg_cancel, add_zero]⟩


/-! ## §4 Spatial `FCC12` Two-Slit Barrier, Wavelength Fringe Spacing, and Which-Way Marker Erasure (`CRY-169` / `QUA-119`) -/

/-- Explicit source site `(0, 0, 0)` on `FCC12`. -/
def xSrcFCC : FCC12 := 0

/-- First barrier opening `(1, 1, 0)` at wall plane `x = 1` on `FCC12`. -/
def slit1FCC : FCC12 := xSrcFCC + fccShiftVec 0

/-- Second barrier opening `(1, -1, 0)` at wall plane `x = 1` on `FCC12`. -/
def slit2FCC : FCC12 := xSrcFCC + fccShiftVec 1

/-- Symmetric interference center site `(2, 0, 0)` at detector plane `x = 2` on `FCC12`. -/
def xCenterFCC : FCC12 := slit1FCC + fccShiftVec 1

/-- Single-slit-only detector site `(2, 2, 0)` at `x = 2`, adjacent to `slit1FCC` but not `slit2FCC`. -/
def xSlit1OnlyFCC : FCC12 := slit1FCC + fccShiftVec 0

/-- Time-dependent `FCC12` two-slit barrier kernel:
- `k = 0`: passes only from `xSrcFCC` through enabled openings `slit1FCC` (`a`) / `slit2FCC` (`a * exp(i Φ)`);
- `k ≠ 0`: free `fccAdj` propagation onto the detector plane `u.1 0 = 2`. -/
noncomputable def K_screen (a : ℂ) (open1 open2 : Bool) (Φ : ℝ) (k : ℕ) (u v : FCC12) : ℂ :=
  if k = 0 then
    (if open1 ∧ u = slit1FCC ∧ v = xSrcFCC then a else 0) +
    (if open2 ∧ u = slit2FCC ∧ v = xSrcFCC then a * Complex.exp ((Φ : ℂ) * Complex.I) else 0)
  else
    letI := Classical.propDecidable
    if fccAdj u v ∧ u.1 0 = 2 then 1 else 0

/-- Far-field two-slit interference intensity `‖a + a * exp(i 2π d y / (λ D))‖^2`. -/
noncomputable def farFieldIntensity (a : ℂ) (d D lam y : ℝ) : ℝ :=
  ‖a + a * Complex.exp (((2 * Real.pi * d * y / (lam * D) : ℝ) : ℂ) * Complex.I)‖ ^ 2

private lemma cos_int_mul_pi_sq (m : ℤ) : Real.cos ((m : ℝ) * Real.pi) ^ 2 = 1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
      push_cast at ih
      have heq : ((m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * Real.pi + Real.pi := by push_cast; ring
      rw [heq, Real.cos_add_pi]
      nlinarith [ih]
  | pred m ih =>
      have heq : ((-↑m : ℤ) : ℝ) * Real.pi = ((-↑m - 1 : ℤ) : ℝ) * Real.pi + Real.pi := by push_cast; ring
      have hcos := congrArg Real.cos heq
      rw [Real.cos_add_pi] at hcos
      push_cast at ih hcos ⊢
      have hsq : Real.cos ((-↑m - 1) * Real.pi) ^ 2 = Real.cos (-↑m * Real.pi) ^ 2 := by
        rw [hcos]; ring
      rw [hsq, ih]

private lemma cos_half_int_mul_pi (m : ℤ) : Real.cos (((m : ℝ) + 1 / 2) * Real.pi) = 0 := by
  induction m using Int.induction_on with
  | zero =>
      rw [Int.cast_zero, zero_add, one_div, mul_comm, ← div_eq_mul_inv, Real.cos_pi_div_two]
  | succ m ih =>
      push_cast at ih
      have heq : (((m + 1 : ℤ) : ℝ) + 1 / 2) * Real.pi = ((m : ℝ) + 1 / 2) * Real.pi + Real.pi := by
        push_cast; ring
      rw [heq, Real.cos_add_pi, ih, neg_zero]
  | pred m ih =>
      have heq : (((-↑m : ℤ) : ℝ) + 1 / 2) * Real.pi = (((-↑m - 1 : ℤ) : ℝ) + 1 / 2) * Real.pi + Real.pi := by
        push_cast; ring
      have hcos := congrArg Real.cos heq
      rw [Real.cos_add_pi] at hcos
      push_cast at ih hcos ⊢
      linarith

private lemma fcc_barrier_geom :
    slit1FCC ≠ slit2FCC ∧
    slit1FCC.1 0 = 1 ∧ slit2FCC.1 0 = 1 ∧
    xCenterFCC.1 0 = 2 ∧ xSlit1OnlyFCC.1 0 = 2 ∧
    fccAdj slit1FCC xSrcFCC ∧ fccAdj slit2FCC xSrcFCC ∧
    fccAdj xCenterFCC slit1FCC ∧ fccAdj xCenterFCC slit2FCC ∧
    fccAdj xSlit1OnlyFCC slit1FCC ∧ ¬ fccAdj xSlit1OnlyFCC slit2FCC := by
  have hne : slit1FCC ≠ slit2FCC := by
    intro h
    have hv := congrArg Subtype.val h
    exact absurd hv (by decide)
  have hx1 : slit1FCC.1 0 = 1 := by decide
  have hx2 : slit2FCC.1 0 = 1 := by decide
  have hxc : xCenterFCC.1 0 = 2 := by decide
  have hxo : xSlit1OnlyFCC.1 0 = 2 := by decide
  have ha1 : fccAdj slit1FCC xSrcFCC := fccAdj_symm4 ⟨0, rfl⟩
  have ha2 : fccAdj slit2FCC xSrcFCC := fccAdj_symm4 ⟨1, rfl⟩
  have hac1 : fccAdj xCenterFCC slit1FCC := fccAdj_symm4 ⟨1, rfl⟩
  have hac2 : fccAdj xCenterFCC slit2FCC := fccAdj_symm4 ⟨0, by unfold xCenterFCC slit1FCC slit2FCC xSrcFCC; abel⟩
  have hao1 : fccAdj xSlit1OnlyFCC slit1FCC := fccAdj_symm4 ⟨0, rfl⟩
  have hao2 : ¬ fccAdj xSlit1OnlyFCC slit2FCC := by
    rintro ⟨e, he⟩
    have h1 := congrArg (fun p : FCC12 => p.1 1) he
    have hcheck : ∀ e0 : Fin 12, fccShifts12 1 1 ≠ fccShifts12 0 1 + fccShifts12 0 1 + fccShifts12 e0 1 := by
      decide
    exact hcheck e (by simpa [xSlit1OnlyFCC, slit1FCC, slit2FCC, xSrcFCC, fccShiftVec] using h1)
  exact ⟨hne, hx1, hx2, hxc, hxo, ha1, ha2, hac1, hac2, hao1, hao2⟩

private lemma K_screen_supp (a : ℂ) (open1 open2 : Bool) (Φ : ℝ) :
    ∀ k u v, K_screen a open1 open2 Φ k u v ≠ 0 → u = v ∨ fccAdj u v := by
  intro k u v hne
  unfold K_screen at hne
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte] at hne
    right
    by_cases h1 : open1 = true ∧ u = slit1FCC ∧ v = xSrcFCC
    · rw [h1.2.1, h1.2.2]; exact fcc_barrier_geom.2.2.2.2.2.1
    · by_cases h2 : open2 = true ∧ u = slit2FCC ∧ v = xSrcFCC
      · rw [h2.2.1, h2.2.2]; exact fcc_barrier_geom.2.2.2.2.2.2.1
      · simp [h1, h2] at hne
  · simp only [hk, ↓reduceIte] at hne
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
    exact Or.inr hne.1

private lemma K_screen_step2_formula (a : ℂ) (open1 open2 : Bool) (Φ : ℝ) (d : FCC12) :
    stepSeq (K_screen a open1 open2 Φ) 2 (Pi.single xSrcFCC (1 : ℂ)) d =
      (letI := Classical.propDecidable
       (if open1 ∧ fccAdj d slit1FCC ∧ d.1 0 = 2 then a else 0) +
       (if open2 ∧ fccAdj d slit2FCC ∧ d.1 0 = 2 then a * Complex.exp ((Φ : ℂ) * Complex.I) else 0)) := by
  let δ : FCC12 → ℂ := Pi.single xSrcFCC 1
  have hstep1 : ∀ y : FCC12, stepSeq (K_screen a open1 open2 Φ) 1 δ y =
      (if open1 ∧ y = slit1FCC then a else 0) +
      (if open2 ∧ y = slit2FCC then a * Complex.exp ((Φ : ℂ) * Complex.I) else 0) := by
    intro y
    unfold stepSeq
    rw [Finset.sum_eq_single xSrcFCC]
    · simp [δ, K_screen, stepSeq]
    · intro z _ hz
      simp [δ, stepSeq, Pi.single_eq_of_ne hz]
    · intro hx; exact absurd (Finset.mem_univ xSrcFCC) hx
  change (∑ y : FCC12, K_screen a open1 open2 Φ 1 d y * stepSeq (K_screen a open1 open2 Φ) 1 δ y) = _
  simp_rw [hstep1, mul_add, Finset.sum_add_distrib]
  have hs1 : (∑ y : FCC12, K_screen a open1 open2 Φ 1 d y * (if open1 ∧ y = slit1FCC then a else 0)) =
      letI := Classical.propDecidable; if open1 ∧ fccAdj d slit1FCC ∧ d.1 0 = 2 then a else 0 := by
    rw [Finset.sum_eq_single slit1FCC]
    · simp only [K_screen, Nat.one_ne_zero, ↓reduceIte]
      classical
      by_cases ho1 : open1 = true <;> by_cases hadj : fccAdj d slit1FCC ∧ d.1 0 = 2 <;>
        simp [ho1, hadj]
    · intro y _ hy
      have hcond : ¬ (open1 ∧ y = slit1FCC) := fun h => hy h.2
      simp [hcond]
    · intro hs; exact absurd (Finset.mem_univ slit1FCC) hs
  have hs2 : (∑ y : FCC12, K_screen a open1 open2 Φ 1 d y *
        (if open2 ∧ y = slit2FCC then a * Complex.exp ((Φ : ℂ) * Complex.I) else 0)) =
      letI := Classical.propDecidable
      if open2 ∧ fccAdj d slit2FCC ∧ d.1 0 = 2 then a * Complex.exp ((Φ : ℂ) * Complex.I) else 0 := by
    rw [Finset.sum_eq_single slit2FCC]
    · simp only [K_screen, Nat.one_ne_zero, ↓reduceIte]
      classical
      by_cases ho2 : open2 = true <;> by_cases hadj : fccAdj d slit2FCC ∧ d.1 0 = 2 <;>
        simp [ho2, hadj]
    · intro y _ hy
      have hcond : ¬ (open2 ∧ y = slit2FCC) := fun h => hy h.2
      simp [hcond]
    · intro hs; exact absurd (Finset.mem_univ slit2FCC) hs
  rw [hs1, hs2]

/-- **Headline Theorem 4 (`CleanCrystal_DoubleSlit_SpatialBarrier_Fringes_And_WhichWay_OnFCC12`, `CRY-169` / `QUA-119`, `shape, not a result`):**
1. **Concrete `FCC12` Spatial Two-Slit Barrier (`864` sites):**
   - Places source at `xSrcFCC = (0,0,0)`, two distinct barrier openings `slit1FCC = (1,1,0)` and
     `slit2FCC = (1,-1,0)` at `x = 1`, symmetric screen center `xCenterFCC = (2,0,0)` adjacent to BOTH
     slits, and control screen site `xSlit1OnlyFCC = (2,2,0)` adjacent ONLY to `slit1FCC`.
   - Connects `stepSeq` directly to `pathSum fccAdj` via Part 3, proves exact `2`-step amplitude
     additivity `ψ_both d = ψ_1 d + ψ_2 d` at EVERY site `d : FCC12`, proves single-slit intensity `‖a‖^2`
     at `xCenterFCC` and `xSlit1OnlyFCC`, and proves two-slit interference at `xCenterFCC`:
     `‖ψ_both xCenterFCC‖^2 = 2 * ‖a‖^2 * (1 + Real.cos Φ) = 4 * ‖a‖^2 * cos^2(Φ / 2)`
     (`4 * ‖a‖^2` constructive at `Φ = 0` vs `0` destructive at `Φ = Real.pi`).
2. **Far-Field Wavelength Fringe Spacing:** For `d > 0, D > 0, λ > 0`, `farFieldIntensity a d D λ y =
   4 * ‖a‖^2 * cos^2(pi d y / (λ D))`, achieving bright maxima `4 * ‖a‖^2` at `y_m = m (λ D / d)`,
   dark minima `0` at `y_{m+1/2} = (m + 1/2)(λ D / d)`, and exact spacing `λ D / d`.
3. **Which-Way Marker Overlap Scaling & `E_{12}` Spin Erasure:** On any `Fin n → ℂ` with unit markers
   `m₁, m₂`, `cNormSq (a₁ • m₁ + a₂ • m₂) = ‖a₁‖^2 + ‖a₂‖^2 + 2 Re(a₁* a₂ ⟨m₁, m₂⟩)`, erasing the
   interference term whenever `⟨m₁, m₂⟩ = 0`; instantiated explicitly with orthogonal `E_{12}`
   `weylPauli2 0` eigenstates `![1, 0]` (`+1`) and `![0, 1]` (`-1`). -/
theorem CleanCrystal_DoubleSlit_SpatialBarrier_Fringes_And_WhichWay_OnFCC12 :
    ((slit1FCC ≠ slit2FCC ∧ slit1FCC.1 0 = 1 ∧ slit2FCC.1 0 = 1 ∧
      xCenterFCC.1 0 = 2 ∧ xSlit1OnlyFCC.1 0 = 2 ∧
      fccAdj slit1FCC xSrcFCC ∧ fccAdj slit2FCC xSrcFCC ∧
      fccAdj xCenterFCC slit1FCC ∧ fccAdj xCenterFCC slit2FCC ∧
      fccAdj xSlit1OnlyFCC slit1FCC ∧ ¬ fccAdj xSlit1OnlyFCC slit2FCC) ∧
      (∀ (a : ℂ) (Φ : ℝ) (d : FCC12),
        let δ := Pi.single xSrcFCC (1 : ℂ)
        stepSeq (K_screen a true true Φ) 2 δ d =
          pathSum fccAdj (K_screen a true true Φ) 2 δ d ∧
        stepSeq (K_screen a true true Φ) 2 δ d =
          stepSeq (K_screen a true false Φ) 2 δ d + stepSeq (K_screen a false true Φ) 2 δ d) ∧
      (∀ (a : ℂ) (Φ : ℝ),
        let δ := Pi.single xSrcFCC (1 : ℂ)
        stepSeq (K_screen a true false Φ) 2 δ xCenterFCC = a ∧
        stepSeq (K_screen a false true Φ) 2 δ xCenterFCC = a * Complex.exp ((Φ : ℂ) * Complex.I) ∧
        ‖stepSeq (K_screen a true false Φ) 2 δ xCenterFCC‖ ^ 2 = ‖a‖ ^ 2 ∧
        ‖stepSeq (K_screen a false true Φ) 2 δ xCenterFCC‖ ^ 2 = ‖a‖ ^ 2 ∧
        stepSeq (K_screen a true true Φ) 2 δ xCenterFCC =
          a + a * Complex.exp ((Φ : ℂ) * Complex.I) ∧
        ‖stepSeq (K_screen a true true Φ) 2 δ xCenterFCC‖ ^ 2 =
          4 * ‖a‖ ^ 2 * (Real.cos (Φ / 2)) ^ 2 ∧
        ‖stepSeq (K_screen a true true 0) 2 δ xCenterFCC‖ ^ 2 = 4 * ‖a‖ ^ 2 ∧
        ‖stepSeq (K_screen a true true Real.pi) 2 δ xCenterFCC‖ ^ 2 = 0 ∧
        stepSeq (K_screen a true true Φ) 2 δ xSlit1OnlyFCC = a ∧
        ‖stepSeq (K_screen a true true Φ) 2 δ xSlit1OnlyFCC‖ ^ 2 = ‖a‖ ^ 2)) ∧
    (∀ (a : ℂ) (d D lam : ℝ), 0 < d → 0 < D → 0 < lam →
      (∀ y : ℝ, farFieldIntensity a d D lam y =
        4 * ‖a‖ ^ 2 * (Real.cos (Real.pi * d * y / (lam * D))) ^ 2) ∧
      (∀ m : ℤ,
        farFieldIntensity a d D lam ((m : ℝ) * (lam * D / d)) = 4 * ‖a‖ ^ 2 ∧
        farFieldIntensity a d D lam (((m : ℝ) + 1 / 2) * (lam * D / d)) = 0 ∧
        ((m + 1 : ℤ) : ℝ) * (lam * D / d) - (m : ℝ) * (lam * D / d) = lam * D / d)) ∧
    ((∀ {n : Type} [Fintype n] (a₁ a₂ : ℂ) (m₁ m₂ : n → ℂ),
        cNormSq m₁ = 1 → cNormSq m₂ = 1 →
        cNormSq (a₁ • m₁ + a₂ • m₂) =
          ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + 2 * (star a₁ * a₂ * cInner m₁ m₂).re ∧
        (cInner m₁ m₂ = 0 → cNormSq (a₁ • m₁ + a₂ • m₂) = ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2)) ∧
      (let m₁ : Fin 2 → ℂ := ![1, 0]
       let m₂ : Fin 2 → ℂ := ![0, 1]
       weylPauli2 0 *ᵥ m₁ = m₁ ∧ weylPauli2 0 *ᵥ m₂ = -m₂ ∧
       cNormSq m₁ = 1 ∧ cNormSq m₂ = 1 ∧ cInner m₁ m₂ = 0 ∧
       ∀ (a : ℂ) (Φ : ℝ),
         cNormSq (a • m₁ + (a * Complex.exp ((Φ : ℂ) * Complex.I)) • m₂) = 2 * ‖a‖ ^ 2)) := by
  have hFeyn := CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12
  have hAB := CleanCrystal_AharonovBohm_FlatTorus_And_Z2Flux_On_FCC12
  have hBell := CleanCrystal_BellCHSH_LocalBound_Tsirelson_And_E12Spin_2Sqrt2
  have hgeom := fcc_barrier_geom
  have hfringe : ∀ (a : ℂ) (Φ : ℝ),
      ‖a + a * Complex.exp ((Φ : ℂ) * Complex.I)‖ ^ 2 = 4 * ‖a‖ ^ 2 * (Real.cos (Φ / 2)) ^ 2 := by
    intro a Φ
    have hmul : a + a * Complex.exp ((Φ : ℂ) * Complex.I) =
        a + Complex.exp ((Φ : ℂ) * Complex.I) * a := by ring
    rw [hmul]
    exact hAB.2.2.1 a Φ
  refine ⟨⟨hgeom, fun a Φ d => ?_, fun a Φ => ?_⟩, fun a d D lam hd hD hlam => ?_, ⟨?_, ?_⟩⟩
  · intro δ
    refine ⟨hFeyn.1 fccAdj (K_screen a true true Φ) (K_screen_supp a true true Φ) 2 _ d, ?_⟩
    rw [K_screen_step2_formula, K_screen_step2_formula, K_screen_step2_formula]
    simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and, false_and,
      ↓reduceIte, add_zero, zero_add]
  · intro δ
    dsimp only [δ]
    have h_s1 : stepSeq (K_screen a true false Φ) 2 (Pi.single xSrcFCC 1) xCenterFCC = a := by
      rw [K_screen_step2_formula]
      simp [hgeom.2.2.2.1, hgeom.2.2.2.2.2.2.2.1]
    have h_s2 : stepSeq (K_screen a false true Φ) 2 (Pi.single xSrcFCC 1) xCenterFCC =
        a * Complex.exp ((Φ : ℂ) * Complex.I) := by
      rw [K_screen_step2_formula]
      simp [hgeom.2.2.2.1, hgeom.2.2.2.2.2.2.2.2.1]
    have h_both : ∀ Ψ : ℝ, stepSeq (K_screen a true true Ψ) 2 (Pi.single xSrcFCC 1) xCenterFCC =
        a + a * Complex.exp ((Ψ : ℂ) * Complex.I) := fun Ψ => by
      rw [K_screen_step2_formula]
      simp [hgeom.2.2.2.1, hgeom.2.2.2.2.2.2.2.1, hgeom.2.2.2.2.2.2.2.2.1]
    have h_only : stepSeq (K_screen a true true Φ) 2 (Pi.single xSrcFCC 1) xSlit1OnlyFCC = a := by
      rw [K_screen_step2_formula]
      simp [hgeom.2.2.2.2.1, hgeom.2.2.2.2.2.2.2.2.2.1, hgeom.2.2.2.2.2.2.2.2.2.2]
    refine ⟨h_s1, h_s2, by rw [h_s1], ?_, h_both Φ, by rw [h_both Φ]; exact hfringe a Φ, ?_, ?_,
      h_only, by rw [h_only]⟩
    · rw [h_s2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [h_both 0]
      have h0 := hfringe a 0
      rw [zero_div, Real.cos_zero, one_pow, mul_one] at h0
      exact h0
    · rw [h_both Real.pi]
      have hp := hfringe a Real.pi
      rw [Real.cos_pi_div_two] at hp
      simpa using hp
  · have hI : ∀ y : ℝ, farFieldIntensity a d D lam y =
        4 * ‖a‖ ^ 2 * (Real.cos (Real.pi * d * y / (lam * D))) ^ 2 := by
      intro y
      unfold farFieldIntensity
      rw [hfringe a (2 * Real.pi * d * y / (lam * D)),
        show (2 * Real.pi * d * y / (lam * D)) / 2 = Real.pi * d * y / (lam * D) by ring]
    refine ⟨hI, fun m => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hI]
      have harg : Real.pi * d * ((m : ℝ) * (lam * D / d)) / (lam * D) = (m : ℝ) * Real.pi := by
        field_simp [hd.ne', hD.ne', hlam.ne']
      rw [harg, cos_int_mul_pi_sq, mul_one]
    · rw [hI]
      have harg : Real.pi * d * (((m : ℝ) + 1 / 2) * (lam * D / d)) / (lam * D) =
          ((m : ℝ) + 1 / 2) * Real.pi := by
        field_simp [hd.ne', hD.ne', hlam.ne']
      rw [harg, cos_half_int_mul_pi, zero_pow (by norm_num), mul_zero]
    · push_cast; ring
  · intro n _ a₁ a₂ m₁ m₂ hm₁ hm₂
    have hsum := cNormSq_add4 (a₁ • m₁) (a₂ • m₂)
    have hn1 : cNormSq (a₁ • m₁) = ‖a₁‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← cInner_self_eq4, cInner_smul_left4, cInner_smul_right4, cInner_self_eq4, hm₁,
        Complex.ofReal_one, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        Complex.star_def, mul_comm]
    have hn2 : cNormSq (a₂ • m₂) = ‖a₂‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← cInner_self_eq4, cInner_smul_left4, cInner_smul_right4, cInner_self_eq4, hm₂,
        Complex.ofReal_one, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        Complex.star_def, mul_comm]
    have hin : cInner (a₁ • m₁) (a₂ • m₂) = star a₁ * a₂ * cInner m₁ m₂ := by
      rw [cInner_smul_left4, cInner_smul_right4]; ring
    rw [hn1, hn2, hin] at hsum
    refine ⟨hsum, fun horth => ?_⟩
    rw [hsum, horth, mul_zero, Complex.zero_re, mul_zero, add_zero]
  · intro m₁ m₂
    have hp0 := hBell.2.2.1.2.2.2.1
    have he1 : weylPauli2 0 *ᵥ m₁ = m₁ := by
      rw [hp0]; ext i; fin_cases i <;> simp [m₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he2 : weylPauli2 0 *ᵥ m₂ = -m₂ := by
      rw [hp0]; ext i; fin_cases i <;> simp [m₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hn1 : cNormSq m₁ = 1 := by simp [cNormSq, m₁, Fin.sum_univ_two]
    have hn2 : cNormSq m₂ = 1 := by simp [cNormSq, m₂, Fin.sum_univ_two]
    have hor : cInner m₁ m₂ = 0 := by simp [cInner, m₁, m₂, Fin.sum_univ_two]
    refine ⟨he1, he2, hn1, hn2, hor, fun a Φ => ?_⟩
    have hgen_orth : cNormSq (a • m₁ + (a * Complex.exp ((Φ : ℂ) * Complex.I)) • m₂) =
        ‖a‖ ^ 2 + ‖a * Complex.exp ((Φ : ℂ) * Complex.I)‖ ^ 2 := by
      have hsum := cNormSq_add4 (a • m₁) ((a * Complex.exp ((Φ : ℂ) * Complex.I)) • m₂)
      have hA : cNormSq (a • m₁) = ‖a‖ ^ 2 := by
        apply Complex.ofReal_injective
        rw [← cInner_self_eq4, cInner_smul_left4, cInner_smul_right4, cInner_self_eq4, hn1,
          Complex.ofReal_one, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          Complex.star_def, mul_comm]
      have hB : cNormSq ((a * Complex.exp ((Φ : ℂ) * Complex.I)) • m₂) =
          ‖a * Complex.exp ((Φ : ℂ) * Complex.I)‖ ^ 2 := by
        apply Complex.ofReal_injective
        rw [← cInner_self_eq4, cInner_smul_left4, cInner_smul_right4, cInner_self_eq4, hn2,
          Complex.ofReal_one, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          Complex.star_def, mul_comm]
      have hC : cInner (a • m₁) ((a * Complex.exp ((Φ : ℂ) * Complex.I)) • m₂) = 0 := by
        rw [cInner_smul_left4, cInner_smul_right4, hor, mul_zero, mul_zero]
      rw [hsum, hA, hB, hC, Complex.zero_re, mul_zero, add_zero]
    rw [hgen_orth, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    ring



/-! ## Local Complex Inner Product and Lattice Shift Helpers for Three-Slit Sorkin -/

private lemma cInner_self_eq5 {n : Type*} [Fintype n] (u : n → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]


private lemma cInner_adjoint5 {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma cInner_unitary5 {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (u v : n → ℂ) :
    cInner (U *ᵥ u) (U *ᵥ v) = cInner u v := by
  rw [cInner_adjoint5, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]


private lemma fccShiftVec_neg_opp5 (e : Fin 12) :
    fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i; fin_cases e <;> fin_cases i <;> decide

private lemma fccAdj_symm5 {x y : FCC12} (h : fccAdj x y) : fccAdj y x := by
  rcases h with ⟨e, rfl⟩
  exact ⟨fccOpp12 e, by rw [add_assoc, fccShiftVec_neg_opp5, add_neg_cancel, add_zero]⟩


/-! ## §1 Spatial `FCC12` Three-Slit Sorkin `I_3 = 0` and Quartic Contrast (`CRY-161` / `QUA-086`) -/

/-- Third barrier opening `(1, 0, 1)` at wall plane `x = 1` on `FCC12`. -/
def slit3FCC : FCC12 := xSrcFCC + fccShiftVec 2

/-- Control detector site `(2, 0, 2)` at `x = 2`, adjacent ONLY to `slit3FCC`. -/
def xSlit3OnlyFCC : FCC12 := slit3FCC + fccShiftVec 2

/-- Time-dependent `FCC12` three-slit barrier kernel:
- `k = 0`: transmits from `xSrcFCC` through enabled openings `slit1FCC` (`a1`), `slit2FCC` (`a2`),
  `slit3FCC` (`a3`);
- `k ≠ 0`: free `fccAdj` propagation onto the detector plane `u.1 0 = 2`. -/
noncomputable def K_screen3 (a1 a2 a3 : ℂ) (o1 o2 o3 : Bool) (k : ℕ) (u v : FCC12) : ℂ :=
  if k = 0 then
    (if o1 ∧ u = slit1FCC ∧ v = xSrcFCC then a1 else 0) +
    (if o2 ∧ u = slit2FCC ∧ v = xSrcFCC then a2 else 0) +
    (if o3 ∧ u = slit3FCC ∧ v = xSrcFCC then a3 else 0)
  else
    letI := Classical.propDecidable
    if fccAdj u v ∧ u.1 0 = 2 then 1 else 0

/-- Pointwise quadratic Sorkin third-order interference functional `I_3(z1, z2, z3)`. -/
noncomputable def sorkinI3Pt (z1 z2 z3 : ℂ) : ℝ :=
  ‖z1 + z2 + z3‖ ^ 2 - ‖z1 + z2‖ ^ 2 - ‖z1 + z3‖ ^ 2 - ‖z2 + z3‖ ^ 2 +
    ‖z1‖ ^ 2 + ‖z2‖ ^ 2 + ‖z3‖ ^ 2

/-- Total lattice quadratic Sorkin third-order interference functional across all sites of `V`. -/
noncomputable def sorkinI3Total {V : Type*} [Fintype V]
    (ψ123 ψ12 ψ13 ψ23 ψ1 ψ2 ψ3 : V → ℂ) : ℝ :=
  cNormSq ψ123 - cNormSq ψ12 - cNormSq ψ13 - cNormSq ψ23 +
    cNormSq ψ1 + cNormSq ψ2 + cNormSq ψ3

/-- Pointwise non-Born quartic Sorkin contrast functional `I_3^(4)(z1, z2, z3)` under `Q(z) = ‖z‖^4`. -/
noncomputable def sorkinI3QuarticPt (z1 z2 z3 : ℂ) : ℝ :=
  ‖z1 + z2 + z3‖ ^ 4 - ‖z1 + z2‖ ^ 4 - ‖z1 + z3‖ ^ 4 - ‖z2 + z3‖ ^ 4 +
    ‖z1‖ ^ 4 + ‖z2‖ ^ 4 + ‖z3‖ ^ 4

/-- Nearest-neighbor dimer involution along `FCC12` shift `e` (`fccShifts12 e 0 = 1`), swapping
odd-`x` sites by `+s_e` and even-`x` sites by `fccOpp12 e`. -/
def fccDimerInv (e : Fin 12) (x : FCC12) : FCC12 :=
  if (x.1 0).val % 2 = 1 then x + fccShiftVec e else x + fccShiftVec (fccOpp12 e)

/-- Hermitian involutive dimer swap matrix on `FCC12` (`864 x 864`) along shift `e`. -/
def P_dimerFCC (e : Fin 12) : Matrix FCC12 FCC12 ℂ :=
  Matrix.of fun u v => if u = fccDimerInv e v then 1 else 0

/-- Strictly `1`-hop local unitary bond-mixing operator `cos θ • 1 + i sin θ • P_dimerFCC e` on `FCC12`. -/
noncomputable def U_dimerFCC (e : Fin 12) (θ : ℝ) : Matrix FCC12 FCC12 ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • P_dimerFCC e

/-- Concrete `3`-step `1`-hop local unitary `FCC12` walk `U_3(π/4) U_1(π/4) U_0(π/4)` overlapping
all three barrier openings at multiple detector sites. -/
noncomputable def W_fcc3 : Matrix FCC12 FCC12 ℂ :=
  U_dimerFCC 3 (Real.pi / 4) * U_dimerFCC 1 (Real.pi / 4) * U_dimerFCC 0 (Real.pi / 4)

private lemma stepSeq_add5 {V : Type*} [Fintype V] (K : ℕ → V → V → ℂ) :
    ∀ (t : ℕ) (ψ₁ ψ₂ : V → ℂ), stepSeq K t (ψ₁ + ψ₂) = stepSeq K t ψ₁ + stepSeq K t ψ₂
  | 0, _, _ => rfl
  | t + 1, ψ₁, ψ₂ => by
      funext x
      simp only [stepSeq, Pi.add_apply, stepSeq_add5 K t ψ₁ ψ₂, mul_add, Finset.sum_add_distrib]

private lemma fccDimerInv_invol (e : Fin 12) (he : fccShifts12 e 0 = 1) (x : FCC12) :
    fccDimerInv e (fccDimerInv e x) = x := by
  have he_opp : fccShifts12 (fccOpp12 e) 0 = -1 := by
    have hneg := congrArg (fun p : FCC12 => p.1 0) (fccShiftVec_neg_opp5 e)
    simpa [fccShiftVec, he] using hneg
  have hp1 : ∀ a : ZMod 12, ((a + 1).val % 2 = 1) ↔ (a.val % 2 ≠ 1) := by decide
  have hm1 : ∀ a : ZMod 12, ((a + -1).val % 2 = 1) ↔ (a.val % 2 ≠ 1) := by decide
  unfold fccDimerInv
  by_cases hx : (x.1 0).val % 2 = 1
  · simp only [hx, ↓reduceIte]
    have hx' : ¬ (((x + fccShiftVec e).1 0).val % 2 = 1) := by
      have h0 : (x + fccShiftVec e).1 0 = x.1 0 + 1 := by
        simp [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, he]
      rw [h0, hp1]; exact not_not.mpr hx
    rw [if_neg hx', add_assoc, fccShiftVec_neg_opp5, add_neg_cancel, add_zero]
  · simp only [hx, ↓reduceIte]
    have hx' : ((x + fccShiftVec (fccOpp12 e)).1 0).val % 2 = 1 := by
      have h0 : (x + fccShiftVec (fccOpp12 e)).1 0 = x.1 0 + -1 := by
        simp [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec, he_opp]
      rw [h0, hm1]; exact hx
    rw [if_pos hx', add_assoc, fccShiftVec_neg_opp5, neg_add_cancel, add_zero]

private lemma U_dimerFCC_laws (e : Fin 12) (he : fccShifts12 e 0 = 1) (θ : ℝ) :
    (P_dimerFCC e)ᴴ = P_dimerFCC e ∧
    P_dimerFCC e * P_dimerFCC e = 1 ∧
    (∀ u v : FCC12, U_dimerFCC e θ u v ≠ 0 → u = v ∨ fccAdj u v) ∧
    (U_dimerFCC e θ)ᴴ * U_dimerFCC e θ = 1 ∧
    U_dimerFCC e θ * (U_dimerFCC e θ)ᴴ = 1 ∧
    (∀ (ψ : FCC12 → ℂ) (x : FCC12),
      (U_dimerFCC e θ *ᵥ ψ) x = (Real.cos θ : ℂ) * ψ x + (Complex.I * (Real.sin θ : ℂ)) * ψ (fccDimerInv e x)) := by
  have hiff : ∀ u v : FCC12, u = fccDimerInv e v ↔ v = fccDimerInv e u := fun u v => by
    constructor <;> intro h <;> rw [h, fccDimerInv_invol e he]
  have hPh : (P_dimerFCC e)ᴴ = P_dimerFCC e := by
    ext u v
    simp only [Matrix.conjTranspose_apply, P_dimerFCC, Matrix.of_apply]
    by_cases h : v = fccDimerInv e u
    · rw [if_pos h, if_pos ((hiff u v).mpr h), star_one]
    · rw [if_neg h, if_neg (fun h' => h ((hiff u v).mp h')), star_zero]
  have hP2 : P_dimerFCC e * P_dimerFCC e = 1 := by
    ext u v
    simp only [Matrix.mul_apply, P_dimerFCC, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (fccDimerInv e u)]
    · rw [if_pos ((hiff u (fccDimerInv e u)).mpr rfl), one_mul]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : fccDimerInv e u ≠ fccDimerInv e v := fun h =>
          huv (by rw [← fccDimerInv_invol e he u, ← fccDimerInv_invol e he v, h])
        rw [if_neg hne, if_neg huv]
    · intro w _ hw
      have hne : u ≠ fccDimerInv e w := fun h => hw ((hiff u w).mp h)
      rw [if_neg hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hloc : ∀ u v : FCC12, U_dimerFCC e θ u v ≠ 0 → u = v ∨ fccAdj u v := by
    intro u v hne
    unfold U_dimerFCC P_dimerFCC at hne
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul] at hne
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hp : u = fccDimerInv e v := by
        by_contra hc
        simp [huv, hc] at hne
      rw [hp]
      unfold fccDimerInv
      by_cases hv : (v.1 0).val % 2 = 1
      · rw [if_pos hv]; exact fccAdj_symm5 ⟨e, rfl⟩
      · rw [if_neg hv]; exact fccAdj_symm5 ⟨fccOpp12 e, rfl⟩
  have hUdag : (U_dimerFCC e θ)ᴴ = (Real.cos θ : ℂ) • 1 - (Complex.I * (Real.sin θ : ℂ)) • P_dimerFCC e := by
    unfold U_dimerFCC
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hPh]
    have hc : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs : star (Complex.I * (Real.sin θ : ℂ)) = -(Complex.I * (Real.sin θ : ℂ)) := by
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hc, hs, neg_smul, sub_eq_add_neg]
  have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hcoef : -((Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ))) =
      (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
    calc -((Complex.I * (Real.sin θ : ℂ)) * (Complex.I * (Real.sin θ : ℂ)))
        = -(Complex.I * Complex.I) * ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) := by ring
      _ = (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by rw [Complex.I_mul_I]; ring
  have hUl : (U_dimerFCC e θ)ᴴ * U_dimerFCC e θ = 1 := by
    rw [hUdag]; unfold U_dimerFCC
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix FCC12 FCC12 ℂ) i j * hcs + (1 : Matrix FCC12 FCC12 ℂ) i j * hcoef
  have hUr : U_dimerFCC e θ * (U_dimerFCC e θ)ᴴ = 1 := by
    rw [hUdag]; unfold U_dimerFCC
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix FCC12 FCC12 ℂ) i j * hcs + (1 : Matrix FCC12 FCC12 ℂ) i j * hcoef
  have hmv : ∀ (ψ : FCC12 → ℂ) (x : FCC12),
      (U_dimerFCC e θ *ᵥ ψ) x = (Real.cos θ : ℂ) * ψ x + (Complex.I * (Real.sin θ : ℂ)) * ψ (fccDimerInv e x) := by
    intro ψ x
    unfold U_dimerFCC
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    simp only [Matrix.mulVec, dotProduct, P_dimerFCC, Matrix.of_apply]
    rw [Finset.sum_eq_single (fccDimerInv e x)]
    · rw [if_pos ((hiff x (fccDimerInv e x)).mpr rfl), one_mul]
    · intro y _ hy
      have hne : x ≠ fccDimerInv e y := fun h => hy ((hiff x y).mp h)
      rw [if_neg hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact ⟨hPh, hP2, hloc, hUl, hUr, hmv⟩

private lemma sorkinI3Pt_eq_zero (z1 z2 z3 : ℂ) : sorkinI3Pt z1 z2 z3 = 0 := by
  simp only [sorkinI3Pt, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im]
  ring

private lemma sorkinI3QuarticPt_equal (a : ℂ) : sorkinI3QuarticPt a a a = 36 * ‖a‖ ^ 4 := by
  have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := fun z => by ring
  have h2 : ∀ (n : ℝ) (z : ℂ), ‖(n : ℂ) * z‖ ^ 2 = n ^ 2 * ‖z‖ ^ 2 := by
    intro n z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold sorkinI3QuarticPt
  rw [show a + a + a = (3 : ℝ) * a by push_cast; ring,
      show a + a = (2 : ℝ) * a by push_cast; ring]
  simp only [h4, h2]
  ring

private lemma W_fcc3_unitary_and_overlap :
    W_fcc3ᴴ * W_fcc3 = 1 ∧ W_fcc3 * W_fcc3ᴴ = 1 ∧
    (let ψ1 : FCC12 → ℂ := Pi.single slit1FCC 1
     let ψ2 : FCC12 → ℂ := Pi.single slit2FCC 1
     let ψ3 : FCC12 → ℂ := Pi.single slit3FCC 1
     let w1 := W_fcc3 *ᵥ ψ1
     let w2 := W_fcc3 *ᵥ ψ2
     let w3 := W_fcc3 *ᵥ ψ3
     let c : ℂ := ((Real.sqrt 2 / 4 : ℝ) : ℂ)
     (w1 xCenterFCC = c * Complex.I ∧ w2 xCenterFCC = c * Complex.I ∧ w3 xCenterFCC = c * Complex.I ∧
       ‖w1 xCenterFCC + w2 xCenterFCC + w3 xCenterFCC‖ ^ 2 = (9 / 8 : ℝ) ∧
       ‖w1 xCenterFCC + w2 xCenterFCC‖ ^ 2 - ‖w1 xCenterFCC‖ ^ 2 - ‖w2 xCenterFCC‖ ^ 2 = (1 / 4 : ℝ) ∧
       sorkinI3Pt (w1 xCenterFCC) (w2 xCenterFCC) (w3 xCenterFCC) = 0 ∧
       sorkinI3QuarticPt (w1 xCenterFCC) (w2 xCenterFCC) (w3 xCenterFCC) = (9 / 16 : ℝ)) ∧
     (w1 slit3FCC = -c ∧ w2 slit3FCC = -c ∧ w3 slit3FCC = c ∧
       ‖w1 slit3FCC + w2 slit3FCC + w3 slit3FCC‖ ^ 2 = (1 / 8 : ℝ) ∧
       ‖w1 slit3FCC + w2 slit3FCC‖ ^ 2 - ‖w1 slit3FCC‖ ^ 2 - ‖w2 slit3FCC‖ ^ 2 = (1 / 4 : ℝ) ∧
       sorkinI3Pt (w1 slit3FCC) (w2 slit3FCC) (w3 slit3FCC) = 0 ∧
       sorkinI3QuarticPt (w1 slit3FCC) (w2 slit3FCC) (w3 slit3FCC) = -(3 / 16 : ℝ)) ∧
     (w1 slit1FCC = c ∧ w2 slit1FCC = -c ∧ w3 slit1FCC = 0 ∧
       w1 slit1FCC + w2 slit1FCC = 0 ∧
       ‖w1 slit1FCC + w2 slit1FCC‖ ^ 2 - ‖w1 slit1FCC‖ ^ 2 - ‖w2 slit1FCC‖ ^ 2 = -(1 / 4 : ℝ))) := by
  have he0 : fccShifts12 0 0 = 1 := by decide
  have he1 : fccShifts12 1 0 = 1 := by decide
  have he3 : fccShifts12 3 0 = 1 := by decide
  obtain ⟨_, _, _, hU0l, hU0r, hmv0⟩ := U_dimerFCC_laws 0 he0 (Real.pi / 4)
  obtain ⟨_, _, _, hU1l, hU1r, hmv1⟩ := U_dimerFCC_laws 1 he1 (Real.pi / 4)
  obtain ⟨_, _, _, hU3l, hU3r, hmv3⟩ := U_dimerFCC_laws 3 he3 (Real.pi / 4)
  have hWl : W_fcc3ᴴ * W_fcc3 = 1 := by
    unfold W_fcc3
    set U0 := U_dimerFCC 0 (Real.pi / 4)
    set U1 := U_dimerFCC 1 (Real.pi / 4)
    set U3 := U_dimerFCC 3 (Real.pi / 4)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc U0ᴴ * (U1ᴴ * U3ᴴ) * (U3 * U1 * U0)
        = U0ᴴ * (U1ᴴ * ((U3ᴴ * U3) * U1)) * U0 := by simp only [Matrix.mul_assoc]
      _ = U0ᴴ * (U1ᴴ * U1) * U0 := by rw [hU3l, Matrix.one_mul]
      _ = 1 := by rw [hU1l, Matrix.mul_one, hU0l]
  have hWr : W_fcc3 * W_fcc3ᴴ = 1 := by
    unfold W_fcc3
    set U0 := U_dimerFCC 0 (Real.pi / 4)
    set U1 := U_dimerFCC 1 (Real.pi / 4)
    set U3 := U_dimerFCC 3 (Real.pi / 4)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc U3 * U1 * U0 * (U0ᴴ * (U1ᴴ * U3ᴴ))
        = U3 * (U1 * ((U0 * U0ᴴ) * U1ᴴ)) * U3ᴴ := by simp only [Matrix.mul_assoc]
      _ = U3 * (U1 * U1ᴴ) * U3ᴴ := by rw [hU0r, Matrix.one_mul]
      _ = 1 := by rw [hU1r, Matrix.mul_one, hU3r]
  refine ⟨hWl, hWr, ?_⟩
  intro ψ1 ψ2 ψ3 w1 w2 w3 c
  have hW_eval : ∀ (ψ : FCC12 → ℂ) (x : FCC12),
      (W_fcc3 *ᵥ ψ) x = c * (ψ x + Complex.I * ψ (fccDimerInv 0 x) +
        Complex.I * ψ (fccDimerInv 1 x) - ψ (fccDimerInv 0 (fccDimerInv 1 x)) +
        Complex.I * ψ (fccDimerInv 3 x) - ψ (fccDimerInv 0 (fccDimerInv 3 x)) -
        ψ (fccDimerInv 1 (fccDimerInv 3 x)) - Complex.I * ψ (fccDimerInv 0 (fccDimerInv 1 (fccDimerInv 3 x)))) := by
    intro ψ x
    unfold W_fcc3
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmv3, hmv1, hmv1, hmv0, hmv0, hmv0, hmv0,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hcube : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = c := by
      dsimp only [c]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2 / 8 := by ring
        _ = 2 * Real.sqrt 2 / 8 := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = Real.sqrt 2 / 4 := by ring
    calc _ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (ψ x + Complex.I * ψ (fccDimerInv 0 x) +
            Complex.I * ψ (fccDimerInv 1 x) + (Complex.I * Complex.I) * ψ (fccDimerInv 0 (fccDimerInv 1 x)) +
            Complex.I * ψ (fccDimerInv 3 x) + (Complex.I * Complex.I) * ψ (fccDimerInv 0 (fccDimerInv 3 x)) +
            (Complex.I * Complex.I) * ψ (fccDimerInv 1 (fccDimerInv 3 x)) +
            (Complex.I * Complex.I * Complex.I) * ψ (fccDimerInv 0 (fccDimerInv 1 (fccDimerInv 3 x)))) := by ring
      _ = _ := by rw [hcube, Complex.I_mul_I]; ring
  have hc_sq : ‖c‖ ^ 2 = (1 / 8 : ℝ) := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hci_sq : ‖c * Complex.I‖ ^ 2 = (1 / 8 : ℝ) := by
    rw [norm_mul, Complex.norm_I, mul_one, hc_sq]
  have hc2_sq : ‖2 * (c * Complex.I)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)],
      mul_pow, hci_sq]; norm_num
  have hc3_sq : ‖3 * (c * Complex.I)‖ ^ 2 = (9 / 8 : ℝ) := by
    rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)],
      mul_pow, hci_sq]; norm_num
  have h2c_sq : ‖-(2 * c)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)],
      mul_pow, hc_sq]; norm_num
  have hnegc_sq : ‖-c‖ ^ 2 = (1 / 8 : ℝ) := by rw [norm_neg, hc_sq]
  have hC_0 : fccDimerInv 0 xCenterFCC = slit2FCC := Subtype.ext (by decide)
  have hC_1 : fccDimerInv 1 xCenterFCC = slit1FCC := Subtype.ext (by decide)
  have hC_3 : fccDimerInv 3 xCenterFCC = slit3FCC := Subtype.ext (by decide)
  have hC_none : xCenterFCC ≠ slit1FCC ∧ xCenterFCC ≠ slit2FCC ∧ xCenterFCC ≠ slit3FCC ∧
      fccDimerInv 0 xCenterFCC ≠ slit1FCC ∧ fccDimerInv 0 xCenterFCC ≠ slit3FCC ∧
      fccDimerInv 1 xCenterFCC ≠ slit2FCC ∧ fccDimerInv 1 xCenterFCC ≠ slit3FCC ∧
      fccDimerInv 3 xCenterFCC ≠ slit1FCC ∧ fccDimerInv 3 xCenterFCC ≠ slit2FCC ∧
      (∀ s ∈ ({slit1FCC, slit2FCC, slit3FCC} : Finset FCC12),
        fccDimerInv 0 (fccDimerInv 1 xCenterFCC) ≠ s ∧
        fccDimerInv 0 (fccDimerInv 3 xCenterFCC) ≠ s ∧
        fccDimerInv 1 (fccDimerInv 3 xCenterFCC) ≠ s ∧
        fccDimerInv 0 (fccDimerInv 1 (fccDimerInv 3 xCenterFCC)) ≠ s) := by
    refine ⟨fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide), fun s hs => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  have hS3_03 : fccDimerInv 0 (fccDimerInv 3 slit3FCC) = slit2FCC := Subtype.ext (by decide)
  have hS3_13 : fccDimerInv 1 (fccDimerInv 3 slit3FCC) = slit1FCC := Subtype.ext (by decide)
  have hS3_none : slit3FCC ≠ slit1FCC ∧ slit3FCC ≠ slit2FCC ∧
      fccDimerInv 0 (fccDimerInv 3 slit3FCC) ≠ slit1FCC ∧
      fccDimerInv 0 (fccDimerInv 3 slit3FCC) ≠ slit3FCC ∧
      fccDimerInv 1 (fccDimerInv 3 slit3FCC) ≠ slit2FCC ∧
      fccDimerInv 1 (fccDimerInv 3 slit3FCC) ≠ slit3FCC ∧
      (∀ s ∈ ({slit1FCC, slit2FCC, slit3FCC} : Finset FCC12),
        fccDimerInv 0 slit3FCC ≠ s ∧
        fccDimerInv 1 slit3FCC ≠ s ∧
        fccDimerInv 0 (fccDimerInv 1 slit3FCC) ≠ s ∧
        fccDimerInv 3 slit3FCC ≠ s ∧
        fccDimerInv 0 (fccDimerInv 1 (fccDimerInv 3 slit3FCC)) ≠ s) := by
    refine ⟨fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide), fun s hs => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  have hS1_01 : fccDimerInv 0 (fccDimerInv 1 slit1FCC) = slit2FCC := Subtype.ext (by decide)
  have hS1_none : slit1FCC ≠ slit2FCC ∧ slit1FCC ≠ slit3FCC ∧
      fccDimerInv 0 (fccDimerInv 1 slit1FCC) ≠ slit1FCC ∧
      fccDimerInv 0 (fccDimerInv 1 slit1FCC) ≠ slit3FCC ∧
      (∀ s ∈ ({slit1FCC, slit2FCC, slit3FCC} : Finset FCC12),
        fccDimerInv 0 slit1FCC ≠ s ∧
        fccDimerInv 1 slit1FCC ≠ s ∧
        fccDimerInv 3 slit1FCC ≠ s ∧
        fccDimerInv 0 (fccDimerInv 3 slit1FCC) ≠ s ∧
        fccDimerInv 1 (fccDimerInv 3 slit1FCC) ≠ s ∧
        fccDimerInv 0 (fccDimerInv 1 (fccDimerInv 3 slit1FCC)) ≠ s) := by
    refine ⟨fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide), fun s hs => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide),
      fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  have hw1_C : w1 xCenterFCC = c * Complex.I := by
    dsimp only [w1, ψ1]; rw [hW_eval]
    have h4 := hC_none.2.2.2.2.2.2.2.2.2 slit1FCC (by simp)
    rw [Pi.single_eq_of_ne h4.1, Pi.single_eq_of_ne h4.2.1, Pi.single_eq_of_ne h4.2.2.1,
      Pi.single_eq_of_ne h4.2.2.2, Pi.single_eq_of_ne hC_none.1, Pi.single_eq_of_ne hC_none.2.2.2.1,
      hC_1, Pi.single_eq_same, Pi.single_eq_of_ne hC_none.2.2.2.2.2.2.2.1]
    ring
  have hw2_C : w2 xCenterFCC = c * Complex.I := by
    dsimp only [w2, ψ2]; rw [hW_eval]
    have h4 := hC_none.2.2.2.2.2.2.2.2.2 slit2FCC (by simp)
    rw [Pi.single_eq_of_ne h4.1, Pi.single_eq_of_ne h4.2.1, Pi.single_eq_of_ne h4.2.2.1,
      Pi.single_eq_of_ne h4.2.2.2, Pi.single_eq_of_ne hC_none.2.1, hC_0, Pi.single_eq_same,
      Pi.single_eq_of_ne hC_none.2.2.2.2.2.1, Pi.single_eq_of_ne hC_none.2.2.2.2.2.2.2.2.1]
    ring
  have hw3_C : w3 xCenterFCC = c * Complex.I := by
    dsimp only [w3, ψ3]; rw [hW_eval]
    have h4 := hC_none.2.2.2.2.2.2.2.2.2 slit3FCC (by simp)
    rw [Pi.single_eq_of_ne h4.1, Pi.single_eq_of_ne h4.2.1, Pi.single_eq_of_ne h4.2.2.1,
      Pi.single_eq_of_ne h4.2.2.2, Pi.single_eq_of_ne hC_none.2.2.1, Pi.single_eq_of_ne hC_none.2.2.2.2.1,
      Pi.single_eq_of_ne hC_none.2.2.2.2.2.2.1, hC_3, Pi.single_eq_same]
    ring
  have hw1_S3 : w1 slit3FCC = -c := by
    dsimp only [w1, ψ1]; rw [hW_eval]
    have h5 := hS3_none.2.2.2.2.2.2 slit1FCC (by simp)
    rw [Pi.single_eq_of_ne h5.1, Pi.single_eq_of_ne h5.2.1, Pi.single_eq_of_ne h5.2.2.1,
      Pi.single_eq_of_ne h5.2.2.2.1, Pi.single_eq_of_ne h5.2.2.2.2,
      Pi.single_eq_of_ne hS3_none.1, Pi.single_eq_of_ne hS3_none.2.2.1, hS3_13, Pi.single_eq_same]
    ring
  have hw2_S3 : w2 slit3FCC = -c := by
    dsimp only [w2, ψ2]; rw [hW_eval]
    have h5 := hS3_none.2.2.2.2.2.2 slit2FCC (by simp)
    rw [Pi.single_eq_of_ne h5.1, Pi.single_eq_of_ne h5.2.1, Pi.single_eq_of_ne h5.2.2.1,
      Pi.single_eq_of_ne h5.2.2.2.1, Pi.single_eq_of_ne h5.2.2.2.2,
      Pi.single_eq_of_ne hS3_none.2.1, hS3_03, Pi.single_eq_same, Pi.single_eq_of_ne hS3_none.2.2.2.2.1]
    ring
  have hw3_S3 : w3 slit3FCC = c := by
    dsimp only [w3, ψ3]; rw [hW_eval]
    have h5 := hS3_none.2.2.2.2.2.2 slit3FCC (by simp)
    rw [Pi.single_eq_of_ne h5.1, Pi.single_eq_of_ne h5.2.1, Pi.single_eq_of_ne h5.2.2.1,
      Pi.single_eq_of_ne h5.2.2.2.1, Pi.single_eq_of_ne h5.2.2.2.2,
      Pi.single_eq_same, Pi.single_eq_of_ne hS3_none.2.2.2.1, Pi.single_eq_of_ne hS3_none.2.2.2.2.2.1]
    ring
  have hw1_S1 : w1 slit1FCC = c := by
    dsimp only [w1, ψ1]; rw [hW_eval]
    have h6 := hS1_none.2.2.2.2 slit1FCC (by simp)
    rw [Pi.single_eq_of_ne h6.1, Pi.single_eq_of_ne h6.2.1, Pi.single_eq_of_ne h6.2.2.1,
      Pi.single_eq_of_ne h6.2.2.2.1, Pi.single_eq_of_ne h6.2.2.2.2.1, Pi.single_eq_of_ne h6.2.2.2.2.2,
      Pi.single_eq_same, Pi.single_eq_of_ne hS1_none.2.2.1]
    ring
  have hw2_S1 : w2 slit1FCC = -c := by
    dsimp only [w2, ψ2]; rw [hW_eval]
    have h6 := hS1_none.2.2.2.2 slit2FCC (by simp)
    rw [Pi.single_eq_of_ne h6.1, Pi.single_eq_of_ne h6.2.1, Pi.single_eq_of_ne h6.2.2.1,
      Pi.single_eq_of_ne h6.2.2.2.1, Pi.single_eq_of_ne h6.2.2.2.2.1, Pi.single_eq_of_ne h6.2.2.2.2.2,
      Pi.single_eq_of_ne hS1_none.1, hS1_01, Pi.single_eq_same]
    ring
  have hw3_S1 : w3 slit1FCC = 0 := by
    dsimp only [w3, ψ3]; rw [hW_eval]
    have h6 := hS1_none.2.2.2.2 slit3FCC (by simp)
    rw [Pi.single_eq_of_ne h6.1, Pi.single_eq_of_ne h6.2.1, Pi.single_eq_of_ne h6.2.2.1,
      Pi.single_eq_of_ne h6.2.2.2.1, Pi.single_eq_of_ne h6.2.2.2.2.1, Pi.single_eq_of_ne h6.2.2.2.2.2,
      Pi.single_eq_of_ne hS1_none.2.1, Pi.single_eq_of_ne hS1_none.2.2.2.1]
    ring
  refine ⟨⟨hw1_C, hw2_C, hw3_C, ?_, ?_, sorkinI3Pt_eq_zero _ _ _, ?_⟩,
      ⟨hw1_S3, hw2_S3, hw3_S3, ?_, ?_, sorkinI3Pt_eq_zero _ _ _, ?_⟩,
      ⟨hw1_S1, hw2_S1, hw3_S1, ?_, ?_⟩⟩
  · rw [hw1_C, hw2_C, hw3_C, show c * Complex.I + c * Complex.I + c * Complex.I = 3 * (c * Complex.I) by ring]
    exact hc3_sq
  · rw [hw1_C, hw2_C, show c * Complex.I + c * Complex.I = 2 * (c * Complex.I) by ring, hc2_sq, hci_sq]
    norm_num
  · rw [hw1_C, hw2_C, hw3_C]
    have hq := sorkinI3QuarticPt_equal (c * Complex.I)
    rw [hq, show ‖c * Complex.I‖ ^ 4 = (‖c * Complex.I‖ ^ 2) ^ 2 by ring, hci_sq]
    norm_num
  · rw [hw1_S3, hw2_S3, hw3_S3, show -c + -c + c = -c by ring, hnegc_sq]
  · rw [hw1_S3, hw2_S3, show -c + -c = -(2 * c) by ring, h2c_sq, hnegc_sq]
    norm_num
  · rw [hw1_S3, hw2_S3, hw3_S3]
    unfold sorkinI3QuarticPt
    rw [show -c + -c + c = -c by ring, show -c + -c = -(2 * c) by ring,
      show -c + c = (0 : ℂ) by ring, norm_zero, zero_pow (by norm_num),
      show ‖-c‖ ^ 4 = (‖-c‖ ^ 2) ^ 2 by ring,
      show ‖-(2 * c)‖ ^ 4 = (‖-(2 * c)‖ ^ 2) ^ 2 by ring,
      show ‖c‖ ^ 4 = (‖c‖ ^ 2) ^ 2 by ring, hnegc_sq, h2c_sq, hc_sq]
    norm_num
  · rw [hw1_S1, hw2_S1]; ring
  · rw [hw1_S1, hw2_S1, show c + -c = (0 : ℂ) by ring, norm_zero, zero_pow (by norm_num), hc_sq, hnegc_sq]
    norm_num

private lemma fcc_barrier3_geom :
    slit1FCC ≠ slit2FCC ∧ slit1FCC ≠ slit3FCC ∧ slit2FCC ≠ slit3FCC ∧
    slit1FCC.1 0 = 1 ∧ slit2FCC.1 0 = 1 ∧ slit3FCC.1 0 = 1 ∧
    xCenterFCC.1 0 = 2 ∧ xSlit1OnlyFCC.1 0 = 2 ∧ xSlit3OnlyFCC.1 0 = 2 ∧
    fccAdj slit1FCC xSrcFCC ∧ fccAdj slit2FCC xSrcFCC ∧ fccAdj slit3FCC xSrcFCC ∧
    fccAdj xCenterFCC slit1FCC ∧ fccAdj xCenterFCC slit2FCC ∧ fccAdj xCenterFCC slit3FCC ∧
    fccAdj xSlit1OnlyFCC slit1FCC ∧ ¬ fccAdj xSlit1OnlyFCC slit2FCC ∧ ¬ fccAdj xSlit1OnlyFCC slit3FCC ∧
    ¬ fccAdj xSlit3OnlyFCC slit1FCC ∧ ¬ fccAdj xSlit3OnlyFCC slit2FCC ∧ fccAdj xSlit3OnlyFCC slit3FCC := by
  have h12 : slit1FCC ≠ slit2FCC := fun h => absurd (congrArg Subtype.val h) (by decide)
  have h13 : slit1FCC ≠ slit3FCC := fun h => absurd (congrArg Subtype.val h) (by decide)
  have h23 : slit2FCC ≠ slit3FCC := fun h => absurd (congrArg Subtype.val h) (by decide)
  have hx1 : slit1FCC.1 0 = 1 := by decide
  have hx2 : slit2FCC.1 0 = 1 := by decide
  have hx3 : slit3FCC.1 0 = 1 := by decide
  have hxc : xCenterFCC.1 0 = 2 := by decide
  have hxo1 : xSlit1OnlyFCC.1 0 = 2 := by decide
  have hxo3 : xSlit3OnlyFCC.1 0 = 2 := by decide
  have hs1 : fccAdj slit1FCC xSrcFCC := fccAdj_symm5 ⟨0, rfl⟩
  have hs2 : fccAdj slit2FCC xSrcFCC := fccAdj_symm5 ⟨1, rfl⟩
  have hs3 : fccAdj slit3FCC xSrcFCC := fccAdj_symm5 ⟨2, rfl⟩
  have hc1 : fccAdj xCenterFCC slit1FCC := fccAdj_symm5 ⟨1, rfl⟩
  have hc2 : fccAdj xCenterFCC slit2FCC := fccAdj_symm5 ⟨0, by unfold xCenterFCC slit1FCC slit2FCC xSrcFCC; abel⟩
  have hc3 : fccAdj xCenterFCC slit3FCC :=
    fccAdj_symm5 ⟨3, by apply Subtype.ext; funext i; fin_cases i <;> decide⟩
  have ho11 : fccAdj xSlit1OnlyFCC slit1FCC := fccAdj_symm5 ⟨0, rfl⟩
  have ho12 : ¬ fccAdj xSlit1OnlyFCC slit2FCC := by
    rintro ⟨e, he⟩
    have h1 := congrArg (fun p : FCC12 => p.1 1) he
    have hcheck : ∀ e0 : Fin 12, fccShifts12 1 1 ≠ fccShifts12 0 1 + fccShifts12 0 1 + fccShifts12 e0 1 := by
      decide
    exact hcheck e (by simpa [xSlit1OnlyFCC, slit1FCC, slit2FCC, xSrcFCC, fccShiftVec] using h1)
  have ho13 : ¬ fccAdj xSlit1OnlyFCC slit3FCC := by
    rintro ⟨e, he⟩
    have h1 := congrArg (fun p : FCC12 => p.1 1) he
    have hcheck : ∀ e0 : Fin 12, fccShifts12 2 1 ≠ fccShifts12 0 1 + fccShifts12 0 1 + fccShifts12 e0 1 := by
      decide
    exact hcheck e (by simpa [xSlit1OnlyFCC, slit1FCC, slit3FCC, xSrcFCC, fccShiftVec] using h1)
  have ho31 : ¬ fccAdj xSlit3OnlyFCC slit1FCC := by
    rintro ⟨e, he⟩
    have h2 := congrArg (fun p : FCC12 => p.1 2) he
    have hcheck : ∀ e0 : Fin 12, fccShifts12 0 2 ≠ fccShifts12 2 2 + fccShifts12 2 2 + fccShifts12 e0 2 := by
      decide
    exact hcheck e (by simpa [xSlit3OnlyFCC, slit1FCC, slit3FCC, xSrcFCC, fccShiftVec] using h2)
  have ho32 : ¬ fccAdj xSlit3OnlyFCC slit2FCC := by
    rintro ⟨e, he⟩
    have h2 := congrArg (fun p : FCC12 => p.1 2) he
    have hcheck : ∀ e0 : Fin 12, fccShifts12 1 2 ≠ fccShifts12 2 2 + fccShifts12 2 2 + fccShifts12 e0 2 := by
      decide
    exact hcheck e (by simpa [xSlit3OnlyFCC, slit2FCC, slit3FCC, xSrcFCC, fccShiftVec] using h2)
  have ho33 : fccAdj xSlit3OnlyFCC slit3FCC := fccAdj_symm5 ⟨2, rfl⟩
  exact ⟨h12, h13, h23, hx1, hx2, hx3, hxc, hxo1, hxo3, hs1, hs2, hs3, hc1, hc2, hc3, ho11, ho12, ho13,
    ho31, ho32, ho33⟩

private lemma K_screen3_supp (a1 a2 a3 : ℂ) (o1 o2 o3 : Bool) :
    ∀ k u v, K_screen3 a1 a2 a3 o1 o2 o3 k u v ≠ 0 → u = v ∨ fccAdj u v := by
  intro k u v hne
  unfold K_screen3 at hne
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte] at hne
    right
    by_cases h1 : o1 = true ∧ u = slit1FCC ∧ v = xSrcFCC
    · rw [h1.2.1, h1.2.2]; exact fcc_barrier3_geom.2.2.2.2.2.2.2.2.2.1
    · by_cases h2 : o2 = true ∧ u = slit2FCC ∧ v = xSrcFCC
      · rw [h2.2.1, h2.2.2]; exact fcc_barrier3_geom.2.2.2.2.2.2.2.2.2.2.1
      · by_cases h3 : o3 = true ∧ u = slit3FCC ∧ v = xSrcFCC
        · rw [h3.2.1, h3.2.2]; exact fcc_barrier3_geom.2.2.2.2.2.2.2.2.2.2.2.1
        · simp [h1, h2, h3] at hne
  · simp only [hk, ↓reduceIte] at hne
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
    exact Or.inr hne.1

private lemma K_screen3_step2_formula (a1 a2 a3 : ℂ) (o1 o2 o3 : Bool) (d : FCC12) :
    stepSeq (K_screen3 a1 a2 a3 o1 o2 o3) 2 (Pi.single xSrcFCC (1 : ℂ)) d =
      (letI := Classical.propDecidable
       (if o1 ∧ fccAdj d slit1FCC ∧ d.1 0 = 2 then a1 else 0) +
       (if o2 ∧ fccAdj d slit2FCC ∧ d.1 0 = 2 then a2 else 0) +
       (if o3 ∧ fccAdj d slit3FCC ∧ d.1 0 = 2 then a3 else 0)) := by
  let δ : FCC12 → ℂ := Pi.single xSrcFCC 1
  have hstep1 : ∀ y : FCC12, stepSeq (K_screen3 a1 a2 a3 o1 o2 o3) 1 δ y =
      (if o1 ∧ y = slit1FCC then a1 else 0) +
      (if o2 ∧ y = slit2FCC then a2 else 0) +
      (if o3 ∧ y = slit3FCC then a3 else 0) := by
    intro y
    unfold stepSeq
    rw [Finset.sum_eq_single xSrcFCC]
    · simp [δ, K_screen3, stepSeq]
    · intro z _ hz; simp [δ, stepSeq, Pi.single_eq_of_ne hz]
    · intro hx; exact absurd (Finset.mem_univ xSrcFCC) hx
  change (∑ y : FCC12, K_screen3 a1 a2 a3 o1 o2 o3 1 d y *
      stepSeq (K_screen3 a1 a2 a3 o1 o2 o3) 1 δ y) = _
  simp_rw [hstep1, mul_add, Finset.sum_add_distrib]
  have hs1 : (∑ y : FCC12, K_screen3 a1 a2 a3 o1 o2 o3 1 d y * (if o1 ∧ y = slit1FCC then a1 else 0)) =
      letI := Classical.propDecidable; if o1 ∧ fccAdj d slit1FCC ∧ d.1 0 = 2 then a1 else 0 := by
    rw [Finset.sum_eq_single slit1FCC]
    · simp only [K_screen3, Nat.one_ne_zero, ↓reduceIte]
      classical
      by_cases ho1 : o1 = true <;> by_cases hadj : fccAdj d slit1FCC ∧ d.1 0 = 2 <;> simp [ho1, hadj]
    · intro y _ hy; have hcond : ¬ (o1 ∧ y = slit1FCC) := fun h => hy h.2; simp [hcond]
    · intro hs; exact absurd (Finset.mem_univ slit1FCC) hs
  have hs2 : (∑ y : FCC12, K_screen3 a1 a2 a3 o1 o2 o3 1 d y * (if o2 ∧ y = slit2FCC then a2 else 0)) =
      letI := Classical.propDecidable; if o2 ∧ fccAdj d slit2FCC ∧ d.1 0 = 2 then a2 else 0 := by
    rw [Finset.sum_eq_single slit2FCC]
    · simp only [K_screen3, Nat.one_ne_zero, ↓reduceIte]
      classical
      by_cases ho2 : o2 = true <;> by_cases hadj : fccAdj d slit2FCC ∧ d.1 0 = 2 <;> simp [ho2, hadj]
    · intro y _ hy; have hcond : ¬ (o2 ∧ y = slit2FCC) := fun h => hy h.2; simp [hcond]
    · intro hs; exact absurd (Finset.mem_univ slit2FCC) hs
  have hs3 : (∑ y : FCC12, K_screen3 a1 a2 a3 o1 o2 o3 1 d y * (if o3 ∧ y = slit3FCC then a3 else 0)) =
      letI := Classical.propDecidable; if o3 ∧ fccAdj d slit3FCC ∧ d.1 0 = 2 then a3 else 0 := by
    rw [Finset.sum_eq_single slit3FCC]
    · simp only [K_screen3, Nat.one_ne_zero, ↓reduceIte]
      classical
      by_cases ho3 : o3 = true <;> by_cases hadj : fccAdj d slit3FCC ∧ d.1 0 = 2 <;> simp [ho3, hadj]
    · intro y _ hy; have hcond : ¬ (o3 ∧ y = slit3FCC) := fun h => hy h.2; simp [hcond]
    · intro hs; exact absurd (Finset.mem_univ slit3FCC) hs
  rw [hs1, hs2, hs3]

/-- `3`-step `1`-hop local unitary schedule realizing `W_fcc3` via `stepSeq` and `pathSum fccAdj`. -/
noncomputable def K_fcc3 (k : ℕ) : Matrix FCC12 FCC12 ℂ :=
  if k = 0 then U_dimerFCC 0 (Real.pi / 4)
  else if k = 1 then U_dimerFCC 1 (Real.pi / 4)
  else U_dimerFCC 3 (Real.pi / 4)

private lemma stepSeq_succ_mulVec5 {V : Type*} [Fintype V]
    (U : ℕ → Matrix V V ℂ) (t : ℕ) (ψ : V → ℂ) :
    stepSeq (fun k u v => U k u v) (t + 1) ψ = U t *ᵥ stepSeq (fun k u v => U k u v) t ψ := by
  funext x
  simp only [stepSeq, Matrix.mulVec, dotProduct]

private lemma stepSeq_unitary_normSq5 {V : Type*} [Fintype V] [DecidableEq V]
    (U : ℕ → Matrix V V ℂ) (hU : ∀ k, (U k)ᴴ * U k = 1) (ψ : V → ℂ) :
    ∀ t : ℕ, cNormSq (stepSeq (fun k u v => U k u v) t ψ) = cNormSq ψ
  | 0 => rfl
  | t + 1 => by
      rw [stepSeq_succ_mulVec5]
      have hnorm : cNormSq (U t *ᵥ stepSeq (fun k u v => U k u v) t ψ) =
          cNormSq (stepSeq (fun k u v => U k u v) t ψ) :=
        Complex.ofReal_injective (by
          rw [← cInner_self_eq5, cInner_unitary5 (U t) (hU t), cInner_self_eq5])
      rw [hnorm, stepSeq_unitary_normSq5 U hU ψ t]

private lemma K_fcc3_laws :
    (∀ (k : ℕ) (u v : FCC12), K_fcc3 k u v ≠ 0 → u = v ∨ fccAdj u v) ∧
    (∀ k : ℕ, (K_fcc3 k)ᴴ * K_fcc3 k = 1) ∧
    (∀ ψ : FCC12 → ℂ, stepSeq (fun k u v => K_fcc3 k u v) 3 ψ = W_fcc3 *ᵥ ψ) := by
  have he0 : fccShifts12 0 0 = 1 := by decide
  have he1 : fccShifts12 1 0 = 1 := by decide
  have he3 : fccShifts12 3 0 = 1 := by decide
  obtain ⟨_, _, hloc0, hUl0, _, _⟩ := U_dimerFCC_laws 0 he0 (Real.pi / 4)
  obtain ⟨_, _, hloc1, hUl1, _, _⟩ := U_dimerFCC_laws 1 he1 (Real.pi / 4)
  obtain ⟨_, _, hloc3, hUl3, _, _⟩ := U_dimerFCC_laws 3 he3 (Real.pi / 4)
  refine ⟨fun k u v hne => ?_, fun k => ?_, fun ψ => ?_⟩
  · unfold K_fcc3 at hne
    by_cases hk0 : k = 0
    · rw [if_pos hk0] at hne; exact hloc0 u v hne
    · rw [if_neg hk0] at hne
      by_cases hk1 : k = 1
      · rw [if_pos hk1] at hne; exact hloc1 u v hne
      · rw [if_neg hk1] at hne; exact hloc3 u v hne
  · unfold K_fcc3
    by_cases hk0 : k = 0
    · rw [if_pos hk0]; exact hUl0
    · rw [if_neg hk0]
      by_cases hk1 : k = 1
      · rw [if_pos hk1]; exact hUl1
      · rw [if_neg hk1]; exact hUl3
  · rw [stepSeq_succ_mulVec5 K_fcc3 2, stepSeq_succ_mulVec5 K_fcc3 1, stepSeq_succ_mulVec5 K_fcc3 0]
    have h0 : stepSeq (fun k u v => K_fcc3 k u v) 0 ψ = ψ := rfl
    have hk0 : K_fcc3 0 = U_dimerFCC 0 (Real.pi / 4) := by simp [K_fcc3]
    have hk1 : K_fcc3 1 = U_dimerFCC 1 (Real.pi / 4) := by simp [K_fcc3]
    have hk2 : K_fcc3 2 = U_dimerFCC 3 (Real.pi / 4) := by simp [K_fcc3]
    rw [h0, hk0, hk1, hk2]
    unfold W_fcc3
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Headline Theorem 1 (`CleanCrystal_SorkinThreeSlit_SpatialBarrier_And_QuarticContrast_OnFCC12`, `CRY-161` / `QUA-086`, `shape, not a result`):**
1. **Concrete `FCC12` Spatial Three-Slit Barrier (`864` sites):**
   - Places source `xSrcFCC = (0,0,0)`, three distinct openings `slit1FCC = (1,1,0)`,
     `slit2FCC = (1,-1,0)`, `slit3FCC = (1,0,1)` at `x = 1`, symmetric screen center
     `xCenterFCC = (2,0,0)` adjacent to ALL THREE slits (`1`, `0`, `3`), and single-slit
     controls `xSlit1OnlyFCC = (2,2,0)` and `xSlit3OnlyFCC = (2,0,2)`.
   - Connects `stepSeq` directly to `pathSum fccAdj` via Part 3 and proves exact `2`-step
     amplitude additivity `ψ_{123} d = ψ_1 d + ψ_2 d + ψ_3 d` (and all pairs `ψ_{ij} = ψ_i + ψ_j`)
     at EVERY site `d : FCC12`.
2. **Exact Vanishing of Born Sorkin Third-Order Interference (`I_3 = 0`):**
   - `sorkinI3Pt (ψ_1 d) (ψ_2 d) (ψ_3 d) = 0` AND
     `‖ψ_{123} d‖^2 - ‖ψ_{12} d‖^2 - ‖ψ_{13} d‖^2 - ‖ψ_{23} d‖^2 + ‖ψ_1 d‖^2 + ‖ψ_2 d‖^2 + ‖ψ_3 d‖^2 = 0`
     at EVERY site `d : FCC12` and for ALL `(a1, a2, a3 : ℂ)`, together with total lattice
     `sorkinI3Total ψ_{123} ψ_{12} ψ_{13} ψ_{23} ψ_1 ψ_2 ψ_3 = 0`.
3. **Nontrivial Pairwise Interference & Sharp Non-Born Quartic Contrast:**
   - At `xCenterFCC` for `a1 = a2 = a3 = 1`: single slits give `1`, pairs give `4`, all three give
     `9`, so `I_2 = 2 ≠ 0`, `I_3 = 9 - 12 + 3 = 0`, whereas under quartic intensity `Q(ψ) = ‖ψ‖^4`
     the Sorkin functional is `sorkinI3QuarticPt = 81 - 48 + 3 = 36 ≠ 0` (and `36 * ‖a‖^4`
     for general equal amplitudes `a`).
4. **Arbitrary `t`-Step Linear/Unitary Lattice Walks & Multi-Site `FCC12` Dimer Overlap (`W_fcc3`):**
   - For EVERY `t : ℕ` and ANY linear kernel `K` (and any `t`-step `1`-hop local unitary walk on
     `FCC12` realizing `pathSum fccAdj` with conserved `cNormSq`), Sorkin `I_3 = 0` holds at ALL sites.
   - Realizes `W_fcc3 = U_dimerFCC 3 (π/4) * U_dimerFCC 1 (π/4) * U_dimerFCC 0 (π/4)` as a `3`-step
     unitary `pathSum fccAdj` walk (`K_fcc3`) overlapping all three slits at multiple detector sites:
     constructive `3`-slit overlap at `xCenterFCC` (`9/8`, `I_2 = 1/4`, `I_3 = 0`, `I_3^(4) = 9/16`),
     mixed `3`-slit overlap at `slit3FCC` (`1/8`, `I_2 = 1/4`, `I_3 = 0`, `I_3^(4) = -3/16`), and
     destructive `2`-slit cancellation at `slit1FCC` (`I_2 = -1/4`). -/
theorem CleanCrystal_SorkinThreeSlit_SpatialBarrier_And_QuarticContrast_OnFCC12 :
    (slit1FCC ≠ slit2FCC ∧ slit1FCC ≠ slit3FCC ∧ slit2FCC ≠ slit3FCC ∧
      slit1FCC.1 0 = 1 ∧ slit2FCC.1 0 = 1 ∧ slit3FCC.1 0 = 1 ∧
      xCenterFCC.1 0 = 2 ∧ xSlit1OnlyFCC.1 0 = 2 ∧ xSlit3OnlyFCC.1 0 = 2 ∧
      fccAdj slit1FCC xSrcFCC ∧ fccAdj slit2FCC xSrcFCC ∧ fccAdj slit3FCC xSrcFCC ∧
      fccAdj xCenterFCC slit1FCC ∧ fccAdj xCenterFCC slit2FCC ∧ fccAdj xCenterFCC slit3FCC ∧
      fccAdj xSlit1OnlyFCC slit1FCC ∧ ¬ fccAdj xSlit1OnlyFCC slit2FCC ∧ ¬ fccAdj xSlit1OnlyFCC slit3FCC ∧
      ¬ fccAdj xSlit3OnlyFCC slit1FCC ∧ ¬ fccAdj xSlit3OnlyFCC slit2FCC ∧ fccAdj xSlit3OnlyFCC slit3FCC) ∧
    (∀ (a1 a2 a3 : ℂ) (d : FCC12),
      let δ := Pi.single xSrcFCC (1 : ℂ)
      let ψ123 := stepSeq (K_screen3 a1 a2 a3 true true true) 2 δ
      let ψ12 := stepSeq (K_screen3 a1 a2 a3 true true false) 2 δ
      let ψ13 := stepSeq (K_screen3 a1 a2 a3 true false true) 2 δ
      let ψ23 := stepSeq (K_screen3 a1 a2 a3 false true true) 2 δ
      let ψ1 := stepSeq (K_screen3 a1 a2 a3 true false false) 2 δ
      let ψ2 := stepSeq (K_screen3 a1 a2 a3 false true false) 2 δ
      let ψ3 := stepSeq (K_screen3 a1 a2 a3 false false true) 2 δ
      ψ123 d = pathSum fccAdj (K_screen3 a1 a2 a3 true true true) 2 δ d ∧
      ψ123 d = ψ1 d + ψ2 d + ψ3 d ∧
      ψ12 d = ψ1 d + ψ2 d ∧
      ψ13 d = ψ1 d + ψ3 d ∧
      ψ23 d = ψ2 d + ψ3 d ∧
      (‖ψ123 d‖ ^ 2 - ‖ψ12 d‖ ^ 2 - ‖ψ13 d‖ ^ 2 - ‖ψ23 d‖ ^ 2 +
        ‖ψ1 d‖ ^ 2 + ‖ψ2 d‖ ^ 2 + ‖ψ3 d‖ ^ 2 = 0) ∧
      sorkinI3Total ψ123 ψ12 ψ13 ψ23 ψ1 ψ2 ψ3 = 0) ∧
    (∀ (a1 a2 a3 : ℂ),
      let δ := Pi.single xSrcFCC (1 : ℂ)
      let ψ123 := stepSeq (K_screen3 a1 a2 a3 true true true) 2 δ
      let ψ12 := stepSeq (K_screen3 a1 a2 a3 true true false) 2 δ
      let ψ13 := stepSeq (K_screen3 a1 a2 a3 true false true) 2 δ
      let ψ23 := stepSeq (K_screen3 a1 a2 a3 false true true) 2 δ
      let ψ1 := stepSeq (K_screen3 a1 a2 a3 true false false) 2 δ
      let ψ2 := stepSeq (K_screen3 a1 a2 a3 false true false) 2 δ
      let ψ3 := stepSeq (K_screen3 a1 a2 a3 false false true) 2 δ
      ψ1 xCenterFCC = a1 ∧ ψ2 xCenterFCC = a2 ∧ ψ3 xCenterFCC = a3 ∧
      ψ12 xCenterFCC = a1 + a2 ∧ ψ13 xCenterFCC = a1 + a3 ∧ ψ23 xCenterFCC = a2 + a3 ∧
      ψ123 xCenterFCC = a1 + a2 + a3 ∧
      ψ123 xSlit1OnlyFCC = a1 ∧ ψ123 xSlit3OnlyFCC = a3 ∧
      ‖ψ12 xCenterFCC‖ ^ 2 - ‖ψ1 xCenterFCC‖ ^ 2 - ‖ψ2 xCenterFCC‖ ^ 2 = 2 * (star a1 * a2).re) ∧
    (let δ := Pi.single xSrcFCC (1 : ℂ)
     let ψ123 := stepSeq (K_screen3 1 1 1 true true true) 2 δ
     let ψ12 := stepSeq (K_screen3 1 1 1 true true false) 2 δ
     let ψ13 := stepSeq (K_screen3 1 1 1 true false true) 2 δ
     let ψ23 := stepSeq (K_screen3 1 1 1 false true true) 2 δ
     let ψ1 := stepSeq (K_screen3 1 1 1 true false false) 2 δ
     let ψ2 := stepSeq (K_screen3 1 1 1 false true false) 2 δ
     let ψ3 := stepSeq (K_screen3 1 1 1 false false true) 2 δ
     ‖ψ123 xCenterFCC‖ ^ 2 = 9 ∧
     ‖ψ12 xCenterFCC‖ ^ 2 = 4 ∧ ‖ψ13 xCenterFCC‖ ^ 2 = 4 ∧ ‖ψ23 xCenterFCC‖ ^ 2 = 4 ∧
     ‖ψ1 xCenterFCC‖ ^ 2 = 1 ∧ ‖ψ2 xCenterFCC‖ ^ 2 = 1 ∧ ‖ψ3 xCenterFCC‖ ^ 2 = 1 ∧
     ‖ψ12 xCenterFCC‖ ^ 2 - ‖ψ1 xCenterFCC‖ ^ 2 - ‖ψ2 xCenterFCC‖ ^ 2 = 2 ∧
     sorkinI3Pt (ψ1 xCenterFCC) (ψ2 xCenterFCC) (ψ3 xCenterFCC) = 0 ∧
     sorkinI3QuarticPt (ψ1 xCenterFCC) (ψ2 xCenterFCC) (ψ3 xCenterFCC) = 36 ∧
     sorkinI3QuarticPt (ψ1 xCenterFCC) (ψ2 xCenterFCC) (ψ3 xCenterFCC) ≠ 0 ∧
     ∀ a : ℂ, sorkinI3QuarticPt a a a = 36 * ‖a‖ ^ 4) ∧
    ((∀ {V : Type} [Fintype V] (K : ℕ → V → V → ℂ) (t : ℕ) (ψ1 ψ2 ψ3 : V → ℂ),
       let w123 := stepSeq K t (ψ1 + ψ2 + ψ3)
       let w12  := stepSeq K t (ψ1 + ψ2)
       let w13  := stepSeq K t (ψ1 + ψ3)
       let w23  := stepSeq K t (ψ2 + ψ3)
       let w1   := stepSeq K t ψ1
       let w2   := stepSeq K t ψ2
       let w3   := stepSeq K t ψ3
       (∀ x : V, w123 x = w1 x + w2 x + w3 x ∧ sorkinI3Pt (w1 x) (w2 x) (w3 x) = 0) ∧
       sorkinI3Total w123 w12 w13 w23 w1 w2 w3 = 0) ∧
     (∀ (U : ℕ → Matrix FCC12 FCC12 ℂ),
       (∀ (k : ℕ) (u v : FCC12), U k u v ≠ 0 → u = v ∨ fccAdj u v) →
       (∀ k : ℕ, (U k)ᴴ * U k = 1) →
       ∀ (t : ℕ) (ψ1 ψ2 ψ3 : FCC12 → ℂ),
         let K := fun k u v => U k u v
         let w123 := stepSeq K t (ψ1 + ψ2 + ψ3)
         let w12  := stepSeq K t (ψ1 + ψ2)
         let w13  := stepSeq K t (ψ1 + ψ3)
         let w23  := stepSeq K t (ψ2 + ψ3)
         let w1   := stepSeq K t ψ1
         let w2   := stepSeq K t ψ2
         let w3   := stepSeq K t ψ3
         (∀ x : FCC12, w123 x = pathSum fccAdj K t (ψ1 + ψ2 + ψ3) x) ∧
         (∀ ψ : FCC12 → ℂ, cNormSq (stepSeq K t ψ) = cNormSq ψ) ∧
         (∀ x : FCC12, w123 x = w1 x + w2 x + w3 x ∧
           ‖w123 x‖ ^ 2 - ‖w12 x‖ ^ 2 - ‖w13 x‖ ^ 2 - ‖w23 x‖ ^ 2 +
             ‖w1 x‖ ^ 2 + ‖w2 x‖ ^ 2 + ‖w3 x‖ ^ 2 = 0) ∧
         sorkinI3Total w123 w12 w13 w23 w1 w2 w3 = 0) ∧
     (∀ ψ : FCC12 → ℂ,
       stepSeq (fun k u v => K_fcc3 k u v) 3 ψ = pathSum fccAdj (fun k u v => K_fcc3 k u v) 3 ψ ∧
       stepSeq (fun k u v => K_fcc3 k u v) 3 ψ = W_fcc3 *ᵥ ψ ∧
       cNormSq (W_fcc3 *ᵥ ψ) = cNormSq ψ) ∧
     W_fcc3ᴴ * W_fcc3 = 1 ∧ W_fcc3 * W_fcc3ᴴ = 1 ∧
     (let ψ1 : FCC12 → ℂ := Pi.single slit1FCC 1
      let ψ2 : FCC12 → ℂ := Pi.single slit2FCC 1
      let ψ3 : FCC12 → ℂ := Pi.single slit3FCC 1
      let w1 := W_fcc3 *ᵥ ψ1
      let w2 := W_fcc3 *ᵥ ψ2
      let w3 := W_fcc3 *ᵥ ψ3
      let c : ℂ := ((Real.sqrt 2 / 4 : ℝ) : ℂ)
      (w1 xCenterFCC = c * Complex.I ∧ w2 xCenterFCC = c * Complex.I ∧ w3 xCenterFCC = c * Complex.I ∧
        ‖w1 xCenterFCC + w2 xCenterFCC + w3 xCenterFCC‖ ^ 2 = (9 / 8 : ℝ) ∧
        ‖w1 xCenterFCC + w2 xCenterFCC‖ ^ 2 - ‖w1 xCenterFCC‖ ^ 2 - ‖w2 xCenterFCC‖ ^ 2 = (1 / 4 : ℝ) ∧
        sorkinI3Pt (w1 xCenterFCC) (w2 xCenterFCC) (w3 xCenterFCC) = 0 ∧
        sorkinI3QuarticPt (w1 xCenterFCC) (w2 xCenterFCC) (w3 xCenterFCC) = (9 / 16 : ℝ)) ∧
      (w1 slit3FCC = -c ∧ w2 slit3FCC = -c ∧ w3 slit3FCC = c ∧
        ‖w1 slit3FCC + w2 slit3FCC + w3 slit3FCC‖ ^ 2 = (1 / 8 : ℝ) ∧
        ‖w1 slit3FCC + w2 slit3FCC‖ ^ 2 - ‖w1 slit3FCC‖ ^ 2 - ‖w2 slit3FCC‖ ^ 2 = (1 / 4 : ℝ) ∧
        sorkinI3Pt (w1 slit3FCC) (w2 slit3FCC) (w3 slit3FCC) = 0 ∧
        sorkinI3QuarticPt (w1 slit3FCC) (w2 slit3FCC) (w3 slit3FCC) = -(3 / 16 : ℝ)) ∧
      (w1 slit1FCC = c ∧ w2 slit1FCC = -c ∧ w3 slit1FCC = 0 ∧
        w1 slit1FCC + w2 slit1FCC = 0 ∧
        ‖w1 slit1FCC + w2 slit1FCC‖ ^ 2 - ‖w1 slit1FCC‖ ^ 2 - ‖w2 slit1FCC‖ ^ 2 = -(1 / 4 : ℝ)))) := by
  have hFeyn := CleanCrystal_Feynman_SumOverPaths_FCC12_And_BCC12
  have hg := fcc_barrier3_geom
  refine ⟨hg, fun a1 a2 a3 d => ?_, fun a1 a2 a3 => ?_, ?_, ?_⟩
  · intro δ ψ123 ψ12 ψ13 ψ23 ψ1 ψ2 ψ3
    have hpath : ψ123 d = pathSum fccAdj (K_screen3 a1 a2 a3 true true true) 2 δ d :=
      hFeyn.1 fccAdj (K_screen3 a1 a2 a3 true true true)
        (K_screen3_supp a1 a2 a3 true true true) 2 δ d
    have hadd3 : ∀ u : FCC12, ψ123 u = ψ1 u + ψ2 u + ψ3 u := fun u => by
      dsimp only [ψ123, ψ1, ψ2, ψ3, δ]
      rw [K_screen3_step2_formula, K_screen3_step2_formula, K_screen3_step2_formula,
        K_screen3_step2_formula]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and, false_and, ↓reduceIte, add_zero, zero_add]
    have hadd12 : ∀ u : FCC12, ψ12 u = ψ1 u + ψ2 u := fun u => by
      dsimp only [ψ12, ψ1, ψ2, δ]
      rw [K_screen3_step2_formula, K_screen3_step2_formula, K_screen3_step2_formula]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and, false_and, ↓reduceIte, add_zero, zero_add]
    have hadd13 : ∀ u : FCC12, ψ13 u = ψ1 u + ψ3 u := fun u => by
      dsimp only [ψ13, ψ1, ψ3, δ]
      rw [K_screen3_step2_formula, K_screen3_step2_formula, K_screen3_step2_formula]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and, false_and, ↓reduceIte, add_zero, zero_add]
    have hadd23 : ∀ u : FCC12, ψ23 u = ψ2 u + ψ3 u := fun u => by
      dsimp only [ψ23, ψ2, ψ3, δ]
      rw [K_screen3_step2_formula, K_screen3_step2_formula, K_screen3_step2_formula]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, true_and, false_and, ↓reduceIte, add_zero, zero_add]
    have hpt : ∀ u : FCC12,
        ‖ψ123 u‖ ^ 2 - ‖ψ12 u‖ ^ 2 - ‖ψ13 u‖ ^ 2 - ‖ψ23 u‖ ^ 2 +
          ‖ψ1 u‖ ^ 2 + ‖ψ2 u‖ ^ 2 + ‖ψ3 u‖ ^ 2 = 0 := fun u => by
      rw [hadd3 u, hadd12 u, hadd13 u, hadd23 u]
      exact sorkinI3Pt_eq_zero (ψ1 u) (ψ2 u) (ψ3 u)
    have htot : sorkinI3Total ψ123 ψ12 ψ13 ψ23 ψ1 ψ2 ψ3 = 0 := by
      unfold sorkinI3Total cNormSq
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun u _ => hpt u
    exact ⟨hpath, hadd3 d, hadd12 d, hadd13 d, hadd23 d, hpt d, htot⟩
  · intro δ ψ123 ψ12 ψ13 ψ23 ψ1 ψ2 ψ3
    have hc_x : xCenterFCC.1 0 = 2 := hg.2.2.2.2.2.2.1
    have hc1 : fccAdj xCenterFCC slit1FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc2 : fccAdj xCenterFCC slit2FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc3 : fccAdj xCenterFCC slit3FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ho1_x : xSlit1OnlyFCC.1 0 = 2 := hg.2.2.2.2.2.2.2.1
    have ho11 : fccAdj xSlit1OnlyFCC slit1FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ho12 : ¬ fccAdj xSlit1OnlyFCC slit2FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ho13 : ¬ fccAdj xSlit1OnlyFCC slit3FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ho3_x : xSlit3OnlyFCC.1 0 = 2 := hg.2.2.2.2.2.2.2.2.1
    have ho31 : ¬ fccAdj xSlit3OnlyFCC slit1FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ho32 : ¬ fccAdj xSlit3OnlyFCC slit2FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ho33 : fccAdj xSlit3OnlyFCC slit3FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h1 : ψ1 xCenterFCC = a1 := by
      dsimp only [ψ1, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1]
    have h2 : ψ2 xCenterFCC = a2 := by
      dsimp only [ψ2, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc2]
    have h3 : ψ3 xCenterFCC = a3 := by
      dsimp only [ψ3, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc3]
    have h12 : ψ12 xCenterFCC = a1 + a2 := by
      dsimp only [ψ12, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1, hc2]
    have h13 : ψ13 xCenterFCC = a1 + a3 := by
      dsimp only [ψ13, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1, hc3]
    have h23 : ψ23 xCenterFCC = a2 + a3 := by
      dsimp only [ψ23, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc2, hc3]
    have h123 : ψ123 xCenterFCC = a1 + a2 + a3 := by
      dsimp only [ψ123, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1, hc2, hc3]
    have hsl1 : ψ123 xSlit1OnlyFCC = a1 := by
      dsimp only [ψ123, δ]; rw [K_screen3_step2_formula]; simp [ho1_x, ho11, ho12, ho13]
    have hsl3 : ψ123 xSlit3OnlyFCC = a3 := by
      dsimp only [ψ123, δ]; rw [K_screen3_step2_formula]; simp [ho3_x, ho31, ho32, ho33]
    have hI2 : ‖ψ12 xCenterFCC‖ ^ 2 - ‖ψ1 xCenterFCC‖ ^ 2 - ‖ψ2 xCenterFCC‖ ^ 2 =
        2 * (star a1 * a2).re := by
      rw [h12, h1, h2]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    exact ⟨h1, h2, h3, h12, h13, h23, h123, hsl1, hsl3, hI2⟩
  · intro δ ψ123 ψ12 ψ13 ψ23 ψ1 ψ2 ψ3
    have hc_x : xCenterFCC.1 0 = 2 := hg.2.2.2.2.2.2.1
    have hc1 : fccAdj xCenterFCC slit1FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc2 : fccAdj xCenterFCC slit2FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc3 : fccAdj xCenterFCC slit3FCC := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : ψ1 xCenterFCC = 1 := by
      dsimp only [ψ1, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1]
    have h2 : ψ2 xCenterFCC = 1 := by
      dsimp only [ψ2, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc2]
    have h3 : ψ3 xCenterFCC = 1 := by
      dsimp only [ψ3, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc3]
    have h12 : ψ12 xCenterFCC = 2 := by
      dsimp only [ψ12, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1, hc2]; norm_num
    have h13 : ψ13 xCenterFCC = 2 := by
      dsimp only [ψ13, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1, hc3]; norm_num
    have h23 : ψ23 xCenterFCC = 2 := by
      dsimp only [ψ23, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc2, hc3]; norm_num
    have h123 : ψ123 xCenterFCC = 3 := by
      dsimp only [ψ123, δ]; rw [K_screen3_step2_formula]; simp [hc_x, hc1, hc2, hc3]; norm_num
    have hn3 : ‖(3 : ℂ)‖ ^ 2 = 9 := by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hn2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have hn1 : ‖(1 : ℂ)‖ ^ 2 = 1 := by simp
    rw [h123, h12, h13, h23, h1, h2, h3]
    have hq36 : sorkinI3QuarticPt (1 : ℂ) 1 1 = 36 := by
      have h := sorkinI3QuarticPt_equal (1 : ℂ)
      simpa using h
    refine ⟨hn3, hn2, hn2, hn2, hn1, hn1, hn1, ?_, sorkinI3Pt_eq_zero 1 1 1, hq36, ?_,
      sorkinI3QuarticPt_equal⟩
    · rw [hn2, hn1]; norm_num
    · rw [hq36]; norm_num
  · have hlin5a : ∀ {V : Type} [Fintype V] (K : ℕ → V → V → ℂ) (t : ℕ) (ψ1 ψ2 ψ3 : V → ℂ),
        let w123 := stepSeq K t (ψ1 + ψ2 + ψ3)
        let w12  := stepSeq K t (ψ1 + ψ2)
        let w13  := stepSeq K t (ψ1 + ψ3)
        let w23  := stepSeq K t (ψ2 + ψ3)
        let w1   := stepSeq K t ψ1
        let w2   := stepSeq K t ψ2
        let w3   := stepSeq K t ψ3
        (∀ x : V, w123 x = w1 x + w2 x + w3 x ∧ sorkinI3Pt (w1 x) (w2 x) (w3 x) = 0) ∧
        sorkinI3Total w123 w12 w13 w23 w1 w2 w3 = 0 := by
      intro V _ K t ψ1 ψ2 ψ3 w123 w12 w13 w23 w1 w2 w3
      have hw123 : ∀ x : V, w123 x = w1 x + w2 x + w3 x := fun x => by
        dsimp only [w123, w1, w2, w3]
        rw [stepSeq_add5 K t (ψ1 + ψ2) ψ3, stepSeq_add5 K t ψ1 ψ2]
        rfl
      have hw12 : ∀ x : V, w12 x = w1 x + w2 x := fun x => by
        dsimp only [w12, w1, w2]; rw [stepSeq_add5]; rfl
      have hw13 : ∀ x : V, w13 x = w1 x + w3 x := fun x => by
        dsimp only [w13, w1, w3]; rw [stepSeq_add5]; rfl
      have hw23 : ∀ x : V, w23 x = w2 x + w3 x := fun x => by
        dsimp only [w23, w2, w3]; rw [stepSeq_add5]; rfl
      refine ⟨fun x => ⟨hw123 x, sorkinI3Pt_eq_zero (w1 x) (w2 x) (w3 x)⟩, ?_⟩
      unfold sorkinI3Total cNormSq
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hw123 x, hw12 x, hw13 x, hw23 x]
      exact sorkinI3Pt_eq_zero (w1 x) (w2 x) (w3 x)
    refine ⟨hlin5a, ?_, ?_, W_fcc3_unitary_and_overlap⟩
    · intro U hsupp hU t ψ1 ψ2 ψ3 K w123 w12 w13 w23 w1 w2 w3
      obtain ⟨hpt, htot⟩ := hlin5a K t ψ1 ψ2 ψ3
      refine ⟨fun x => hFeyn.1 fccAdj K hsupp t (ψ1 + ψ2 + ψ3) x,
        fun ψ => stepSeq_unitary_normSq5 U hU ψ t,
        fun x => ?_, htot⟩
      have hw' : w123 x = w1 x + w2 x + w3 x := (hpt x).1
      have hw12 : w12 x = w1 x + w2 x := by dsimp only [w12, w1, w2]; rw [stepSeq_add5]; rfl
      have hw13 : w13 x = w1 x + w3 x := by dsimp only [w13, w1, w3]; rw [stepSeq_add5]; rfl
      have hw23 : w23 x = w2 x + w3 x := by dsimp only [w23, w2, w3]; rw [stepSeq_add5]; rfl
      refine ⟨hw', ?_⟩
      rw [hw', hw12, hw13, hw23]
      exact sorkinI3Pt_eq_zero (w1 x) (w2 x) (w3 x)
    · intro ψ
      obtain ⟨hsupp3, hU3, hW3⟩ := K_fcc3_laws
      have hf : stepSeq (fun k u v => K_fcc3 k u v) 3 ψ =
          pathSum fccAdj (fun k u v => K_fcc3 k u v) 3 ψ :=
        funext fun x => hFeyn.1 fccAdj (fun k u v => K_fcc3 k u v) hsupp3 3 ψ x
      have hnorm : cNormSq (W_fcc3 *ᵥ ψ) = cNormSq ψ := by
        rw [← hW3]
        exact stepSeq_unitary_normSq5 K_fcc3 hU3 ψ 3
      exact ⟨hf, hW3 ψ, hnorm⟩



/-! ## Axiom check -/

#print axioms CleanCrystal_DoubleSlit_SpatialBarrier_Fringes_And_WhichWay_OnFCC12
#print axioms CleanCrystal_SorkinThreeSlit_SpatialBarrier_And_QuarticContrast_OnFCC12

end Reached.MultiSlitInterference
