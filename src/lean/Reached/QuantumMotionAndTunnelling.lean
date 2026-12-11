import Mathlib
import Physics.SpaceTime.Core
import Physics.SpaceTime.WebBoostAndDwell
import Reached.UncertaintyAndEhrenfest
import Reached.PathIntegralAndAharonovBohm

/-!
# Clean-lattice Rest-Frame `E = mc^2`, Lattice Schrodinger, Galileo Inertia & Quantum Tunnelling

**Records:** CRY-090, CRY-164, CRY-168, CRY-173, CRY-423, CRY-432
**Shows:**
- `Clean lattice Schrodinger Emc2 And FCC Lorentz Violation` (`CRY-090`, `CRY-145`, `CRY-168`): Rest-frame `E = mc^2` on `E_{10}` `Q_web`, exact `DwellFlip_8D` non-relativistic Schrodinger dispersion remainder, and `FCC12` isotropic `O(k^2)` continuum limit with quartic `O(k^4)` anisotropy.
- `Clean lattice Galileo Inertia Free Lattice Momentum On Z12 And FCC12` (`CRY-173` / `STA-074`): Periodic `ZMod 12` lattice shift unitarity, `[H_free12, P_free12] = 0`, Bloch plane-wave eigenstates, free-chain zero-force Ehrenfest inertia, and `FCC12` translation-invariance of `covHop (U_flat 0)`.
- `Clean lattice Quantum Tunnelling Discrete Barrier Transfer Matrix And Gap Decay` (`CRY-164` / `QUA-106`): `SL(2, R)` discrete barrier transfer matrix `M_step`, hyperbolic Chebyshev closed form, exponential gap decay across a forbidden barrier, and explicit `Fin 12` eigenstates.
**Does not show:**
- All physics labels (`E = mc^2`, `Schrodinger`, `Lorentz violation`, `Galileo inertia`, `quantum tunnelling`) denote shape, not a result. Zero comparisons with measured physical constants appear anywhere in this file.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/Quantum Motion And Tunnelling] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from.
- Split on 1 Dec 2026 (our standing permission, CRY-593): the part earned is CRY-601; what stays here is inertia for bodies and packets (several waves, a body's own mass and its force-free motion).
**Rests on:** none (mathematics only)
-/

namespace Reached.QuantumMotionAndTunnelling

open Matrix BigOperators
open scoped Kronecker
open Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core Physics.SpaceTime.WebBoostAndDwell
  Reached.UncertaintyAndEhrenfest
  Reached.PathIntegralAndAharonovBohm

/-! ## §4 Rest-Frame `E = mc^2`, Lattice Schrodinger Identity, and `FCC12` Quartic Lorentz Violation (`CRY-090`, `CRY-145`, `CRY-168`) -/

/-- `3D A_3` `FCC12` scalar Laplacian symbol `(1/12) ∑_{e=0}^{11} (1 - cos(s_e · k))`. -/
noncomputable def fccDisp (kx ky kz : ℝ) : ℝ :=
  (1 / 12 : ℝ) * ∑ e : Fin 12,
    (1 - Real.cos ((fccShiftsZ e 0 : ℝ) * kx + (fccShiftsZ e 1 : ℝ) * ky + (fccShiftsZ e 2 : ℝ) * kz))

/-- Isotropic quadratic continuum limit `(1/3) (kx^2 + ky^2 + kz^2)` of `fccDisp`. -/
noncomputable def fccLead2 (kx ky kz : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (kx ^ 2 + ky ^ 2 + kz ^ 2)

/-- Anisotropic quartic Lorentz-violating `O(k^4)` term of `fccDisp`. -/
noncomputable def fccQuart4 (kx ky kz : ℝ) : ℝ :=
  -(1 / 36 : ℝ) * (kx ^ 4 + ky ^ 4 + kz ^ 4 + 3 * (kx ^ 2 * ky ^ 2 + kx ^ 2 * kz ^ 2 + ky ^ 2 * kz ^ 2))

/-- Exact `4`-th order Maclaurin polynomial `fccLead2 + fccQuart4` of `fccDisp`. -/
noncomputable def fccPoly4 (kx ky kz : ℝ) : ℝ :=
  fccLead2 kx ky kz + fccQuart4 kx ky kz

private lemma cos_lt_one_sub_sq_add_quartic {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, deriv f t = Real.sin t - (t - t ^ 3 / 6) := by
    intro t
    simp (disch := fun_prop) [f]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv t]
    exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
  have h0 : f 0 < f x := hmono (by simp) hx.le hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, Real.cos_zero] at h0
  linarith

private lemma sin_lt_sub_cube_add_five {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g (t : ℝ) : ℝ := (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t : ℝ, deriv g t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
    intro t
    simp (disch := fun_prop) [g]
    ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv t]
    exact sub_pos.mpr (cos_lt_one_sub_sq_add_quartic ht)
  have h0 : g 0 < g x := hmono (by simp) hx.le hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, Real.sin_zero] at h0
  linarith

private lemma one_sub_sq_add_quartic_sub_six_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  let h (t : ℝ) : ℝ := Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t : ℝ, deriv h t = (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
    intro t
    simp (disch := fun_prop) [h]
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv t]
    exact sub_pos.mpr (sin_lt_sub_cube_add_five ht)
  have h0 : h 0 < h x := hmono (by simp) hx.le hx
  simp only [h, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero] at h0
  linarith

private lemma one_sub_cos_taylor4_bound (x : ℝ) :
    |(1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have hpos : ∀ y : ℝ, 0 < y → |(1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24)| ≤ y ^ 6 / 720 := by
    intro y hy
    have hup := cos_lt_one_sub_sq_add_quartic hy
    have hlo := one_sub_sq_add_quartic_sub_six_lt_cos hy
    rw [abs_le]
    constructor <;> linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := hpos (-x) (neg_pos.mpr hx)
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    have h6 : (-x) ^ 6 = x ^ 6 := by ring
    simpa [Real.cos_neg, h4, h6] using h
  · simp [Real.cos_zero]
  · exact hpos x hx

private lemma fccShiftsZ_val :
    (fccShiftsZ 0 0 = 1 ∧ fccShiftsZ 0 1 = 1 ∧ fccShiftsZ 0 2 = 0) ∧
    (fccShiftsZ 1 0 = 1 ∧ fccShiftsZ 1 1 = -1 ∧ fccShiftsZ 1 2 = 0) ∧
    (fccShiftsZ 2 0 = 1 ∧ fccShiftsZ 2 1 = 0 ∧ fccShiftsZ 2 2 = 1) ∧
    (fccShiftsZ 3 0 = 1 ∧ fccShiftsZ 3 1 = 0 ∧ fccShiftsZ 3 2 = -1) ∧
    (fccShiftsZ 4 0 = 0 ∧ fccShiftsZ 4 1 = 1 ∧ fccShiftsZ 4 2 = 1) ∧
    (fccShiftsZ 5 0 = 0 ∧ fccShiftsZ 5 1 = 1 ∧ fccShiftsZ 5 2 = -1) ∧
    (fccShiftsZ 6 0 = -1 ∧ fccShiftsZ 6 1 = -1 ∧ fccShiftsZ 6 2 = 0) ∧
    (fccShiftsZ 7 0 = -1 ∧ fccShiftsZ 7 1 = 1 ∧ fccShiftsZ 7 2 = 0) ∧
    (fccShiftsZ 8 0 = -1 ∧ fccShiftsZ 8 1 = 0 ∧ fccShiftsZ 8 2 = -1) ∧
    (fccShiftsZ 9 0 = -1 ∧ fccShiftsZ 9 1 = 0 ∧ fccShiftsZ 9 2 = 1) ∧
    (fccShiftsZ 10 0 = 0 ∧ fccShiftsZ 10 1 = -1 ∧ fccShiftsZ 10 2 = -1) ∧
    (fccShiftsZ 11 0 = 0 ∧ fccShiftsZ 11 1 = -1 ∧ fccShiftsZ 11 2 = 1) := by
  decide

private lemma fccDisp_closed_form (kx ky kz : ℝ) :
    fccDisp kx ky kz =
      1 - (1 / 3 : ℝ) * (Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz +
        Real.cos ky * Real.cos kz) := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩, ⟨h30, h31, h32⟩,
    ⟨h40, h41, h42⟩, ⟨h50, h51, h52⟩, ⟨h60, h61, h62⟩, ⟨h70, h71, h72⟩,
    ⟨h80, h81, h82⟩, ⟨h90, h91, h92⟩, ⟨h100, h101, h102⟩, ⟨h110, h111, h112⟩⟩ := fccShiftsZ_val
  unfold fccDisp
  rw [sum_univ_12]
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    h40, h41, h42, h50, h51, h52, h60, h61, h62, h70, h71, h72,
    h80, h81, h82, h90, h91, h92, h100, h101, h102, h110, h111, h112,
    Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul,
    zero_mul, add_zero, zero_add]
  have hn1 : -kx + -ky = -(kx + ky) := by ring
  have hn2 : -kx + ky = -(kx - ky) := by ring
  have hn3 : -kx + -kz = -(kx + kz) := by ring
  have hn4 : -kx + kz = -(kx - kz) := by ring
  have hn5 : -ky + -kz = -(ky + kz) := by ring
  have hn6 : -ky + kz = -(ky - kz) := by ring
  have hs1 : kx + -ky = kx - ky := sub_eq_add_neg _ _
  have hs2 : kx + -kz = kx - kz := sub_eq_add_neg _ _
  have hs3 : ky + -kz = ky - kz := sub_eq_add_neg _ _
  rw [hn1, hn2, hn3, hn4, hn5, hn6, hs1, hs2, hs3]
  simp only [Real.cos_neg, Real.cos_add, Real.cos_sub]
  ring

private lemma fccDisp_taylor4_bound (kx ky kz : ℝ) :
    |fccDisp kx ky kz - fccPoly4 kx ky kz| ≤ (1 / 90 : ℝ) * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 3 := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩, ⟨h30, h31, h32⟩,
    ⟨h40, h41, h42⟩, ⟨h50, h51, h52⟩, ⟨h60, h61, h62⟩, ⟨h70, h71, h72⟩,
    ⟨h80, h81, h82⟩, ⟨h90, h91, h92⟩, ⟨h100, h101, h102⟩, ⟨h110, h111, h112⟩⟩ := fccShiftsZ_val
  let θ : Fin 12 → ℝ := fun e =>
    (fccShiftsZ e 0 : ℝ) * kx + (fccShiftsZ e 1 : ℝ) * ky + (fccShiftsZ e 2 : ℝ) * kz
  have hpoly : fccPoly4 kx ky kz =
      (1 / 12 : ℝ) * ∑ e : Fin 12, (θ e ^ 2 / 2 - θ e ^ 4 / 24) := by
    dsimp only [θ, fccPoly4, fccLead2, fccQuart4]
    rw [sum_univ_12]
    simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
      h40, h41, h42, h50, h51, h52, h60, h61, h62, h70, h71, h72,
      h80, h81, h82, h90, h91, h92, h100, h101, h102, h110, h111, h112,
      Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul,
      zero_mul, add_zero, zero_add]
    ring
  have hdiff : fccDisp kx ky kz - fccPoly4 kx ky kz =
      (1 / 12 : ℝ) * ∑ e : Fin 12, ((1 - Real.cos (θ e)) - (θ e ^ 2 / 2 - θ e ^ 4 / 24)) := by
    rw [hpoly]
    unfold fccDisp
    dsimp only [θ]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hθ6 : ∀ e : Fin 12, θ e ^ 6 ≤ 8 * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 3 := by
    have hle_ab : ∀ a b c : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
        (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
        (-a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
        (-a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c =>
      ⟨by nlinarith [sq_nonneg (a - b), sq_nonneg c],
       by nlinarith [sq_nonneg (a + b), sq_nonneg c],
       by nlinarith [sq_nonneg (a - b), sq_nonneg c],
       by nlinarith [sq_nonneg (a + b), sq_nonneg c]⟩
    intro e
    have hθ2 : θ e ^ 2 ≤ 2 * (kx ^ 2 + ky ^ 2 + kz ^ 2) := by
      fin_cases e
      · change (θ 0) ^ 2 ≤ _; dsimp only [θ]
        simp only [h00, h01, h02, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
        exact (hle_ab kx ky kz).1
      · change (θ 1) ^ 2 ≤ _; dsimp only [θ]
        simp only [h10, h11, h12, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul, zero_mul, add_zero, ← sub_eq_add_neg]
        exact (hle_ab kx ky kz).2.1
      · change (θ 2) ^ 2 ≤ _; dsimp only [θ]
        simp only [h20, h21, h22, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
        linarith [(hle_ab kx kz ky).1]
      · change (θ 3) ^ 2 ≤ _; dsimp only [θ]
        simp only [h30, h31, h32, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul, zero_mul, add_zero, ← sub_eq_add_neg]
        linarith [(hle_ab kx kz ky).2.1]
      · change (θ 4) ^ 2 ≤ _; dsimp only [θ]
        simp only [h40, h41, h42, Int.cast_one, Int.cast_zero, one_mul, zero_mul, zero_add]
        linarith [(hle_ab ky kz kx).1]
      · change (θ 5) ^ 2 ≤ _; dsimp only [θ]
        simp only [h50, h51, h52, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul, zero_mul, zero_add, ← sub_eq_add_neg]
        linarith [(hle_ab ky kz kx).2.1]
      · change (θ 6) ^ 2 ≤ _; dsimp only [θ]
        simp only [h60, h61, h62, Int.cast_one, Int.cast_neg, Int.cast_zero, neg_one_mul, zero_mul, add_zero, ← sub_eq_add_neg]
        exact (hle_ab kx ky kz).2.2.1
      · change (θ 7) ^ 2 ≤ _; dsimp only [θ]
        simp only [h70, h71, h72, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul, zero_mul, add_zero]
        exact (hle_ab kx ky kz).2.2.2
      · change (θ 8) ^ 2 ≤ _; dsimp only [θ]
        simp only [h80, h81, h82, Int.cast_one, Int.cast_neg, Int.cast_zero, neg_one_mul, zero_mul, add_zero, ← sub_eq_add_neg]
        linarith [(hle_ab kx kz ky).2.2.1]
      · change (θ 9) ^ 2 ≤ _; dsimp only [θ]
        simp only [h90, h91, h92, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul, zero_mul, add_zero]
        linarith [(hle_ab kx kz ky).2.2.2]
      · change (θ 10) ^ 2 ≤ _; dsimp only [θ]
        simp only [h100, h101, h102, Int.cast_one, Int.cast_neg, Int.cast_zero, neg_one_mul, zero_mul, zero_add, ← sub_eq_add_neg]
        linarith [(hle_ab ky kz kx).2.2.1]
      · change (θ 11) ^ 2 ≤ _; dsimp only [θ]
        simp only [h110, h111, h112, Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, neg_one_mul, zero_mul, zero_add]
        linarith [(hle_ab ky kz kx).2.2.2]
    have hpow : (θ e ^ 2) ^ 3 ≤ (2 * (kx ^ 2 + ky ^ 2 + kz ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (sq_nonneg _) hθ2 3
    calc θ e ^ 6 = (θ e ^ 2) ^ 3 := by ring
      _ ≤ (2 * (kx ^ 2 + ky ^ 2 + kz ^ 2)) ^ 3 := hpow
      _ = 8 * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 3 := by ring
  rw [hdiff, abs_mul, show |(1 / 12 : ℝ)| = 1 / 12 by norm_num]
  have hsum : |∑ e : Fin 12, ((1 - Real.cos (θ e)) - (θ e ^ 2 / 2 - θ e ^ 4 / 24))| ≤
      ∑ e : Fin 12, (θ e ^ 6 / 720) := by
    calc |∑ e : Fin 12, ((1 - Real.cos (θ e)) - (θ e ^ 2 / 2 - θ e ^ 4 / 24))|
        ≤ ∑ e : Fin 12, |(1 - Real.cos (θ e)) - (θ e ^ 2 / 2 - θ e ^ 4 / 24)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : Fin 12, (θ e ^ 6 / 720) :=
            Finset.sum_le_sum fun e _ => one_sub_cos_taylor4_bound (θ e)
  have hbound : ∑ e : Fin 12, (θ e ^ 6 / 720) ≤
      (12 : ℝ) * (8 * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 3 / 720) := by
    calc ∑ e : Fin 12, (θ e ^ 6 / 720)
        ≤ ∑ _e : Fin 12, (8 * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 3 / 720) :=
            Finset.sum_le_sum fun e _ =>
              div_le_div_of_nonneg_right (hθ6 e) (by norm_num)
      _ = (12 : ℝ) * (8 * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 3 / 720) := by
            simp [Finset.sum_const, Finset.card_univ]
  nlinarith

/-- **Headline Theorem 4 (`CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation`, `CRY-090`, `CRY-145`, `CRY-168`, `shape, not a result`):**
1. **Exact rest-frame `E = mc^2` (`CRY-145`):**
   - On `DwellFlip_8D` at `k = 0, θ_s = θ_m = 0`: `(Hsin_8d 0 μ 0 0)^2 = ((Real.sin μ)^2 : ℂ) • 1`
     and `Real.sqrt ((Real.sin μ)^2) = Real.sin μ` for `0 ≤ μ ≤ π / 2`.
   - On `E_{10}` web (`E10_Web_Boost_Rapidity_ProperTime_And_MassShell`):
     `toMinkowski (E_plus, E_minus)` satisfies `E^2 - p^2 = 2 * E_+ * E_-` (linked directly to
     `Ten.nrm` and `WebMotion.M2`), hence at rest (`p = 0, E ≥ 0`) `E = Real.sqrt (2 * E_+ * E_-)`.
2. **Exact lattice Schrodinger identity with explicit nonpositive remainder (`CRY-090`):**
   With `E_s := Real.sqrt (dispSq k μ)` and `m_s := Real.sin μ > 0`:
   `(Hsin_8d k μ 0 0)^2 = (dispSq k μ : ℂ) • 1`,
   `dispSq k μ = m_s^2 + (Real.cos μ)^2 * (Real.sin k)^2`, and
   `E_s - m_s = ((Real.cos μ)^2 / (2 * m_s)) * (Real.sin k)^2 - (E_s - m_s)^2 / (2 * m_s)`
   with `0 ≤ (E_s - m_s)^2 / (2 * m_s) ≤ ((Real.cos μ)^4 / (8 * m_s^3)) * (Real.sin k)^4`.
3. **Exact `FCC12` isotropic `O(k^2)` and anisotropic `O(k^4)` Lorentz violation (`CRY-168`):**
   - `fccDisp` equals `1 - (1/3) (cos kx cos ky + cos kx cos kz + cos ky cos kz)`,
   - `|fccDisp kx ky kz - fccPoly4 kx ky kz| ≤ (1 / 90) * (kx^2 + ky^2 + kz^2)^3`,
   - Isotropic quadratic term `fccLead2` equals `r^2 / 3` along ALL three unit rays `(1,0,0)`,
     `(1/√2, 1/√2, 0)`, `(1/√3, 1/√3, 1/√3)`, whereas the quartic Lorentz-violating coefficients
     take strictly distinct values `-r^4 / 36`, `-5 * r^4 / 144`, `-r^4 / 27` along those rays. -/
theorem CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation :
    ((∀ μ : ℝ, (Hsin_8d 0 μ 0 0) ^ 2 = (((Real.sin μ) ^ 2 : ℝ) : ℂ) • 1) ∧
      (∀ μ : ℝ, 0 ≤ μ → μ ≤ Real.pi / 2 → Real.sqrt (Real.sin μ ^ 2) = Real.sin μ) ∧
      (∀ E_plus E_minus : ℝ,
        let tx := toMinkowski (E_plus, E_minus)
        tx.1 ^ 2 - tx.2 ^ 2 = 2 * E_plus * E_minus ∧
        (tx.2 = 0 → 0 ≤ tx.1 → tx.1 = Real.sqrt (2 * E_plus * E_minus))) ∧
      (∀ v : Fin 10 → ℤ,
        let tx := toMinkowski ((Ten.level v : ℝ), (Ten.frame v : ℝ))
        tx.1 ^ 2 - tx.2 ^ 2 =
          q8R (fun i => (Ten.xpart v i : ℝ)) - ((Ten.nrm v : ℤ) : ℝ))) ∧
    ((∀ k μ : ℝ, (Hsin_8d k μ 0 0) ^ 2 = (dispSq k μ : ℂ) • 1) ∧
      (∀ k μ : ℝ, dispSq k μ = (Real.sin μ) ^ 2 + (Real.cos μ) ^ 2 * (Real.sin k) ^ 2) ∧
      (∀ k μ : ℝ, 0 < Real.sin μ →
        let E_s := Real.sqrt (dispSq k μ)
        let m_s := Real.sin μ
        m_s ≤ E_s ∧
        E_s - m_s = ((Real.cos μ) ^ 2 / (2 * m_s)) * (Real.sin k) ^ 2 - (E_s - m_s) ^ 2 / (2 * m_s) ∧
        0 ≤ (E_s - m_s) ^ 2 / (2 * m_s) ∧
        (E_s - m_s) ^ 2 / (2 * m_s) ≤ ((Real.cos μ) ^ 4 / (8 * m_s ^ 3)) * (Real.sin k) ^ 4)) ∧
    ((∀ kx ky kz : ℝ,
        fccDisp kx ky kz =
          1 - (1 / 3 : ℝ) * (Real.cos kx * Real.cos ky + Real.cos kx * Real.cos kz +
            Real.cos ky * Real.cos kz)) ∧
      (∀ kx ky kz : ℝ,
        |fccDisp kx ky kz - fccPoly4 kx ky kz| ≤ (1 / 90 : ℝ) * (kx ^ 2 + ky ^ 2 + kz ^ 2) ^ 3) ∧
      (∀ r : ℝ,
        fccLead2 r 0 0 = r ^ 2 / 3 ∧
        fccLead2 (r / Real.sqrt 2) (r / Real.sqrt 2) 0 = r ^ 2 / 3 ∧
        fccLead2 (r / Real.sqrt 3) (r / Real.sqrt 3) (r / Real.sqrt 3) = r ^ 2 / 3) ∧
      (∀ r : ℝ,
        fccQuart4 r 0 0 = -(r ^ 4) / 36 ∧
        fccQuart4 (r / Real.sqrt 2) (r / Real.sqrt 2) 0 = -(5 * r ^ 4) / 144 ∧
        fccQuart4 (r / Real.sqrt 3) (r / Real.sqrt 3) (r / Real.sqrt 3) = -(r ^ 4) / 27) ∧
      (∀ r : ℝ, r ≠ 0 →
        fccQuart4 r 0 0 ≠ fccQuart4 (r / Real.sqrt 2) (r / Real.sqrt 2) 0 ∧
        fccQuart4 (r / Real.sqrt 2) (r / Real.sqrt 2) 0 ≠
          fccQuart4 (r / Real.sqrt 3) (r / Real.sqrt 3) (r / Real.sqrt 3) ∧
        fccQuart4 r 0 0 ≠ fccQuart4 (r / Real.sqrt 3) (r / Real.sqrt 3) (r / Real.sqrt 3))) := by
  have hD8 := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2
  have hWeb := E10_Web_Boost_Rapidity_ProperTime_And_MassShell
  have hdisp_eq : ∀ k μ : ℝ, dispSq k μ = (Real.sin μ) ^ 2 + (Real.cos μ) ^ 2 * (Real.sin k) ^ 2 := by
    intro k μ
    unfold dispSq
    nlinarith [Real.sin_sq_add_cos_sq k, Real.sin_sq_add_cos_sq μ]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, hdisp_eq, ?_⟩,
    ⟨fccDisp_closed_form, fccDisp_taylor4_bound, ?_, ?_, ?_⟩⟩
  · intro μ
    simpa [Real.cos_zero] using (hD8 0 μ 0 0).2.2.2.2.1
  · intro μ h0 hpi2
    exact Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
  · intro E_plus E_minus
    have hsh := (hWeb.2.2.2.1 0 (fun _ => 0) E_plus E_minus).1
    refine ⟨hsh, fun hp hE => ?_⟩
    rw [hp, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hsh
    rw [← hsh, Real.sqrt_sq hE]
  · intro v
    have hv := (hWeb.1 v).1
    have hsh := (hWeb.2.2.2.1 0 (fun i => (Ten.xpart v i : ℝ)) (Ten.level v : ℝ) (Ten.frame v : ℝ)).1
    unfold Q_web at hv
    linarith
  · intro k μ
    have hH2 := (hD8 k μ 0 0).2.2.2.1
    simpa [dispSq, Real.cos_zero] using hH2
  · intro k μ hm E_s m_s
    have hnonneg : 0 ≤ dispSq k μ := by unfold dispSq; positivity
    have hE2 : E_s ^ 2 = m_s ^ 2 + (Real.cos μ) ^ 2 * (Real.sin k) ^ 2 := by
      dsimp only [E_s, m_s]
      rw [Real.sq_sqrt hnonneg, hdisp_eq]
    have hle : m_s ≤ E_s := by
      dsimp only [E_s, m_s]
      exact Real.le_sqrt_of_sq_le (by rw [hdisp_eq]; nlinarith [sq_nonneg (Real.cos μ * Real.sin k)])
    have hid : E_s - m_s =
        ((Real.cos μ) ^ 2 / (2 * m_s)) * (Real.sin k) ^ 2 - (E_s - m_s) ^ 2 / (2 * m_s) := by
      have h2m : 2 * m_s ≠ 0 := by positivity
      have hmul : (2 * m_s) * (E_s - m_s) =
          (Real.cos μ) ^ 2 * (Real.sin k) ^ 2 - (E_s - m_s) ^ 2 := by
        linear_combination hE2
      rw [div_mul_eq_mul_div, ← sub_div, eq_div_iff h2m]
      linarith [hmul]
    have hrem_nn : 0 ≤ (E_s - m_s) ^ 2 / (2 * m_s) := by positivity
    have hrem_ub : (E_s - m_s) ^ 2 / (2 * m_s) ≤
        ((Real.cos μ) ^ 4 / (8 * m_s ^ 3)) * (Real.sin k) ^ 4 := by
      have hprod : 2 * m_s * (E_s - m_s) ≤ (Real.cos μ) ^ 2 * (Real.sin k) ^ 2 := by
        nlinarith [hle, hE2]
      have hsq : (2 * m_s * (E_s - m_s)) ^ 2 ≤ ((Real.cos μ) ^ 2 * (Real.sin k) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith [hle, hm]) hprod 2
      have h8 : 0 < 8 * m_s ^ 3 := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h8]
      nlinarith [hsq]
    exact ⟨hle, hid, hrem_nn, hrem_ub⟩
  · intro r
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨by simp [fccLead2]; ring, ?_, ?_⟩
    · simp only [fccLead2, div_pow, hs2]; ring
    · simp only [fccLead2, div_pow, hs3]; ring
  · intro r
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hs2]; norm_num
    have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hs3]; norm_num
    refine ⟨by simp [fccQuart4]; ring, ?_, ?_⟩
    · simp only [fccQuart4, div_pow, hs2, hs2_4]; ring
    · simp only [fccQuart4, div_pow, hs3, hs3_4]; ring
  · intro r hr
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hs2]; norm_num
    have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hs3]; norm_num
    have hq1 : fccQuart4 r 0 0 = -(r ^ 4) / 36 := by simp [fccQuart4]; ring
    have hq2 : fccQuart4 (r / Real.sqrt 2) (r / Real.sqrt 2) 0 = -(5 * r ^ 4) / 144 := by
      simp only [fccQuart4, div_pow, hs2, hs2_4]; ring
    have hq3 : fccQuart4 (r / Real.sqrt 3) (r / Real.sqrt 3) (r / Real.sqrt 3) = -(r ^ 4) / 27 := by
      simp only [fccQuart4, div_pow, hs3, hs3_4]; ring
    have hr4 : 0 < r ^ 4 := pow_pos (sq_pos_iff.mpr hr) 2 |> fun h => by
      calc 0 < (r ^ 2) ^ 2 := h
        _ = r ^ 4 := by ring
    rw [hq1, hq2, hq3]
    refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Local Inner-Product and `FCC12` Shift Helpers for Inertia & Tunnelling -/

private lemma cInner_adjoint5 {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    cInner (A *ᵥ u) v = cInner u (Aᴴ *ᵥ v) := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma fccOpp12_invol5 (e : Fin 12) : fccOpp12 (fccOpp12 e) = e := by
  fin_cases e <;> rfl

private lemma fcc_sum_addRight5 {R : Type*} [AddCommMonoid R] (s : FCC12) (f : FCC12 → R) :
    (∑ x : FCC12, f (x + s)) = ∑ x : FCC12, f x :=
  Fintype.sum_equiv (Equiv.addRight s) (fun x => f (x + s)) f (fun _ => rfl)

private lemma sum_univ_12_5 {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ e : Fin 12, f e =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-! ## §2 Galileo's Inertia: Periodic `12`-Site Momentum, `H_chain`, and `FCC12` Translations (`CRY-173` / `STA-074`) -/

/-- Fundamental `12`th-root additive character `a ↦ exp(i 2π a / 12)` on `ZMod 12`. -/
noncomputable def phase12 (a : ZMod 12) : ℂ :=
  Complex.exp (((2 * Real.pi * (a.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)

/-- Periodic right-shift unitary `S_per12` on `ZMod 12` (`j + 1 = i`). -/
def S_per12 : Matrix (ZMod 12) (ZMod 12) ℂ :=
  Matrix.of fun i j => if j + 1 = i then 1 else 0

/-- Periodic free hopping Hamiltonian `H_free12 t_hop = (-t_hop) (S + Sᴴ)` on `ZMod 12`. -/
def H_free12 (t_hop : ℝ) : Matrix (ZMod 12) (ZMod 12) ℂ :=
  (-(t_hop : ℂ)) • (S_per12 + S_per12ᴴ)

/-- Periodic discrete lattice momentum operator `P_free12 = (i / 2) (S - Sᴴ)` on `ZMod 12`. -/
noncomputable def P_free12 : Matrix (ZMod 12) (ZMod 12) ℂ :=
  (Complex.I / 2 : ℂ) • (S_per12 - S_per12ᴴ)

/-- Normalized Bloch plane wave `k : ZMod 12` on the periodic `12`-site chain. -/
noncomputable def bloch12 (k j : ZMod 12) : ℂ :=
  ((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k * j)

/-- Free tight-binding dispersion energy `-2 t_hop cos(2π k / 12)` on `ZMod 12`. -/
noncomputable def blochEnergy12 (t_hop : ℝ) (k : ZMod 12) : ℝ :=
  -2 * t_hop * Real.cos (2 * Real.pi * (k.val : ℝ) / 12)

/-- Exact spectral time-evolution unitary `exp(-i t H_free12 t_hop)` on `ZMod 12`. -/
noncomputable def U_free12 (t_hop t : ℝ) : Matrix (ZMod 12) (ZMod 12) ℂ :=
  Matrix.of fun i j =>
    ∑ k : ZMod 12,
      Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) * bloch12 k i * star (bloch12 k j)

/-- Elementary `FCC12` translation operator `(T_fcc e ψ) x = ψ (x + fccShiftVec e)`. -/
def T_fcc (e : Fin 12) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  ψ (x + fccShiftVec e)

/-- `3D` Bloch plane wave `exp(i 2π (k · x) / 12)` on `FCC12` (`864` sites). -/
noncomputable def blochFCC (k : Grid12) (x : FCC12) : ℂ :=
  phase12 (k 0 * x.1 0 + k 1 * x.1 1 + k 2 * x.1 2)

private lemma phase12_zero : phase12 0 = 1 := by
  simp [phase12]

private lemma phase12_add (a b : ZMod 12) : phase12 (a + b) = phase12 a * phase12 b := by
  unfold phase12
  have hmod : (a + b).val + 12 * ((a.val + b.val) / 12) = a.val + b.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have hcast : ((a + b).val : ℝ) + 12 * (((a.val + b.val) / 12 : ℕ) : ℝ) =
      (a.val : ℝ) + (b.val : ℝ) := by
    exact_mod_cast hmod
  have hq : Complex.exp ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_nat_mul_two_pi_mul_I ((a.val + b.val) / 12)
  rw [← Complex.exp_add]
  calc Complex.exp (((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
          rw [hq, mul_one]
    _ = Complex.exp ((((2 * Real.pi * ((a + b).val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
          ((((a.val + b.val) / 12 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) :=
          (Complex.exp_add _ _).symm
    _ = Complex.exp ((((2 * Real.pi * (a.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * (b.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I)) := by
          congr 1
          have hc : ((a + b).val : ℂ) + 12 * (((a.val + b.val) / 12 : ℕ) : ℂ) =
              (a.val : ℂ) + (b.val : ℂ) := by
            exact_mod_cast hmod
          push_cast
          linear_combination ((2 * (Real.pi : ℂ) * Complex.I) / 12) * hc

private lemma phase12_neg (a : ZMod 12) : phase12 (-a) = star (phase12 a) := by
  have h1 : phase12 (-a) * phase12 a = 1 := by
    rw [← phase12_add, neg_add_cancel, phase12_zero]
  have hnorm : ‖phase12 a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 : star (phase12 a) * phase12 a = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      hnorm, one_pow, Complex.ofReal_one]
  have hnz : phase12 a ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hnz (h1.trans h2.symm)

private lemma phase12_nsmul (a : ZMod 12) (n : ℕ) :
    phase12 ((n : ZMod 12) * a) = (phase12 a) ^ n := by
  induction n with
  | zero => simp [phase12_zero]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, phase12_add, ih, pow_succ]

private lemma phase12_int_cast (z : ℤ) :
    phase12 (z : ZMod 12) = Complex.exp (((2 * Real.pi * (z : ℝ) / 12 : ℝ) : ℂ) * Complex.I) := by
  have h1 : phase12 (1 : ZMod 12) = Complex.exp (((2 * Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
    unfold phase12
    have hv : (1 : ZMod 12).val = 1 := by decide
    rw [hv]; push_cast; ring_nf
  induction z using Int.induction_on with
  | zero => simp [phase12_zero]
  | succ m ih =>
      rw [Int.cast_add, Int.cast_one, phase12_add, ih, h1, ← Complex.exp_add]
      congr 1; push_cast; ring
  | pred m ih =>
      have hcast : ((-↑m - 1 : ℤ) : ZMod 12) = ((-↑m : ℤ) : ZMod 12) + (-1 : ZMod 12) := by push_cast; ring
      rw [hcast, phase12_add, ih, phase12_neg, h1]
      have hst : star (Complex.exp (((2 * Real.pi / 12 : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((2 * Real.pi / 12 : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hst, ← Complex.exp_add]
      congr 1; push_cast; ring

private lemma phase12_eq_one_iff (m : ZMod 12) : phase12 m = 1 ↔ m = 0 := by
  constructor
  · intro hm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hm
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_mul, zero_add, sub_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have him' : 2 * Real.pi * (m.val : ℝ) / 12 = (n : ℝ) * (2 * Real.pi) := by linarith
    have hdiv : (m.val : ℝ) / 12 = (n : ℝ) := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      apply mul_right_cancel₀ hpi
      linarith
    have hmz : (m.val : ℤ) = 12 * n := by
      have hm' : (m.val : ℝ) = (12 : ℝ) * (n : ℝ) := by linarith
      exact_mod_cast hm'
    have hm0 : m.val = 0 := by
      have hlt : m.val < 12 := m.isLt
      omega
    exact Fin.ext hm0
  · intro hm; subst hm; exact phase12_zero

private lemma sum_phase12_mul (m : ZMod 12) :
    (∑ j : ZMod 12, phase12 (m * j)) = if m = 0 then 12 else 0 := by
  have hpow : ∀ j : ZMod 12, phase12 (m * j) = (phase12 m) ^ j.val := fun j => by
    have hj : m * j = (j.val : ZMod 12) * m := by
      rw [mul_comm, ZMod.natCast_zmod_val]
    rw [hj, phase12_nsmul]
  simp_rw [hpow]
  by_cases hm : m = 0
  · subst hm
    simp [phase12_zero]
  · simp only [hm, ↓reduceIte]
    have hne : 1 - phase12 m ≠ 0 := sub_ne_zero.mpr (Ne.symm ((phase12_eq_one_iff m).not.mpr hm))
    have h12 : (phase12 m) ^ 12 = 1 := by
      rw [← phase12_nsmul]
      have hz : ((12 : ℕ) : ZMod 12) = 0 := by decide
      rw [hz, zero_mul, phase12_zero]
    have htel : (1 - phase12 m) * ∑ j : ZMod 12, (phase12 m) ^ j.val = 1 - (phase12 m) ^ 12 := by
      change (1 - phase12 m) * ∑ j : Fin 12, (phase12 m) ^ j.val = 1 - (phase12 m) ^ 12
      rw [sum_univ_12_5]
      have hv : (0 : Fin 12).val = 0 ∧ (1 : Fin 12).val = 1 ∧ (2 : Fin 12).val = 2 ∧
          (3 : Fin 12).val = 3 ∧ (4 : Fin 12).val = 4 ∧ (5 : Fin 12).val = 5 ∧
          (6 : Fin 12).val = 6 ∧ (7 : Fin 12).val = 7 ∧ (8 : Fin 12).val = 8 ∧
          (9 : Fin 12).val = 9 ∧ (10 : Fin 12).val = 10 ∧ (11 : Fin 12).val = 11 := by
        decide
      change (1 - phase12 m) * ((phase12 m) ^ (0 : Fin 12).val + ((phase12 m) ^ (1 : Fin 12).val +
        ((phase12 m) ^ (2 : Fin 12).val + ((phase12 m) ^ (3 : Fin 12).val + ((phase12 m) ^ (4 : Fin 12).val +
        ((phase12 m) ^ (5 : Fin 12).val + ((phase12 m) ^ (6 : Fin 12).val + ((phase12 m) ^ (7 : Fin 12).val +
        ((phase12 m) ^ (8 : Fin 12).val + ((phase12 m) ^ (9 : Fin 12).val + ((phase12 m) ^ (10 : Fin 12).val +
        (phase12 m) ^ (11 : Fin 12).val))))))))))) = _
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2]
      ring
    rw [h12, sub_self] at htel
    exact mul_eq_zero.mp htel |>.resolve_left hne

private lemma S_per12_unitary_and_actions :
    S_per12ᴴ * S_per12 = 1 ∧
    S_per12 * S_per12ᴴ = 1 ∧
    (∀ v : ZMod 12 → ℂ, ∀ i, (S_per12 *ᵥ v) i = v (i - 1)) ∧
    (∀ v : ZMod 12 → ℂ, ∀ i, (S_per12ᴴ *ᵥ v) i = v (i + 1)) := by
  have hl : S_per12ᴴ * S_per12 = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S_per12, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (i + 1)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (j + 1 = i + 1) := fun h => hij (add_right_cancel h).symm
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ (i + 1)) hi
  have hr : S_per12 * S_per12ᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S_per12, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (i - 1)]
    · have hsub : i - 1 + 1 = i := sub_add_cancel i 1
      by_cases hij : i = j
      · subst hij; simp [hsub]
      · have hne : ¬ (i - 1 + 1 = j) := by rw [hsub]; exact hij
        simp [hij, hsub, hne]
    · intro k _ hk
      have hne : ¬ (k + 1 = i) := fun h => hk (eq_sub_of_add_eq h)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ (i - 1)) hi
  have hm1 : ∀ (v : ZMod 12 → ℂ) i, (S_per12 *ᵥ v) i = v (i - 1) := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, S_per12, Matrix.of_apply]
    rw [Finset.sum_eq_single (i - 1)]
    · simp [sub_add_cancel]
    · intro k _ hk
      have hne : ¬ (k + 1 = i) := fun h => hk (eq_sub_of_add_eq h)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ (i - 1)) hi
  have hm2 : ∀ (v : ZMod 12 → ℂ) i, (S_per12ᴴ *ᵥ v) i = v (i + 1) := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, S_per12, Matrix.of_apply]
    rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ (i + 1)) hi
  exact ⟨hl, hr, hm1, hm2⟩

private lemma bloch12_ortho_and_complete :
    (∀ k k' : ZMod 12, cInner (bloch12 k) (bloch12 k') = if k = k' then 1 else 0) ∧
    (∀ i j : ZMod 12, ∑ k : ZMod 12, bloch12 k i * star (bloch12 k j) = if i = j then 1 else 0) := by
  have h12c : ((1 / Real.sqrt 12 : ℝ) : ℂ) * ((1 / Real.sqrt 12 : ℝ) : ℂ) = (1 / 12 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hst : star (((1 / Real.sqrt 12 : ℝ) : ℂ)) = ((1 / Real.sqrt 12 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  constructor
  · intro k k'
    unfold cInner bloch12
    have hterm : ∀ j : ZMod 12,
        star (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k * j)) *
          (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k' * j)) =
          (1 / 12 : ℂ) * phase12 ((k' - k) * j) := by
      intro j
      rw [star_mul', hst, ← phase12_neg, show -(k * j) = (-k) * j by ring]
      calc (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 ((-k) * j)) *
            (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k' * j))
          = (((1 / Real.sqrt 12 : ℝ) : ℂ) * ((1 / Real.sqrt 12 : ℝ) : ℂ)) *
              (phase12 (k' * j) * phase12 ((-k) * j)) := by ring
        _ = (1 / 12 : ℂ) * phase12 ((k' - k) * j) := by
            rw [h12c, ← phase12_add]; congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_phase12_mul]
    by_cases hkk' : k = k'
    · subst hkk'; simp
    · have hnz : k' - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkk')
      simp [hkk', hnz]
  · intro i j
    unfold bloch12
    have hterm : ∀ k : ZMod 12,
        (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k * i)) *
          star (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k * j)) =
          (1 / 12 : ℂ) * phase12 ((i - j) * k) := by
      intro k
      rw [star_mul', hst, ← phase12_neg, show -(k * j) = k * (-j) by ring]
      calc (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k * i)) *
            (((1 / Real.sqrt 12 : ℝ) : ℂ) * phase12 (k * (-j)))
          = (((1 / Real.sqrt 12 : ℝ) : ℂ) * ((1 / Real.sqrt 12 : ℝ) : ℂ)) *
              (phase12 (k * i) * phase12 (k * (-j))) := by ring
        _ = (1 / 12 : ℂ) * phase12 ((i - j) * k) := by
            rw [h12c, ← phase12_add]; congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_phase12_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hnz : i - j ≠ 0 := sub_ne_zero.mpr hij
      simp [hij, hnz]

private lemma bloch12_eigenstates (t_hop : ℝ) (k : ZMod 12) :
    S_per12 *ᵥ bloch12 k = Complex.exp (-((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) • bloch12 k ∧
    S_per12ᴴ *ᵥ bloch12 k = Complex.exp (((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) • bloch12 k ∧
    H_free12 t_hop *ᵥ bloch12 k = (blochEnergy12 t_hop k : ℂ) • bloch12 k ∧
    P_free12 *ᵥ bloch12 k = ((Real.sin (2 * Real.pi * (k.val : ℝ) / 12) : ℝ) : ℂ) • bloch12 k := by
  obtain ⟨_, _, hm1, hm2⟩ := S_per12_unitary_and_actions
  have hS : S_per12 *ᵥ bloch12 k =
      Complex.exp (-((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) • bloch12 k := by
    ext i
    rw [hm1, Pi.smul_apply, smul_eq_mul]
    unfold bloch12
    have hm : k * (i - 1) = (-k) + k * i := by ring
    have hneg : phase12 (-k) = Complex.exp (-((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) := by
      rw [phase12_neg, phase12, Complex.star_def, ← Complex.exp_conj]
      congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hm, phase12_add, hneg]
    ring
  have hSd : S_per12ᴴ *ᵥ bloch12 k =
      Complex.exp (((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) • bloch12 k := by
    ext i
    rw [hm2, Pi.smul_apply, smul_eq_mul]
    unfold bloch12
    have hp : k * (i + 1) = k + k * i := by ring
    rw [hp, phase12_add, phase12]
    ring
  have hH : H_free12 t_hop *ᵥ bloch12 k = (blochEnergy12 t_hop k : ℂ) • bloch12 k := by
    unfold H_free12 blochEnergy12
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, hS, hSd, ← add_smul, smul_smul]
    congr 1
    have hcos : Complex.exp (-((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / 12) : ℝ) : ℂ) := by
      rw [show -((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi * (k.val : ℝ) / 12) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
    rw [hcos]
    push_cast; ring
  have hP : P_free12 *ᵥ bloch12 k = ((Real.sin (2 * Real.pi * (k.val : ℝ) / 12) : ℝ) : ℂ) • bloch12 k := by
    unfold P_free12
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, hS, hSd, ← sub_smul, smul_smul]
    congr 1
    have hsin : Complex.exp (-((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) =
        -2 * Complex.I * ((Real.sin (2 * Real.pi * (k.val : ℝ) / 12) : ℝ) : ℂ) := by
      rw [show -((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi * (k.val : ℝ) / 12) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
          Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
      · simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
    rw [hsin]
    calc (Complex.I / 2) * (-2 * Complex.I * (Real.sin (2 * Real.pi * (k.val : ℝ) / 12) : ℂ))
        = -(Complex.I * Complex.I) * (Real.sin (2 * Real.pi * (k.val : ℝ) / 12) : ℂ) := by ring
      _ = (Real.sin (2 * Real.pi * (k.val : ℝ) / 12) : ℂ) := by rw [Complex.I_mul_I]; ring
  exact ⟨hS, hSd, hH, hP⟩

private lemma U_free12_props (t_hop t : ℝ) :
    (U_free12 t_hop t)ᴴ * U_free12 t_hop t = 1 ∧
    U_free12 t_hop t * (U_free12 t_hop t)ᴴ = 1 ∧
    U_free12 t_hop 0 = 1 ∧
    U_free12 t_hop t * S_per12 = S_per12 * U_free12 t_hop t ∧
    U_free12 t_hop t * P_free12 = P_free12 * U_free12 t_hop t ∧
    U_free12 t_hop t * H_free12 t_hop = H_free12 t_hop * U_free12 t_hop t ∧
    (∀ k : ZMod 12, U_free12 t_hop t *ᵥ bloch12 k =
      Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) • bloch12 k) := by
  have h0 : U_free12 t_hop 0 = 1 := by
    ext i j
    simp only [U_free12, Matrix.of_apply, zero_mul, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_mul, bloch12_ortho_and_complete.2 i j, Matrix.one_apply]
  have hU_mul_vec : ∀ k : ZMod 12, U_free12 t_hop t *ᵥ bloch12 k =
      Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) • bloch12 k := by
    intro k
    ext i
    simp only [Matrix.mulVec, dotProduct, U_free12, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ k' : ZMod 12,
        (∑ j : ZMod 12, Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I) *
          bloch12 k' i * star (bloch12 k' j) * bloch12 k j) =
        Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I) *
          bloch12 k' i * cInner (bloch12 k') (bloch12 k) := by
      intro k'
      unfold cInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm, bloch12_ortho_and_complete.1]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hUl : (U_free12 t_hop t)ᴴ * U_free12 t_hop t = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_free12, Matrix.of_apply,
      Matrix.one_apply]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : (∑ k : ZMod 12, ∑ r : ZMod 12, ∑ k' : ZMod 12,
        star (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) * bloch12 k r * star (bloch12 k i)) *
        (Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I) * bloch12 k' r * star (bloch12 k' j))) =
        ∑ k : ZMod 12, ∑ k' : ZMod 12,
          (star (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I) *
            bloch12 k i * star (bloch12 k' j)) * cInner (bloch12 k) (bloch12 k') := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      unfold cInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [star_mul', star_star]
      ring
    rw [hsplit]
    have hdiag : ∀ k : ZMod 12,
        (∑ k' : ZMod 12,
          (star (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I) *
            bloch12 k i * star (bloch12 k' j)) * cInner (bloch12 k) (bloch12 k')) =
        bloch12 k i * star (bloch12 k j) := by
      intro k
      simp_rw [bloch12_ortho_and_complete.1]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        have hn : ‖Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I)‖ = 1 := by
          rw [show -((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I =
            ((-(t * blochEnergy12 t_hop k) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hst : star (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
          norm_num
        rw [mul_assoc _ _ (bloch12 k i), ← mul_assoc (star _) _ (bloch12 k i), hst, one_mul]
      · intro k' _ hk'; simp [Ne.symm hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hdiag]
    exact bloch12_ortho_and_complete.2 i j
  have hUr : U_free12 t_hop t * (U_free12 t_hop t)ᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_free12, Matrix.of_apply,
      Matrix.one_apply]
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : (∑ k : ZMod 12, ∑ r : ZMod 12, ∑ k' : ZMod 12,
        (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) * bloch12 k i * star (bloch12 k r)) *
        star (Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I) * bloch12 k' j * star (bloch12 k' r))) =
        ∑ k : ZMod 12, ∑ k' : ZMod 12,
          (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) *
            star (Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I)) *
            bloch12 k i * star (bloch12 k' j)) * cInner (bloch12 k) (bloch12 k') := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      unfold cInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [star_mul', star_star]
      ring
    rw [hsplit]
    have hdiag : ∀ k : ZMod 12,
        (∑ k' : ZMod 12,
          (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) *
            star (Complex.exp (-((t * blochEnergy12 t_hop k' : ℝ) : ℂ) * Complex.I)) *
            bloch12 k i * star (bloch12 k' j)) * cInner (bloch12 k) (bloch12 k')) =
        bloch12 k i * star (bloch12 k j) := by
      intro k
      simp_rw [bloch12_ortho_and_complete.1]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        have hn : ‖Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I)‖ = 1 := by
          rw [show -((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I =
            ((-(t * blochEnergy12 t_hop k) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hst : Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I) *
            star (Complex.exp (-((t * blochEnergy12 t_hop k : ℝ) : ℂ) * Complex.I)) = 1 := by
          rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
          norm_num
        rw [mul_assoc _ _ (bloch12 k i), ← mul_assoc (Complex.exp _) _ (bloch12 k i), hst, one_mul]
      · intro k' _ hk'; simp [Ne.symm hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hdiag]
    exact bloch12_ortho_and_complete.2 i j
  have hUS : U_free12 t_hop t * S_per12 = S_per12 * U_free12 t_hop t := by
    ext i j
    have hl_ij : (U_free12 t_hop t * S_per12) i j = U_free12 t_hop t i (j + 1) := by
      simp only [Matrix.mul_apply, S_per12, Matrix.of_apply]
      rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ (j + 1)) h
    have hr_ij : (S_per12 * U_free12 t_hop t) i j = U_free12 t_hop t (i - 1) j := by
      simp only [Matrix.mul_apply, S_per12, Matrix.of_apply]
      rw [Finset.sum_eq_single (i - 1)]
      · simp [sub_add_cancel]
      · intro r _ hr
        have hne : ¬ (r + 1 = i) := fun h => hr (eq_sub_of_add_eq h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ (i - 1)) h
    rw [hl_ij, hr_ij]
    unfold U_free12
    simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hshift : bloch12 k i * star (bloch12 k (j + 1)) = bloch12 k (i - 1) * star (bloch12 k j) := by
      unfold bloch12
      have h1 : k * (j + 1) = k + k * j := by ring
      have h2 : k * (i - 1) = (-k) + k * i := by ring
      rw [h1, h2, phase12_add, phase12_add, phase12_neg]
      simp only [star_mul']
      ring
    rw [mul_assoc, hshift, ← mul_assoc]
  have hUSd : U_free12 t_hop t * S_per12ᴴ = S_per12ᴴ * U_free12 t_hop t := by
    obtain ⟨hSl, hSr, _⟩ := S_per12_unitary_and_actions
    calc U_free12 t_hop t * S_per12ᴴ
        = S_per12ᴴ * S_per12 * U_free12 t_hop t * S_per12ᴴ := by rw [hSl, Matrix.one_mul]
      _ = S_per12ᴴ * (S_per12 * U_free12 t_hop t) * S_per12ᴴ := by simp only [Matrix.mul_assoc]
      _ = S_per12ᴴ * (U_free12 t_hop t * S_per12) * S_per12ᴴ := by rw [hUS]
      _ = S_per12ᴴ * U_free12 t_hop t * (S_per12 * S_per12ᴴ) := by simp only [Matrix.mul_assoc]
      _ = S_per12ᴴ * U_free12 t_hop t := by rw [hSr, Matrix.mul_one]
  have hUP : U_free12 t_hop t * P_free12 = P_free12 * U_free12 t_hop t := by
    unfold P_free12
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hUS, hUSd]
  have hUH : U_free12 t_hop t * H_free12 t_hop = H_free12 t_hop * U_free12 t_hop t := by
    unfold H_free12
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hUS, hUSd]
  exact ⟨hUl, hUr, h0, hUS, hUP, hUH, hU_mul_vec⟩

private lemma fcc_free_translation_and_bloch (e : Fin 12) (k : Grid12) :
    (∀ ψ : FCC12 → ℂ, cNormSq (T_fcc e ψ) = cNormSq ψ) ∧
    (∀ (e' : Fin 12) (ψ : FCC12 → ℂ), T_fcc e (T_fcc e' ψ) = T_fcc e' (T_fcc e ψ)) ∧
    (∀ ψ : FCC12 → ℂ, T_fcc e (covHop (U_flat 0) ψ) = covHop (U_flat 0) (T_fcc e ψ)) ∧
    (∀ x : FCC12, T_fcc e (blochFCC k) x =
      phase12 (k 0 * fccShifts12 e 0 + k 1 * fccShifts12 e 1 + k 2 * fccShifts12 e 2) * blochFCC k x) ∧
    (∀ x : FCC12, covHop (U_flat 0) (blochFCC k) x =
      ((∑ e' : Fin 12, Real.cos (2 * Real.pi *
        (((k 0).val : ℝ) * (fccShiftsZ e' 0 : ℝ) + ((k 1).val : ℝ) * (fccShiftsZ e' 1 : ℝ) +
          ((k 2).val : ℝ) * (fccShiftsZ e' 2 : ℝ)) / 12) : ℝ) : ℂ) * blochFCC k x) := by
  have hU0 : ∀ x e', U_flat 0 x e' = (1 : ℂ) := fun _ _ => by simp [U_flat]
  have hnorm : ∀ ψ : FCC12 → ℂ, cNormSq (T_fcc e ψ) = cNormSq ψ := fun ψ =>
    fcc_sum_addRight5 (fccShiftVec e) (fun y => ‖ψ y‖ ^ 2)
  have hcommT : ∀ (e' : Fin 12) (ψ : FCC12 → ℂ), T_fcc e (T_fcc e' ψ) = T_fcc e' (T_fcc e ψ) := by
    intro e' ψ; funext x; unfold T_fcc; rw [add_assoc, add_comm (fccShiftVec e), ← add_assoc]
  have hcommH : ∀ ψ : FCC12 → ℂ, T_fcc e (covHop (U_flat 0) ψ) = covHop (U_flat 0) (T_fcc e ψ) := by
    intro ψ; funext x; unfold T_fcc covHop
    simp_rw [hU0]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [add_assoc, add_comm (fccShiftVec e), ← add_assoc]
  have hTeig : ∀ x : FCC12, T_fcc e (blochFCC k) x =
      phase12 (k 0 * fccShifts12 e 0 + k 1 * fccShifts12 e 1 + k 2 * fccShifts12 e 2) * blochFCC k x := by
    intro x; unfold T_fcc blochFCC
    have hadd : k 0 * (x + fccShiftVec e).1 0 + k 1 * (x + fccShiftVec e).1 1 +
          k 2 * (x + fccShiftVec e).1 2 =
        (k 0 * fccShifts12 e 0 + k 1 * fccShifts12 e 1 + k 2 * fccShifts12 e 2) +
          (k 0 * x.1 0 + k 1 * x.1 1 + k 2 * x.1 2) := by
      simp only [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec]
      ring
    rw [hadd, phase12_add]
  have hdisp : ∀ x : FCC12, covHop (U_flat 0) (blochFCC k) x =
      ((∑ e' : Fin 12, Real.cos (2 * Real.pi *
        (((k 0).val : ℝ) * (fccShiftsZ e' 0 : ℝ) + ((k 1).val : ℝ) * (fccShiftsZ e' 1 : ℝ) +
          ((k 2).val : ℝ) * (fccShiftsZ e' 2 : ℝ)) / 12) : ℝ) : ℂ) * blochFCC k x := by
    intro x
    unfold covHop
    have hstep : ∀ e' : Fin 12, U_flat 0 x e' * blochFCC k (x + fccShiftVec e') =
        phase12 (k 0 * fccShifts12 e' 0 + k 1 * fccShifts12 e' 1 + k 2 * fccShifts12 e' 2) * blochFCC k x := by
      intro e'
      rw [hU0, one_mul]
      unfold blochFCC
      have hadd : k 0 * (x + fccShiftVec e').1 0 + k 1 * (x + fccShiftVec e').1 1 +
            k 2 * (x + fccShiftVec e').1 2 =
          (k 0 * fccShifts12 e' 0 + k 1 * fccShifts12 e' 1 + k 2 * fccShifts12 e' 2) +
            (k 0 * x.1 0 + k 1 * x.1 1 + k 2 * x.1 2) := by
        simp only [AddSubgroup.coe_add, Pi.add_apply, fccShiftVec]
        ring
      rw [hadd, phase12_add]
    simp_rw [hstep, ← Finset.sum_mul]
    congr 1
    let dotZ : Fin 12 → ℤ := fun e' =>
      (k 0).val * fccShiftsZ e' 0 + (k 1).val * fccShiftsZ e' 1 + (k 2).val * fccShiftsZ e' 2
    have hcast : ∀ e' : Fin 12,
        k 0 * fccShifts12 e' 0 + k 1 * fccShifts12 e' 1 + k 2 * fccShifts12 e' 2 = (dotZ e' : ZMod 12) := by
      intro e'
      have hs0 : ∀ i : Fin 3, (fccShiftsZ e' i : ZMod 12) = fccShifts12 e' i := by
        intro i; fin_cases e' <;> fin_cases i <;> decide
      dsimp only [dotZ]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hs0 0, hs0 1, hs0 2]
    have hopp_z : ∀ e' : Fin 12, dotZ (fccOpp12 e') = -dotZ e' := by
      intro e'
      have hsz : ∀ i : Fin 3, fccShiftsZ (fccOpp12 e') i = -fccShiftsZ e' i := by
        intro i; fin_cases e' <;> fin_cases i <;> decide
      dsimp only [dotZ]
      rw [hsz 0, hsz 1, hsz 2]
      ring
    have hsum_re : ∑ e' : Fin 12, phase12 (dotZ e' : ZMod 12) =
        ((∑ e' : Fin 12, (phase12 (dotZ e' : ZMod 12)).re : ℝ) : ℂ) := by
      let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol5, fccOpp12_invol5⟩
      have hswap : ∑ e' : Fin 12, phase12 (dotZ e' : ZMod 12) =
          ∑ e' : Fin 12, star (phase12 (dotZ e' : ZMod 12)) := by
        rw [← Equiv.sum_comp eOpp (fun e' => phase12 (dotZ e' : ZMod 12))]
        refine Finset.sum_congr rfl fun e' _ => ?_
        simp only [eOpp, Equiv.coe_fn_mk, hopp_z e', Int.cast_neg, phase12_neg]
      have h2 : (2 : ℂ) * ∑ e' : Fin 12, phase12 (dotZ e' : ZMod 12) =
          ∑ e' : Fin 12, (phase12 (dotZ e' : ZMod 12) + star (phase12 (dotZ e' : ZMod 12))) := by
        rw [Finset.sum_add_distrib, ← hswap, two_mul]
      have hpair : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
        apply Complex.ext <;> simp [Complex.star_def]; ring
      simp_rw [hpair] at h2
      rw [← Complex.ofReal_sum, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat] at h2
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    have hcos_eq : ∀ e' : Fin 12,
        (phase12 (dotZ e' : ZMod 12)).re = Real.cos (2 * Real.pi *
          (((k 0).val : ℝ) * (fccShiftsZ e' 0 : ℝ) + ((k 1).val : ℝ) * (fccShiftsZ e' 1 : ℝ) +
            ((k 2).val : ℝ) * (fccShiftsZ e' 2 : ℝ)) / 12) := by
      intro e'
      rw [phase12_int_cast, Complex.exp_ofReal_mul_I_re]
      dsimp only [dotZ]
      congr 1
      push_cast
      ring
    simp_rw [hcast]
    rw [hsum_re]
    simp_rw [hcos_eq]
  exact ⟨hnorm, hcommT, hcommH, hTeig, hdisp⟩

/-- **Headline Theorem 2 (`CleanCrystal_GalileoInertia_FreeLatticeMomentum_OnZ12_And_FCC12`, `CRY-173` / `STA-074`, `shape, not a result`):**
1. **Periodic `12`-Site Chain (`ZMod 12`, matching `FCC12`'s `x`-period):**
   - `S_per12` is exact unitary (`Sᴴ S = 1 = S Sᴴ`), `H_free12 t_hop` and `P_free12` are Hermitian,
     and `[H_free12 t_hop, P_free12] = 0` and `[H_free12 t_hop, S_per12] = 0`.
   - The `12` normalized Bloch plane waves `bloch12 k` form an orthonormal eigenbasis simultaneously
     diagonalizing `S_per12` (`exp(-i 2π k / 12)`), `H_free12 t_hop` (`-2 t_hop cos(2π k / 12)`), and
     `P_free12` (`sin(2π k / 12)`).
   - Unitary free evolution `U_free12 t_hop t` commutes with `P_free12` and `H_free12 t_hop`,
     preserving `expVal P_free12 (U_free12 t_hop t *ᵥ ψ) = expVal P_free12 ψ` identically for ALL
     states `ψ` and ALL times `t : ℝ` (Galileo's law of inertia).
2. **Open `Fin (N + 2)` Chain Link to Part 4:**
   - For ANY constant potential `V = fun _ => V0`, `F_chain N (fun _ => V0) = 0`, so
     `i[H_chain N t_hop (const V0), P_chain N] = boundaryForce N t_hop` vanishes identically on ALL
     interior states (zero interior acceleration).
3. **`FCC12` (`864`-Site) `3D` Free Translation Symmetry:**
   - Every elementary lattice shift `T_fcc e` (`e : Fin 12`) preserves `cNormSq`, commutes with all
     shifts `T_fcc e'`, and commutes identically with free `FCC12` hopping `covHop (U_flat 0)`.
   - `3D` Bloch plane waves `blochFCC k` are simultaneous eigenstates of all `12` shifts `T_fcc e`
     and `covHop (U_flat 0)` with exact real dispersion `∑ e, cos(2π (k · s_e) / 12)`. -/
theorem CleanCrystal_GalileoInertia_FreeLatticeMomentum_OnZ12_And_FCC12 :
    ((S_per12ᴴ * S_per12 = 1 ∧ S_per12 * S_per12ᴴ = 1 ∧ P_free12ᴴ = P_free12) ∧
      (∀ t_hop : ℝ,
        (H_free12 t_hop)ᴴ = H_free12 t_hop ∧
        H_free12 t_hop * P_free12 - P_free12 * H_free12 t_hop = 0 ∧
        H_free12 t_hop * S_per12 - S_per12 * H_free12 t_hop = 0) ∧
      (∀ k k' : ZMod 12, cInner (bloch12 k) (bloch12 k') = if k = k' then 1 else 0) ∧
      (∀ (t_hop : ℝ) (k : ZMod 12),
        S_per12 *ᵥ bloch12 k = Complex.exp (-((2 * Real.pi * (k.val : ℝ) / 12 : ℝ) : ℂ) * Complex.I) • bloch12 k ∧
        H_free12 t_hop *ᵥ bloch12 k = (blochEnergy12 t_hop k : ℂ) • bloch12 k ∧
        P_free12 *ᵥ bloch12 k = ((Real.sin (2 * Real.pi * (k.val : ℝ) / 12) : ℝ) : ℂ) • bloch12 k) ∧
      (∀ (t_hop t : ℝ) (ψ : ZMod 12 → ℂ),
        (U_free12 t_hop t)ᴴ * U_free12 t_hop t = 1 ∧
        U_free12 t_hop t * (U_free12 t_hop t)ᴴ = 1 ∧
        U_free12 t_hop 0 = 1 ∧
        expVal P_free12 (U_free12 t_hop t *ᵥ ψ) = expVal P_free12 ψ ∧
        expVal (H_free12 t_hop) (U_free12 t_hop t *ᵥ ψ) = expVal (H_free12 t_hop) ψ)) ∧
    (∀ (N : ℕ) (t_hop V0 : ℝ),
      F_chain N (fun _ => V0) = 0 ∧
      Complex.I • (H_chain N t_hop (fun _ => V0) * P_chain N -
        P_chain N * H_chain N t_hop (fun _ => V0)) = boundaryForce N t_hop ∧
      ∀ ψ : Fin (N + 2) → ℂ, ψ 0 = 0 → ψ (Fin.last (N + 1)) = 0 →
        expVal (Complex.I • (H_chain N t_hop (fun _ => V0) * P_chain N -
          P_chain N * H_chain N t_hop (fun _ => V0))) ψ = 0) ∧
    (∀ (e : Fin 12) (k : Grid12),
      (∀ ψ : FCC12 → ℂ, cNormSq (T_fcc e ψ) = cNormSq ψ) ∧
      (∀ (e' : Fin 12) (ψ : FCC12 → ℂ), T_fcc e (T_fcc e' ψ) = T_fcc e' (T_fcc e ψ)) ∧
      (∀ ψ : FCC12 → ℂ, T_fcc e (covHop (U_flat 0) ψ) = covHop (U_flat 0) (T_fcc e ψ)) ∧
      (∀ x : FCC12, T_fcc e (blochFCC k) x =
        phase12 (k 0 * fccShifts12 e 0 + k 1 * fccShifts12 e 1 + k 2 * fccShifts12 e 2) * blochFCC k x) ∧
      (∀ x : FCC12, covHop (U_flat 0) (blochFCC k) x =
        ((∑ e' : Fin 12, Real.cos (2 * Real.pi *
          (((k 0).val : ℝ) * (fccShiftsZ e' 0 : ℝ) + ((k 1).val : ℝ) * (fccShiftsZ e' 1 : ℝ) +
            ((k 2).val : ℝ) * (fccShiftsZ e' 2 : ℝ)) / 12) : ℝ) : ℂ) * blochFCC k x)) := by
  obtain ⟨hSl, hSr, _⟩ := S_per12_unitary_and_actions
  have hPh : P_free12ᴴ = P_free12 := by
    unfold P_free12
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hs : star (Complex.I / 2 : ℂ) = -(Complex.I / 2 : ℂ) := by
      rw [Complex.star_def, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [hs, neg_smul, ← smul_neg, neg_sub]
  have hHh : ∀ t_hop : ℝ, (H_free12 t_hop)ᴴ = H_free12 t_hop := fun t_hop => by
    unfold H_free12
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm (S_per12ᴴ)]
    have hs : star (-(t_hop : ℂ)) = -(t_hop : ℂ) := by
      rw [star_neg, Complex.star_def, Complex.conj_ofReal]
    rw [hs]
  have hSSd : S_per12 * S_per12ᴴ = S_per12ᴴ * S_per12 := hSr.trans hSl.symm
  have hHP : ∀ t_hop : ℝ, H_free12 t_hop * P_free12 - P_free12 * H_free12 t_hop = 0 := fun t_hop => by
    unfold H_free12 P_free12
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (Complex.I / 2) (-(t_hop : ℂ)), ← smul_sub]
    have hzero : (S_per12 + S_per12ᴴ) * (S_per12 - S_per12ᴴ) -
        (S_per12 - S_per12ᴴ) * (S_per12 + S_per12ᴴ) = 0 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      ext i j
      have hcomm := congrFun (congrFun hSSd i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hcomm ⊢
      linear_combination -2 * hcomm
    rw [hzero, smul_zero]
  have hHS : ∀ t_hop : ℝ, H_free12 t_hop * S_per12 - S_per12 * H_free12 t_hop = 0 := fun t_hop => by
    unfold H_free12
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.add_mul, Matrix.mul_add]
    have hzero : (S_per12 * S_per12 + S_per12ᴴ * S_per12) -
        (S_per12 * S_per12 + S_per12 * S_per12ᴴ) = 0 := by
      rw [hSSd, sub_self]
    rw [hzero, smul_zero]
  refine ⟨⟨⟨hSl, hSr, hPh⟩, fun t_hop => ⟨hHh t_hop, hHP t_hop, hHS t_hop⟩,
      bloch12_ortho_and_complete.1, fun t_hop k => ?_, fun t_hop t ψ => ?_⟩,
    fun N t_hop V0 => ?_, fcc_free_translation_and_bloch⟩
  · obtain ⟨hS, _, hH, hP⟩ := bloch12_eigenstates t_hop k
    exact ⟨hS, hH, hP⟩
  · obtain ⟨hUl, hUr, hU0, _, hUP, hUH, _⟩ := U_free12_props t_hop t
    refine ⟨hUl, hUr, hU0, ?_, ?_⟩
    · unfold expVal
      rw [cInner_adjoint5, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hUP,
        ← Matrix.mul_assoc, hUl, Matrix.one_mul]
    · unfold expVal
      rw [cInner_adjoint5, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hUH,
        ← Matrix.mul_assoc, hUl, Matrix.one_mul]
  · have hF0 : F_chain N (fun _ => V0) = 0 := by
      ext i j
      unfold F_chain
      simp only [Matrix.of_apply, Matrix.zero_apply, sub_self, mul_zero, Complex.ofReal_zero]
      split_ifs <;> rfl
    have hEhr := CleanCrystal_SpatialLattice_Ehrenfest_ForceAndVelocity_OnZ12.1 N t_hop (fun _ => V0)
    have hcomm : Complex.I • (H_chain N t_hop (fun _ => V0) * P_chain N -
        P_chain N * H_chain N t_hop (fun _ => V0)) = boundaryForce N t_hop := by
      rw [hEhr.2.2.2.2.1, hF0, zero_add]
    refine ⟨hF0, hcomm, fun ψ h0 hN => ?_⟩
    have hv := (hEhr.2.2.2.2.2.2 ψ h0 hN).2
    rw [hv, hF0]
    simp [expVal, cInner]


/-! ## §3 Quantum Tunnelling: Discrete Barrier Transfer Matrix, Hyperbolic Decay, and `Fin 12` Eigenstates (`CRY-164` / `QUA-106`) -/

/-- `2 x 2` discrete Schrödinger transfer matrix `M_step z = !![z, -1; 1, 0]` for `ψ_{j+1} + ψ_{j-1} = z ψ_j`. -/
def M_step (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z, -1; 1, 0]

/-- Exact hyperbolic closed form for `M_step (2 * cosh κ) ^ (L + 1)` in the classically forbidden regime. -/
noncomputable def M_hyper (κ : ℝ) (L : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sinh κ) •
    !![Real.sinh (((L + 2 : ℕ) : ℝ) * κ), -Real.sinh (((L + 1 : ℕ) : ℝ) * κ);
       Real.sinh (((L + 1 : ℕ) : ℝ) * κ), -Real.sinh ((L : ℝ) * κ)]

/-- Exact discrete tight-binding barrier transmission probability `T(L, κ, k)`. -/
noncomputable def tunnellingT (L : ℕ) (κ k : ℝ) : ℝ :=
  1 / (1 + ((Real.cosh κ - Real.cos k) / (Real.sinh κ * Real.sin k)) ^ 2 *
    (Real.sinh ((L : ℝ) * κ)) ^ 2)

/-- General `SL(2, ℝ)` scattering transmission amplitude `t_tilde` for an incident plane wave `e^{i k j}`. -/
noncomputable def tunnellingAmp (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) : ℂ :=
  (2 * Complex.I * (Real.sin k : ℂ)) /
    ((M 1 1 : ℂ) * Complex.exp ((k : ℂ) * Complex.I) - (M 0 1 : ℂ) + (M 1 0 : ℂ) -
      (M 0 0 : ℂ) * Complex.exp (-((k : ℂ) * Complex.I)))

/-- General `SL(2, ℝ)` scattering reflection amplitude `r_amp` for an incident plane wave `e^{i k j}`. -/
noncomputable def reflectAmp (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) : ℂ :=
  tunnellingAmp M k * (-(M 1 0 : ℂ) * Complex.exp ((k : ℂ) * Complex.I) + (M 0 0 : ℂ)) - 1

/-- Barrier potential on `Fin 12` of height `5 / 2` across sites `5 ≤ j < 5 + L`. -/
noncomputable def V_barr12 (L : ℕ) : Fin 12 → ℝ :=
  fun j => if 5 ≤ j.val ∧ j.val < 5 + L then (5 / 2 : ℝ) else 0

/-- Exact `Fin 12` integer-scaled lattice eigenstate witness (`41 * ψ`, `L = 1`, `E = 0`, `T = 16 / 41`). -/
def psiTun1Raw12 : Fin 12 → ℂ :=
  ![66 + 20 * Complex.I, 20 + 16 * Complex.I, -(66 + 20 * Complex.I), -(20 + 16 * Complex.I),
    66 + 20 * Complex.I, 20 + 16 * Complex.I, -16 + 20 * Complex.I, -(20 + 16 * Complex.I),
    16 - 20 * Complex.I, 20 + 16 * Complex.I, -16 + 20 * Complex.I, -(20 + 16 * Complex.I)]

/-- Normalized-incident `L = 1` tunnelling eigenstate on `Fin 12` (`T = ‖ψ 10‖^2 = 16 / 41`). -/
noncomputable def psiTun1_12 : Fin 12 → ℂ :=
  ((1 / 41 : ℝ) : ℂ) • psiTun1Raw12

/-- Exact `Fin 12` integer-scaled lattice eigenstate witness (`689 * ψ`, `L = 2`, `E = 0`, `T = 64 / 689`). -/
def psiTun2Raw12 : Fin 12 → ℂ :=
  ![1114 + 500 * Complex.I, 500 + 264 * Complex.I, -(1114 + 500 * Complex.I), -(500 + 264 * Complex.I),
    1114 + 500 * Complex.I, 500 + 264 * Complex.I, 136 + 160 * Complex.I, -160 + 136 * Complex.I,
    -(136 + 160 * Complex.I), 160 - 136 * Complex.I, 136 + 160 * Complex.I, -160 + 136 * Complex.I]

/-- Normalized-incident `L = 2` tunnelling eigenstate on `Fin 12` (`T = ‖ψ 10‖^2 = 64 / 689`). -/
noncomputable def psiTun2_12 : Fin 12 → ℂ :=
  ((1 / 689 : ℝ) : ℂ) • psiTun2Raw12

private lemma sinh_chebyshev_recurrence (κ : ℝ) (n : ℕ) :
    Real.sinh (((n + 2 : ℕ) : ℝ) * κ) =
      2 * Real.cosh κ * Real.sinh (((n + 1 : ℕ) : ℝ) * κ) - Real.sinh ((n : ℝ) * κ) := by
  have h1 : (((n + 2 : ℕ) : ℝ) * κ) = (((n + 1 : ℕ) : ℝ) * κ) + κ := by push_cast; ring
  have h2 : ((n : ℝ) * κ) = (((n + 1 : ℕ) : ℝ) * κ) - κ := by push_cast; ring
  rw [h1, h2, Real.sinh_add, Real.sinh_sub]
  ring

private lemma M_step_pow_hyper (κ : ℝ) (hκ : κ ≠ 0) (L : ℕ) :
    M_step (2 * Real.cosh κ) ^ (L + 1) = M_hyper κ L := by
  have hsh : Real.sinh κ ≠ 0 := fun h => hκ (by
    rcases lt_trichotomy κ 0 with hlt | rfl | hgt
    · exact absurd h ((Real.sinh_neg_iff.mpr hlt).ne)
    · rfl
    · exact absurd h ((Real.sinh_pos_iff.mpr hgt).ne'))
  induction L with
  | zero =>
      ext i j
      unfold M_step M_hyper
      have h2 : (((0 + 2 : ℕ) : ℝ) * κ) = 2 * κ := by norm_num
      have h1 : (((0 + 1 : ℕ) : ℝ) * κ) = κ := by norm_num
      rw [pow_one, h2, h1, Real.sinh_two_mul]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, smul_eq_mul] <;> field_simp [hsh] <;> ring
  | succ L ih =>
      rw [pow_succ', ih]
      ext i j
      unfold M_step M_hyper
      simp only [Matrix.mul_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply]
      have hr1 := sinh_chebyshev_recurrence κ (L + 1)
      have hr0 := sinh_chebyshev_recurrence κ L
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          one_mul, zero_mul, neg_mul, mul_neg, add_zero, zero_add] <;> field_simp [hsh]
      · simp_rw [mul_comm κ]; linarith [hr1]
      · simp_rw [mul_comm κ]; linarith [hr0]
      · ring

private lemma sl2_scattering_laws (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : Matrix.det M = 1)
    (k : ℝ) (hsin : Real.sin k ≠ 0) :
    let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
    let D : ℂ := (d : ℂ) * Complex.exp ((k : ℂ) * Complex.I) - (b : ℂ) + (c : ℂ) -
      (a : ℂ) * Complex.exp (-((k : ℂ) * Complex.I))
    D ≠ 0 ∧
    ‖tunnellingAmp M k‖ ^ 2 + ‖reflectAmp M k‖ ^ 2 = 1 ∧
    (∀ i : Fin 2,
      (M.map (Complex.ofReal : ℝ → ℂ) *ᵥ
        ![Complex.exp ((k : ℂ) * Complex.I) + reflectAmp M k * Complex.exp (-((k : ℂ) * Complex.I)),
          1 + reflectAmp M k]) i =
      (tunnellingAmp M k • ![Complex.exp ((k : ℂ) * Complex.I), (1 : ℂ)]) i) := by
  intro a b c d D
  have hdet' : a * d - b * c = 1 := by
    simpa [a, b, c, d, Matrix.det_fin_two] using hdet
  set eik : ℂ := Complex.exp ((k : ℂ) * Complex.I)
  set emik : ℂ := Complex.exp (-((k : ℂ) * Complex.I))
  set Nr : ℂ := (2 * Complex.I * (Real.sin k : ℂ)) * (-(c : ℂ) * eik + (a : ℂ)) - D
  have h2isin : eik - emik = 2 * Complex.I * (Real.sin k : ℂ) := by
    have hneg : -((k : ℂ) * Complex.I) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    apply Complex.ext
    · dsimp only [eik, emik]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, hneg, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg]
      ring
    · dsimp only [eik, emik]
      simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, hneg,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Real.sin_neg]
      ring
  have he_mul : eik * emik = 1 := by
    dsimp only [eik, emik]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hDre : D.re = (c - b) + (d - a) * Real.cos k := by
    have hneg : -((k : ℂ) * Complex.I) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [D, eik, emik]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hneg, Real.cos_neg, Real.sin_neg,
      zero_mul, sub_zero]
    ring
  have hDim : D.im = (d + a) * Real.sin k := by
    have hneg : -((k : ℂ) * Complex.I) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [D, eik, emik]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hneg, Real.cos_neg, Real.sin_neg,
      zero_mul, add_zero]
    ring
  have hNalt : Nr = -eik * ((c : ℂ) * eik - (b : ℂ) * emik + (d : ℂ) - (a : ℂ)) := by
    dsimp only [Nr, D]
    rw [← h2isin]
    calc (eik - emik) * (-(c : ℂ) * eik + (a : ℂ)) -
          ((d : ℂ) * eik - (b : ℂ) + (c : ℂ) - (a : ℂ) * emik)
        = -(c : ℂ) * eik * eik + (b : ℂ) + (c : ℂ) * (eik * emik - 1) - (d : ℂ) * eik + (a : ℂ) * eik := by ring
      _ = -(c : ℂ) * eik * eik + (b : ℂ) * (eik * emik) - (d : ℂ) * eik + (a : ℂ) * eik := by
          rw [he_mul]; ring
      _ = -eik * ((c : ℂ) * eik - (b : ℂ) * emik + (d : ℂ) - (a : ℂ)) := by ring
  let W : ℂ := (c : ℂ) * eik - (b : ℂ) * emik + (d : ℂ) - (a : ℂ)
  have hWre : W.re = (d - a) + (c - b) * Real.cos k := by
    have hneg : -((k : ℂ) * Complex.I) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [W, eik, emik]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hneg, Real.cos_neg, Real.sin_neg,
      zero_mul, sub_zero]
    ring
  have hWim : W.im = (c + b) * Real.sin k := by
    have hneg : -((k : ℂ) * Complex.I) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [W, eik, emik]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hneg, Real.cos_neg, Real.sin_neg,
      zero_mul, add_zero]
    ring
  have hnorm_Nr : Complex.normSq Nr = Complex.normSq W := by
    rw [hNalt, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  have hWronskian : Complex.normSq D - Complex.normSq Nr = 4 * Real.sin k ^ 2 := by
    rw [hnorm_Nr, Complex.normSq_apply, Complex.normSq_apply, hDre, hDim, hWre, hWim]
    have hcs := Real.cos_sq_add_sin_sq k
    calc ((c - b) + (d - a) * Real.cos k) * ((c - b) + (d - a) * Real.cos k) +
          ((d + a) * Real.sin k) * ((d + a) * Real.sin k) -
          (((d - a) + (c - b) * Real.cos k) * ((d - a) + (c - b) * Real.cos k) +
            ((c + b) * Real.sin k) * ((c + b) * Real.sin k))
        = (c - b) ^ 2 * (1 - Real.cos k ^ 2) - (d - a) ^ 2 * (1 - Real.cos k ^ 2) +
            (d + a) ^ 2 * Real.sin k ^ 2 - (c + b) ^ 2 * Real.sin k ^ 2 := by ring
      _ = Real.sin k ^ 2 * (((c - b) ^ 2 - (c + b) ^ 2) + ((d + a) ^ 2 - (d - a) ^ 2)) := by
          rw [show 1 - Real.cos k ^ 2 = Real.sin k ^ 2 by linarith [hcs]]; ring
      _ = Real.sin k ^ 2 * (4 * (a * d - b * c)) := by ring
      _ = 4 * Real.sin k ^ 2 := by rw [hdet']; ring
  have hDpos : 0 < Complex.normSq D := by
    have hsin2 : 0 < 4 * Real.sin k ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hsin)
    have hnn : 0 ≤ Complex.normSq Nr := Complex.normSq_nonneg Nr
    linarith
  have hDnz : D ≠ 0 := fun hz => by rw [hz, Complex.normSq_zero] at hDpos; exact lt_irrefl 0 hDpos
  have hr_eq : reflectAmp M k = Nr / D := by
    unfold reflectAmp tunnellingAmp
    change ((2 * Complex.I * (Real.sin k : ℂ)) / D) * (-(c : ℂ) * eik + (a : ℂ)) - 1 = Nr / D
    dsimp only [Nr]
    field_simp [hDnz]
  have hrt : ‖tunnellingAmp M k‖ ^ 2 + ‖reflectAmp M k‖ ^ 2 = 1 := by
    have ht_eq : ‖tunnellingAmp M k‖ ^ 2 = 4 * Real.sin k ^ 2 / Complex.normSq D := by
      unfold tunnellingAmp
      change ‖(2 * Complex.I * (Real.sin k : ℂ)) / D‖ ^ 2 = _
      rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
        Complex.mul_im]
      ring
    have hr_sq : ‖reflectAmp M k‖ ^ 2 = Complex.normSq Nr / Complex.normSq D := by
      rw [hr_eq, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [ht_eq, hr_sq]
    field_simp [hDpos.ne']
    linarith [hWronskian]
  have hsys : ∀ i : Fin 2,
      (M.map (Complex.ofReal : ℝ → ℂ) *ᵥ
        ![eik + reflectAmp M k * emik, 1 + reflectAmp M k]) i =
      (tunnellingAmp M k • ![eik, (1 : ℂ)]) i := by
    intro i
    have hDN1 : D + Nr = (2 * Complex.I * (Real.sin k : ℂ)) * (-(c : ℂ) * eik + (a : ℂ)) := by
      dsimp only [Nr]; ring
    have hDN0 : D * eik + Nr * emik = (2 * Complex.I * (Real.sin k : ℂ)) * ((d : ℂ) * eik - (b : ℂ)) := by
      calc D * eik + Nr * emik
          = D * (eik - emik) + (2 * Complex.I * (Real.sin k : ℂ)) * (-(c : ℂ) * eik + (a : ℂ)) * emik := by
            dsimp only [Nr]; ring
        _ = (2 * Complex.I * (Real.sin k : ℂ)) * (D - (c : ℂ) * (eik * emik) + (a : ℂ) * emik) := by
            rw [h2isin]; ring
        _ = (2 * Complex.I * (Real.sin k : ℂ)) * ((d : ℂ) * eik - (b : ℂ)) := by
            rw [he_mul]; dsimp only [D]; ring
    have ht_def : tunnellingAmp M k = (2 * Complex.I * (Real.sin k : ℂ)) / D := rfl
    fin_cases i
    · simp only [Fin.mk_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul]
      rw [hr_eq, ht_def]
      field_simp [hDnz]
      have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet'
      linear_combination (a : ℂ) * hDN0 + (b : ℂ) * hDN1 + (2 * Complex.I * (Real.sin k : ℂ) * eik) * hdetC
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [hr_eq, ht_def]
      field_simp [hDnz]
      have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet'
      calc (c : ℂ) * (eik * D + Nr * emik) + (d : ℂ) * (D + Nr)
          = (c : ℂ) * (D * eik + Nr * emik) + (d : ℂ) * (D + Nr) := by ring
        _ = (2 * Complex.I * (Real.sin k : ℂ)) * ((a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ)) := by
            rw [hDN0, hDN1]; ring
        _ = 2 * Complex.I * (Real.sin k : ℂ) := by rw [hdetC]; ring
  exact ⟨hDnz, hrt, hsys⟩

private lemma hyper_transmission_closed_form (L : ℕ) (κ k : ℝ) (hκ : 0 < κ) (hsin : Real.sin k ≠ 0) :
    ‖tunnellingAmp (M_step (2 * Real.cosh κ) ^ (L + 1)) k‖ ^ 2 = tunnellingT (L + 1) κ k := by
  have hsh : Real.sinh κ ≠ 0 := (Real.sinh_pos_iff.mpr hκ).ne'
  rw [M_step_pow_hyper κ hκ.ne' L]
  set M := M_hyper κ L
  have hM00 : M 0 0 = Real.sinh (((L + 2 : ℕ) : ℝ) * κ) / Real.sinh κ := by
    simp [M, M_hyper, one_div]; ring
  have hM01 : M 0 1 = -Real.sinh (((L + 1 : ℕ) : ℝ) * κ) / Real.sinh κ := by
    simp [M, M_hyper, one_div]; ring
  have hM10 : M 1 0 = Real.sinh (((L + 1 : ℕ) : ℝ) * κ) / Real.sinh κ := by
    simp [M, M_hyper, one_div]; ring
  have hM11 : M 1 1 = -Real.sinh ((L : ℝ) * κ) / Real.sinh κ := by
    simp [M, M_hyper, one_div]; ring
  have hdiff_s : Real.sinh (((L + 2 : ℕ) : ℝ) * κ) + Real.sinh ((L : ℝ) * κ) =
      2 * Real.cosh κ * Real.sinh (((L + 1 : ℕ) : ℝ) * κ) := by
    linarith [sinh_chebyshev_recurrence κ L]
  have hsub_s : Real.sinh (((L + 2 : ℕ) : ℝ) * κ) - Real.sinh ((L : ℝ) * κ) =
      2 * Real.cosh (((L + 1 : ℕ) : ℝ) * κ) * Real.sinh κ := by
    have h1 : (((L + 2 : ℕ) : ℝ) * κ) = (((L + 1 : ℕ) : ℝ) * κ) + κ := by push_cast; ring
    have h2 : ((L : ℝ) * κ) = (((L + 1 : ℕ) : ℝ) * κ) - κ := by push_cast; ring
    rw [h1, h2, Real.sinh_add, Real.sinh_sub]
    ring
  set D : ℂ := (M 1 1 : ℂ) * Complex.exp ((k : ℂ) * Complex.I) - (M 0 1 : ℂ) + (M 1 0 : ℂ) -
    (M 0 0 : ℂ) * Complex.exp (-((k : ℂ) * Complex.I))
  have hDre : D.re = 2 * Real.sinh (((L + 1 : ℕ) : ℝ) * κ) * (1 - Real.cosh κ * Real.cos k) / Real.sinh κ := by
    have hneg : -((k : ℂ) * Complex.I) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [D]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hneg, Real.cos_neg, Real.sin_neg,
      zero_mul, sub_zero]
    rw [hM00, hM01, hM10, hM11]
    field_simp [hsh]
    simp_rw [mul_comm κ]
    linear_combination -Real.cos k * hdiff_s
  have hDim : D.im = 2 * Real.cosh (((L + 1 : ℕ) : ℝ) * κ) * Real.sin k := by
    have hneg : -((k : ℂ) * Complex.I) = ((-k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [D]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hneg, Real.cos_neg, Real.sin_neg,
      zero_mul, add_zero]
    rw [hM00, hM11]
    field_simp [hsh]
    simp_rw [mul_comm κ]
    linear_combination Real.sin k * hsub_s
  have hnormD : Complex.normSq D = 4 * Real.sin k ^ 2 +
      4 * Real.sinh (((L + 1 : ℕ) : ℝ) * κ) ^ 2 * (Real.cosh κ - Real.cos k) ^ 2 / Real.sinh κ ^ 2 := by
    rw [Complex.normSq_apply, hDre, hDim]
    have hch1 : Real.cosh (((L + 1 : ℕ) : ℝ) * κ) ^ 2 = 1 + Real.sinh (((L + 1 : ℕ) : ℝ) * κ) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (((L + 1 : ℕ) : ℝ) * κ)]
    have hshk : Real.sinh κ ^ 2 = Real.cosh κ ^ 2 - 1 := Real.sinh_sq κ
    have hcs := Real.cos_sq_add_sin_sq k
    field_simp [hsh]
    rw [hch1, hshk, show Real.sin k ^ 2 = 1 - Real.cos k ^ 2 by linarith [hcs]]
    ring
  have hnum : ‖2 * Complex.I * (Real.sin k : ℂ)‖ ^ 2 = 4 * Real.sin k ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hDpos : 0 < Complex.normSq D := by
    have h1 : 0 < 4 * Real.sin k ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hsin)
    have h2 : 0 ≤ 4 * Real.sinh (((L + 1 : ℕ) : ℝ) * κ) ^ 2 * (Real.cosh κ - Real.cos k) ^ 2 / Real.sinh κ ^ 2 := by
      positivity
    linarith
  have ht_eq : ‖tunnellingAmp M k‖ ^ 2 = 4 * Real.sin k ^ 2 / Complex.normSq D := by
    unfold tunnellingAmp
    change ‖(2 * Complex.I * (Real.sin k : ℂ)) / D‖ ^ 2 = _
    rw [norm_div, div_pow, hnum, ← Complex.normSq_eq_norm_sq]
  rw [ht_eq, hnormD]
  unfold tunnellingT
  have hsin2 : 4 * Real.sin k ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin)
  field_simp [hsin2, hsh]

private lemma tunnellingT_properties (L : ℕ) (hL : 1 ≤ L) (κ k : ℝ) (hκ : 0 < κ) (hsin : Real.sin k ≠ 0) :
    0 < tunnellingT L κ k ∧ tunnellingT L κ k < 1 ∧
    tunnellingT (L + 1) κ k < tunnellingT L κ k ∧
    tunnellingT L κ k ≤
      (4 / (((Real.cosh κ - Real.cos k) / (Real.sinh κ * Real.sin k)) ^ 2 *
        (1 - Real.exp (-2 * κ)) ^ 2)) * Real.exp (-2 * κ * (L : ℝ)) := by
  have hsh_pos : 0 < Real.sinh κ := Real.sinh_pos_iff.mpr hκ
  have hch_gt : 1 < Real.cosh κ := Real.one_lt_cosh.mpr hκ.ne'
  have hcos_le : Real.cos k ≤ 1 := Real.cos_le_one k
  have hgap : 0 < Real.cosh κ - Real.cos k := by linarith
  set A : ℝ := ((Real.cosh κ - Real.cos k) / (Real.sinh κ * Real.sin k)) ^ 2
  have hA_pos : 0 < A := sq_pos_of_ne_zero (div_ne_zero hgap.ne' (mul_ne_zero hsh_pos.ne' hsin))
  have hLk_pos : 0 < (L : ℝ) * κ := mul_pos (by exact_mod_cast hL) hκ
  have hshL_pos : 0 < Real.sinh ((L : ℝ) * κ) := Real.sinh_pos_iff.mpr hLk_pos
  have hshL_lt : Real.sinh ((L : ℝ) * κ) < Real.sinh (((L + 1 : ℕ) : ℝ) * κ) := by
    apply Real.sinh_strictMono
    have h1 : (L : ℝ) < (L + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self L
    nlinarith
  have hden_gt1 : 1 < 1 + A * Real.sinh ((L : ℝ) * κ) ^ 2 := by
    linarith [mul_pos hA_pos (sq_pos_of_pos hshL_pos)]
  have hden_lt : 1 + A * Real.sinh ((L : ℝ) * κ) ^ 2 <
      1 + A * Real.sinh (((L + 1 : ℕ) : ℝ) * κ) ^ 2 := by
    nlinarith [sq_lt_sq' (by linarith) hshL_lt]
  have hTpos : 0 < tunnellingT L κ k := by
    unfold tunnellingT; exact div_pos one_pos (by linarith)
  have hTlt1 : tunnellingT L κ k < 1 := by
    unfold tunnellingT; exact (div_lt_one (by linarith)).mpr hden_gt1
  have hTdec : tunnellingT (L + 1) κ k < tunnellingT L κ k := by
    unfold tunnellingT
    exact div_lt_div_of_pos_left one_pos (by linarith) hden_lt
  have hexp_bound : tunnellingT L κ k ≤
      (4 / (A * (1 - Real.exp (-2 * κ)) ^ 2)) * Real.exp (-2 * κ * (L : ℝ)) := by
    have h1e_pos : 0 < 1 - Real.exp (-2 * κ) := by
      have : Real.exp (-2 * κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h2L : -2 * κ * (L : ℝ) ≤ -2 * κ := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have he_le : Real.exp (-2 * κ * (L : ℝ)) ≤ Real.exp (-2 * κ) := Real.exp_le_exp.mpr h2L
    have hsh_fac : Real.sinh ((L : ℝ) * κ) =
        Real.exp ((L : ℝ) * κ) * (1 - Real.exp (-2 * κ * (L : ℝ))) / 2 := by
      rw [Real.sinh_eq]
      have he_inv : Real.exp (-((L : ℝ) * κ)) = Real.exp ((L : ℝ) * κ) * Real.exp (-2 * κ * (L : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he_inv]; ring
    have hsh_lb : Real.exp ((L : ℝ) * κ) * (1 - Real.exp (-2 * κ)) / 2 ≤ Real.sinh ((L : ℝ) * κ) := by
      rw [hsh_fac]
      have : 1 - Real.exp (-2 * κ) ≤ 1 - Real.exp (-2 * κ * (L : ℝ)) := by linarith
      have hexp_pos : 0 < Real.exp ((L : ℝ) * κ) := Real.exp_pos _
      nlinarith
    have hsh_sq_lb : Real.exp (2 * κ * (L : ℝ)) * (1 - Real.exp (-2 * κ)) ^ 2 / 4 ≤
        Real.sinh ((L : ℝ) * κ) ^ 2 := by
      have h0 : 0 ≤ Real.exp ((L : ℝ) * κ) * (1 - Real.exp (-2 * κ)) / 2 := by positivity
      have hsq := sq_le_sq' (by linarith) hsh_lb
      have hexp2 : Real.exp ((L : ℝ) * κ) ^ 2 = Real.exp (2 * κ * (L : ℝ)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [div_pow, mul_pow, hexp2] at hsq
      linarith
    have hden_lb : A * (1 - Real.exp (-2 * κ)) ^ 2 / 4 * Real.exp (2 * κ * (L : ℝ)) ≤
        1 + A * Real.sinh ((L : ℝ) * κ) ^ 2 := by
      nlinarith
    have hc_pos : 0 < A * (1 - Real.exp (-2 * κ)) ^ 2 / 4 * Real.exp (2 * κ * (L : ℝ)) := by
      positivity
    have hdiv := div_le_div_of_nonneg_left zero_le_one hc_pos hden_lb
    have hrhs_eq : 1 / (A * (1 - Real.exp (-2 * κ)) ^ 2 / 4 * Real.exp (2 * κ * (L : ℝ))) =
        (4 / (A * (1 - Real.exp (-2 * κ)) ^ 2)) * Real.exp (-2 * κ * (L : ℝ)) := by
      rw [show -2 * κ * (L : ℝ) = -(2 * κ * (L : ℝ)) by ring, Real.exp_neg]
      have hene : Real.exp (2 * κ * (L : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hAne : A * (1 - Real.exp (-2 * κ)) ^ 2 ≠ 0 := mul_ne_zero hA_pos.ne' (pow_ne_zero 2 h1e_pos.ne')
      field_simp [hene, hAne]
    unfold tunnellingT
    exact hdiv.trans_eq hrhs_eq
  exact ⟨hTpos, hTlt1, hTdec, hexp_bound⟩

private lemma H_chain_10_interior_apply (t_hop : ℝ) (V : Fin 12 → ℝ) (ψ : Fin 12 → ℂ)
    (j : Fin 12) (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ 10) :
    (H_chain 10 t_hop V *ᵥ ψ) j =
      -(t_hop : ℂ) * (ψ ⟨j.val - 1, by omega⟩ + ψ ⟨j.val + 1, by omega⟩) + (V j : ℂ) * ψ j := by
  have hS : (S_chain 10 *ᵥ ψ) j = ψ ⟨j.val - 1, by omega⟩ := by
    simp only [Matrix.mulVec, dotProduct, S_chain, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · have hk : (⟨j.val - 1, by omega⟩ : Fin 12).val + 1 = j.val := by dsimp; omega
      simp [hk]
    · intro k _ hk
      have hne : k.val + 1 ≠ j.val := fun heq => hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSd : ((S_chain 10)ᴴ *ᵥ ψ) j = ψ ⟨j.val + 1, by omega⟩ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, S_chain, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
    · simp
    · intro k _ hk
      have hne : j.val + 1 ≠ k.val := fun heq => hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV : (V_mat 10 V *ᵥ ψ) j = (V j : ℂ) * ψ j := by
    simp [V_mat, Matrix.mulVec_diagonal]
  unfold H_chain T_chain
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, hS, hSd, hV]

private lemma fin12_tunnelling_witnesses :
    (∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 10 →
      (H_chain 10 1 (V_barr12 1) *ᵥ psiTun1_12) j = 0) ∧
    (∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 10 →
      (H_chain 10 1 (V_barr12 2) *ᵥ psiTun2_12) j = 0) ∧
    ‖psiTun1_12 10‖ ^ 2 = (16 / 41 : ℝ) ∧
    ‖psiTun2_12 10‖ ^ 2 = (64 / 689 : ℝ) := by
  have h1raw : ∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 10 →
      (H_chain 10 1 (V_barr12 1) *ᵥ psiTun1Raw12) j = 0 := by
    intro j hj1 hj2
    rw [H_chain_10_interior_apply 1 (V_barr12 1) psiTun1Raw12 j hj1 hj2]
    fin_cases j <;> first
      | (dsimp at hj1 hj2; omega)
      | (simp [psiTun1Raw12, V_barr12]; try ring)
  have h2raw : ∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 10 →
      (H_chain 10 1 (V_barr12 2) *ᵥ psiTun2Raw12) j = 0 := by
    intro j hj1 hj2
    rw [H_chain_10_interior_apply 1 (V_barr12 2) psiTun2Raw12 j hj1 hj2]
    fin_cases j <;> first
      | (dsimp at hj1 hj2; omega)
      | (simp [psiTun2Raw12, V_barr12]; try ring)
  refine ⟨fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_, ?_, ?_⟩
  · unfold psiTun1_12; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h1raw j hj1 hj2, mul_zero]
  · unfold psiTun2_12; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2raw j hj1 hj2, mul_zero]
  · unfold psiTun1_12
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, psiTun1Raw12,
      Complex.normSq_apply]
    norm_num
  · unfold psiTun2_12
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, psiTun2Raw12,
      Complex.normSq_apply]
    norm_num

/-- **Headline Theorem 3 (`CleanCrystal_QuantumTunnelling_DiscreteBarrier_TransferMatrix_And_GapDecay`, `CRY-164` / `QUA-106`, `shape, not a result`):**
1. **Unimodular Discrete Transfer Matrix & Hyperbolic Forbidden-Gap Solution:**
   - `Matrix.det (M_step z) = 1` and `Matrix.det (M_step z ^ L) = 1` for ALL `z : ℝ, L : ℕ`.
   - For `κ ≠ 0`, `M_step (2 * cosh κ) ^ (L + 1) = M_hyper κ L` identically for ALL `L : ℕ`,
     and evanescent combinations `A e^{-κ j} + B e^{κ j}` satisfy the forbidden-region
     Schrödinger recurrence `ψ(j + 1) + ψ(j - 1) = (2 cosh κ) ψ(j)` for ALL `j : ℤ`.
2. **Exact `SL(2, ℝ)` Scattering & Closed-Form Barrier Tunnelling (`R + T = 1`):**
   - For ANY unimodular `M` (`det M = 1`) and `sin k ≠ 0`, `‖tunnellingAmp M k‖^2 + ‖reflectAmp M k‖^2 = 1`
     and `(tunnellingAmp M k, reflectAmp M k)` solves the exact `2 x 2` scattering boundary system.
   - For an `(L + 1)`-site classically forbidden barrier (`V_0 - E = 2 t_hop cosh κ > 2 t_hop`),
     `‖tunnellingAmp (M_step (2 cosh κ) ^ (L + 1)) k‖^2 = tunnellingT (L + 1) κ k`, with
     strictly positive transmission `0 < T < 1`, strict width decay `T(L + 1) < T(L)`, and
     exponential suppression `T(L) ≤ C(κ, k) * exp(-2 κ L)` for ALL `L ≥ 1`.
3. **Concrete `Fin 12` Lattice Eigenstates & `DwellFlip_8D` Mass-Gap Link:**
   - Explicit normalized-incident eigenstates `psiTun1_12` (`1`-site barrier at `j = 5`, `V_0 = 5/2`,
     `T = 16/41`) and `psiTun2_12` (`2`-site barrier at `j = 5, 6`, `V_0 = 5/2`, `T = 64/689`) satisfy
     `(H_chain 10 1 (V_barr12 L) *ᵥ ψ) j = 0` at ALL `10` interior sites `j = 1..10`.
   - On Part 1/2's `DwellFlip_8D`, for any energy `|E| < |sin μ|`, `Hsin_8d k μ 0 0 ^ 2 - E^2 • 1`
     is strictly positive scalar `(dispSq k μ - E^2) • 1` with `0 < dispSq k μ - E^2` for ALL real `k`
     (forcing complex momentum in the forbidden gap). -/
theorem CleanCrystal_QuantumTunnelling_DiscreteBarrier_TransferMatrix_And_GapDecay :
    ((∀ (z : ℝ) (L : ℕ), Matrix.det (M_step z) = 1 ∧ Matrix.det (M_step z ^ L) = 1) ∧
      (∀ (κ : ℝ), κ ≠ 0 → ∀ (L : ℕ), M_step (2 * Real.cosh κ) ^ (L + 1) = M_hyper κ L) ∧
      (∀ (A B κ : ℝ) (j : ℤ),
        let ψ := fun m : ℤ => A * Real.exp (-κ * (m : ℝ)) + B * Real.exp (κ * (m : ℝ))
        ψ (j + 1) + ψ (j - 1) = (2 * Real.cosh κ) * ψ j)) ∧
    ((∀ (M : Matrix (Fin 2) (Fin 2) ℝ), Matrix.det M = 1 → ∀ (k : ℝ), Real.sin k ≠ 0 →
        ‖tunnellingAmp M k‖ ^ 2 + ‖reflectAmp M k‖ ^ 2 = 1 ∧
        ∀ i : Fin 2,
          (M.map (Complex.ofReal : ℝ → ℂ) *ᵥ
            ![Complex.exp ((k : ℂ) * Complex.I) + reflectAmp M k * Complex.exp (-((k : ℂ) * Complex.I)),
              1 + reflectAmp M k]) i =
          (tunnellingAmp M k • ![Complex.exp ((k : ℂ) * Complex.I), (1 : ℂ)]) i) ∧
      (∀ (L : ℕ) (κ k : ℝ), 0 < κ → Real.sin k ≠ 0 →
        ‖tunnellingAmp (M_step (2 * Real.cosh κ) ^ (L + 1)) k‖ ^ 2 = tunnellingT (L + 1) κ k ∧
        0 < tunnellingT (L + 1) κ k ∧ tunnellingT (L + 1) κ k < 1 ∧
        tunnellingT (L + 2) κ k < tunnellingT (L + 1) κ k ∧
        tunnellingT (L + 1) κ k ≤
          (4 / (((Real.cosh κ - Real.cos k) / (Real.sinh κ * Real.sin k)) ^ 2 *
            (1 - Real.exp (-2 * κ)) ^ 2)) * Real.exp (-2 * κ * ((L + 1 : ℕ) : ℝ)))) ∧
    (((∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 10 → (H_chain 10 1 (V_barr12 1) *ᵥ psiTun1_12) j = 0) ∧
      (∀ j : Fin 12, 1 ≤ j.val → j.val ≤ 10 → (H_chain 10 1 (V_barr12 2) *ᵥ psiTun2_12) j = 0) ∧
      ‖psiTun1_12 10‖ ^ 2 = (16 / 41 : ℝ) ∧ ‖psiTun2_12 10‖ ^ 2 = (64 / 689 : ℝ) ∧
      ‖psiTun2_12 10‖ ^ 2 < ‖psiTun1_12 10‖ ^ 2) ∧
      (∀ (k μ E : ℝ), |E| < |Real.sin μ| →
        (Hsin_8d k μ 0 0) ^ 2 - ((E ^ 2 : ℝ) : ℂ) • 1 = ((dispSq k μ - E ^ 2 : ℝ) : ℂ) • 1 ∧
        0 < dispSq k μ - E ^ 2)) := by
  have hdet : ∀ (z : ℝ) (L : ℕ), Matrix.det (M_step z) = 1 ∧ Matrix.det (M_step z ^ L) = 1 := by
    intro z L
    have hd : Matrix.det (M_step z) = 1 := by
      unfold M_step; rw [Matrix.det_fin_two_of]; ring
    exact ⟨hd, by rw [Matrix.det_pow, hd, one_pow]⟩
  have hevan : ∀ (A B κ : ℝ) (j : ℤ),
      let ψ := fun m : ℤ => A * Real.exp (-κ * (m : ℝ)) + B * Real.exp (κ * (m : ℝ))
      ψ (j + 1) + ψ (j - 1) = (2 * Real.cosh κ) * ψ j := by
    intro A B κ j ψ
    dsimp only [ψ]
    push_cast
    have hch : 2 * Real.cosh κ = Real.exp κ + Real.exp (-κ) := by
      rw [Real.cosh_eq]; ring
    have ha1 : Real.exp (-κ * ((j : ℝ) + 1)) = Real.exp (-κ) * Real.exp (-κ * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha2 : Real.exp (-κ * ((j : ℝ) - 1)) = Real.exp κ * Real.exp (-κ * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb1 : Real.exp (κ * ((j : ℝ) + 1)) = Real.exp κ * Real.exp (κ * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb2 : Real.exp (κ * ((j : ℝ) - 1)) = Real.exp (-κ) * Real.exp (κ * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [ha1, ha2, hb1, hb2, hch]
    ring
  have hD8 := DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation.2
  refine ⟨⟨hdet, M_step_pow_hyper, hevan⟩, ⟨fun M hM k hk => ?_, fun L κ k hκ hk => ?_⟩, ?_⟩
  · have hs := sl2_scattering_laws M hM k hk
    exact ⟨hs.2.1, hs.2.2⟩
  · have ht := tunnellingT_properties (L + 1) (by omega) κ k hκ hk
    exact ⟨hyper_transmission_closed_form L κ k hκ hk, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
  · refine ⟨⟨fin12_tunnelling_witnesses.1, fin12_tunnelling_witnesses.2.1,
      fin12_tunnelling_witnesses.2.2.1, fin12_tunnelling_witnesses.2.2.2, ?_⟩, fun k μ E hE => ?_⟩
    · rw [fin12_tunnelling_witnesses.2.2.1, fin12_tunnelling_witnesses.2.2.2]; norm_num
    · have hH2 := (hD8 k μ 0 0).2.2.2.1
      simp only [Real.cos_zero, one_mul] at hH2
      have hsq : (Hsin_8d k μ 0 0) ^ 2 - ((E ^ 2 : ℝ) : ℂ) • 1 =
          ((dispSq k μ - E ^ 2 : ℝ) : ℂ) • 1 := by
        rw [hH2]
        unfold dispSq
        rw [← sub_smul, ← Complex.ofReal_sub]
      have hdisp_ge : Real.sin μ ^ 2 ≤ dispSq k μ := by
        unfold dispSq
        have hcs := Real.cos_sq_add_sin_sq k
        have hnn : 0 ≤ Real.sin k ^ 2 * Real.cos μ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have hcs2 := Real.cos_sq_add_sin_sq μ
        nlinarith
      have hE2 : E ^ 2 < Real.sin μ ^ 2 := by
        rw [← sq_abs E, ← sq_abs (Real.sin μ)]
        exact sq_lt_sq' (by linarith [abs_nonneg E, abs_nonneg (Real.sin μ)]) hE
      exact ⟨hsq, by linarith⟩


/-! ## Axiom check on headline theorems -/

#print axioms CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation
#print axioms CleanCrystal_GalileoInertia_FreeLatticeMomentum_OnZ12_And_FCC12
#print axioms CleanCrystal_QuantumTunnelling_DiscreteBarrier_TransferMatrix_And_GapDecay

end Reached.QuantumMotionAndTunnelling
