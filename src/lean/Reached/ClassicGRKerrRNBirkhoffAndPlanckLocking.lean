import Mathlib
import Physics.SpaceTime.Core
import Reached.SchwarzschildAndEinstein
import Reached.GravitationalWaves
import Reached.DiscreteCosmology
import Reached.Photon
import Reached.UnruhEffect
import Reached.PathIntegralAndAharonovBohm
import Reached.StrongForce
import Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis

/-!
# Classical GR (Reissner-Nordstrom, Birkhoff, Kerr, Lense-Thirring, Perihelion, Quadrupole), FLRW Killing / Hubble, Cross-Sector Planck Locking & Atomic Nucleus

**Records:** CRY-074, CRY-104, CRY-136, CRY-144, CRY-146, CRY-158, CRY-476
**Shows:**
- Proves the main results (fin2_cases, fin3_cases, fin4_cases, const_on_Ioi_of_hasDerivAt_zero, const_all_of_hasDerivAt_zero, gSphTD4_mul_inv, koszul4_eq_gammaSphTD4, dgSphTD4_hasDerivAt_t) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking, Reached/GravitationalWaves] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking, Reached/DiscreteCosmology] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/ClassicGRKerrRNBirkhoffAndPlanckLocking, Reached/KerrVacuumBirkhoffGaugeAndLenseThirring] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

open Physics.SpaceTime Physics.Particles

/-! ## §0. Core Finite-Index & Calculus Helpers -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma const_on_Ioi_of_hasDerivAt_zero {r0 : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, r0 < x → HasDerivAt f 0 x) {x y : ℝ} (hx : r0 < x) (hy : r0 < y) :
    f x = f y := by
  rcases le_total y x with hle | hle
  · have hcont : ContinuousOn f (Set.Icc y x) := fun z hz =>
      (hf z (lt_of_lt_of_le hy hz.1)).continuousAt.continuousWithinAt
    exact constant_of_has_deriv_right_zero hcont
      (fun z hz => (hf z (lt_of_lt_of_le hy hz.1)).hasDerivWithinAt) x ⟨hle, le_rfl⟩
  · have hcont : ContinuousOn f (Set.Icc x y) := fun z hz =>
      (hf z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
    exact (constant_of_has_deriv_right_zero hcont
      (fun z hz => (hf z (lt_of_lt_of_le hx hz.1)).hasDerivWithinAt) y ⟨hle, le_rfl⟩).symm

private lemma const_all_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) : f x = f y := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  rcases le_total y x with hle | hle
  · exact constant_of_has_deriv_right_zero hcont.continuousOn
      (fun z _ => (hf z).hasDerivWithinAt) x ⟨hle, le_rfl⟩
  · exact (constant_of_has_deriv_right_zero hcont.continuousOn
      (fun z _ => (hf z).hasDerivWithinAt) y ⟨hle, le_rfl⟩).symm

/-! ## §1. Time-Dependent Spherical Koszul-Ricci-Einstein Engine, RN (`CRY-104`), Birkhoff (`CRY-148`), Kerr (`CRY-146`), & Lense-Thirring (`CRY-073`) -/

/-- General time-dependent spherically symmetric `4 x 4` metric `diag(-e^{2 alpha}, e^{2 beta}, r^2, r^2 sin^2 theta)`. -/
noncomputable def gSphTD4 (e2a e2b r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-e2a, e2b, r ^ 2, r ^ 2 * Real.sin θ ^ 2]

/-- Inverse `4 x 4` time-dependent spherical metric. -/
noncomputable def gSphTD4Inv (e2a e2b r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(e2a)⁻¹, (e2b)⁻¹, (r ^ 2)⁻¹, (r ^ 2 * Real.sin θ ^ 2)⁻¹]

/-- Coordinate partial derivatives `d_mu g_{alpha beta}` for `ds^2 = -e^{2a} dt^2 + e^{2b} dr^2 + r^2 dOmega^2`. -/
noncomputable def dgSphTD4 (e2a e2b a_t ar bt br r θ : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => Matrix.diagonal ![-2 * a_t * e2a, 2 * bt * e2b, 0, 0]
  | 1 => Matrix.diagonal ![-2 * ar * e2a, 2 * br * e2b, 2 * r, 2 * r * Real.sin θ ^ 2]
  | 2 => Matrix.diagonal ![0, 0, 0, 2 * r ^ 2 * Real.sin θ * Real.cos θ]
  | 3 => 0

/-- Textbook Koszul Christoffel formula `(1/2) sum_rho g^{lam rho} (d_mu g_{nu rho} + d_nu g_{mu rho} - d_rho g_{mu nu})`. -/
noncomputable def koszul4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (lam mu nu : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ rho : Fin 4, gInv lam rho * (dg mu nu rho + dg nu mu rho - dg rho mu nu)

/-- Explicit Christoffel connection `Gamma^lam_{mu nu}` of the time-dependent spherical metric. -/
noncomputable def gammaSphTD4 (e2a e2b a_t ar bt br r θ : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![a_t, ar, 0, 0;
            ar, bt * e2b / e2a, 0, 0;
            0, 0, 0, 0;
            0, 0, 0, 0]
  | 1 => !![ar * e2a / e2b, bt, 0, 0;
            bt, br, 0, 0;
            0, 0, -r / e2b, 0;
            0, 0, 0, -r * Real.sin θ ^ 2 / e2b]
  | 2 => !![0, 0, 0, 0;
            0, 0, 1 / r, 0;
            0, 1 / r, 0, 0;
            0, 0, 0, -Real.sin θ * Real.cos θ]
  | 3 => !![0, 0, 0, 0;
            0, 0, 0, 1 / r;
            0, 0, 0, Real.cos θ / Real.sin θ;
            0, 1 / r, Real.cos θ / Real.sin θ, 0]

/-- Coordinate partial derivatives `d_alpha Gamma^lam_{mu nu}` for smooth `(alpha, beta)`. -/
noncomputable def dgammaSphTD4 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => !![att, atr, 0, 0;
               atr, (e2b / e2a) * (btt + 2 * bt * (bt - a_t)), 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0]
  | 0, 1 => !![(e2a / e2b) * (atr + 2 * ar * (a_t - bt)), btt, 0, 0;
               btt, btr, 0, 0;
               0, 0, 2 * bt * r / e2b, 0;
               0, 0, 0, 2 * bt * r * Real.sin θ ^ 2 / e2b]
  | 1, 0 => !![atr, arr, 0, 0;
               arr, (e2b / e2a) * (btr + 2 * bt * (br - ar)), 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0]
  | 1, 1 => !![(e2a / e2b) * (arr + 2 * ar * (ar - br)), btr, 0, 0;
               btr, brr, 0, 0;
               0, 0, (2 * br * r - 1) / e2b, 0;
               0, 0, 0, (2 * br * r - 1) * Real.sin θ ^ 2 / e2b]
  | 1, 2 => !![0, 0, 0, 0;
               0, 0, -(1 / r ^ 2), 0;
               0, -(1 / r ^ 2), 0, 0;
               0, 0, 0, 0]
  | 1, 3 => !![0, 0, 0, 0;
               0, 0, 0, -(1 / r ^ 2);
               0, 0, 0, 0;
               0, -(1 / r ^ 2), 0, 0]
  | 2, 1 => !![0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, -2 * r * Real.sin θ * Real.cos θ / e2b]
  | 2, 2 => !![0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, Real.sin θ ^ 2 - Real.cos θ ^ 2]
  | 2, 3 => !![0, 0, 0, 0;
               0, 0, 0, 0;
               0, 0, 0, -(1 / Real.sin θ ^ 2);
               0, 0, -(1 / Real.sin θ ^ 2), 0]
  | _, _ => 0

/-- Full `4 x 4` contracted Ricci tensor `R_{mu nu}`. -/
noncomputable def ricci4 (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ lam : Fin 4,
    (dgamma lam lam mu nu - dgamma nu lam mu lam +
      ∑ sig : Fin 4, gamma lam lam sig * gamma sig mu nu -
      ∑ sig : Fin 4, gamma lam nu sig * gamma sig mu lam)

/-- Ricci scalar `R = sum_{alpha, beta} g^{alpha beta} R_{alpha beta}`. -/
noncomputable def ricciScalar4 (gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (R : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R a b

/-- Einstein tensor `G_{mu nu} = R_{mu nu} - (1/2) g_{mu nu} R`. -/
noncomputable def einstein4 (g gInv : Matrix (Fin 4) (Fin 4) ℝ)
    (gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (dgamma : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) : ℝ :=
  let R := ricci4 gamma dgamma
  R mu nu - (1 / 2 : ℝ) * g mu nu * ricciScalar4 gInv R

private lemma gSphTD4_mul_inv {e2a e2b r θ : ℝ}
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    gSphTD4 e2a e2b r θ * gSphTD4Inv e2a e2b r θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, gSphTD4, gSphTD4Inv, Matrix.diagonal_apply, Fin.sum_univ_four,
      Matrix.one_apply] <;>
    (simp; try field_simp [ha, hb, hr, hs])

private lemma koszul4_eq_gammaSphTD4 {e2a e2b a_t ar bt br r θ : ℝ}
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (lam mu nu : Fin 4) :
    koszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ) lam mu nu =
      gammaSphTD4 e2a e2b a_t ar bt br r θ lam mu nu := by
  fin_cases lam
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszul4, Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, gammaSphTD4] <;>
      try field_simp [ha]
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszul4, Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, gammaSphTD4] <;>
      try field_simp [hb, hr, hs]
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszul4, Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, gammaSphTD4] <;>
      try field_simp [hb, hr, hs]
  · fin_cases mu <;> fin_cases nu <;>
      simp [koszul4, Fin.sum_univ_four, gSphTD4Inv, dgSphTD4, gammaSphTD4] <;>
      try field_simp [hb, hr, hs]

private lemma dgSphTD4_hasDerivAt_t {α β : ℝ → ℝ → ℝ} {at0 bt0 r θ t : ℝ}
    (hα : HasDerivAt (fun s => α s r) at0 t) (hβ : HasDerivAt (fun s => β s r) bt0 t)
    (mu nu : Fin 4) :
    HasDerivAt (fun s => gSphTD4 (Real.exp (2 * α s r)) (Real.exp (2 * β s r)) r θ mu nu)
      (dgSphTD4 (Real.exp (2 * α t r)) (Real.exp (2 * β t r)) at0 0 bt0 0 r θ 0 mu nu) t := by
  have he2a : HasDerivAt (fun s => Real.exp (2 * α s r)) (2 * at0 * Real.exp (2 * α t r)) t :=
    ((hα.const_mul 2).exp).congr_deriv (by ring)
  have he2b : HasDerivAt (fun s => Real.exp (2 * β s r)) (2 * bt0 * Real.exp (2 * β t r)) t :=
    ((hβ.const_mul 2).exp).congr_deriv (by ring)
  fin_cases mu <;> fin_cases nu <;>
    simp [gSphTD4, dgSphTD4] <;>
    first
    | exact hasDerivAt_const t _
    | exact he2a.fun_neg.congr_deriv (by ring)
    | exact he2b.congr_deriv (by ring)

private lemma dgSphTD4_hasDerivAt_r {α β : ℝ → ℝ → ℝ} {ar0 br0 t r θ : ℝ}
    (hα : HasDerivAt (fun ρ => α t ρ) ar0 r) (hβ : HasDerivAt (fun ρ => β t ρ) br0 r)
    (mu nu : Fin 4) :
    HasDerivAt (fun ρ => gSphTD4 (Real.exp (2 * α t ρ)) (Real.exp (2 * β t ρ)) ρ θ mu nu)
      (dgSphTD4 (Real.exp (2 * α t r)) (Real.exp (2 * β t r)) 0 ar0 0 br0 r θ 1 mu nu) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id r
  have he2a : HasDerivAt (fun ρ => Real.exp (2 * α t ρ)) (2 * ar0 * Real.exp (2 * α t r)) r :=
    ((hα.const_mul 2).exp).congr_deriv (by ring)
  have he2b : HasDerivAt (fun ρ => Real.exp (2 * β t ρ)) (2 * br0 * Real.exp (2 * β t r)) r :=
    ((hβ.const_mul 2).exp).congr_deriv (by ring)
  have hr2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * r) r :=
    (hid.fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
  have hrs2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 * Real.sin θ ^ 2) (2 * r * Real.sin θ ^ 2) r := by
    simpa using hr2.mul_const (Real.sin θ ^ 2)
  fin_cases mu <;> fin_cases nu <;>
    simp [gSphTD4, dgSphTD4] <;>
    first
    | exact hasDerivAt_const r _
    | exact he2a.fun_neg.congr_deriv (by ring)
    | exact he2b.congr_deriv (by ring)
    | exact hr2
    | exact hrs2

private lemma einsteinSphTD4_01 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (_hs : Real.sin θ ≠ 0) :
    einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
      (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 1 =
      (2 / r) * bt := by
  simp only [einstein4, ricciScalar4, ricci4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    Fin.sum_univ_four]
  simp
  field_simp [ha, hb, hr]
  ring

private lemma einsteinSphTD4_10 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (_hs : Real.sin θ ≠ 0) :
    einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
      (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 1 0 =
      (2 / r) * bt := by
  simp only [einstein4, ricciScalar4, ricci4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    Fin.sum_univ_four]
  simp
  field_simp [ha, hb, hr]
  ring

private lemma ricciSphTD4_02 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 2 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_03 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 3 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_12 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 1 2 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_13 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 1 3 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_20 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 2 0 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_21 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 2 1 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]; ring

private lemma ricciSphTD4_23 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 2 3 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_30 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 3 0 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_31 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 3 1 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma ricciSphTD4_32 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ) :
    ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 3 2 = 0 := by
  simp [ricci4, gammaSphTD4, dgammaSphTD4, Fin.sum_univ_four]

private lemma einsteinSphTD4_offdiag_zero (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (mu nu : Fin 4) (hne : mu ≠ nu) (hn01 : ¬ (mu = 0 ∧ nu = 1)) (hn10 : ¬ (mu = 1 ∧ nu = 0)) :
    einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
      (gammaSphTD4 e2a e2b a_t ar bt br r θ)
      (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) mu nu = 0 := by
  have hg0 : gSphTD4 e2a e2b r θ mu nu = 0 := by
    simp [gSphTD4, hne]
  dsimp only [einstein4]
  rw [hg0, mul_zero, zero_mul, sub_zero]
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd ⟨rfl, rfl⟩ hn01
  · exact ricciSphTD4_02 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact ricciSphTD4_03 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact absurd ⟨rfl, rfl⟩ hn10
  · exact absurd rfl hne
  · exact ricciSphTD4_12 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact ricciSphTD4_13 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact ricciSphTD4_20 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact ricciSphTD4_21 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact absurd rfl hne
  · exact ricciSphTD4_23 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact ricciSphTD4_30 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact ricciSphTD4_31 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact ricciSphTD4_32 e2a e2b a_t ar bt br att atr arr btt btr brr r θ
  · exact absurd rfl hne

private lemma einsteinSphTD4_mixed_00 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    gSphTD4Inv e2a e2b r θ 0 0 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
        (gammaSphTD4 e2a e2b a_t ar bt br r θ)
        (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 0 =
      -(e2b⁻¹) * (2 * br / r - 1 / r ^ 2) - 1 / r ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [einstein4, ricciScalar4, ricci4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    Fin.sum_univ_four]
  simp
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  field_simp [ha, hb, hr, hs]
  rw [hcos]
  ring

private lemma einsteinSphTD4_mixed_11 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    gSphTD4Inv e2a e2b r θ 1 1 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
        (gammaSphTD4 e2a e2b a_t ar bt br r θ)
        (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 1 1 =
      e2b⁻¹ * (2 * ar / r + 1 / r ^ 2) - 1 / r ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [einstein4, ricciScalar4, ricci4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    Fin.sum_univ_four]
  simp
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  field_simp [ha, hb, hr, hs]
  rw [hcos]
  ring

private lemma einsteinSphTD4_mixed_22 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    gSphTD4Inv e2a e2b r θ 2 2 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
        (gammaSphTD4 e2a e2b a_t ar bt br r θ)
        (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 2 2 =
      e2b⁻¹ * (arr + ar ^ 2 - ar * br + (ar - br) / r) - e2a⁻¹ * (btt + bt ^ 2 - a_t * bt) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [einstein4, ricciScalar4, ricci4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    Fin.sum_univ_four]
  simp
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  field_simp [ha, hb, hr, hs]
  rw [hcos]
  ring

private lemma einsteinSphTD4_mixed_33 (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    gSphTD4Inv e2a e2b r θ 3 3 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
        (gammaSphTD4 e2a e2b a_t ar bt br r θ)
        (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 3 3 =
      e2b⁻¹ * (arr + ar ^ 2 - ar * br + (ar - br) / r) - e2a⁻¹ * (btt + bt ^ 2 - a_t * bt) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  simp only [einstein4, ricciScalar4, ricci4, gSphTD4, gSphTD4Inv, gammaSphTD4, dgammaSphTD4,
    Fin.sum_univ_four]
  simp
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  field_simp [ha, hb, hr, hs]
  rw [hcos]
  ring

private lemma ricciScalarSphTD4_eq (e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ)
    (ha : e2a ≠ 0) (hb : e2b ≠ 0) (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) :
    ricciScalar4 (gSphTD4Inv e2a e2b r θ)
      (ricci4 (gammaSphTD4 e2a e2b a_t ar bt br r θ)
        (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ)) =
      -(gSphTD4Inv e2a e2b r θ 0 0 *
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
            (gammaSphTD4 e2a e2b a_t ar bt br r θ)
            (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 0 +
        gSphTD4Inv e2a e2b r θ 1 1 *
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
            (gammaSphTD4 e2a e2b a_t ar bt br r θ)
            (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 1 1 +
        gSphTD4Inv e2a e2b r θ 2 2 *
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
            (gammaSphTD4 e2a e2b a_t ar bt br r θ)
            (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 2 2 +
        gSphTD4Inv e2a e2b r θ 3 3 *
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
            (gammaSphTD4 e2a e2b a_t ar bt br r θ)
            (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 3 3) := by
  simp only [einstein4, ricciScalar4, gSphTD4, gSphTD4Inv, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp
  field_simp [ha, hb, hr, hs]
  ring

/-! ### §1.1 Reissner-Nordstrom Electrovacuum & Charged Horizon Thermodynamics (`CRY-104`) -/

/-- Reissner-Nordstrom metric lapse `f_RN(r) = 1 - 2 G M / r + G Q^2 / r^2`. -/
noncomputable def fRN (G M Q r : ℝ) : ℝ :=
  1 - 2 * G * M / r + G * Q ^ 2 / r ^ 2

/-- First radial derivative `f_RN'(r) = 2 G M / r^2 - 2 G Q^2 / r^3`. -/
noncomputable def fRN' (G M Q r : ℝ) : ℝ :=
  2 * G * M / r ^ 2 - 2 * G * Q ^ 2 / r ^ 3

/-- Second radial derivative `f_RN''(r) = -4 G M / r^3 + 6 G Q^2 / r^4`. -/
noncomputable def fRN'' (G M Q r : ℝ) : ℝ :=
  -4 * G * M / r ^ 3 + 6 * G * Q ^ 2 / r ^ 4

/-- Radial Coulomb Maxwell `2`-form `F_{tr} = Q / r^2`, `F_{rt} = -Q / r^2`. -/
noncomputable def F_RN (Q r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, Q / r ^ 2, 0, 0;
     -(Q / r ^ 2), 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Maxwell electromagnetic stress-energy tensor
`T^{EM}_{mu nu} = (1/(4 pi)) (F_{mu a} F_{nu b} g^{ab} - (1/4) g_{mu nu} F_{ac} F_{bd} g^{ab} g^{cd})`. -/
noncomputable def maxwellTEM4 (g gInv F : Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) : ℝ :=
  (1 / (4 * Real.pi)) *
    ((∑ a : Fin 4, ∑ b : Fin 4, F mu a * F nu b * gInv a b) -
      (1 / 4 : ℝ) * g mu nu *
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          F a c * F b d * gInv a b * gInv c d)

/-- Reissner-Nordstrom metric `diag(-f_RN, f_RN^{-1}, r^2, r^2 sin^2 theta)`. -/
noncomputable def gRN4 (G M Q r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ r θ

/-- Inverse Reissner-Nordstrom metric. -/
noncomputable def gRN4Inv (G M Q r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gSphTD4Inv (fRN G M Q r) (fRN G M Q r)⁻¹ r θ

/-- Reissner-Nordstrom outer event horizon `r_+ = G M + sqrt(G^2 M^2 - G Q^2)`. -/
noncomputable def rRN_plus (G M Q : ℝ) : ℝ :=
  G * M + Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2)

/-- Reissner-Nordstrom inner Cauchy horizon `r_- = G M - sqrt(G^2 M^2 - G Q^2)`. -/
noncomputable def rRN_minus (G M Q : ℝ) : ℝ :=
  G * M - Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2)

/-- Reissner-Nordstrom surface gravity `kappa_RN = (r_+ - r_-) / (2 r_+^2)`. -/
noncomputable def kappaRN (G M Q : ℝ) : ℝ :=
  (rRN_plus G M Q - rRN_minus G M Q) / (2 * rRN_plus G M Q ^ 2)

/-- Reissner-Nordstrom Hawking temperature `T_H = kappa_RN / (2 pi)`. -/
noncomputable def tempHawkingRN (G M Q : ℝ) : ℝ :=
  UnruhEffect.tempUnruh (kappaRN G M Q)

/-- Reissner-Nordstrom horizon area `A_RN = 4 pi r_+^2`. -/
noncomputable def areaRN (G M Q : ℝ) : ℝ :=
  4 * Real.pi * rRN_plus G M Q ^ 2

/-- Reissner-Nordstrom Bekenstein-Hawking entropy `S_RN = A_RN / (4 G)`. -/
noncomputable def entropyRN (G M Q : ℝ) : ℝ :=
  areaRN G M Q / (4 * G)

/-- Reissner-Nordstrom horizon electrostatic potential `Phi_H = Q / r_+`. -/
noncomputable def phiRN (G M Q : ℝ) : ℝ :=
  Q / rRN_plus G M Q

/-- Reissner-Nordstrom Christodoulou-Ruffini mass formula `M(G, S, Q) = (S / pi + Q^2) / (2 sqrt(G S / pi))`. -/
noncomputable def M_RN_SJ (G S Q : ℝ) : ℝ :=
  (S / Real.pi + Q ^ 2) / (2 * Real.sqrt (G * S / Real.pi))

private lemma fRN_hasDerivAt (G M Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ => fRN G M Q ρ) (fRN' G M Q r) r ∧
    HasDerivAt (fun ρ => fRN' G M Q ρ) (fRN'' G M Q r) r := by
  have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id r
  have h1 : HasDerivAt (fun ρ => 1 - 2 * G * M / ρ) (2 * G * M / r ^ 2) r := by
    have hdiv := (hasDerivAt_const r (2 * G * M)).fun_div hid hr
    refine (hdiv.const_sub 1).congr_deriv ?_
    field_simp [hr]; ring
  have hr2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * r) r :=
    (hid.fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
  have h2 : HasDerivAt (fun ρ => G * Q ^ 2 / ρ ^ 2) (-(2 * G * Q ^ 2 / r ^ 3)) r := by
    have hdiv := (hasDerivAt_const r (G * Q ^ 2)).fun_div hr2 (pow_ne_zero 2 hr)
    refine hdiv.congr_deriv ?_
    field_simp [hr]; ring
  have h3 : HasDerivAt (fun ρ => 2 * G * M / ρ ^ 2) (-(4 * G * M / r ^ 3)) r := by
    have hdiv := (hasDerivAt_const r (2 * G * M)).fun_div hr2 (pow_ne_zero 2 hr)
    refine hdiv.congr_deriv ?_
    field_simp [hr]; ring
  have hr3 : HasDerivAt (fun ρ : ℝ => ρ ^ 3) (3 * r ^ 2) r :=
    (hid.fun_pow 3).congr_deriv (by simp [Nat.cast_ofNat])
  have h4 : HasDerivAt (fun ρ => 2 * G * Q ^ 2 / ρ ^ 3) (-(6 * G * Q ^ 2 / r ^ 4)) r := by
    have hdiv := (hasDerivAt_const r (2 * G * Q ^ 2)).fun_div hr3 (pow_ne_zero 3 hr)
    refine hdiv.congr_deriv ?_
    field_simp [hr]; ring
  refine ⟨?_, ?_⟩
  · refine (h1.fun_add h2).congr_deriv ?_
    unfold fRN'; ring
  · refine (h3.fun_sub h4).congr_deriv ?_
    unfold fRN''; ring

private lemma rn_einstein_eq_maxwell {G M Q r θ : ℝ}
    (hr : r ≠ 0) (hs : Real.sin θ ≠ 0) (hf : fRN G M Q r ≠ 0) :
    let f := fRN G M Q r
    let f' := fRN' G M Q r
    let f'' := fRN'' G M Q r
    let ar := f' / (2 * f)
    let br := -ar
    let arr := (f * f'' - f' ^ 2) / (2 * f ^ 2)
    let brr := -arr
    let g := gRN4 G M Q r θ
    let gInv := gRN4Inv G M Q r θ
    let gam := gammaSphTD4 f f⁻¹ 0 ar 0 br r θ
    let dgam := dgammaSphTD4 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ
    (∀ mu nu : Fin 4,
      einstein4 g gInv gam dgam mu nu = 8 * Real.pi * G * maxwellTEM4 g gInv (F_RN Q r) mu nu) ∧
    (gInv 0 0 * maxwellTEM4 g gInv (F_RN Q r) 0 0 = -(Q ^ 2 / (8 * Real.pi * r ^ 4)) ∧
     gInv 1 1 * maxwellTEM4 g gInv (F_RN Q r) 1 1 = -(Q ^ 2 / (8 * Real.pi * r ^ 4)) ∧
     gInv 2 2 * maxwellTEM4 g gInv (F_RN Q r) 2 2 = Q ^ 2 / (8 * Real.pi * r ^ 4) ∧
     gInv 3 3 * maxwellTEM4 g gInv (F_RN Q r) 3 3 = Q ^ 2 / (8 * Real.pi * r ^ 4)) ∧
    ricciScalar4 gInv (ricci4 gam dgam) = 0 := by
  intro f f' f'' ar br arr brr g gInv gam dgam
  have hf0 : f ≠ 0 := hf
  have hfinv : f⁻¹ ≠ 0 := inv_ne_zero hf0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h01 : einstein4 g gInv gam dgam 0 1 = 0 := by
    simpa [g, gInv, gam, dgam, gRN4, gRN4Inv] using
      einsteinSphTD4_01 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf0 hfinv hr hs
  have h10 : einstein4 g gInv gam dgam 1 0 = 0 := by
    simpa [g, gInv, gam, dgam, gRN4, gRN4Inv] using
      einsteinSphTD4_10 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf0 hfinv hr hs
  have hm0 : gInv 0 0 * einstein4 g gInv gam dgam 0 0 = -(G * Q ^ 2 / r ^ 4) := by
    have h := einsteinSphTD4_mixed_00 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf0 hfinv hr hs
    change gInv 0 0 * einstein4 g gInv gam dgam 0 0 = _ at h
    calc gInv 0 0 * einstein4 g gInv gam dgam 0 0
        = -f⁻¹⁻¹ * (2 * br / r - 1 / r ^ 2) - 1 / r ^ 2 := h
      _ = f' / r + (f - 1) / r ^ 2 := by
            simp only [inv_inv, br, ar]; field_simp [hf0, hr]; ring
      _ = -(G * Q ^ 2 / r ^ 4) := by
            dsimp only [f, f', fRN, fRN']; field_simp [hr]; ring
  have hm1 : gInv 1 1 * einstein4 g gInv gam dgam 1 1 = -(G * Q ^ 2 / r ^ 4) := by
    have h := einsteinSphTD4_mixed_11 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf0 hfinv hr hs
    change gInv 1 1 * einstein4 g gInv gam dgam 1 1 = _ at h
    calc gInv 1 1 * einstein4 g gInv gam dgam 1 1
        = f⁻¹⁻¹ * (2 * ar / r + 1 / r ^ 2) - 1 / r ^ 2 := h
      _ = f' / r + (f - 1) / r ^ 2 := by
            simp only [inv_inv, ar]; field_simp [hf0, hr]; ring
      _ = -(G * Q ^ 2 / r ^ 4) := by
            dsimp only [f, f', fRN, fRN']; field_simp [hr]; ring
  have hm2 : gInv 2 2 * einstein4 g gInv gam dgam 2 2 = G * Q ^ 2 / r ^ 4 := by
    have h := einsteinSphTD4_mixed_22 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf0 hfinv hr hs
    change gInv 2 2 * einstein4 g gInv gam dgam 2 2 = _ at h
    calc gInv 2 2 * einstein4 g gInv gam dgam 2 2
        = f⁻¹⁻¹ * (arr + ar ^ 2 - ar * br + (ar - br) / r) - f⁻¹ * (0 + 0 ^ 2 - 0 * 0) := h
      _ = f'' / 2 + f' / r := by
            simp only [inv_inv, arr, ar, br]; field_simp [hf0, hr]; ring
      _ = G * Q ^ 2 / r ^ 4 := by
            dsimp only [f', f'', fRN', fRN'']; field_simp [hr]; ring
  have hm3 : gInv 3 3 * einstein4 g gInv gam dgam 3 3 = G * Q ^ 2 / r ^ 4 := by
    have h := einsteinSphTD4_mixed_33 f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf0 hfinv hr hs
    change gInv 3 3 * einstein4 g gInv gam dgam 3 3 = _ at h
    calc gInv 3 3 * einstein4 g gInv gam dgam 3 3
        = f⁻¹⁻¹ * (arr + ar ^ 2 - ar * br + (ar - br) / r) - f⁻¹ * (0 + 0 ^ 2 - 0 * 0) := h
      _ = f'' / 2 + f' / r := by
            simp only [inv_inv, arr, ar, br]; field_simp [hf0, hr]; ring
      _ = G * Q ^ 2 / r ^ 4 := by
            dsimp only [f', f'', fRN', fRN'']; field_simp [hr]; ring
  have hT00 : gInv 0 0 * maxwellTEM4 g gInv (F_RN Q r) 0 0 = -(Q ^ 2 / (8 * Real.pi * r ^ 4)) := by
    simp only [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    simp
    field_simp [hf0, hr, hpi]
    ring
  have hT11 : gInv 1 1 * maxwellTEM4 g gInv (F_RN Q r) 1 1 = -(Q ^ 2 / (8 * Real.pi * r ^ 4)) := by
    simp only [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    simp
    field_simp [hf0, hr, hpi]
    ring
  have hT22 : gInv 2 2 * maxwellTEM4 g gInv (F_RN Q r) 2 2 = Q ^ 2 / (8 * Real.pi * r ^ 4) := by
    simp only [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    simp
    field_simp [hf0, hr, hpi]
    ring
  have hT33 : gInv 3 3 * maxwellTEM4 g gInv (F_RN Q r) 3 3 = Q ^ 2 / (8 * Real.pi * r ^ 4) := by
    simp only [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN,
      Fin.sum_univ_four, Matrix.diagonal_apply]
    simp
    field_simp [hf0, hr, hs, hpi]
    ring
  have hR0 : ricciScalar4 gInv (ricci4 gam dgam) = 0 := by
    have h := ricciScalarSphTD4_eq f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ hf0 hfinv hr hs
    change ricciScalar4 gInv (ricci4 gam dgam) =
      -(gInv 0 0 * einstein4 g gInv gam dgam 0 0 + gInv 1 1 * einstein4 g gInv gam dgam 1 1 +
        gInv 2 2 * einstein4 g gInv gam dgam 2 2 + gInv 3 3 * einstein4 g gInv gam dgam 3 3) at h
    rw [h, hm0, hm1, hm2, hm3]
    ring
  have hoff : ∀ mu nu : Fin 4, mu ≠ nu → ¬ (mu = 0 ∧ nu = 1) → ¬ (mu = 1 ∧ nu = 0) →
      einstein4 g gInv gam dgam mu nu = 0 := fun mu nu hne h01n h10n => by
    have h := einsteinSphTD4_offdiag_zero f f⁻¹ 0 ar 0 br 0 0 arr 0 0 brr r θ mu nu hne h01n h10n
    simpa [g, gInv, gam, dgam, gRN4, gRN4Inv] using h
  refine ⟨fun mu nu => ?_, ⟨hT00, hT11, hT22, hT33⟩, hR0⟩
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
  · have hg00 : gInv 0 0 = -f⁻¹ := by simp [gInv, gRN4Inv, gSphTD4Inv, f]
    have hlhs : einstein4 g gInv gam dgam 0 0 = f * (G * Q ^ 2 / r ^ 4) := by
      calc einstein4 g gInv gam dgam 0 0
          = (-f) * (gInv 0 0 * einstein4 g gInv gam dgam 0 0) := by
              rw [hg00]; field_simp [hf0]
        _ = (-f) * (-(G * Q ^ 2 / r ^ 4)) := by rw [hm0]
        _ = f * (G * Q ^ 2 / r ^ 4) := by ring
    have hrhs : maxwellTEM4 g gInv (F_RN Q r) 0 0 = f * (Q ^ 2 / (8 * Real.pi * r ^ 4)) := by
      calc maxwellTEM4 g gInv (F_RN Q r) 0 0
          = (-f) * (gInv 0 0 * maxwellTEM4 g gInv (F_RN Q r) 0 0) := by
              rw [hg00]; field_simp [hf0]
        _ = (-f) * (-(Q ^ 2 / (8 * Real.pi * r ^ 4))) := by rw [hT00]
        _ = f * (Q ^ 2 / (8 * Real.pi * r ^ 4)) := by ring
    rw [hlhs, hrhs]; field_simp [hpi]
  · rw [h01]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 0 2 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 0 3 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [h10]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · have hg11 : gInv 1 1 = f := by simp [gInv, gRN4Inv, gSphTD4Inv, f]
    have hlhs : einstein4 g gInv gam dgam 1 1 = -(G * Q ^ 2 / r ^ 4) / f := by
      calc einstein4 g gInv gam dgam 1 1
          = f⁻¹ * (gInv 1 1 * einstein4 g gInv gam dgam 1 1) := by
              rw [hg11]; field_simp [hf0]
        _ = f⁻¹ * (-(G * Q ^ 2 / r ^ 4)) := by rw [hm1]
        _ = -(G * Q ^ 2 / r ^ 4) / f := by ring
    have hrhs : maxwellTEM4 g gInv (F_RN Q r) 1 1 = -(Q ^ 2 / (8 * Real.pi * r ^ 4)) / f := by
      calc maxwellTEM4 g gInv (F_RN Q r) 1 1
          = f⁻¹ * (gInv 1 1 * maxwellTEM4 g gInv (F_RN Q r) 1 1) := by
              rw [hg11]; field_simp [hf0]
        _ = f⁻¹ * (-(Q ^ 2 / (8 * Real.pi * r ^ 4))) := by rw [hT11]
        _ = -(Q ^ 2 / (8 * Real.pi * r ^ 4)) / f := by ring
    rw [hlhs, hrhs]; field_simp [hf0, hpi]
  · rw [hoff 1 2 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 1 3 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 2 0 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 2 1 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · have hg22 : gInv 2 2 = (r ^ 2)⁻¹ := by simp [gInv, gRN4Inv, gSphTD4Inv]
    have hlhs : einstein4 g gInv gam dgam 2 2 = r ^ 2 * (G * Q ^ 2 / r ^ 4) := by
      calc einstein4 g gInv gam dgam 2 2 = r ^ 2 * (gInv 2 2 * einstein4 g gInv gam dgam 2 2) := by
            rw [hg22]; field_simp [hr]
        _ = r ^ 2 * (G * Q ^ 2 / r ^ 4) := by rw [hm2]
    have hrhs : maxwellTEM4 g gInv (F_RN Q r) 2 2 = r ^ 2 * (Q ^ 2 / (8 * Real.pi * r ^ 4)) := by
      calc maxwellTEM4 g gInv (F_RN Q r) 2 2 =
            r ^ 2 * (gInv 2 2 * maxwellTEM4 g gInv (F_RN Q r) 2 2) := by rw [hg22]; field_simp [hr]
        _ = r ^ 2 * (Q ^ 2 / (8 * Real.pi * r ^ 4)) := by rw [hT22]
    rw [hlhs, hrhs]; field_simp [hpi]
  · rw [hoff 2 3 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 3 0 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 3 1 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · rw [hoff 3 2 (by decide) (by simp) (by simp)]
    simp [maxwellTEM4, g, gInv, gRN4, gRN4Inv, gSphTD4, gSphTD4Inv, F_RN, Fin.sum_univ_four]
  · have hg33 : gInv 3 3 = (r ^ 2 * Real.sin θ ^ 2)⁻¹ := by simp [gInv, gRN4Inv, gSphTD4Inv]
    have hlhs : einstein4 g gInv gam dgam 3 3 = (r ^ 2 * Real.sin θ ^ 2) * (G * Q ^ 2 / r ^ 4) := by
      calc einstein4 g gInv gam dgam 3 3 =
            (r ^ 2 * Real.sin θ ^ 2) * (gInv 3 3 * einstein4 g gInv gam dgam 3 3) := by
              rw [hg33]; field_simp [hr, hs]
        _ = (r ^ 2 * Real.sin θ ^ 2) * (G * Q ^ 2 / r ^ 4) := by rw [hm3]
    have hrhs : maxwellTEM4 g gInv (F_RN Q r) 3 3 =
        (r ^ 2 * Real.sin θ ^ 2) * (Q ^ 2 / (8 * Real.pi * r ^ 4)) := by
      calc maxwellTEM4 g gInv (F_RN Q r) 3 3 =
            (r ^ 2 * Real.sin θ ^ 2) * (gInv 3 3 * maxwellTEM4 g gInv (F_RN Q r) 3 3) := by
              rw [hg33]; field_simp [hr, hs]
        _ = (r ^ 2 * Real.sin θ ^ 2) * (Q ^ 2 / (8 * Real.pi * r ^ 4)) := by rw [hT33]
    rw [hlhs, hrhs]; field_simp [hpi]

private lemma rn_horizons_and_smarr {G M Q : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hQ : Q ^ 2 ≤ G * M ^ 2) :
    let rp := rRN_plus G M Q
    let rm := rRN_minus G M Q
    0 < rp ∧ 0 ≤ rm ∧ rp + rm = 2 * G * M ∧ rp * rm = G * Q ^ 2 ∧
    fRN G M Q rp = 0 ∧ (0 < rm → fRN G M Q rm = 0) ∧
    (Q ^ 2 = G * M ^ 2 → kappaRN G M Q = 0 ∧ tempHawkingRN G M Q = 0) ∧
    M = 2 * tempHawkingRN G M Q * entropyRN G M Q + phiRN G M Q * Q := by
  intro rp rm
  have hdisc : 0 ≤ G ^ 2 * M ^ 2 - G * Q ^ 2 := by nlinarith
  have hsq : Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2) ^ 2 = G ^ 2 * M ^ 2 - G * Q ^ 2 :=
    Real.sq_sqrt hdisc
  have hsqrt_le : Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2) ≤ G * M := by
    rw [← Real.sqrt_sq (mul_pos hG hM).le]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Q])
  have hrp_pos : 0 < rp := by
    dsimp [rp, rRN_plus]; linarith [Real.sqrt_nonneg (G ^ 2 * M ^ 2 - G * Q ^ 2), mul_pos hG hM]
  have hrm_nonneg : 0 ≤ rm := by dsimp [rm, rRN_minus]; linarith
  have hsum : rp + rm = 2 * G * M := by dsimp [rp, rm, rRN_plus, rRN_minus]; ring
  have hprod : rp * rm = G * Q ^ 2 := by
    dsimp [rp, rm, rRN_plus, rRN_minus]
    calc (G * M + Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2)) *
          (G * M - Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2))
        = (G * M) ^ 2 - Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2) ^ 2 := by ring
      _ = G ^ 2 * M ^ 2 - (G ^ 2 * M ^ 2 - G * Q ^ 2) := by rw [hsq]; ring
      _ = G * Q ^ 2 := by ring
  have hquad_p : rp ^ 2 - 2 * G * M * rp + G * Q ^ 2 = 0 := by
    calc rp ^ 2 - 2 * G * M * rp + G * Q ^ 2
        = rp ^ 2 - (rp + rm) * rp + rp * rm := by rw [hsum, hprod]
      _ = 0 := by ring
  have hf_p : fRN G M Q rp = 0 := by
    unfold fRN; rw [show rp = rRN_plus G M Q from rfl] at *
    field_simp [hrp_pos.ne']
    linarith [hquad_p]
  have hf_m : 0 < rm → fRN G M Q rm = 0 := by
    intro hrm_pos
    have hquad_m : rm ^ 2 - 2 * G * M * rm + G * Q ^ 2 = 0 := by
      calc rm ^ 2 - 2 * G * M * rm + G * Q ^ 2
          = rm ^ 2 - (rp + rm) * rm + rp * rm := by rw [hsum, hprod]
        _ = 0 := by ring
    unfold fRN; rw [show rm = rRN_minus G M Q from rfl] at *
    field_simp [hrm_pos.ne']
    linarith [hquad_m]
  have hext : Q ^ 2 = G * M ^ 2 → kappaRN G M Q = 0 ∧ tempHawkingRN G M Q = 0 := by
    intro heq
    have hd0 : G ^ 2 * M ^ 2 - G * Q ^ 2 = 0 := by rw [heq]; ring
    have hkap0 : kappaRN G M Q = 0 := by
      simp [kappaRN, rRN_plus, rRN_minus, hd0]
    exact ⟨hkap0, by simp [tempHawkingRN, UnruhEffect.tempUnruh, hkap0]⟩
  have hsmarr : M = 2 * tempHawkingRN G M Q * entropyRN G M Q + phiRN G M Q * Q := by
    simp only [tempHawkingRN, UnruhEffect.tempUnruh, kappaRN, entropyRN, areaRN, phiRN]
    change M = 2 * ((rp - rm) / (2 * rp ^ 2) / (2 * Real.pi)) * (4 * Real.pi * rp ^ 2 / (4 * G)) +
      (Q / rp) * Q
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmain : 2 * rp * M * G = (rp - rm) * rp + 2 * (G * Q ^ 2) := by
      calc 2 * rp * M * G = (2 * G * M) * rp := by ring
        _ = (rp + rm) * rp := by rw [hsum]
        _ = (rp - rm) * rp + 2 * (rp * rm) := by ring
        _ = (rp - rm) * rp + 2 * (G * Q ^ 2) := by rw [hprod]
    field_simp [hrp_pos.ne', hG.ne', hpi]
    linarith [hmain]
  exact ⟨hrp_pos, hrm_nonneg, hsum, hprod, hf_p, hf_m, hext, hsmarr⟩

private lemma rn_first_law_hasDerivAt {G M Q : ℝ} (hG : 0 < G) (hM : 0 < M)
    (hQ : Q ^ 2 ≤ G * M ^ 2) :
    let S := entropyRN G M Q
    let rp := rRN_plus G M Q
    0 < S ∧
    Real.sqrt (G * S / Real.pi) = rp ∧
    M_RN_SJ G S Q = M ∧
    HasDerivAt (fun s => M_RN_SJ G s Q) (tempHawkingRN G M Q) S ∧
    HasDerivAt (fun q => M_RN_SJ G S q) (phiRN G M Q) Q := by
  intro S rp
  obtain ⟨hrp_pos, _, hsum, hprod, _, _, _, _⟩ := rn_horizons_and_smarr hG hM hQ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_eq : S = Real.pi * rp ^ 2 / G := by
    dsimp [S, entropyRN, areaRN, rp]; field_simp [hG.ne']
  have hS_pos : 0 < S := by rw [hS_eq]; positivity
  have hsqrt_rp : Real.sqrt (G * S / Real.pi) = rp := by
    rw [hS_eq, show G * (Real.pi * rp ^ 2 / G) / Real.pi = rp ^ 2 by field_simp [hG.ne', hpi.ne']]
    exact Real.sqrt_sq hrp_pos.le
  have hMRN_eq : M_RN_SJ G S Q = M := by
    have hrp0 : rp ≠ 0 := hrp_pos.ne'
    have hq : rp ^ 2 + G * Q ^ 2 = 2 * G * M * rp := by
      calc rp ^ 2 + G * Q ^ 2 = rp ^ 2 + rp * rRN_minus G M Q := by rw [hprod]
        _ = rp * (rp + rRN_minus G M Q) := by ring
        _ = rp * (2 * G * M) := by rw [hsum]
        _ = 2 * G * M * rp := by ring
    calc M_RN_SJ G S Q
        = ((Real.pi * rp ^ 2 / G) / Real.pi + Q ^ 2) / (2 * rp) := by
            dsimp [M_RN_SJ]; rw [hsqrt_rp, hS_eq]
      _ = (rp ^ 2 + G * Q ^ 2) / (2 * G * rp) := by
            field_simp [hG.ne', hpi.ne', hrp0]
      _ = (2 * G * M * rp) / (2 * G * rp) := by rw [hq]
      _ = M := by field_simp [hG.ne', hrp0]
  have hdS : HasDerivAt (fun s => M_RN_SJ G s Q) (tempHawkingRN G M Q) S := by
    have hrew : ∀ s : ℝ, 0 < s →
        M_RN_SJ G s Q =
          (1 / (2 * Real.sqrt (Real.pi * G))) * Real.sqrt s +
          (Q ^ 2 * Real.sqrt Real.pi / (2 * Real.sqrt G)) * (Real.sqrt s)⁻¹ := by
      intro s hs
      have hs_nn : 0 ≤ s := hs.le
      have hrw : Real.sqrt (G * s / Real.pi) =
          Real.sqrt G * Real.sqrt s / Real.sqrt Real.pi := by
        rw [mul_div_assoc, Real.sqrt_mul hG.le, Real.sqrt_div hs_nn]; ring
      have hpg : Real.sqrt (Real.pi * G) = Real.sqrt Real.pi * Real.sqrt G :=
        Real.sqrt_mul hpi.le G
      have h1 : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG).ne'
      have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have h3 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      have hs_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_nn
      have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
      have ht1 : (s / Real.pi) / (2 * (Real.sqrt G * Real.sqrt s / Real.sqrt Real.pi)) =
          (1 / (2 * (Real.sqrt Real.pi * Real.sqrt G))) * Real.sqrt s := by
        calc (s / Real.pi) / (2 * (Real.sqrt G * Real.sqrt s / Real.sqrt Real.pi))
            = (Real.sqrt s ^ 2 / Real.sqrt Real.pi ^ 2) /
                (2 * (Real.sqrt G * Real.sqrt s / Real.sqrt Real.pi)) := by
                  rw [hs_sq, hpi_sq]
          _ = (1 / (2 * (Real.sqrt Real.pi * Real.sqrt G))) * Real.sqrt s := by
                field_simp [h1, h2, h3]
      have ht2 : Q ^ 2 / (2 * (Real.sqrt G * Real.sqrt s / Real.sqrt Real.pi)) =
          (Q ^ 2 * Real.sqrt Real.pi / (2 * Real.sqrt G)) * (Real.sqrt s)⁻¹ := by
        field_simp [h1, h2, h3]
      dsimp [M_RN_SJ]
      rw [hrw, hpg, add_div, ht1, ht2]
    have hev : (fun s => M_RN_SJ G s Q) =ᶠ[nhds S]
        (fun s => (1 / (2 * Real.sqrt (Real.pi * G))) * Real.sqrt s +
          (Q ^ 2 * Real.sqrt Real.pi / (2 * Real.sqrt G)) * (Real.sqrt s)⁻¹) := by
      filter_upwards [eventually_gt_nhds hS_pos] with s hs using hrew s hs
    have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt S)) S :=
      (hasDerivAt_id S).sqrt hS_pos.ne'
    have hsqrt_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
    have hinv_d : HasDerivAt (fun s => (Real.sqrt s)⁻¹)
        (-(1 / (2 * Real.sqrt S)) / Real.sqrt S ^ 2) S :=
      hsqrt_d.inv hsqrt_ne
    have hcomb := (hsqrt_d.const_mul (1 / (2 * Real.sqrt (Real.pi * G)))).fun_add
      (hinv_d.const_mul (Q ^ 2 * Real.sqrt Real.pi / (2 * Real.sqrt G)))
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    have hsqrt_S_rp : Real.sqrt S = rp * Real.sqrt (Real.pi / G) := by
      rw [hS_eq, show Real.pi * rp ^ 2 / G = rp ^ 2 * (Real.pi / G) by ring,
        Real.sqrt_mul (sq_nonneg rp), Real.sqrt_sq hrp_pos.le]
    have h1 : Real.sqrt G ≠ 0 := (Real.sqrt_pos.mpr hG).ne'
    have h2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hS_sq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_pos.le
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    have hgp : G * Q ^ 2 = rp * rRN_minus G M Q := hprod.symm
    simp only [tempHawkingRN, UnruhEffect.tempUnruh, kappaRN]
    change (1 / (2 * Real.sqrt (Real.pi * G))) * (1 / (2 * Real.sqrt S)) +
      (Q ^ 2 * Real.sqrt Real.pi / (2 * Real.sqrt G)) * (-(1 / (2 * Real.sqrt S)) / Real.sqrt S ^ 2) =
      (rp - rRN_minus G M Q) / (2 * rp ^ 2) / (2 * Real.pi)
    rw [hS_sq, hsqrt_S_rp, hS_eq, Real.sqrt_mul hpi.le,
      show Real.sqrt (Real.pi / G) = Real.sqrt Real.pi / Real.sqrt G from Real.sqrt_div hpi.le G]
    have ht1 : (1 / (2 * (Real.sqrt Real.pi * Real.sqrt G))) *
        (1 / (2 * (rp * (Real.sqrt Real.pi / Real.sqrt G)))) = 1 / (4 * Real.pi * rp) := by
      field_simp [h1, h2, hG.ne', hpi.ne', hrp_pos.ne']
      rw [hpi_sq]; ring
    have ht2 : (Q ^ 2 * Real.sqrt Real.pi / (2 * Real.sqrt G)) *
        (-(1 / (2 * (rp * (Real.sqrt Real.pi / Real.sqrt G)))) / (Real.pi * rp ^ 2 / G)) =
        -(G * Q ^ 2 / (4 * Real.pi * rp ^ 3)) := by
      field_simp [h1, h2, hG.ne', hpi.ne', hrp_pos.ne']
      ring
    rw [ht1, ht2, hgp]
    field_simp [hpi.ne', hrp_pos.ne']; ring
  have hdQ : HasDerivAt (fun q => M_RN_SJ G S q) (phiRN G M Q) Q := by
    have hid : HasDerivAt (fun q : ℝ => q) 1 Q := hasDerivAt_id Q
    have hnum : HasDerivAt (fun q => S / Real.pi + q ^ 2) (2 * Q) Q :=
      ((hid.fun_pow 2).const_add (S / Real.pi)).congr_deriv (by simp [Nat.cast_ofNat])
    refine ((hnum.div_const (2 * Real.sqrt (G * S / Real.pi)))).congr_deriv ?_
    rw [hsqrt_rp]; dsimp [phiRN, rp]; field_simp [hrp_pos.ne']
  exact ⟨hS_pos, hsqrt_rp, hMRN_eq, hdS, hdQ⟩

/-! ### §1.2 Birkhoff's Uniqueness Theorem (`CRY-148`) -/

/-- A `C^2` time-dependent spherically symmetric metric ansatz on an exterior domain `ℝ x (r_0, ∞)`
(`r_0 >= 0`, covering any positive-mass Schwarzschild exterior `r_0 = 2 G M`) satisfying vacuum
Einstein `G_{01} = G_0^0 = G_1^1 = 0` at a non-polar angle `sin theta != 0` forces staticity
`beta_t = 0`, Schwarzschild spatial curvature `exp(-2 beta(t, r)) = 1 - C / r`, and pure time-gauge
lapse `alpha(t, r) = -beta(0, r) + f(t)`; conversely, ANY `C^2` oscillating time gauge `f(t)` leaves
all `16` Einstein components identically zero (zero monopole GW). -/
private lemma birkhoff_uniqueness :
    ∀ (r0 : ℝ) (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr : ℝ → ℝ → ℝ) (θ : ℝ),
      0 ≤ r0 → Real.sin θ ≠ 0 →
      (∀ t r : ℝ, r0 < r →
        HasDerivAt (fun s => β s r) (β_t t r) t ∧
        HasDerivAt (fun ρ => α t ρ) (α_r t r) r ∧
        HasDerivAt (fun ρ => β t ρ) (β_r t r) r) →
      (∀ t r : ℝ, r0 < r →
        let e2a := Real.exp (2 * α t r)
        let e2b := Real.exp (2 * β t r)
        let gam := gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ
        let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
          (α_tt t r) (α_tr t r) (α_rr t r) (β_tt t r) (β_tr t r) (β_rr t r) r θ
        let g := gSphTD4 e2a e2b r θ
        let gInv := gSphTD4Inv e2a e2b r θ
        einstein4 g gInv gam dgam 0 1 = 0 ∧
        gInv 0 0 * einstein4 g gInv gam dgam 0 0 = 0 ∧
        gInv 1 1 * einstein4 g gInv gam dgam 1 1 = 0) →
      (∀ t r : ℝ, r0 < r → β t r = β 0 r) ∧
      (∃ C : ℝ, ∀ t r : ℝ, r0 < r → Real.exp (-2 * β t r) = 1 - C / r) ∧
      (∃ f : ℝ → ℝ, ∀ t r : ℝ, r0 < r →
        α t r = -β 0 r + f t ∧
        Real.exp (2 * α t r) = Real.exp (2 * f t) * Real.exp (-2 * β 0 r)) := by
  intro r0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr θ hr0_nn hsin hder hvac
  have hbt_zero : ∀ t r : ℝ, r0 < r → β_t t r = 0 := by
    intro t r hr
    have hr_pos : 0 < r := lt_of_le_of_lt hr0_nn hr
    have h01 := (hvac t r hr).1
    rw [einsteinSphTD4_01 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Real.exp_ne_zero _) (Real.exp_ne_zero _) hr_pos.ne' hsin] at h01
    have h2r : (2 / r : ℝ) ≠ 0 := div_ne_zero two_ne_zero hr_pos.ne'
    exact (mul_eq_zero.mp h01).resolve_left h2r
  have hβ_stat : ∀ t r : ℝ, r0 < r → β t r = β 0 r := by
    intro t r hr
    refine const_all_of_hasDerivAt_zero (f := fun s => β s r) (fun s => ?_) t 0
    simpa [hbt_zero s r hr] using (hder s r hr).1
  have h_const_r : ∀ r : ℝ, r0 < r →
      HasDerivAt (fun ρ => ρ * (1 - Real.exp (-2 * β 0 ρ))) 0 r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt hr0_nn hr
    have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 r := hasDerivAt_id r
    have hexp : HasDerivAt (fun ρ => 1 - Real.exp (-2 * β 0 ρ))
        (2 * β_r 0 r * Real.exp (-2 * β 0 r)) r := by
      have h1 := ((hder 0 r hr).2.2.const_mul (-2)).exp.const_sub 1
      refine h1.congr_deriv ?_
      ring
    have hmul := hid.fun_mul hexp
    have hG00 := (hvac 0 r hr).2.1
    rw [einsteinSphTD4_mixed_00 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Real.exp_ne_zero _) (Real.exp_ne_zero _) hr_pos.ne' hsin] at hG00
    have hexp_inv : (Real.exp (2 * β 0 r))⁻¹ = Real.exp (-2 * β 0 r) := by
      rw [← Real.exp_neg]; ring_nf
    rw [hexp_inv] at hG00
    have hr0 :
        1 * (1 - Real.exp (-2 * β 0 r)) + r * (2 * β_r 0 r * Real.exp (-2 * β 0 r)) = 0 := by
      have hzero : -(r ^ 2) * (-(Real.exp (-2 * β 0 r)) * (2 * β_r 0 r / r - 1 / r ^ 2) - 1 / r ^ 2) = 0 := by
        rw [hG00]; ring
      have hexp_eq : Real.exp (-(2 * β 0 r)) = Real.exp (-2 * β 0 r) := by ring_nf
      field_simp [hr_pos.ne'] at hzero
      rw [hexp_eq] at hzero
      linarith
    exact hmul.congr_deriv hr0
  let r_ref : ℝ := r0 + 1
  have hr_ref : r0 < r_ref := lt_add_one r0
  let C : ℝ := r_ref * (1 - Real.exp (-2 * β 0 r_ref))
  have hC : ∀ t r : ℝ, r0 < r → Real.exp (-2 * β t r) = 1 - C / r := by
    intro t r hr
    have hr_pos : 0 < r := lt_of_le_of_lt hr0_nn hr
    rw [hβ_stat t r hr]
    have heq := const_on_Ioi_of_hasDerivAt_zero h_const_r hr hr_ref
    change r * (1 - Real.exp (-2 * β 0 r)) = C at heq
    field_simp [hr_pos.ne'] at heq ⊢
    linarith
  have harbr : ∀ t r : ℝ, r0 < r → α_r t r + β_r t r = 0 := by
    intro t r hr
    have hr_pos : 0 < r := lt_of_le_of_lt hr0_nn hr
    have ⟨_, hG00, hG11⟩ := hvac t r hr
    rw [einsteinSphTD4_mixed_00 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Real.exp_ne_zero _) (Real.exp_ne_zero _) hr_pos.ne' hsin] at hG00
    rw [einsteinSphTD4_mixed_11 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Real.exp_ne_zero _) (Real.exp_ne_zero _) hr_pos.ne' hsin] at hG11
    have hsub : (Real.exp (2 * β t r))⁻¹ * (2 * α_r t r / r + 1 / r ^ 2) - 1 / r ^ 2 -
        (-(Real.exp (2 * β t r))⁻¹ * (2 * β_r t r / r - 1 / r ^ 2) - 1 / r ^ 2) = 0 := by
      linarith
    have hfac : (2 / r * (Real.exp (2 * β t r))⁻¹) * (α_r t r + β_r t r) = 0 := by
      calc (2 / r * (Real.exp (2 * β t r))⁻¹) * (α_r t r + β_r t r)
          = (Real.exp (2 * β t r))⁻¹ * (2 * α_r t r / r + 1 / r ^ 2) - 1 / r ^ 2 -
              (-(Real.exp (2 * β t r))⁻¹ * (2 * β_r t r / r - 1 / r ^ 2) - 1 / r ^ 2) := by ring
        _ = 0 := hsub
    have hnz : (2 / r * (Real.exp (2 * β t r))⁻¹) ≠ 0 :=
      mul_ne_zero (div_ne_zero two_ne_zero hr_pos.ne') (inv_ne_zero (Real.exp_ne_zero _))
    exact (mul_eq_zero.mp hfac).resolve_left hnz
  let f : ℝ → ℝ := fun t => α t r_ref + β 0 r_ref
  have hf : ∀ t r : ℝ, r0 < r →
      α t r = -β 0 r + f t ∧
      Real.exp (2 * α t r) = Real.exp (2 * f t) * Real.exp (-2 * β 0 r) := by
    intro t r hr
    have hab_r : ∀ ρ : ℝ, r0 < ρ → HasDerivAt (fun x => α t x + β t x) 0 ρ := by
      intro ρ hρ
      have hsumd := (hder t ρ hρ).2.1.fun_add (hder t ρ hρ).2.2
      rwa [harbr t ρ hρ] at hsumd
    have hconst := const_on_Ioi_of_hasDerivAt_zero hab_r hr hr_ref
    rw [hβ_stat t r hr, hβ_stat t r_ref hr_ref] at hconst
    have hα : α t r = -β 0 r + f t := by dsimp [f]; linarith
    refine ⟨hα, ?_⟩
    rw [hα, show 2 * (-β 0 r + f t) = 2 * f t + -2 * β 0 r by ring, Real.exp_add]
  exact ⟨hβ_stat, ⟨C, hC⟩, ⟨f, hf⟩⟩

private lemma birkhoff_timegauge_converse :
    ∀ (G M : ℝ) (f f' f'' : ℝ → ℝ) (t r θ : ℝ),
      0 < r → r ≠ 2 * G * M → Real.sin θ ≠ 0 →
      let ψ := 1 - 2 * G * M / r
      let e2a := Real.exp (2 * f t) * ψ
      let e2b := ψ⁻¹
      let ψ' := 2 * G * M / r ^ 2
      let ψ'' := -(4 * G * M / r ^ 3)
      let ar := ψ' / (2 * ψ)
      let br := -ar
      let arr := (ψ * ψ'' - ψ' ^ 2) / (2 * ψ ^ 2)
      let brr := -arr
      let gam := gammaSphTD4 e2a e2b (f' t) ar 0 br r θ
      let dgam := dgammaSphTD4 e2a e2b (f' t) ar 0 br (f'' t) 0 arr 0 0 brr r θ
      ∀ mu nu : Fin 4, einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam mu nu = 0 := by
  intro G M f f' f'' t r θ hr hneq hsin ψ e2a e2b ψ' ψ'' ar br arr brr gam dgam mu nu
  have hpsi : ψ ≠ 0 := by
    dsimp [ψ]; intro h0; apply hneq; field_simp [hr.ne'] at h0; linarith
  have ha : e2a ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hpsi
  have hb : e2b ≠ 0 := inv_ne_zero hpsi
  have h01 : einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 0 1 = 0 := by
    rw [einsteinSphTD4_01 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr.ne' hsin]; ring
  have h10 : einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 1 0 = 0 := by
    rw [einsteinSphTD4_10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr.ne' hsin]; ring
  have hm0 : gSphTD4Inv e2a e2b r θ 0 0 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 0 0 = 0 := by
    rw [einsteinSphTD4_mixed_00 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr.ne' hsin]
    simp only [e2b, inv_inv, br, ar, ψ, ψ']
    field_simp [hpsi, hr.ne']; all_goals ring
  have hm1 : gSphTD4Inv e2a e2b r θ 1 1 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 1 1 = 0 := by
    rw [einsteinSphTD4_mixed_11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr.ne' hsin]
    simp only [e2b, inv_inv, ar, ψ, ψ']
    field_simp [hpsi, hr.ne']; all_goals ring
  have hm2 : gSphTD4Inv e2a e2b r θ 2 2 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 2 2 = 0 := by
    rw [einsteinSphTD4_mixed_22 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr.ne' hsin]
    simp only [e2b, inv_inv, arr, ar, br, ψ, ψ', ψ'']
    field_simp [hpsi, hr.ne']; all_goals ring
  have hm3 : gSphTD4Inv e2a e2b r θ 3 3 *
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam 3 3 = 0 := by
    rw [einsteinSphTD4_mixed_33 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr.ne' hsin]
    simp only [e2b, inv_inv, arr, ar, br, ψ, ψ', ψ'']
    field_simp [hpsi, hr.ne']; all_goals ring
  rcases fin4_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases nu with rfl | rfl | rfl | rfl
  · have hg00 : gSphTD4Inv e2a e2b r θ 0 0 = -e2a⁻¹ := by simp [gSphTD4Inv]
    rw [hg00] at hm0
    exact (mul_eq_zero.mp hm0).resolve_left (neg_ne_zero.mpr (inv_ne_zero ha))
  · exact h01
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 2 (by decide) (by simp) (by simp)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 3 (by decide) (by simp) (by simp)
  · exact h10
  · have hg11 : gSphTD4Inv e2a e2b r θ 1 1 = e2b⁻¹ := by simp [gSphTD4Inv]
    rw [hg11] at hm1
    exact (mul_eq_zero.mp hm1).resolve_left (inv_ne_zero hb)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 2 (by decide) (by simp) (by simp)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 3 (by decide) (by simp) (by simp)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2 0 (by decide) (by simp) (by simp)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2 1 (by decide) (by simp) (by simp)
  · have hg22 : gSphTD4Inv e2a e2b r θ 2 2 = (r ^ 2)⁻¹ := by simp [gSphTD4Inv]
    rw [hg22] at hm2
    exact (mul_eq_zero.mp hm2).resolve_left (inv_ne_zero (pow_ne_zero 2 hr.ne'))
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 2 3 (by decide) (by simp) (by simp)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3 0 (by decide) (by simp) (by simp)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3 1 (by decide) (by simp) (by simp)
  · exact einsteinSphTD4_offdiag_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ 3 2 (by decide) (by simp) (by simp)
  · have hg33 : gSphTD4Inv e2a e2b r θ 3 3 = (r ^ 2 * Real.sin θ ^ 2)⁻¹ := by simp [gSphTD4Inv]
    rw [hg33] at hm3
    exact (mul_eq_zero.mp hm3).resolve_left
      (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin)))

/-! ### §1.3 Kerr Horizon Geometry, Thermodynamics, & Lense-Thirring (`CRY-146`, `CRY-073`) -/

/-- Kerr Boyer-Lindquist horizon function `Delta(r) = r^2 - 2 G M r + a^2`. -/
noncomputable def deltaKerr (G M a r : ℝ) : ℝ :=
  r ^ 2 - 2 * G * M * r + a ^ 2

/-- Kerr outer event horizon `r_+ = G M + sqrt(G^2 M^2 - a^2)`. -/
noncomputable def rKerrPlus (G M a : ℝ) : ℝ :=
  G * M + Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2)

/-- Kerr inner Cauchy horizon `r_- = G M - sqrt(G^2 M^2 - a^2)`. -/
noncomputable def rKerrMinus (G M a : ℝ) : ℝ :=
  G * M - Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2)

/-- Kerr outer static-limit ergosphere radius `r_ergo(theta) = G M + sqrt(G^2 M^2 - a^2 cos^2 theta)`. -/
noncomputable def rKerrErgo (G M a θ : ℝ) : ℝ :=
  G * M + Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2)

/-- Boyer-Lindquist `g_{tt}(r, theta) = -(1 - 2 G M r / (r^2 + a^2 cos^2 theta))`. -/
noncomputable def gttKerrBL (G M a r θ : ℝ) : ℝ :=
  -(1 - 2 * G * M * r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2))

/-- Kerr horizon angular velocity `Omega_H = a / (r_+^2 + a^2)`. -/
noncomputable def omegaHKerr (G M a : ℝ) : ℝ :=
  a / (rKerrPlus G M a ^ 2 + a ^ 2)

/-- Kerr horizon area `A_K = 4 pi (r_+^2 + a^2)`. -/
noncomputable def areaKerr (G M a : ℝ) : ℝ :=
  4 * Real.pi * (rKerrPlus G M a ^ 2 + a ^ 2)

/-- Kerr surface gravity `kappa_K = (r_+ - r_-) / (2 (r_+^2 + a^2))`. -/
noncomputable def kappaKerr (G M a : ℝ) : ℝ :=
  (rKerrPlus G M a - rKerrMinus G M a) / (2 * (rKerrPlus G M a ^ 2 + a ^ 2))

/-- Kerr Hawking temperature `T_H = kappa_K / (2 pi)`. -/
noncomputable def tempHKerr (G M a : ℝ) : ℝ :=
  UnruhEffect.tempUnruh (kappaKerr G M a)

/-- Kerr Bekenstein-Hawking entropy `S_K = A_K / (4 G)`. -/
noncomputable def entropyKerr (G M a : ℝ) : ℝ :=
  areaKerr G M a / (4 * G)

/-- Kerr Smarr-Christodoulou irreducible-mass formula `M(G, S, J) = sqrt(S / (4 pi G) + pi J^2 / (G S))`. -/
noncomputable def M_Kerr_SJ (G S J : ℝ) : ℝ :=
  Real.sqrt (S / (4 * Real.pi * G) + Real.pi * J ^ 2 / (G * S))

private lemma kerr_horizons_smarr_and_ergo {G M a θ : ℝ} (hG : 0 < G) (hM : 0 < M)
    (ha : a ^ 2 ≤ G ^ 2 * M ^ 2) :
    let rp := rKerrPlus G M a
    let rm := rKerrMinus G M a
    let re := rKerrErgo G M a θ
    0 < rp ∧ 0 ≤ rm ∧ deltaKerr G M a rp = 0 ∧ deltaKerr G M a rm = 0 ∧
    rp ^ 2 + a ^ 2 = 2 * G * M * rp ∧
    rp ≤ re ∧
    (a ≠ 0 → Real.sin θ ≠ 0 → rp < re) ∧
    (0 < re → gttKerrBL G M a re θ = 0) ∧
    omegaHKerr G M a = a / (2 * G * M * rp) ∧
    areaKerr G M a = 8 * Real.pi * G * M * rp ∧
    (|a| = G * M → kappaKerr G M a = 0 ∧ tempHKerr G M a = 0) ∧
    M = 2 * tempHKerr G M a * entropyKerr G M a + 2 * omegaHKerr G M a * (M * a) := by
  intro rp rm re
  have hdisc : 0 ≤ G ^ 2 * M ^ 2 - a ^ 2 := by linarith
  have hsq : Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2) ^ 2 = G ^ 2 * M ^ 2 - a ^ 2 :=
    Real.sq_sqrt hdisc
  have hrp_pos : 0 < rp := by
    dsimp [rp, rKerrPlus]; linarith [Real.sqrt_nonneg (G ^ 2 * M ^ 2 - a ^ 2), mul_pos hG hM]
  have hsqrt_le : Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2) ≤ G * M := by
    rw [← Real.sqrt_sq (mul_pos hG hM).le]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have hrm_nonneg : 0 ≤ rm := by dsimp [rm, rKerrMinus]; linarith
  have hsum : rp + rm = 2 * G * M := by dsimp [rp, rm, rKerrPlus, rKerrMinus]; ring
  have hprod : rp * rm = a ^ 2 := by
    dsimp [rp, rm, rKerrPlus, rKerrMinus]
    calc (G * M + Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2)) *
          (G * M - Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2))
        = (G * M) ^ 2 - Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2) ^ 2 := by ring
      _ = a ^ 2 := by rw [hsq]; ring
  have hdp : deltaKerr G M a rp = 0 := by
    unfold deltaKerr
    calc rp ^ 2 - 2 * G * M * rp + a ^ 2
        = rp ^ 2 - (rp + rm) * rp + rp * rm := by rw [hsum, hprod]
      _ = 0 := by ring
  have hdm : deltaKerr G M a rm = 0 := by
    unfold deltaKerr
    calc rm ^ 2 - 2 * G * M * rm + a ^ 2
        = rm ^ 2 - (rp + rm) * rm + rp * rm := by rw [hsum, hprod]
      _ = 0 := by ring
  have hrp_sq : rp ^ 2 + a ^ 2 = 2 * G * M * rp := by unfold deltaKerr at hdp; linarith
  have hcos_le : Real.cos θ ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq θ; linarith [sq_nonneg (Real.sin θ)]
  have hle_ergo : rp ≤ re := by
    dsimp [rp, re, rKerrPlus, rKerrErgo]
    linarith [Real.sqrt_le_sqrt (show G ^ 2 * M ^ 2 - a ^ 2 ≤ G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2 by nlinarith [sq_nonneg a])]
  have hlt_ergo : a ≠ 0 → Real.sin θ ≠ 0 → rp < re := by
    intro ha0 hsin0
    have hcos_lt : Real.cos θ ^ 2 < 1 := by
      have := Real.sin_sq_add_cos_sq θ
      have hsin_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin0
      linarith
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
    have hstrict : G ^ 2 * M ^ 2 - a ^ 2 < G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by
      nlinarith
    dsimp [rp, re, rKerrPlus, rKerrErgo]
    linarith [Real.sqrt_lt_sqrt hdisc hstrict]
  have hgtt0 : 0 < re → gttKerrBL G M a re θ = 0 := by
    intro hre_pos
    have hed : 0 ≤ G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg (Real.cos θ)]
    have hesq : Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2) ^ 2 =
        G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := Real.sq_sqrt hed
    have hre_quad : re ^ 2 + a ^ 2 * Real.cos θ ^ 2 = 2 * G * M * re := by
      dsimp [re, rKerrErgo]
      calc (G * M + Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2)) ^ 2 + a ^ 2 * Real.cos θ ^ 2
          = G ^ 2 * M ^ 2 + 2 * G * M * Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2) +
              Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2) ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by ring
        _ = 2 * G * M * (G * M + Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2 * Real.cos θ ^ 2)) := by
            rw [hesq]; ring
    have hden_pos : 0 < re ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
      linarith [sq_pos_of_pos hre_pos, mul_nonneg (sq_nonneg a) (sq_nonneg (Real.cos θ))]
    unfold gttKerrBL
    rw [hre_quad, div_self (by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hG hM)) hre_pos]),
      sub_self, neg_zero]
  have hom : omegaHKerr G M a = a / (2 * G * M * rp) := by
    unfold omegaHKerr; change a / (rp ^ 2 + a ^ 2) = a / (2 * G * M * rp); rw [hrp_sq]
  have hA : areaKerr G M a = 8 * Real.pi * G * M * rp := by
    unfold areaKerr; change 4 * Real.pi * (rp ^ 2 + a ^ 2) = 8 * Real.pi * G * M * rp
    rw [hrp_sq]; ring
  have hext : |a| = G * M → kappaKerr G M a = 0 ∧ tempHKerr G M a = 0 := by
    intro heq
    have ha2 : a ^ 2 = G ^ 2 * M ^ 2 := by
      calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
        _ = (G * M) ^ 2 := by rw [heq]
        _ = G ^ 2 * M ^ 2 := by ring
    have hd0 : G ^ 2 * M ^ 2 - a ^ 2 = 0 := by rw [ha2]; ring
    have hk0 : kappaKerr G M a = 0 := by simp [kappaKerr, rKerrPlus, rKerrMinus, hd0]
    exact ⟨hk0, by simp [tempHKerr, UnruhEffect.tempUnruh, hk0]⟩
  have hsmarr : M = 2 * tempHKerr G M a * entropyKerr G M a + 2 * omegaHKerr G M a * (M * a) := by
    simp only [tempHKerr, UnruhEffect.tempUnruh, kappaKerr, entropyKerr, areaKerr, omegaHKerr]
    change M = 2 * ((rp - rm) / (2 * (rp ^ 2 + a ^ 2)) / (2 * Real.pi)) *
      (4 * Real.pi * (rp ^ 2 + a ^ 2) / (4 * G)) + 2 * (a / (rp ^ 2 + a ^ 2)) * (M * a)
    have hden_pos : 0 < rp ^ 2 + a ^ 2 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmain : 2 * G * M ^ 2 * rp = (rp - rm) * M * rp + 2 * M * a ^ 2 := by
      calc 2 * G * M ^ 2 * rp = (2 * G * M) * M * rp := by ring
        _ = (rp + rm) * M * rp := by rw [hsum]
        _ = (rp - rm) * M * rp + 2 * M * (rp * rm) := by ring
        _ = (rp - rm) * M * rp + 2 * M * a ^ 2 := by rw [hprod]
    rw [hrp_sq]
    have hmainG := congrArg (fun x => x * G) hmain
    field_simp [hden_pos.ne', hrp_pos.ne', hG.ne', hM.ne', hpi]
    linarith [hmainG]
  exact ⟨hrp_pos, hrm_nonneg, hdp, hdm, hrp_sq, hle_ergo, hlt_ergo, hgtt0, hom, hA, hext, hsmarr⟩

private lemma kerr_first_law_hasDerivAt {G M a : ℝ} (hG : 0 < G) (hM : 0 < M)
    (ha : a ^ 2 ≤ G ^ 2 * M ^ 2) :
    let J := M * a
    let S := entropyKerr G M a
    0 < S ∧
    M_Kerr_SJ G S J = M ∧
    HasDerivAt (fun s => M_Kerr_SJ G s J) (tempHKerr G M a) S ∧
    HasDerivAt (fun j => M_Kerr_SJ G S j) (omegaHKerr G M a) J := by
  intro J S
  obtain ⟨hrp_pos, _, _, _, hrp_sq, _, _, _, hom, hA, _, _⟩ :=
    kerr_horizons_smarr_and_ergo (θ := 0) hG hM ha
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_eq : S = 2 * Real.pi * M * rKerrPlus G M a := by
    dsimp [S, entropyKerr]; rw [hA]; field_simp [hG.ne']; ring
  have hS_pos : 0 < S := by rw [hS_eq]; positivity
  have hrad_pos : 0 < S / (4 * Real.pi * G) + Real.pi * J ^ 2 / (G * S) := by positivity
  have hprod : rKerrPlus G M a * rKerrMinus G M a = a ^ 2 := by
    dsimp [rKerrPlus, rKerrMinus]
    have hsq := Real.sq_sqrt (show 0 ≤ G ^ 2 * M ^ 2 - a ^ 2 by linarith)
    calc (G * M + Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2)) *
          (G * M - Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2))
        = G ^ 2 * M ^ 2 - Real.sqrt (G ^ 2 * M ^ 2 - a ^ 2) ^ 2 := by ring
      _ = a ^ 2 := by rw [hsq]; ring
  have h1 : S / (4 * Real.pi * G) = M * rKerrPlus G M a / (2 * G) := by
    rw [hS_eq]; field_simp [hG.ne', hpi.ne']; ring
  have h2 : Real.pi * J ^ 2 / (G * S) = M * a ^ 2 / (2 * G * rKerrPlus G M a) := by
    rw [hS_eq]; dsimp [J]; field_simp [hG.ne', hpi.ne', hM.ne', hrp_pos.ne']
  have hrad_eq : S / (4 * Real.pi * G) + Real.pi * J ^ 2 / (G * S) = M ^ 2 := by
    rw [h1, h2]
    have hcomb : M * rKerrPlus G M a / (2 * G) + M * a ^ 2 / (2 * G * rKerrPlus G M a) =
        M * (rKerrPlus G M a ^ 2 + a ^ 2) / (2 * G * rKerrPlus G M a) := by
      field_simp [hG.ne', hrp_pos.ne']
    rw [hcomb, hrp_sq]
    field_simp [hG.ne', hrp_pos.ne']
  have hM_eq : M_Kerr_SJ G S J = M := by
    dsimp [M_Kerr_SJ]
    rw [hrad_eq, Real.sqrt_sq hM.le]
  have hdS : HasDerivAt (fun s => M_Kerr_SJ G s J) (tempHKerr G M a) S := by
    have harg : HasDerivAt (fun s => s / (4 * Real.pi * G) + Real.pi * J ^ 2 / (G * s))
        (1 / (4 * Real.pi * G) - Real.pi * J ^ 2 / (G * S ^ 2)) S := by
      have h1d : HasDerivAt (fun s => s / (4 * Real.pi * G)) (1 / (4 * Real.pi * G)) S :=
        (hasDerivAt_id S).div_const (4 * Real.pi * G)
      have hs_mul : HasDerivAt (fun s => G * s) G S :=
        ((hasDerivAt_id' S).const_mul G).congr_deriv (mul_one G)
      have h2d : HasDerivAt (fun s => Real.pi * J ^ 2 / (G * s))
          (-(Real.pi * J ^ 2 * G / (G * S) ^ 2)) S := by
        have h := (hasDerivAt_const S (Real.pi * J ^ 2)).fun_div hs_mul (mul_pos hG hS_pos).ne'
        refine h.congr_deriv ?_
        ring
      refine (h1d.fun_add h2d).congr_deriv ?_
      field_simp [hG.ne', hpi.ne', hS_pos.ne']; ring
    refine (harg.sqrt hrad_pos.ne').congr_deriv ?_
    rw [hrad_eq, Real.sqrt_sq hM.le]
    have ht2 : Real.pi * J ^ 2 / (G * S ^ 2) / (2 * M) =
        a ^ 2 / (8 * Real.pi * G * M * rKerrPlus G M a ^ 2) := by
      rw [hS_eq]; dsimp [J]; field_simp [hG.ne', hpi.ne', hM.ne', hrp_pos.ne']; ring
    have hlhs : (1 / (4 * Real.pi * G) - Real.pi * J ^ 2 / (G * S ^ 2)) / (2 * M) =
        (rKerrPlus G M a ^ 2 - a ^ 2) / (8 * Real.pi * G * M * rKerrPlus G M a ^ 2) := by
      rw [sub_div, ht2]
      field_simp [hG.ne', hpi.ne', hM.ne', hrp_pos.ne']; ring
    have hdiff : rKerrPlus G M a ^ 2 - a ^ 2 =
        rKerrPlus G M a * (rKerrPlus G M a - rKerrMinus G M a) := by
      rw [← hprod]; ring
    simp only [tempHKerr, UnruhEffect.tempUnruh, kappaKerr]
    rw [hlhs, hdiff, hrp_sq]
    field_simp [hG.ne', hpi.ne', hM.ne', hrp_pos.ne']; ring
  have hdJ : HasDerivAt (fun j => M_Kerr_SJ G S j) (omegaHKerr G M a) J := by
    have harg : HasDerivAt (fun j => S / (4 * Real.pi * G) + Real.pi * j ^ 2 / (G * S))
        (2 * Real.pi * J / (G * S)) J := by
      have hj2 : HasDerivAt (fun j : ℝ => j ^ 2) (2 * J) J :=
        ((hasDerivAt_id J).fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
      have h2 := ((hj2.const_mul Real.pi).div_const (G * S)).const_add (S / (4 * Real.pi * G))
      refine h2.congr_deriv ?_
      ring
    refine (harg.sqrt hrad_pos.ne').congr_deriv ?_
    rw [hrad_eq, Real.sqrt_sq hM.le, hom, hS_eq]
    dsimp [J]
    field_simp [hG.ne', hpi.ne', hM.ne', hrp_pos.ne']
  exact ⟨hS_pos, hM_eq, hdS, hdJ⟩

/-- Weak-field Kerr gravitomagnetic metric shift `g_{0i} = -2 G (J x r)_i / r^3`. -/
noncomputable def g0_Kerr (G : ℝ) (J x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => -2 * G * (CoulombAndPeierls.cross3 J x i) / (NewtonAndRedshift.rNorm3 x) ^ 3

/-- Exact partial derivative `d_j g_{0k}` of `g0_Kerr`. -/
noncomputable def dg0_Kerr (G : ℝ) (J x : Fin 3 → ℝ) (j k : Fin 3) : ℝ :=
  let r2 := Core.dot3R x x
  let r := NewtonAndRedshift.rNorm3 x
  (-2 * G / r ^ 5) * (r2 * CoulombAndPeierls.cross3 J (Pi.single j (1 : ℝ)) k -
    3 * x j * CoulombAndPeierls.cross3 J x k)

/-- Exact `3D` curl `(nabla x g_0)_i`. -/
def curl3 (dg : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => dg 1 2 - dg 2 1
  | 1 => dg 2 0 - dg 0 2
  | 2 => dg 0 1 - dg 1 0

/-- Exact Lense-Thirring frame-dragging precession vector `Omega_LT = (G / r^5) (3 (J . r) r - r^2 J)`. -/
noncomputable def omegaLT (G : ℝ) (J x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r2 := Core.dot3R x x
  let r := NewtonAndRedshift.rNorm3 x
  fun i => (G / r ^ 5) * (3 * Core.dot3R J x * x i - r2 * J i)

/-- Linearized gravitomagnetic Christoffel connection `Gamma^i_{0j} = (1/2) (d_j g_{0i} - d_i g_{0j})`. -/
noncomputable def gammaLT (G : ℝ) (J x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * (dg0_Kerr G J x j i - dg0_Kerr G J x i j)

private lemma rNorm3_sq {x : Fin 3 → ℝ} :
    NewtonAndRedshift.rNorm3 x ^ 2 = Core.dot3R x x := by
  apply Real.sq_sqrt
  unfold Core.dot3R
  rw [Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma lenseThirring_curl_and_christoffel (G : ℝ) (J x S : Fin 3 → ℝ)
    (hx : NewtonAndRedshift.rNorm3 x ≠ 0) :
    (∑ i : Fin 3, dg0_Kerr G J x i i = 0) ∧
    (∀ i : Fin 3, -(1 / 2 : ℝ) * curl3 (dg0_Kerr G J x) i = omegaLT G J x i) ∧
    (∀ i : Fin 3, -curl3 (dg0_Kerr G J x) i = 2 * omegaLT G J x i) ∧
    (∀ i : Fin 3, -∑ j : Fin 3, gammaLT G J x i j * S j =
      CoulombAndPeierls.cross3 (omegaLT G J x) S i) := by
  have hr2 : NewtonAndRedshift.rNorm3 x ^ 2 = Core.dot3R x x := rNorm3_sq
  have hr5 : NewtonAndRedshift.rNorm3 x ^ 5 ≠ 0 := pow_ne_zero 5 hx
  have hdiv : ∑ i : Fin 3, dg0_Kerr G J x i i = 0 := by
    simp only [dg0_Kerr, CoulombAndPeierls.cross3, Core.dot3R, Fin.sum_univ_three]
    simp; ring
  have hcurl : ∀ i : Fin 3, -(1 / 2 : ℝ) * curl3 (dg0_Kerr G J x) i = omegaLT G J x i := by
    intro i
    fin_cases i <;>
      · simp only [curl3, dg0_Kerr, omegaLT, CoulombAndPeierls.cross3, Core.dot3R,
          Fin.sum_univ_three]
        simp
        have : Core.dot3R x x = NewtonAndRedshift.rNorm3 x ^ 2 := hr2.symm
        dsimp [Core.dot3R] at this; rw [Fin.sum_univ_three] at this
        field_simp [hr5]
        ring
  have hcor : ∀ i : Fin 3, -curl3 (dg0_Kerr G J x) i = 2 * omegaLT G J x i := by
    intro i; linarith [hcurl i]
  have hspin : ∀ i : Fin 3, -∑ j : Fin 3, gammaLT G J x i j * S j =
      CoulombAndPeierls.cross3 (omegaLT G J x) S i := by
    intro i
    fin_cases i <;>
      · simp only [gammaLT, dg0_Kerr, omegaLT, CoulombAndPeierls.cross3, Core.dot3R,
          Fin.sum_univ_three]
        simp
        field_simp [hr5]
        ring
  exact ⟨hdiv, hcurl, hcor, hspin⟩

/-- **Section 1 Theorem (`ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring`):**
1. **`CRY-104` Reissner-Nordstrom:** Full `16`-component electrovacuum `G_{mu nu} = 8 pi G T^{EM}_{mu nu}`,
   `R = 0`, horizons `r_+-`, extremal `T_H(Q^2 = G M^2) = 0`, Smarr `M = 2 T_H S + Phi_H Q`,
   and exact `HasDerivAt` First Law `dM = T_H dS + Phi_H dQ`.
2. **`CRY-148` Birkhoff Uniqueness & Zero Monopole Radiation:** On the `4 x 4` time-dependent
   spherical metric (`gSphTD4` / `koszul4`), `G_{01} = (2/r) beta_t`, vacuum forces `beta_t = 0`,
   `exp(-2 beta) = 1 - C/r`, `alpha = -beta + f(t)`, and arbitrary `C^2` time-gauge oscillations
   `f(t)` leave all `16` Einstein components `= 0`.
3. **`CRY-146` Kerr Horizons, Ergosphere, Smarr & First Law:** Exact Kerr `r_+-`, ergosphere
   `r_ergo >= r_+` (strictly `>` off poles for `a != 0`) with `g_{tt}(r_ergo) = 0`, `Omega_H`,
   `A_K = 4 pi (r_+^2 + a^2)`, extremal `kappa_K = 0`, Kerr Smarr `M = 2 T_H S + 2 Omega_H J`,
   and `HasDerivAt` First Law `dM = T_H dS + Omega_H dJ`.
4. **`CRY-073` Lense-Thirring & `E_{12}` Shift Link:** Weak-field `g_{0i}` (`3` shift components
   paired with the `3` `A_3` `v 11 = 1` shift roots of `E_{12}`) satisfies `div(g_0) = 0`,
   `Omega_LT = -(1/2) curl(g_0)` (`-curl(g_0) = 2 Omega_LT`), and `-Gamma^i_{0j} S_j = (Omega_LT x S)_i`. -/
theorem ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring :
    ((∀ e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ,
        e2a ≠ 0 → e2b ≠ 0 → r ≠ 0 → Real.sin θ ≠ 0 →
        gSphTD4 e2a e2b r θ * gSphTD4Inv e2a e2b r θ = 1 ∧
        (∀ lam mu nu : Fin 4,
          koszul4 (gSphTD4Inv e2a e2b r θ) (dgSphTD4 e2a e2b a_t ar bt br r θ) lam mu nu =
            gammaSphTD4 e2a e2b a_t ar bt br r θ lam mu nu) ∧
        einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
          (gammaSphTD4 e2a e2b a_t ar bt br r θ)
          (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 1 = (2 / r) * bt ∧
        gSphTD4Inv e2a e2b r θ 0 0 *
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
            (gammaSphTD4 e2a e2b a_t ar bt br r θ)
            (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 0 =
          -(e2b⁻¹) * (2 * br / r - 1 / r ^ 2) - 1 / r ^ 2 ∧
        gSphTD4Inv e2a e2b r θ 1 1 *
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
            (gammaSphTD4 e2a e2b a_t ar bt br r θ)
            (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 1 1 -
        gSphTD4Inv e2a e2b r θ 0 0 *
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
            (gammaSphTD4 e2a e2b a_t ar bt br r θ)
            (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 0 =
          (2 / r) * e2b⁻¹ * (ar + br)) ∧
      (∀ G M Q r θ : ℝ, r ≠ 0 → Real.sin θ ≠ 0 → fRN G M Q r ≠ 0 →
        let f := fRN G M Q r
        let f' := fRN' G M Q r
        let f'' := fRN'' G M Q r
        let ar := f' / (2 * f)
        let arr := (f * f'' - f' ^ 2) / (2 * f ^ 2)
        let g := gRN4 G M Q r θ
        let gInv := gRN4Inv G M Q r θ
        let gam := gammaSphTD4 f f⁻¹ 0 ar 0 (-ar) r θ
        let dgam := dgammaSphTD4 f f⁻¹ 0 ar 0 (-ar) 0 0 arr 0 0 (-arr) r θ
        HasDerivAt (fun ρ => fRN G M Q ρ) f' r ∧
        HasDerivAt (fun ρ => fRN' G M Q ρ) f'' r ∧
        (∀ mu nu : Fin 4,
          einstein4 g gInv gam dgam mu nu =
            8 * Real.pi * G * maxwellTEM4 g gInv (F_RN Q r) mu nu) ∧
        gInv 0 0 * maxwellTEM4 g gInv (F_RN Q r) 0 0 = -(Q ^ 2 / (8 * Real.pi * r ^ 4)) ∧
        gInv 2 2 * maxwellTEM4 g gInv (F_RN Q r) 2 2 = Q ^ 2 / (8 * Real.pi * r ^ 4) ∧
        ricciScalar4 gInv (ricci4 gam dgam) = 0) ∧
      (∀ G M Q : ℝ, 0 < G → 0 < M → Q ^ 2 ≤ G * M ^ 2 →
        0 < rRN_plus G M Q ∧ 0 ≤ rRN_minus G M Q ∧
        fRN G M Q (rRN_plus G M Q) = 0 ∧
        (Q ^ 2 = G * M ^ 2 → kappaRN G M Q = 0 ∧ tempHawkingRN G M Q = 0) ∧
        M = 2 * tempHawkingRN G M Q * entropyRN G M Q + phiRN G M Q * Q ∧
        HasDerivAt (fun s => M_RN_SJ G s Q) (tempHawkingRN G M Q) (entropyRN G M Q) ∧
        HasDerivAt (fun q => M_RN_SJ G (entropyRN G M Q) q) (phiRN G M Q) Q)) ∧
    ((∀ (r0 : ℝ) (α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr : ℝ → ℝ → ℝ) (θ : ℝ),
        0 ≤ r0 → Real.sin θ ≠ 0 →
        (∀ t r : ℝ, r0 < r →
          HasDerivAt (fun s => β s r) (β_t t r) t ∧
          HasDerivAt (fun ρ => α t ρ) (α_r t r) r ∧
          HasDerivAt (fun ρ => β t ρ) (β_r t r) r) →
        (∀ t r : ℝ, r0 < r →
          let e2a := Real.exp (2 * α t r)
          let e2b := Real.exp (2 * β t r)
          let gam := gammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r) r θ
          let dgam := dgammaSphTD4 e2a e2b (α_t t r) (α_r t r) (β_t t r) (β_r t r)
            (α_tt t r) (α_tr t r) (α_rr t r) (β_tt t r) (β_tr t r) (β_rr t r) r θ
          let g := gSphTD4 e2a e2b r θ
          let gInv := gSphTD4Inv e2a e2b r θ
          einstein4 g gInv gam dgam 0 1 = 0 ∧
          gInv 0 0 * einstein4 g gInv gam dgam 0 0 = 0 ∧
          gInv 1 1 * einstein4 g gInv gam dgam 1 1 = 0) →
        (∀ t r : ℝ, r0 < r → β t r = β 0 r) ∧
        (∃ C : ℝ, ∀ t r : ℝ, r0 < r → Real.exp (-2 * β t r) = 1 - C / r) ∧
        (∃ f : ℝ → ℝ, ∀ t r : ℝ, r0 < r → α t r = -β 0 r + f t)) ∧
      (∀ (G M : ℝ) (f f' f'' : ℝ → ℝ) (t r θ : ℝ),
        0 < r → r ≠ 2 * G * M → Real.sin θ ≠ 0 →
        let ψ := 1 - 2 * G * M / r
        let e2a := Real.exp (2 * f t) * ψ
        let e2b := ψ⁻¹
        let ψ' := 2 * G * M / r ^ 2
        let ψ'' := -(4 * G * M / r ^ 3)
        let ar := ψ' / (2 * ψ)
        let arr := (ψ * ψ'' - ψ' ^ 2) / (2 * ψ ^ 2)
        let gam := gammaSphTD4 e2a e2b (f' t) ar 0 (-ar) r θ
        let dgam := dgammaSphTD4 e2a e2b (f' t) ar 0 (-ar) (f'' t) 0 arr 0 0 (-arr) r θ
        ∀ mu nu : Fin 4,
          einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ) gam dgam mu nu = 0)) ∧
    ((∀ G M a θ : ℝ, 0 < G → 0 < M → a ^ 2 ≤ G ^ 2 * M ^ 2 →
        0 < rKerrPlus G M a ∧
        deltaKerr G M a (rKerrPlus G M a) = 0 ∧
        rKerrPlus G M a ≤ rKerrErgo G M a θ ∧
        (a ≠ 0 → Real.sin θ ≠ 0 → rKerrPlus G M a < rKerrErgo G M a θ) ∧
        (0 < rKerrErgo G M a θ → gttKerrBL G M a (rKerrErgo G M a θ) θ = 0) ∧
        omegaHKerr G M a = a / (2 * G * M * rKerrPlus G M a) ∧
        areaKerr G M a = 8 * Real.pi * G * M * rKerrPlus G M a ∧
        (|a| = G * M → kappaKerr G M a = 0 ∧ tempHKerr G M a = 0) ∧
        M = 2 * tempHKerr G M a * entropyKerr G M a + 2 * omegaHKerr G M a * (M * a) ∧
        HasDerivAt (fun s => M_Kerr_SJ G s (M * a)) (tempHKerr G M a) (entropyKerr G M a) ∧
        HasDerivAt (fun j => M_Kerr_SJ G (entropyKerr G M a) j) (omegaHKerr G M a) (M * a)) ∧
      ((E11E12ShiftAndDynamicalOrbifoldLeptogenesis.a3PosRoots6_E12.filter
          (fun v => decide (v 11 = 1))).length = 3 ∧
        ∀ G : ℝ, ∀ J x S : Fin 3 → ℝ, NewtonAndRedshift.rNorm3 x ≠ 0 →
          (∑ i : Fin 3, dg0_Kerr G J x i i = 0) ∧
          (∀ i : Fin 3, -(1 / 2 : ℝ) * curl3 (dg0_Kerr G J x) i = omegaLT G J x i) ∧
          (∀ i : Fin 3, -curl3 (dg0_Kerr G J x) i = 2 * omegaLT G J x i) ∧
          (∀ i : Fin 3, -∑ j : Fin 3, gammaLT G J x i j * S j =
            CoulombAndPeierls.cross3 (omegaLT G J x) S i))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha hb hr hs
    refine ⟨gSphTD4_mul_inv ha hb hr hs,
      fun lam mu nu => koszul4_eq_gammaSphTD4 ha hb hr hs lam mu nu,
      einsteinSphTD4_01 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr hs,
      einsteinSphTD4_mixed_00 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr hs, ?_⟩
    rw [einsteinSphTD4_mixed_11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr hs,
      einsteinSphTD4_mixed_00 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hr hs]
    ring
  · intro G M Q r θ hr hs hf
    obtain ⟨hd1, hd2⟩ := fRN_hasDerivAt G M Q hr
    obtain ⟨hEE, ⟨hT0, _, hT2, _⟩, hR0⟩ := rn_einstein_eq_maxwell hr hs hf
    exact ⟨hd1, hd2, hEE, hT0, hT2, hR0⟩
  · intro G M Q hG hM hQ
    obtain ⟨hrp, hrm, _, _, hfp, _, hext, hsm⟩ := rn_horizons_and_smarr hG hM hQ
    obtain ⟨_, _, _, hdS, hdQ⟩ := rn_first_law_hasDerivAt hG hM hQ
    exact ⟨hrp, hrm, hfp, hext, hsm, hdS, hdQ⟩
  · intro r0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr θ hr0 hsin hder hvac
    obtain ⟨hstat, hC, f, hf⟩ := birkhoff_uniqueness
      r0 α β α_t α_r β_t β_r α_tt α_tr α_rr β_tt β_tr β_rr θ hr0 hsin hder hvac
    exact ⟨hstat, hC, f, fun t r hr => (hf t r hr).1⟩
  · exact birkhoff_timegauge_converse
  · intro G M a θ hG hM ha
    obtain ⟨hrp, _, hdp, _, _, hle, hlt, hgtt, hom, hA, hext, hsm⟩ :=
      kerr_horizons_smarr_and_ergo (θ := θ) hG hM ha
    obtain ⟨_, _, hdS, hdJ⟩ := kerr_first_law_hasDerivAt hG hM ha
    exact ⟨hrp, hdp, hle, hlt, hgtt, hom, hA, hext, hsm, hdS, hdJ⟩
  · refine ⟨E11E12ShiftAndDynamicalOrbifoldLeptogenesis.E11_E12_l0_gravitomagnetic_shift_and_omegaT_split.2.1.2.2.1,
      fun G J x S hx => lenseThirring_curl_and_christoffel G J x S hx⟩

/-! ## §2. GR Perihelion Advance (`CRY-144`), Quadrupole GW Formula (`CRY-074`), & FLRW Killing / Hubble `d_L(z)` (`CRY-136`, `CRY-137`) -/

/-! ### §2.1 GR Timelike Binet First Integral & Poincare-Lindstedt Perihelion Advance (`CRY-144`) -/

/-- Exact Schwarzschild timelike Binet first-integral invariant `(u')^2 + u^2 - 2 u / p - 2 G M u^3`. -/
noncomputable def binetFirstIntegral (p G M u u' : ℝ) : ℝ :=
  u' ^ 2 + u ^ 2 - 2 * u / p - 2 * G * M * u ^ 3

/-- Poincare-Lindstedt perturbed Schwarzschild orbit `u_PL(phi)` to first order in `eps = G M / p`
with frequency detuning parameter `delta = k * eps`. -/
noncomputable def uPL (p e eps k φ : ℝ) : ℝ :=
  (1 / p) * (1 + e * Real.cos ((1 - k * eps) * φ)) +
    (3 * eps / p) * (1 + e ^ 2 / 2 - (e ^ 2 / 6) * Real.cos (2 * φ))

/-- First angular derivative `du_PL / dphi`. -/
noncomputable def uPL' (p e eps k φ : ℝ) : ℝ :=
  -(e * (1 - k * eps) / p) * Real.sin ((1 - k * eps) * φ) +
    (eps * e ^ 2 / p) * Real.sin (2 * φ)

/-- Second angular derivative `d^2 u_PL / dphi^2`. -/
noncomputable def uPL'' (p e eps k φ : ℝ) : ℝ :=
  -(e * (1 - k * eps) ^ 2 / p) * Real.cos ((1 - k * eps) * φ) +
    (2 * eps * e ^ 2 / p) * Real.cos (2 * φ)

/-- Exact GR Binet ODE residual `u'' + u - 1/p - 3 p eps u^2` evaluated on `uPL` (`eps = G M / p`). -/
noncomputable def binetResidualPL (p e eps k φ : ℝ) : ℝ :=
  uPL'' p e eps k φ + uPL p e eps k φ - 1 / p - 3 * p * eps * uPL p e eps k φ ^ 2

private lemma binet_first_integral_hasDerivAt {u u' u'' : ℝ → ℝ} (p G M φ : ℝ)
    (hu : HasDerivAt u (u' φ) φ) (hu' : HasDerivAt u' (u'' φ) φ) :
    HasDerivAt (fun ψ => binetFirstIntegral p G M (u ψ) (u' ψ))
      (2 * u' φ * (u'' φ + u φ - 1 / p - 3 * G * M * u φ ^ 2)) φ := by
  have hu'2 : HasDerivAt (fun ψ => u' ψ ^ 2) (2 * u' φ * u'' φ) φ := by
    have h := hu'.fun_pow 2
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hu2 : HasDerivAt (fun ψ => u ψ ^ 2) (2 * u φ * u' φ) φ := by
    have h := hu.fun_pow 2
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hu1 : HasDerivAt (fun ψ => 2 * u ψ / p) (2 * u' φ / p) φ :=
    (hu.const_mul 2).div_const p
  have hu3 : HasDerivAt (fun ψ => 2 * G * M * u ψ ^ 3) (6 * G * M * u φ ^ 2 * u' φ) φ := by
    have h := (hu.fun_pow 3).const_mul (2 * G * M)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  refine (((hu'2.fun_add hu2).fun_sub hu1).fun_sub hu3).congr_deriv ?_
  ring

private lemma uPL_phi_hasDerivAt (p e eps k φ : ℝ) :
    HasDerivAt (fun ψ => uPL p e eps k ψ) (uPL' p e eps k φ) φ ∧
    HasDerivAt (fun ψ => uPL' p e eps k ψ) (uPL'' p e eps k φ) φ := by
  have hid : HasDerivAt (fun ψ : ℝ => ψ) 1 φ := hasDerivAt_id φ
  have h1 : HasDerivAt (fun ψ => (1 - k * eps) * ψ) (1 - k * eps) φ := by
    simpa using hid.const_mul (1 - k * eps)
  have h2 : HasDerivAt (fun ψ => 2 * ψ) 2 φ := by
    simpa using hid.const_mul 2
  have hc1 := h1.cos
  have hs1 := h1.sin
  have hc2 := h2.cos
  have hs2 := h2.sin
  refine ⟨?_, ?_⟩
  · have hu := ((hc1.const_mul e).const_add 1).const_mul (1 / p)
    have hv := ((hc2.const_mul (e ^ 2 / 6)).const_sub (1 + e ^ 2 / 2)).const_mul (3 * eps / p)
    refine (hu.fun_add hv).congr_deriv ?_
    unfold uPL'; ring
  · have hu' := hs1.const_mul (-(e * (1 - k * eps) / p))
    have hv' := hs2.const_mul (eps * e ^ 2 / p)
    refine (hu'.fun_add hv').congr_deriv ?_
    unfold uPL''; ring

private lemma binetResidualPL_secular_iff (p e k φ : ℝ) (hp : p ≠ 0) :
    binetResidualPL p e 0 k φ = 0 ∧
    HasDerivAt (fun ε => binetResidualPL p e ε k φ) (2 * (k - 3) * (e / p) * Real.cos φ) 0 := by
  have hres0 : binetResidualPL p e 0 k φ = 0 := by
    simp [binetResidualPL, uPL, uPL'']; ring
  have hid : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id 0
  have harg : HasDerivAt (fun ε => (1 - k * ε) * φ) (-k * φ) 0 := by
    have h1 := ((hid.const_mul k).const_sub 1).mul_const φ
    refine h1.congr_deriv ?_; ring
  have hcos : HasDerivAt (fun ε => Real.cos ((1 - k * ε) * φ)) (Real.sin φ * (k * φ)) 0 := by
    have hc := harg.cos
    refine hc.congr_deriv ?_
    simp
  have hsq_lin : HasDerivAt (fun ε => (1 - k * ε) ^ 2) (-2 * k) 0 := by
    have h1 := (hid.const_mul k).const_sub 1
    have h2 := h1.fun_pow 2
    refine h2.congr_deriv ?_
    simp [Nat.cast_ofNat]
  have hu : HasDerivAt (fun ε => uPL p e ε k φ)
      ((e / p) * Real.sin φ * (k * φ) + (3 / p) * (1 + e ^ 2 / 2 - (e ^ 2 / 6) * Real.cos (2 * φ))) 0 := by
    have ha := ((hcos.const_mul e).const_add 1).const_mul (1 / p)
    have hb_pre : HasDerivAt
        (fun ε : ℝ => ((3 / p) * (1 + e ^ 2 / 2 - (e ^ 2 / 6) * Real.cos (2 * φ))) * ε)
        ((3 / p) * (1 + e ^ 2 / 2 - (e ^ 2 / 6) * Real.cos (2 * φ))) 0 :=
      (hid.const_mul ((3 / p) * (1 + e ^ 2 / 2 - (e ^ 2 / 6) * Real.cos (2 * φ)))).congr_deriv
        (mul_one _)
    have hb : HasDerivAt (fun ε => (3 * ε / p) * (1 + e ^ 2 / 2 - (e ^ 2 / 6) * Real.cos (2 * φ)))
        ((3 / p) * (1 + e ^ 2 / 2 - (e ^ 2 / 6) * Real.cos (2 * φ))) 0 :=
      hb_pre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by ring)
    refine (ha.fun_add hb).congr_deriv ?_
    ring
  have hu'' : HasDerivAt (fun ε => uPL'' p e ε k φ)
      (-((-(2 * k * e / p) * Real.cos φ + (e / p) * Real.sin φ * (k * φ))) +
        (2 * e ^ 2 / p) * Real.cos (2 * φ)) 0 := by
    have hc_prod : HasDerivAt (fun ε => (e * (1 - k * ε) ^ 2 / p) * Real.cos ((1 - k * ε) * φ))
        ((-(2 * k * e / p) * Real.cos φ) + (e / p) * Real.sin φ * (k * φ)) 0 := by
      have hpre := (((hsq_lin.const_mul e).div_const p).fun_mul hcos)
      refine hpre.congr_deriv ?_
      simp; ring
    have ha := hc_prod.fun_neg
    have hb2_pre : HasDerivAt (fun ε : ℝ => ((2 * e ^ 2 / p) * Real.cos (2 * φ)) * ε)
        ((2 * e ^ 2 / p) * Real.cos (2 * φ)) 0 :=
      (hid.const_mul ((2 * e ^ 2 / p) * Real.cos (2 * φ))).congr_deriv (mul_one _)
    have hb2 : HasDerivAt (fun ε => (2 * ε * e ^ 2 / p) * Real.cos (2 * φ))
        ((2 * e ^ 2 / p) * Real.cos (2 * φ)) 0 :=
      hb2_pre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by ring)
    refine ((ha.fun_add hb2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => by unfold uPL''; ring)).congr_deriv ?_
    ring
  have hnl : HasDerivAt (fun ε => 3 * p * ε * uPL p e ε k φ ^ 2)
      (3 * p * uPL p e 0 k φ ^ 2) 0 := by
    have h1 : HasDerivAt (fun ε => 3 * p * ε) (3 * p) 0 := by
      simpa using hid.const_mul (3 * p)
    have h2 := h1.fun_mul (hu.fun_pow 2)
    refine h2.congr_deriv ?_
    simp
  have hcos2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := by
    rw [two_mul, Real.cos_add, ← sq, ← sq]
    linarith [Real.sin_sq_add_cos_sq φ]
  refine ⟨hres0, ?_⟩
  refine (((hu''.fun_add hu).fun_sub (hasDerivAt_const 0 (1 / p))).fun_sub hnl).congr_deriv ?_
  simp only [uPL, mul_zero, sub_zero, one_mul, zero_mul, zero_div, add_zero]
  rw [hcos2]
  field_simp [hp]
  ring

/-! ### §2.2 Quadrupole Gravitational-Wave Formula & Peters-Mathews Luminosity (`CRY-074`) -/

/-- Equal-mass circular binary traceless quadrupole tensor `Q_{ij}(t)` (`mu = m/2`, separation `R`,
angular frequency `omega`). -/
noncomputable def Qbin (mu R omega t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![mu * R ^ 2 * (1 / 6 + (1 / 2) * Real.cos (2 * omega * t)),
     (1 / 2) * mu * R ^ 2 * Real.sin (2 * omega * t), 0;
     (1 / 2) * mu * R ^ 2 * Real.sin (2 * omega * t),
     mu * R ^ 2 * (1 / 6 - (1 / 2) * Real.cos (2 * omega * t)), 0;
     0, 0, -(mu * R ^ 2 / 3)]

/-- First time derivative `dQ_{ij}/dt` of `Qbin`. -/
noncomputable def Qbin_d (mu R omega t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-mu * R ^ 2 * omega * Real.sin (2 * omega * t),
     mu * R ^ 2 * omega * Real.cos (2 * omega * t), 0;
     mu * R ^ 2 * omega * Real.cos (2 * omega * t),
     mu * R ^ 2 * omega * Real.sin (2 * omega * t), 0;
     0, 0, 0]

/-- Second time derivative `d^2 Q_{ij}/dt^2` of `Qbin`. -/
noncomputable def Qbin_dd (mu R omega t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2 * mu * R ^ 2 * omega ^ 2 * Real.cos (2 * omega * t),
     -2 * mu * R ^ 2 * omega ^ 2 * Real.sin (2 * omega * t), 0;
     -2 * mu * R ^ 2 * omega ^ 2 * Real.sin (2 * omega * t),
     2 * mu * R ^ 2 * omega ^ 2 * Real.cos (2 * omega * t), 0;
     0, 0, 0]

/-- Third time derivative `d^3 Q_{ij}/dt^3` of `Qbin`. -/
noncomputable def Qbin_ddd (mu R omega t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4 * mu * R ^ 2 * omega ^ 3 * Real.sin (2 * omega * t),
     -4 * mu * R ^ 2 * omega ^ 3 * Real.cos (2 * omega * t), 0;
     -4 * mu * R ^ 2 * omega ^ 3 * Real.cos (2 * omega * t),
     -4 * mu * R ^ 2 * omega ^ 3 * Real.sin (2 * omega * t), 0;
     0, 0, 0]

/-- Sky spherical polar unit vector `thetaHat`. -/
noncomputable def thetaHat3 (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- Sky spherical azimuthal unit vector `phiHat`. -/
noncomputable def phiHat3 (φ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin φ, Real.cos φ, 0]

/-- `3 x 3` sky-direction `+` TT polarization tensor `thetaHat x thetaHat - phiHat x phiHat`. -/
noncomputable def ttPlusBasis3 (θ φ : ℝ) (i j : Fin 3) : ℝ :=
  thetaHat3 θ φ i * thetaHat3 θ φ j - phiHat3 φ i * phiHat3 φ j

/-- `3 x 3` sky-direction `x` TT polarization tensor `thetaHat x phiHat + phiHat x thetaHat`. -/
noncomputable def ttCrossBasis3 (θ φ : ℝ) (i j : Fin 3) : ℝ :=
  thetaHat3 θ φ i * phiHat3 φ j + phiHat3 φ i * thetaHat3 θ φ j

/-- Quadrupole angular radiation pattern `f_quad(cos theta) = 1 + 6 cos^2 theta + cos^4 theta`. -/
def f_quad (x : ℝ) : ℝ :=
  1 + 6 * x ^ 2 + x ^ 4

/-- Linearized GW strain time-derivative amplitude `hPdot_quad` in sky direction `(theta, phi)`. -/
noncomputable def hPdot_quad (G mu R omega r θ φ t : ℝ) : ℝ :=
  (G / r) * ∑ i : Fin 3, ∑ j : Fin 3, ttPlusBasis3 θ φ i j * Qbin_ddd mu R omega t i j

/-- Linearized GW strain time-derivative amplitude `hCdot_quad` in sky direction `(theta, phi)`. -/
noncomputable def hCdot_quad (G mu R omega r θ φ t : ℝ) : ℝ :=
  (G / r) * ∑ i : Fin 3, ∑ j : Fin 3, ttCrossBasis3 θ φ i j * Qbin_ddd mu R omega t i j

private lemma qbin_hasDerivAt_all (mu R omega t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => Qbin mu R omega s i j) (Qbin_d mu R omega t i j) t ∧
    HasDerivAt (fun s => Qbin_d mu R omega s i j) (Qbin_dd mu R omega t i j) t ∧
    HasDerivAt (fun s => Qbin_dd mu R omega s i j) (Qbin_ddd mu R omega t i j) t := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h2wt : HasDerivAt (fun s => 2 * omega * s) (2 * omega) t := by
    simpa using hid.const_mul (2 * omega)
  have hc := h2wt.cos
  have hs := h2wt.sin
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Qbin, Qbin_d, Qbin_dd, Qbin_ddd] <;>
    dsimp
  · refine ⟨((hc.const_mul (1 / 2)).const_add (1 / 6) |>.const_mul (mu * R ^ 2)).congr_deriv (by ring),
      (hs.const_mul (-mu * R ^ 2 * omega)).congr_deriv (by ring),
      (hc.const_mul (-2 * mu * R ^ 2 * omega ^ 2)).congr_deriv (by ring)⟩
  · refine ⟨(hs.const_mul ((1 / 2) * mu * R ^ 2)).congr_deriv (by ring),
      (hc.const_mul (mu * R ^ 2 * omega)).congr_deriv (by ring),
      (hs.const_mul (-2 * mu * R ^ 2 * omega ^ 2)).congr_deriv (by ring)⟩
  · exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  · refine ⟨(hs.const_mul ((1 / 2) * mu * R ^ 2)).congr_deriv (by ring),
      (hc.const_mul (mu * R ^ 2 * omega)).congr_deriv (by ring),
      (hs.const_mul (-2 * mu * R ^ 2 * omega ^ 2)).congr_deriv (by ring)⟩
  · refine ⟨((hc.const_mul (1 / 2)).const_sub (1 / 6) |>.const_mul (mu * R ^ 2)).congr_deriv (by ring),
      (hs.const_mul (mu * R ^ 2 * omega)).congr_deriv (by ring),
      (hc.const_mul (2 * mu * R ^ 2 * omega ^ 2)).congr_deriv (by ring)⟩
  · exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  · exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  · exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  · exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩

private lemma qbin_trace_and_ddd_sq (mu R omega t : ℝ) :
    Matrix.trace (Qbin mu R omega t) = 0 ∧
    ∑ i : Fin 3, ∑ j : Fin 3, Qbin_ddd mu R omega t i j ^ 2 = 32 * mu ^ 2 * R ^ 4 * omega ^ 6 := by
  have htr : Matrix.trace (Qbin mu R omega t) = 0 := by
    simp [Matrix.trace, Matrix.diag, Qbin, Fin.sum_univ_three]; ring
  have hsq : ∑ i : Fin 3, ∑ j : Fin 3, Qbin_ddd mu R omega t i j ^ 2 =
      32 * mu ^ 2 * R ^ 4 * omega ^ 6 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * omega * t)
    simp only [Qbin_ddd, Fin.sum_univ_three]; simp
    linear_combination 32 * mu ^ 2 * R ^ 4 * omega ^ 6 * hsc
  exact ⟨htr, hsq⟩

private lemma quad_waveform_and_angular_integral (G mu R omega r θ φ t : ℝ) :
    (hPdot_quad G mu R omega r θ φ t =
      (G / r) * (4 * mu * R ^ 2 * omega ^ 3) * (1 + Real.cos θ ^ 2) * Real.sin (2 * omega * t - 2 * φ)) ∧
    (hCdot_quad G mu R omega r θ φ t =
      -(G / r) * (8 * mu * R ^ 2 * omega ^ 3) * Real.cos θ * Real.cos (2 * omega * t - 2 * φ)) ∧
    (hPdot_quad G mu R omega r θ φ t ^ 2 + hCdot_quad G mu R omega r θ φ t ^ 2 +
      (hPdot_quad G mu R omega r θ (φ + Real.pi / 4) t ^ 2 +
        hCdot_quad G mu R omega r θ (φ + Real.pi / 4) t ^ 2) =
      (G / r) ^ 2 * 16 * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad (Real.cos θ)) ∧
    ((∑ i : Fin 4, ∑ j : Fin 4, GravitationalWaves.epsPlus4 i j ^ 2 = 2) ∧
      (∑ i : Fin 4, ∑ j : Fin 4, GravitationalWaves.epsCross4 i j ^ 2 = 2) ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        GravitationalWaves.epsPlus4 i j * GravitationalWaves.epsCross4 i j = 0)) ∧
    f_quad 1 / f_quad 0 = 8 ∧
    (∫ x in (-1 : ℝ)..1, f_quad x = 32 / 5) ∧
    (∫ x in (-1 : ℝ)..1,
      (G / (2 * Real.pi)) * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad x =
      (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6 / (2 * Real.pi)) := by
  have hP_gen : ∀ φ0 : ℝ, hPdot_quad G mu R omega r θ φ0 t =
      (G / r) * (4 * mu * R ^ 2 * omega ^ 3) * (1 + Real.cos θ ^ 2) *
        Real.sin (2 * omega * t - 2 * φ0) := by
    intro φ0
    have hcos2 : Real.cos (2 * φ0) = Real.cos φ0 ^ 2 - Real.sin φ0 ^ 2 := by
      rw [two_mul, Real.cos_add, sq, sq]
    have hsin2 : Real.sin (2 * φ0) = 2 * Real.sin φ0 * Real.cos φ0 := by
      rw [two_mul, Real.sin_add]; ring
    unfold hPdot_quad ttPlusBasis3 thetaHat3 phiHat3 Qbin_ddd
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    simp
    rw [Real.sin_sub, hcos2, hsin2]
    ring
  have hC_gen : ∀ φ0 : ℝ, hCdot_quad G mu R omega r θ φ0 t =
      -(G / r) * (8 * mu * R ^ 2 * omega ^ 3) * Real.cos θ *
        Real.cos (2 * omega * t - 2 * φ0) := by
    intro φ0
    have hcos2 : Real.cos (2 * φ0) = Real.cos φ0 ^ 2 - Real.sin φ0 ^ 2 := by
      rw [two_mul, Real.cos_add, sq, sq]
    have hsin2 : Real.sin (2 * φ0) = 2 * Real.sin φ0 * Real.cos φ0 := by
      rw [two_mul, Real.sin_add]; ring
    unfold hCdot_quad ttCrossBasis3 thetaHat3 phiHat3 Qbin_ddd
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    simp
    rw [Real.cos_sub, hcos2, hsin2]
    ring
  have hP : hPdot_quad G mu R omega r θ φ t =
      (G / r) * (4 * mu * R ^ 2 * omega ^ 3) * (1 + Real.cos θ ^ 2) * Real.sin (2 * omega * t - 2 * φ) :=
    hP_gen φ
  have hC : hCdot_quad G mu R omega r θ φ t =
      -(G / r) * (8 * mu * R ^ 2 * omega ^ 3) * Real.cos θ * Real.cos (2 * omega * t - 2 * φ) :=
    hC_gen φ
  have havg : hPdot_quad G mu R omega r θ φ t ^ 2 + hCdot_quad G mu R omega r θ φ t ^ 2 +
      (hPdot_quad G mu R omega r θ (φ + Real.pi / 4) t ^ 2 +
        hCdot_quad G mu R omega r θ (φ + Real.pi / 4) t ^ 2) =
      (G / r) ^ 2 * 16 * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad (Real.cos θ) := by
    have hP2 : hPdot_quad G mu R omega r θ (φ + Real.pi / 4) t =
        (G / r) * (4 * mu * R ^ 2 * omega ^ 3) * (1 + Real.cos θ ^ 2) *
          (-Real.cos (2 * omega * t - 2 * φ)) := by
      rw [hP_gen (φ + Real.pi / 4), show 2 * omega * t - 2 * (φ + Real.pi / 4) =
        (2 * omega * t - 2 * φ) - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    have hC2 : hCdot_quad G mu R omega r θ (φ + Real.pi / 4) t =
        -(G / r) * (8 * mu * R ^ 2 * omega ^ 3) * Real.cos θ *
          Real.sin (2 * omega * t - 2 * φ) := by
      rw [hC_gen (φ + Real.pi / 4), show 2 * omega * t - 2 * (φ + Real.pi / 4) =
        (2 * omega * t - 2 * φ) - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    rw [hP, hC, hP2, hC2]
    have hsc := Real.sin_sq_add_cos_sq (2 * omega * t - 2 * φ)
    unfold f_quad
    calc ((G / r) * (4 * mu * R ^ 2 * omega ^ 3) * (1 + Real.cos θ ^ 2) * Real.sin (2 * omega * t - 2 * φ)) ^ 2 +
          (-(G / r) * (8 * mu * R ^ 2 * omega ^ 3) * Real.cos θ * Real.cos (2 * omega * t - 2 * φ)) ^ 2 +
          (((G / r) * (4 * mu * R ^ 2 * omega ^ 3) * (1 + Real.cos θ ^ 2) * (-Real.cos (2 * omega * t - 2 * φ))) ^ 2 +
          (-(G / r) * (8 * mu * R ^ 2 * omega ^ 3) * Real.cos θ * Real.sin (2 * omega * t - 2 * φ)) ^ 2)
        = (G / r) ^ 2 * 16 * mu ^ 2 * R ^ 4 * omega ^ 6 *
            ((1 + Real.cos θ ^ 2) ^ 2 + 4 * Real.cos θ ^ 2) *
            (Real.sin (2 * omega * t - 2 * φ) ^ 2 + Real.cos (2 * omega * t - 2 * φ) ^ 2) := by ring
      _ = (G / r) ^ 2 * 16 * mu ^ 2 * R ^ 4 * omega ^ 6 * (1 + 6 * Real.cos θ ^ 2 + Real.cos θ ^ 4) := by
            rw [hsc]; ring
  have heps : (∑ i : Fin 4, ∑ j : Fin 4, GravitationalWaves.epsPlus4 i j ^ 2 = 2) ∧
      (∑ i : Fin 4, ∑ j : Fin 4, GravitationalWaves.epsCross4 i j ^ 2 = 2) ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        GravitationalWaves.epsPlus4 i j * GravitationalWaves.epsCross4 i j = 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [GravitationalWaves.epsPlus4, Fin.sum_univ_four]; norm_num
    · simp [GravitationalWaves.epsCross4, Fin.sum_univ_four]; norm_num
    · simp [GravitationalWaves.epsPlus4, GravitationalWaves.epsCross4, Fin.sum_univ_four]
  have hrat : f_quad 1 / f_quad 0 = 8 := by unfold f_quad; norm_num
  have hint : ∫ x in (-1 : ℝ)..1, f_quad x = 32 / 5 := by
    let F : ℝ → ℝ := fun x => x + 2 * x ^ 3 + (1 / 5 : ℝ) * x ^ 5
    have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (f_quad x) x := by
      intro x _
      have hid := hasDerivAt_id' x
      have h3 : HasDerivAt (fun y : ℝ => 2 * y ^ 3) (6 * x ^ 2) x := by
        have h := (hid.fun_pow 3).const_mul 2
        refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring
      have h5 : HasDerivAt (fun y : ℝ => (1 / 5 : ℝ) * y ^ 5) (x ^ 4) x := by
        have h := (hid.fun_pow 5).const_mul (1 / 5 : ℝ)
        refine h.congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring
      exact ((hid.fun_add h3).fun_add h5).congr_deriv (by unfold f_quad; ring)
    have hci : IntervalIntegrable f_quad MeasureTheory.volume (-1) 1 :=
      (Continuous.continuousOn (by unfold f_quad; continuity)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
    dsimp [F]; norm_num
  have hint_flux : ∫ x in (-1 : ℝ)..1,
      (G / (2 * Real.pi)) * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad x =
      (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6 / (2 * Real.pi) := by
    rw [intervalIntegral.integral_const_mul, hint]
    ring
  exact ⟨hP, hC, havg, heps, hrat, hint, hint_flux⟩

/-! ### §2.3 Hubble `d_L(z)` Taylor Law (`CRY-136`) & FLRW Spatial Killing Isometries (`CRY-137`) -/

/-- General Lie derivative `(L_K g)_{mu nu} = K^rho d_rho g_{mu nu} + (d_mu K^rho) g_{rho nu} + (d_nu K^rho) g_{mu rho}`. -/
def lieDeriv4 (g : Matrix (Fin 4) (Fin 4) ℝ) (dg : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (K : Fin 4 → ℝ) (dK : Matrix (Fin 4) (Fin 4) ℝ) (mu nu : Fin 4) : ℝ :=
  ∑ rho : Fin 4, (K rho * dg rho mu nu + dK rho mu * g rho nu + dK rho nu * g mu rho)

/-- Three spatial translation Killing vectors `d_x, d_y, d_z` (`dK = 0`). -/
def kTransFLRW (i : Fin 3) : Fin 4 → ℝ :=
  Pi.single i.succ (1 : ℝ)

/-- Three `SO(3)` spatial rotation Killing vectors evaluated at `x : Fin 4 → ℝ`. -/
def kRotFLRW (i : Fin 3) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  match i with
  | 0 => ![0, 0, -x 3, x 2]
  | 1 => ![0, x 3, 0, -x 1]
  | 2 => ![0, -x 2, x 1, 0]

/-- Exact Jacobian `d_nu (kRotFLRW i)^mu` (`dK mu nu`). -/
def dkRotFLRW (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  match i with
  | 0 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
  | 1 => !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0]
  | 2 => !![0, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0]

/-- Non-Killing time-translation `d_t`. -/
def kTimeFLRW : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Pure Lorentz boost vector field `K_boost_1 = (x, t, 0, 0)` (fails on expanding FLRW). -/
def kBoost1FLRW (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 1, x 0, 0, 0]

/-- Jacobian of `kBoost1FLRW`. -/
def dkBoost1FLRW : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Vector field Lie bracket `[X, Y]^mu = sum_rho (X^rho d_rho Y^mu - Y^rho d_rho X^mu)`. -/
def vecBracket4 (X : Fin 4 → ℝ) (dX : Matrix (Fin 4) (Fin 4) ℝ)
    (Y : Fin 4 → ℝ) (dY : Matrix (Fin 4) (Fin 4) ℝ) (mu : Fin 4) : ℝ :=
  ∑ rho : Fin 4, (X rho * dY mu rho - Y rho * dX mu rho)

/-- Closed-form dust luminosity distance `d_L(z) = (2 / H_0) (1 + z - sqrt(1 + z))`. -/
noncomputable def dL_dust (H0 z : ℝ) : ℝ :=
  (2 / H0) * (1 + z - Real.sqrt (1 + z))

/-- Closed-form radiation luminosity distance `d_L(z) = z / H_0`. -/
noncomputable def dL_rad (H0 z : ℝ) : ℝ :=
  z / H0

/-- Closed-form de Sitter luminosity distance `d_L(z) = z (1 + z) / H_0`. -/
noncomputable def dL_dS (H0 z : ℝ) : ℝ :=
  z * (1 + z) / H0

/-- General FLRW luminosity distance `d_L(t_emit) = (1 + z) * a(t_obs) * eta(t_emit..t_obs)`
as a function of emission time `t`. -/
noncomputable def dL_time (a : ℝ → ℝ) (t0 t : ℝ) : ℝ :=
  (a t0 ^ 2 / a t) * ∫ s in t..t0, (a s)⁻¹

private lemma flrw_killing_and_nonkilling (a a' : ℝ) (x : Fin 4 → ℝ) :
    (∀ (i : Fin 3) (mu nu : Fin 4),
      lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
        (kTransFLRW i) 0 mu nu = 0) ∧
    (∀ (i : Fin 3) (mu nu : Fin 4),
      lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
        (kRotFLRW i x) (dkRotFLRW i) mu nu = 0) ∧
    (vecBracket4 (kRotFLRW 0 x) (dkRotFLRW 0) (kRotFLRW 1 x) (dkRotFLRW 1) = -kRotFLRW 2 x ∧
     vecBracket4 (kRotFLRW 1 x) (dkRotFLRW 1) (kRotFLRW 2 x) (dkRotFLRW 2) = -kRotFLRW 0 x ∧
     vecBracket4 (kRotFLRW 2 x) (dkRotFLRW 2) (kRotFLRW 0 x) (dkRotFLRW 0) = -kRotFLRW 1 x) ∧
    (vecBracket4 (kRotFLRW 0 x) (dkRotFLRW 0) (kTransFLRW 1) 0 = -kTransFLRW 2 ∧
     vecBracket4 (kRotFLRW 0 x) (dkRotFLRW 0) (kTransFLRW 2) 0 = kTransFLRW 1 ∧
     vecBracket4 (kRotFLRW 0 x) (dkRotFLRW 0) (kTransFLRW 0) 0 = 0) ∧
    (lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      kTimeFLRW 0 1 1 = 2 * a * a') ∧
    (lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
      (kBoost1FLRW x) dkBoost1FLRW 0 1 = a ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i mu nu
    fin_cases i <;> fin_cases mu <;> fin_cases nu <;>
      simp [lieDeriv4, DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
        kTransFLRW, Fin.sum_univ_four]
  · intro i mu nu
    fin_cases i <;> fin_cases mu <;> fin_cases nu <;>
      simp [lieDeriv4, DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
        kRotFLRW, dkRotFLRW, Fin.sum_univ_four]
  · refine ⟨?_, ?_, ?_⟩ <;> ext mu <;> fin_cases mu <;>
      simp [vecBracket4, kRotFLRW, dkRotFLRW, Fin.sum_univ_four]
  · refine ⟨?_, ?_, ?_⟩ <;> ext mu <;> fin_cases mu <;>
      simp [vecBracket4, kRotFLRW, dkRotFLRW, kTransFLRW, Fin.sum_univ_four]
  · simp [lieDeriv4, DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
      kTimeFLRW, Fin.sum_univ_four]
  · simp [lieDeriv4, DiscreteCosmology.gFLRW4, DiscreteCosmology.dgFLRW4,
      kBoost1FLRW, dkBoost1FLRW, Fin.sum_univ_four]
    ring

private lemma dL_models_exact_and_taylor (t0 t H0 : ℝ) (ht0 : 0 < t0) (ht : 0 < t)
    (htt0 : t ≤ t0) (hH : H0 ≠ 0) :
    (let H_d := DiscreteCosmology.hubbleRate (DiscreteCosmology.a_dust t0 t0)
        (DiscreteCosmology.a_dust' t0 t0)
     let z_d := DiscreteCosmology.zCosmo (DiscreteCosmology.a_dust t0 t)
        (DiscreteCosmology.a_dust t0 t0)
     dL_time (DiscreteCosmology.a_dust t0) t0 t = dL_dust H_d z_d) ∧
    (let H_r := DiscreteCosmology.hubbleRate (DiscreteCosmology.a_rad t0 t0)
        (DiscreteCosmology.a_rad' t0 t0)
     let z_r := DiscreteCosmology.zCosmo (DiscreteCosmology.a_rad t0 t)
        (DiscreteCosmology.a_rad t0 t0)
     dL_time (DiscreteCosmology.a_rad t0) t0 t = dL_rad H_r z_r) ∧
    (0 < H0 →
      let z_dS := DiscreteCosmology.zCosmo (DiscreteCosmology.a_dS 1 H0 t)
        (DiscreteCosmology.a_dS 1 H0 t0)
      (DiscreteCosmology.a_dS 1 H0 t0 / DiscreteCosmology.a_dS 1 H0 t) *
        (DiscreteCosmology.a_dS 1 H0 t0 *
          DiscreteCosmology.etaFLRW (DiscreteCosmology.a_dS 1 H0) t t0) = dL_dS H0 z_dS) ∧
    (dL_dust H0 0 = 0 ∧
      HasDerivAt (dL_dust H0) (1 / H0) 0 ∧
      HasDerivAt (fun z => (1 / H0) * (2 - 1 / Real.sqrt (1 + z))) (1 / (2 * H0)) 0 ∧
      (∀ z, -1 < z → HasDerivAt (dL_dust H0) ((1 / H0) * (2 - 1 / Real.sqrt (1 + z))) z)) ∧
    (dL_rad H0 0 = 0 ∧
      HasDerivAt (dL_rad H0) (1 / H0) 0 ∧
      HasDerivAt (fun _ : ℝ => 1 / H0) 0 0) ∧
    (dL_dS H0 0 = 0 ∧
      HasDerivAt (dL_dS H0) (1 / H0) 0 ∧
      HasDerivAt (fun z => (1 + 2 * z) / H0) (2 / H0) 0 ∧
      (∀ z, HasDerivAt (dL_dS H0) ((1 + 2 * z) / H0) z)) := by
  have hdiv_pos : 0 < t / t0 := div_pos ht ht0
  have hd_uIcc : ∀ s ∈ Set.uIcc t t0, 0 < s ∧ s / t0 ≠ 0 := by
    intro s hs
    have hsi : s ∈ Set.Icc t t0 := by rwa [Set.uIcc_of_le htt0] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le ht hsi.1
    exact ⟨hs_pos, (div_pos hs_pos ht0).ne'⟩
  -- 1. Dust closed form
  have hd_eq : dL_time (DiscreteCosmology.a_dust t0) t0 t = dL_dust
      (DiscreteCosmology.hubbleRate (DiscreteCosmology.a_dust t0 t0)
        (DiscreteCosmology.a_dust' t0 t0))
      (DiscreteCosmology.zCosmo (DiscreteCosmology.a_dust t0 t)
        (DiscreteCosmology.a_dust t0 t0)) := by
    let H_d := DiscreteCosmology.hubbleRate (DiscreteCosmology.a_dust t0 t0)
      (DiscreteCosmology.a_dust' t0 t0)
    let z_d := DiscreteCosmology.zCosmo (DiscreteCosmology.a_dust t0 t)
      (DiscreteCosmology.a_dust t0 t0)
    change dL_time (DiscreteCosmology.a_dust t0) t0 t = dL_dust H_d z_d
    have ha0 : DiscreteCosmology.a_dust t0 t0 = 1 := by
      simp [DiscreteCosmology.a_dust, div_self ht0.ne']
    have hHd : H_d = 2 / (3 * t0) := by
      simp [H_d, DiscreteCosmology.hubbleRate, DiscreteCosmology.a_dust', ha0]
    let Fd : ℝ → ℝ := fun s => 3 * t0 * (s / t0) ^ ((1 : ℝ) / 3)
    have hFd : ∀ s ∈ Set.uIcc t t0,
        HasDerivAt Fd (DiscreteCosmology.a_dust t0 s)⁻¹ s := by
      intro s hs
      obtain ⟨hs_pos, hdiv_nz⟩ := hd_uIcc s hs
      have hlin : HasDerivAt (fun x : ℝ => x / t0) (1 / t0) s := by
        simpa using (hasDerivAt_id s).div_const t0
      have hrp := hlin.rpow_const (p := (1 : ℝ) / 3) (Or.inl hdiv_nz)
      refine (hrp.const_mul (3 * t0)).congr_deriv ?_
      unfold DiscreteCosmology.a_dust
      rw [show (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg (div_pos hs_pos ht0).le]
      have hp23 : (s / t0) ^ ((2 : ℝ) / 3) ≠ 0 :=
        (Real.rpow_pos_of_pos (div_pos hs_pos ht0) _).ne'
      field_simp [ht0.ne', hp23]
    have hcd : ContinuousOn (fun s => (DiscreteCosmology.a_dust t0 s)⁻¹) (Set.uIcc t t0) := by
      refine ContinuousOn.inv₀ ?_ (fun s hs => ?_)
      · refine (ContinuousOn.rpow_const (continuous_id.continuousOn.div_const t0) ?_)
        intro s hs; exact Or.inl (hd_uIcc s hs).2
      · exact (Real.rpow_pos_of_pos (div_pos (hd_uIcc s hs).1 ht0) _).ne'
    have hint_d : ∫ s in t..t0, (DiscreteCosmology.a_dust t0 s)⁻¹ = Fd t0 - Fd t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hcd.intervalIntegrable
    have ha_pos : 0 < DiscreteCosmology.a_dust t0 t := Real.rpow_pos_of_pos hdiv_pos _
    have hsqrt_z : Real.sqrt (1 + z_d) = (t0 / t) ^ ((1 : ℝ) / 3) := by
      have hz1 : 1 + z_d = (t / t0) ^ (-(2 : ℝ) / 3) := by
        dsimp [z_d, DiscreteCosmology.zCosmo]
        rw [ha0, DiscreteCosmology.a_dust]
        rw [show 1 + (1 / (t / t0) ^ ((2 : ℝ) / 3) - 1) = ((t / t0) ^ ((2 : ℝ) / 3))⁻¹ by ring,
          ← Real.rpow_neg hdiv_pos.le, neg_div]
      have hsq_pos : 0 < (t / t0) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hdiv_pos _
      rw [hz1, show (t / t0) ^ (-(2 : ℝ) / 3) = ((t / t0) ^ (-(1 : ℝ) / 3)) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_pos.le]; norm_num,
        Real.sqrt_sq hsq_pos.le]
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hdiv_pos.le,
        ← Real.inv_rpow hdiv_pos.le, inv_div]
    have hpow_inv : (t / t0) ^ ((1 : ℝ) / 3) * (t0 / t) ^ ((2 : ℝ) / 3) = (t0 / t) ^ ((1 : ℝ) / 3) := by
      have hpos2 : 0 ≤ t0 / t := (div_pos ht0 ht).le
      calc (t / t0) ^ ((1 : ℝ) / 3) * (t0 / t) ^ ((2 : ℝ) / 3)
          = ((t0 / t)⁻¹) ^ ((1 : ℝ) / 3) * (t0 / t) ^ ((2 : ℝ) / 3) := by rw [inv_div t0 t]
        _ = (t0 / t) ^ (-((1 : ℝ) / 3)) * (t0 / t) ^ ((2 : ℝ) / 3) := by
              rw [Real.inv_rpow hpos2, Real.rpow_neg hpos2]
        _ = (t0 / t) ^ (-((1 : ℝ) / 3) + (2 : ℝ) / 3) := by rw [← Real.rpow_add (div_pos ht0 ht)]
        _ = (t0 / t) ^ ((1 : ℝ) / 3) := by norm_num
    have h1z_eq : 1 + z_d = (t0 / t) ^ ((2 : ℝ) / 3) := by
      dsimp [z_d, DiscreteCosmology.zCosmo]
      rw [ha0, DiscreteCosmology.a_dust]
      rw [show 1 + (1 / (t / t0) ^ ((2 : ℝ) / 3) - 1) = ((t / t0) ^ ((2 : ℝ) / 3))⁻¹ by ring,
        ← Real.inv_rpow hdiv_pos.le, inv_div]
    dsimp [dL_time, dL_dust]
    rw [hint_d, ha0, hHd, hsqrt_z, h1z_eq]
    dsimp [Fd]
    rw [div_self ht0.ne', Real.one_rpow, one_pow, one_div]
    rw [show (DiscreteCosmology.a_dust t0 t)⁻¹ = (t0 / t) ^ ((2 : ℝ) / 3) by
      simp [DiscreteCosmology.a_dust, ← Real.inv_rpow hdiv_pos.le, inv_div]]
    calc (t0 / t) ^ ((2 : ℝ) / 3) * (3 * t0 * 1 - 3 * t0 * (t / t0) ^ ((1 : ℝ) / 3))
        = 3 * t0 * (t0 / t) ^ ((2 : ℝ) / 3) -
            3 * t0 * ((t / t0) ^ ((1 : ℝ) / 3) * (t0 / t) ^ ((2 : ℝ) / 3)) := by ring
      _ = 3 * t0 * ((t0 / t) ^ ((2 : ℝ) / 3) - (t0 / t) ^ ((1 : ℝ) / 3)) := by rw [hpow_inv]; ring
      _ = 2 / (2 / (3 * t0)) * ((t0 / t) ^ ((2 : ℝ) / 3) - (t0 / t) ^ ((1 : ℝ) / 3)) := by
            field_simp [ht0.ne']
  -- 2. Radiation closed form
  have hr_eq : dL_time (DiscreteCosmology.a_rad t0) t0 t = dL_rad
      (DiscreteCosmology.hubbleRate (DiscreteCosmology.a_rad t0 t0)
        (DiscreteCosmology.a_rad' t0 t0))
      (DiscreteCosmology.zCosmo (DiscreteCosmology.a_rad t0 t)
        (DiscreteCosmology.a_rad t0 t0)) := by
    let H_r := DiscreteCosmology.hubbleRate (DiscreteCosmology.a_rad t0 t0)
      (DiscreteCosmology.a_rad' t0 t0)
    let z_r := DiscreteCosmology.zCosmo (DiscreteCosmology.a_rad t0 t)
      (DiscreteCosmology.a_rad t0 t0)
    change dL_time (DiscreteCosmology.a_rad t0) t0 t = dL_rad H_r z_r
    have ha0 : DiscreteCosmology.a_rad t0 t0 = 1 := by
      simp [DiscreteCosmology.a_rad, div_self ht0.ne']
    have hHr : H_r = 1 / (2 * t0) := by
      simp [H_r, DiscreteCosmology.hubbleRate, DiscreteCosmology.a_rad', ha0]
    let Fr : ℝ → ℝ := fun s => 2 * t0 * (s / t0) ^ ((1 : ℝ) / 2)
    have hFr : ∀ s ∈ Set.uIcc t t0,
        HasDerivAt Fr (DiscreteCosmology.a_rad t0 s)⁻¹ s := by
      intro s hs
      obtain ⟨hs_pos, hdiv_nz⟩ := hd_uIcc s hs
      have hlin : HasDerivAt (fun x : ℝ => x / t0) (1 / t0) s := by
        simpa using (hasDerivAt_id s).div_const t0
      have hrp := hlin.rpow_const (p := (1 : ℝ) / 2) (Or.inl hdiv_nz)
      refine (hrp.const_mul (2 * t0)).congr_deriv ?_
      unfold DiscreteCosmology.a_rad
      rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (div_pos hs_pos ht0).le]
      have hp12 : (s / t0) ^ ((1 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (div_pos hs_pos ht0) _).ne'
      field_simp [ht0.ne', hp12]
    have hcr : ContinuousOn (fun s => (DiscreteCosmology.a_rad t0 s)⁻¹) (Set.uIcc t t0) := by
      refine ContinuousOn.inv₀ ?_ (fun s hs => ?_)
      · refine (ContinuousOn.rpow_const (continuous_id.continuousOn.div_const t0) ?_)
        intro s hs; exact Or.inl (hd_uIcc s hs).2
      · exact (Real.rpow_pos_of_pos (div_pos (hd_uIcc s hs).1 ht0) _).ne'
    have hint_r : ∫ s in t..t0, (DiscreteCosmology.a_rad t0 s)⁻¹ = Fr t0 - Fr t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFr hcr.intervalIntegrable
    dsimp [dL_time, dL_rad, z_r, DiscreteCosmology.zCosmo]
    rw [hint_r, ha0, hHr, one_pow, one_div]
    dsimp [Fr, DiscreteCosmology.a_rad]
    rw [div_self ht0.ne', Real.one_rpow]
    have hp12_t : (t / t0) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdiv_pos _).ne'
    field_simp [hp12_t, ht0.ne']
  -- 3. de Sitter closed form
  have hdS_eq : 0 < H0 →
      let z_dS := DiscreteCosmology.zCosmo (DiscreteCosmology.a_dS 1 H0 t)
        (DiscreteCosmology.a_dS 1 H0 t0)
      (DiscreteCosmology.a_dS 1 H0 t0 / DiscreteCosmology.a_dS 1 H0 t) *
        (DiscreteCosmology.a_dS 1 H0 t0 *
          DiscreteCosmology.etaFLRW (DiscreteCosmology.a_dS 1 H0) t t0) = dL_dS H0 z_dS := by
    intro hH_pos z_dS
    let Fds : ℝ → ℝ := fun s => -(1 / H0) * Real.exp (-H0 * s)
    have hFds : ∀ s ∈ Set.uIcc t t0,
        HasDerivAt Fds (DiscreteCosmology.a_dS 1 H0 s)⁻¹ s := by
      intro s _
      have hlin : HasDerivAt (fun x : ℝ => -H0 * x) (-H0) s := by
        simpa using (hasDerivAt_id s).const_mul (-H0)
      refine (hlin.exp.const_mul (-(1 / H0))).congr_deriv ?_
      simp only [DiscreteCosmology.a_dS, one_mul, ← Real.exp_neg]
      field_simp [hH_pos.ne']
    have hcds : ContinuousOn (fun s => (DiscreteCosmology.a_dS 1 H0 s)⁻¹) (Set.uIcc t t0) := by
      refine ContinuousOn.inv₀ ?_ (fun s _ => by
        unfold DiscreteCosmology.a_dS; exact (mul_pos one_pos (Real.exp_pos _)).ne')
      unfold DiscreteCosmology.a_dS
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have hint_ds : DiscreteCosmology.etaFLRW (DiscreteCosmology.a_dS 1 H0) t t0 = Fds t0 - Fds t := by
      unfold DiscreteCosmology.etaFLRW
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hFds hcds.intervalIntegrable
    rw [hint_ds]
    dsimp [Fds, z_dS, dL_dS, DiscreteCosmology.zCosmo, DiscreteCosmology.a_dS]
    simp only [one_mul]
    rw [show -H0 * t0 = -(H0 * t0) by ring, show -H0 * t = -(H0 * t) by ring,
      Real.exp_neg, Real.exp_neg]
    field_simp [hH_pos.ne', (Real.exp_pos (H0 * t)).ne', (Real.exp_pos (H0 * t0)).ne']
    ring
  -- 4-6. Taylor derivatives at z = 0
  have hd_tay : dL_dust H0 0 = 0 ∧
      HasDerivAt (dL_dust H0) (1 / H0) 0 ∧
      HasDerivAt (fun z => (1 / H0) * (2 - 1 / Real.sqrt (1 + z))) (1 / (2 * H0)) 0 ∧
      (∀ z, -1 < z → HasDerivAt (dL_dust H0) ((1 / H0) * (2 - 1 / Real.sqrt (1 + z))) z) := by
    have h0 : dL_dust H0 0 = 0 := by simp [dL_dust]
    have hall : ∀ z, -1 < z →
        HasDerivAt (dL_dust H0) ((1 / H0) * (2 - 1 / Real.sqrt (1 + z))) z := by
      intro z hz
      have hpos : 0 < 1 + z := by linarith
      have hlin : HasDerivAt (fun w : ℝ => 1 + w) 1 z := (hasDerivAt_id z).const_add 1
      have hsq : HasDerivAt (fun w => Real.sqrt (1 + w)) (1 / (2 * Real.sqrt (1 + z))) z :=
        hlin.sqrt hpos.ne'
      have hs_nz : Real.sqrt (1 + z) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      refine (((hlin.fun_sub hsq).const_mul (2 / H0))).congr_deriv ?_
      field_simp [hH, hs_nz]
    have hd1 : HasDerivAt (dL_dust H0) (1 / H0) 0 := by
      have h := hall 0 (by norm_num)
      refine h.congr_deriv ?_
      simp only [add_zero, Real.sqrt_one, div_one]; ring
    have hd2 : HasDerivAt (fun z => (1 / H0) * (2 - 1 / Real.sqrt (1 + z))) (1 / (2 * H0)) 0 := by
      have hlin : HasDerivAt (fun w : ℝ => 1 + w) 1 0 := (hasDerivAt_id 0).const_add 1
      have hsq : HasDerivAt (fun w => Real.sqrt (1 + w)) (1 / (2 * Real.sqrt (1 + 0))) 0 :=
        hlin.sqrt (by norm_num)
      have hinv : HasDerivAt (fun w => 1 / Real.sqrt (1 + w)) (-(1 / 2)) 0 := by
        have h := hsq.inv (by norm_num)
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [one_div])).congr_deriv ?_
        norm_num
      refine ((hinv.const_sub 2).const_mul (1 / H0)).congr_deriv ?_
      ring
    exact ⟨h0, hd1, hd2, hall⟩
  have hr_tay : dL_rad H0 0 = 0 ∧
      HasDerivAt (dL_rad H0) (1 / H0) 0 ∧
      HasDerivAt (fun _ : ℝ => 1 / H0) 0 0 := by
    refine ⟨by simp [dL_rad], ?_, hasDerivAt_const 0 _⟩
    have hmul : HasDerivAt (fun x : ℝ => x * (1 / H0)) (1 * (1 / H0)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul_const (1 / H0)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      dsimp [dL_rad]; ring)).congr_deriv ?_
    ring
  have hdS_tay : dL_dS H0 0 = 0 ∧
      HasDerivAt (dL_dS H0) (1 / H0) 0 ∧
      HasDerivAt (fun z => (1 + 2 * z) / H0) (2 / H0) 0 ∧
      (∀ z, HasDerivAt (dL_dS H0) ((1 + 2 * z) / H0) z) := by
    have hall : ∀ z, HasDerivAt (dL_dS H0) ((1 + 2 * z) / H0) z := by
      intro z
      have hid := hasDerivAt_id' z
      have hprod := hid.fun_mul (hid.const_add 1)
      refine (hprod.div_const H0).congr_deriv ?_
      ring
    have hd1 : HasDerivAt (dL_dS H0) (1 / H0) 0 := by
      simpa using hall 0
    have hd2 : HasDerivAt (fun z => (1 + 2 * z) / H0) (2 / H0) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1).div_const H0
      refine h.congr_deriv ?_; ring
    exact ⟨by simp [dL_dS], hd1, hd2, hall⟩
  exact ⟨hd_eq, hr_eq, hdS_eq, hd_tay, hr_tay, hdS_tay⟩

private lemma dL_general_flrw_hubble_decel {a a' a'' dL dL' : ℝ → ℝ} {t0 d1 d2 : ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ t : ℝ, 0 < a t)
    (ha' : ∀ t : ℝ, HasDerivAt a (a' t) t)
    (ha'' : HasDerivAt a' (a'' t0) t0)
    (ha'_pos : 0 < a' t0)
    (hdL1 : ∀ t : ℝ, HasDerivAt dL (dL' (DiscreteCosmology.zCosmo (a t) (a t0)))
      (DiscreteCosmology.zCosmo (a t) (a t0)))
    (hd1 : dL' 0 = d1)
    (hd2 : HasDerivAt dL' d2 0)
    (hmatch : ∀ t : ℝ, dL (DiscreteCosmology.zCosmo (a t) (a t0)) = dL_time a t0 t) :
    let H0 := DiscreteCosmology.hubbleRate (a t0) (a' t0)
    let q0 := DiscreteCosmology.decelParam (a t0) (a' t0) (a'' t0)
    0 < H0 ∧ dL 0 = 0 ∧ d1 = 1 / H0 ∧ d2 = (1 - q0) / H0 := by
  intro H0 q0
  have ha0 : 0 < a t0 := ha_pos t0
  have hH0 : 0 < H0 := div_pos ha'_pos ha0
  have heta_d : ∀ t : ℝ, HasDerivAt (DiscreteCosmology.etaFLRW a t0) (a t)⁻¹ t := fun t =>
    ((ha_cont.inv₀ (fun s => (ha_pos s).ne')).integral_hasStrictDerivAt t0 t).hasDerivAt
  have hchi_eq : ∀ t : ℝ, ∫ s in t..t0, (a s)⁻¹ = -(DiscreteCosmology.etaFLRW a t0 t) := by
    intro t; unfold DiscreteCosmology.etaFLRW; exact intervalIntegral.integral_symm t0 t
  have hdL_time_eq : dL_time a t0 = fun t => -(a t0 ^ 2) * (DiscreteCosmology.etaFLRW a t0 t / a t) := by
    ext t; simp [dL_time, hchi_eq]; ring
  have hq_d : ∀ t : ℝ, HasDerivAt (fun s => DiscreteCosmology.etaFLRW a t0 s / a s)
      (((a t)⁻¹ * a t - DiscreteCosmology.etaFLRW a t0 t * a' t) / a t ^ 2) t := fun t =>
    (heta_d t).fun_div (ha' t) (ha_pos t).ne'
  have hz_d : ∀ t : ℝ, HasDerivAt (fun s => DiscreteCosmology.zCosmo (a s) (a t0))
      (-(a t0 * a' t / a t ^ 2)) t := by
    intro t
    have hdiv := (hasDerivAt_const t (a t0)).fun_div (ha' t) (ha_pos t).ne'
    refine (hdiv.sub_const 1).congr_deriv ?_
    ring
  have hcomp_d : ∀ t : ℝ, HasDerivAt (fun s => dL (DiscreteCosmology.zCosmo (a s) (a t0)))
      (dL' (DiscreteCosmology.zCosmo (a t) (a t0)) * (-(a t0 * a' t / a t ^ 2))) t := fun t =>
    (hdL1 t).comp t (hz_d t)
  have heta0 : DiscreteCosmology.etaFLRW a t0 t0 = 0 := by
    simp [DiscreteCosmology.etaFLRW]
  have hz0 : DiscreteCosmology.zCosmo (a t0) (a t0) = 0 := by
    simp [DiscreteCosmology.zCosmo, div_self ha0.ne']
  have hdL_t0 : HasDerivAt (dL_time a t0) (-1) t0 := by
    have h := (hq_d t0).const_mul (-(a t0 ^ 2))
    rw [← hdL_time_eq] at h
    refine h.congr_deriv ?_
    rw [heta0, inv_mul_cancel₀ ha0.ne']
    field_simp [ha0.ne']; all_goals ring
  have hcomp_t0 : HasDerivAt (fun s => dL (DiscreteCosmology.zCosmo (a s) (a t0)))
      (d1 * (-H0)) t0 := by
    refine (hcomp_d t0).congr_deriv ?_
    rw [hz0, hd1]
    dsimp [H0, DiscreteCosmology.hubbleRate]
    field_simp [ha0.ne']
  have hmatch_deriv := hcomp_t0.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => (hmatch s).symm))
  have hd1_eq_eq : d1 * (-H0) = -1 := hmatch_deriv.unique hdL_t0
  have hd1_eq : d1 = 1 / H0 := by
    field_simp [hH0.ne'] at hd1_eq_eq ⊢; linarith
  -- Second derivative at t0
  have hz'_d : HasDerivAt (fun s => -(a t0 * a' s / a s ^ 2))
      (-(a t0 * (a'' t0 * a t0 ^ 2 - a' t0 * (2 * a t0 * a' t0)) / (a t0 ^ 2) ^ 2)) t0 := by
    have hnum := (ha''.const_mul (a t0))
    have hden := (ha' t0).fun_pow 2
    have hq := hnum.fun_div hden (pow_ne_zero 2 ha0.ne')
    refine hq.fun_neg.congr_deriv ?_
    push_cast; ring
  have hdL_time'_fun : ∀ t : ℝ, HasDerivAt (dL_time a t0)
      (-(a t0 ^ 2) * (1 - DiscreteCosmology.etaFLRW a t0 t * a' t) / a t ^ 2) t := by
    intro t
    have h := (hq_d t).const_mul (-(a t0 ^ 2))
    rw [← hdL_time_eq] at h
    refine h.congr_deriv ?_
    rw [inv_mul_cancel₀ (ha_pos t).ne']; ring
  have hdL_time_eq_der : ∀ t : ℝ,
      dL' (DiscreteCosmology.zCosmo (a t) (a t0)) * (-(a t0 * a' t / a t ^ 2)) =
      -(a t0 ^ 2) * (1 - DiscreteCosmology.etaFLRW a t0 t * a' t) / a t ^ 2 := by
    intro t
    have hh : HasDerivAt (fun s => dL (DiscreteCosmology.zCosmo (a s) (a t0)))
        (-(a t0 ^ 2) * (1 - DiscreteCosmology.etaFLRW a t0 t * a' t) / a t ^ 2) t :=
      (hdL_time'_fun t).congr_of_eventuallyEq (Filter.Eventually.of_forall hmatch)
    exact (hcomp_d t).unique hh
  have hlhs_d2 : HasDerivAt (fun s => dL' (DiscreteCosmology.zCosmo (a s) (a t0)) * (-(a t0 * a' s / a s ^ 2)))
      ((d2 * (-H0)) * (-H0) + d1 * (H0 ^ 2 * (2 + q0))) t0 := by
    have hd2' : HasDerivAt dL' d2 (DiscreteCosmology.zCosmo (a t0) (a t0)) := by rwa [hz0]
    have hf := hd2'.comp t0 (hz_d t0)
    have hprod := hf.fun_mul hz'_d
    refine hprod.congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [hz0, hd1]
    dsimp [H0, q0, DiscreteCosmology.hubbleRate, DiscreteCosmology.decelParam]
    field_simp [ha0.ne', ha'_pos.ne']; all_goals ring
  have hrhs_d2 : HasDerivAt (fun s => -(a t0 ^ 2) * (1 - DiscreteCosmology.etaFLRW a t0 s * a' s) / a s ^ 2)
      (3 * H0) t0 := by
    have hnum_in : HasDerivAt (fun s => 1 - DiscreteCosmology.etaFLRW a t0 s * a' s)
        (-((a t0)⁻¹ * a' t0)) t0 := by
      have hmul := (heta_d t0).fun_mul ha''
      rw [heta0, zero_mul, add_zero] at hmul
      exact hmul.const_sub 1
    have hnum := hnum_in.const_mul (-(a t0 ^ 2))
    have hden := (ha' t0).fun_pow 2
    have hq := hnum.fun_div hden (pow_ne_zero 2 ha0.ne')
    refine hq.congr_deriv ?_
    rw [heta0]
    push_cast
    dsimp [H0, DiscreteCosmology.hubbleRate]
    field_simp [ha0.ne']; all_goals ring
  have heq2 := (hlhs_d2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s => (hdL_time_eq_der s).symm))).unique hrhs_d2
  have hd2_eq : d2 = (1 - q0) / H0 := by
    rw [hd1_eq] at heq2
    field_simp [hH0.ne'] at heq2 ⊢
    linarith
  have hdL0_out : dL 0 = 0 := by
    have := hmatch t0
    rw [hz0] at this
    simpa [dL_time] using this
  exact ⟨hH0, hdL0_out, hd1_eq, hd2_eq⟩

/-- **Section 2 Theorem (`Perihelion_Quadrupole_And_FLRWKillingHubble`):**
1. **`CRY-144` GR Perihelion Advance:** Exact conservation of the Schwarzschild timelike Binet
   first integral, and first-order Poincare-Lindstedt secular resonance cancellation holds
   **iff** `k = 3`, i.e., `delta = 3 G M / p` (`Delta phi = 6 pi G M / (a (1 - e^2)) = 6 pi (G M / L)^2`).
2. **`CRY-074` Quadrupole GW Formula:** Traceless equal-mass binary `Q_{ij}(t)` (`Tr Q = 0`),
   exact 3rd derivative `sum (dddot{Q}_{ij})^2 = 32 mu^2 R^4 omega^6`, sky `TT` radiation pattern
   `f_quad(cos theta) = 1 + 6 cos^2 theta + cos^4 theta` (`f_quad 1 / f_quad 0 = 8`), exact Mathlib
   `intervalIntegral` `32 / 5` giving Peters-Mathews `P_GW = (32 / 5) G mu^2 R^4 omega^6`,
   and explicit `Tr(eps_+^2) = Tr(eps_x^2) = 2` normalization linking `2 * fluxGW` to `dP/dA`.
3. **`CRY-136` Hubble `d_L(z)` & `CRY-137` FLRW Killing Isometries:** All `6` `iso(3)` spatial Killing vectors
   (`3` translations + `3` `SO(3)` rotations) annihilate `L_K gFLRW4`, while `d_t` (`2 a a'`) and
   boosts fail for `a' != 0`; closed-form `d_L(z)` for dust / radiation / de Sitter and universal
   `HasDerivAt` Hubble-deceleration law `d_L(0) = 0`, `d_L'(0) = 1/H_0`, `d_L''(0) = (1 - q_0)/H_0`. -/
theorem Perihelion_Quadrupole_And_FLRWKillingHubble :
    ((∀ (u u' u'' : ℝ → ℝ) (p G M : ℝ),
        (∀ φ : ℝ, HasDerivAt u (u' φ) φ ∧ HasDerivAt u' (u'' φ) φ) →
        (∀ φ : ℝ, u'' φ + u φ = 1 / p + 3 * G * M * u φ ^ 2) →
        ∀ φ : ℝ, binetFirstIntegral p G M (u φ) (u' φ) = binetFirstIntegral p G M (u 0) (u' 0)) ∧
      (∀ (p e k : ℝ), p ≠ 0 → e ≠ 0 →
        (binetResidualPL p e 0 k 0 = 0 ∧
          ((∀ φ : ℝ, HasDerivAt (fun ε => binetResidualPL p e ε k φ) 0 0) ↔ k = 3)) ∧
        (∀ G M a L : ℝ, 0 < G → 0 < M → p = a * (1 - e ^ 2) → p = L ^ 2 / (G * M) →
          2 * Real.pi * (3 * G * M / p) = 6 * Real.pi * G * M / (a * (1 - e ^ 2)) ∧
          2 * Real.pi * (3 * G * M / p) = 6 * Real.pi * (G * M / L) ^ 2))) ∧
    ((∀ (mu R omega t : ℝ),
        (∀ i j : Fin 3,
          HasDerivAt (fun s => Qbin mu R omega s i j) (Qbin_d mu R omega t i j) t ∧
          HasDerivAt (fun s => Qbin_d mu R omega s i j) (Qbin_dd mu R omega t i j) t ∧
          HasDerivAt (fun s => Qbin_dd mu R omega s i j) (Qbin_ddd mu R omega t i j) t) ∧
        Matrix.trace (Qbin mu R omega t) = 0 ∧
        ∑ i : Fin 3, ∑ j : Fin 3, Qbin_ddd mu R omega t i j ^ 2 = 32 * mu ^ 2 * R ^ 4 * omega ^ 6) ∧
      (∀ (G mu R omega r θ φ t : ℝ),
        0 < G → r ≠ 0 →
        hPdot_quad G mu R omega r θ φ t ^ 2 + hCdot_quad G mu R omega r θ φ t ^ 2 +
          (hPdot_quad G mu R omega r θ (φ + Real.pi / 4) t ^ 2 +
            hCdot_quad G mu R omega r θ (φ + Real.pi / 4) t ^ 2) =
          (G / r) ^ 2 * 16 * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad (Real.cos θ) ∧
        (∑ i : Fin 4, ∑ j : Fin 4, GravitationalWaves.epsPlus4 i j ^ 2 = 2) ∧
        (∑ i : Fin 4, ∑ j : Fin 4, GravitationalWaves.epsCross4 i j ^ 2 = 2) ∧
        f_quad 1 / f_quad 0 = 8 ∧
        (∫ x in (-1 : ℝ)..1, f_quad x = 32 / 5) ∧
        (2 * Real.pi * r ^ 2 * ∫ x in (-1 : ℝ)..1,
          ((1 / (32 * Real.pi * G)) * 2 * ((G / r) ^ 2 * 8 * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad x)) =
          (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6) ∧
        (G / 5 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, Qbin_ddd mu R omega t i j ^ 2) =
          (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6 ∧
        (2 * GravitationalWaves.fluxGW G (hPdot_quad G mu R omega r θ φ t)
            (hCdot_quad G mu R omega r θ φ t) =
          (1 / (16 * Real.pi * G)) *
            (hPdot_quad G mu R omega r θ φ t ^ 2 + hCdot_quad G mu R omega r θ φ t ^ 2)))) ∧
    ((∀ (a a' : ℝ) (x : Fin 4 → ℝ),
        (∀ (i : Fin 3) (mu nu : Fin 4),
          lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
            (kTransFLRW i) 0 mu nu = 0) ∧
        (∀ (i : Fin 3) (mu nu : Fin 4),
          lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
            (kRotFLRW i x) (dkRotFLRW i) mu nu = 0) ∧
        (vecBracket4 (kRotFLRW 0 x) (dkRotFLRW 0) (kRotFLRW 1 x) (dkRotFLRW 1) = -kRotFLRW 2 x ∧
         vecBracket4 (kRotFLRW 0 x) (dkRotFLRW 0) (kTransFLRW 1) 0 = -kTransFLRW 2) ∧
        lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a') kTimeFLRW 0 1 1 =
          2 * a * a' ∧
        lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a')
          (kBoost1FLRW x) dkBoost1FLRW 0 1 = a ^ 2 - 1) ∧
      (∀ (t0 t H0 : ℝ), 0 < t0 → 0 < t → t ≤ t0 → 0 < H0 →
        (let H_d := DiscreteCosmology.hubbleRate (DiscreteCosmology.a_dust t0 t0)
            (DiscreteCosmology.a_dust' t0 t0)
         let z_d := DiscreteCosmology.zCosmo (DiscreteCosmology.a_dust t0 t)
            (DiscreteCosmology.a_dust t0 t0)
         dL_time (DiscreteCosmology.a_dust t0) t0 t = dL_dust H_d z_d) ∧
        (let H_r := DiscreteCosmology.hubbleRate (DiscreteCosmology.a_rad t0 t0)
            (DiscreteCosmology.a_rad' t0 t0)
         let z_r := DiscreteCosmology.zCosmo (DiscreteCosmology.a_rad t0 t)
            (DiscreteCosmology.a_rad t0 t0)
         dL_time (DiscreteCosmology.a_rad t0) t0 t = dL_rad H_r z_r) ∧
        (let z_dS := DiscreteCosmology.zCosmo (DiscreteCosmology.a_dS 1 H0 t)
            (DiscreteCosmology.a_dS 1 H0 t0)
         (DiscreteCosmology.a_dS 1 H0 t0 / DiscreteCosmology.a_dS 1 H0 t) *
           (DiscreteCosmology.a_dS 1 H0 t0 *
             DiscreteCosmology.etaFLRW (DiscreteCosmology.a_dS 1 H0) t t0) = dL_dS H0 z_dS) ∧
        (dL_dust H0 0 = 0 ∧ HasDerivAt (dL_dust H0) (1 / H0) 0 ∧
          HasDerivAt (fun z => (1 / H0) * (2 - 1 / Real.sqrt (1 + z))) ((1 - 1 / 2) / H0) 0) ∧
        (dL_rad H0 0 = 0 ∧ HasDerivAt (dL_rad H0) (1 / H0) 0 ∧
          HasDerivAt (fun _ : ℝ => 1 / H0) ((1 - 1) / H0) 0) ∧
        (dL_dS H0 0 = 0 ∧ HasDerivAt (dL_dS H0) (1 / H0) 0 ∧
          HasDerivAt (fun z => (1 + 2 * z) / H0) ((1 - (-1)) / H0) 0)) ∧
      (∀ (a a' a'' dL dL' : ℝ → ℝ) (t0 d1 d2 : ℝ),
        Continuous a → (∀ t : ℝ, 0 < a t) →
        (∀ t : ℝ, HasDerivAt a (a' t) t) → HasDerivAt a' (a'' t0) t0 → 0 < a' t0 →
        (∀ t : ℝ, HasDerivAt dL (dL' (DiscreteCosmology.zCosmo (a t) (a t0)))
          (DiscreteCosmology.zCosmo (a t) (a t0))) →
        dL' 0 = d1 → HasDerivAt dL' d2 0 →
        (∀ t : ℝ, dL (DiscreteCosmology.zCosmo (a t) (a t0)) = dL_time a t0 t) →
        dL 0 = 0 ∧
        d1 = 1 / DiscreteCosmology.hubbleRate (a t0) (a' t0) ∧
        d2 = (1 - DiscreteCosmology.decelParam (a t0) (a' t0) (a'' t0)) /
          DiscreteCosmology.hubbleRate (a t0) (a' t0))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro u u' u'' p G M hder hode φ
    refine const_all_of_hasDerivAt_zero (f := fun ψ => binetFirstIntegral p G M (u ψ) (u' ψ))
      (fun ψ => ?_) φ 0
    have h0 := binet_first_integral_hasDerivAt p G M ψ (hder ψ).1 (hder ψ).2
    refine h0.congr_deriv ?_
    rw [hode ψ]; ring
  · intro p e k hp he
    refine ⟨⟨(binetResidualPL_secular_iff p e k 0 hp).1, ?_⟩, ?_⟩
    · constructor
      · intro hderiv
        have hz := (hderiv 0).unique (binetResidualPL_secular_iff p e k 0 hp).2
        simp only [Real.cos_zero, mul_one] at hz
        have he_nz : 2 * (e / p) ≠ 0 := mul_ne_zero two_ne_zero (div_ne_zero he hp)
        have hk3 : k - 3 = 0 := by
          have : (k - 3) * (2 * (e / p)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right he_nz
        linarith
      · rintro rfl φ
        simpa using (binetResidualPL_secular_iff p e 3 φ hp).2
    · intro G M a L hG hM hpa hpL
      have hL : L ≠ 0 := by
        intro h0; apply hp; rw [hpL, h0]; ring
      refine ⟨by rw [hpa]; ring, ?_⟩
      rw [hpL]; field_simp [hG.ne', hM.ne', hL]; all_goals ring
  · intro mu R omega t
    obtain ⟨htr, hddd⟩ := qbin_trace_and_ddd_sq mu R omega t
    exact ⟨fun i j => qbin_hasDerivAt_all mu R omega t i j, htr, hddd⟩
  · intro G mu R omega r θ φ t hG hr
    obtain ⟨_, _, havg, ⟨heP, heC, _⟩, hrat, hint, _⟩ :=
      quad_waveform_and_angular_integral G mu R omega r θ φ t
    have hpow : (G / 5 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, Qbin_ddd mu R omega t i j ^ 2) =
        (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6 := by
      rw [(qbin_trace_and_ddd_sq mu R omega t).2]; ring
    have hint2 : 2 * Real.pi * r ^ 2 * ∫ x in (-1 : ℝ)..1,
        ((1 / (32 * Real.pi * G)) * 2 * ((G / r) ^ 2 * 8 * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad x)) =
        (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6 := by
      have hrew : (fun x => (1 / (32 * Real.pi * G)) * 2 * ((G / r) ^ 2 * 8 * mu ^ 2 * R ^ 4 * omega ^ 6 * f_quad x)) =
          (fun x => ((1 / (32 * Real.pi * G)) * 2 * ((G / r) ^ 2 * 8 * mu ^ 2 * R ^ 4 * omega ^ 6)) * f_quad x) := by
        ext x; ring
      rw [hrew, intervalIntegral.integral_const_mul, hint]
      field_simp [hG.ne', hr, Real.pi_ne_zero]
      ring
    have hflux : 2 * GravitationalWaves.fluxGW G (hPdot_quad G mu R omega r θ φ t)
        (hCdot_quad G mu R omega r θ φ t) =
        (1 / (16 * Real.pi * G)) *
          (hPdot_quad G mu R omega r θ φ t ^ 2 + hCdot_quad G mu R omega r θ φ t ^ 2) := by
      unfold GravitationalWaves.fluxGW; ring
    exact ⟨havg, heP, heC, hrat, hint, hint2, hpow, hflux⟩
  · intro a a' x
    obtain ⟨htr, hrot, ⟨hb1, _⟩, ⟨hm1, _⟩, htime, hboost⟩ := flrw_killing_and_nonkilling a a' x
    exact ⟨htr, hrot, ⟨hb1, hm1⟩, htime, hboost⟩
  · intro t0 t H0 ht0 ht htt0 hH0
    obtain ⟨hd1, hd2, hd3, ⟨hd0, hd1d, hd2d, _⟩, ⟨hr0, hr1d, hr2d⟩, ⟨hs0, hs1d, hs2d, _⟩⟩ :=
      dL_models_exact_and_taylor t0 t H0 ht0 ht htt0 hH0.ne'
    refine ⟨hd1, hd2, hd3 hH0, ⟨hd0, hd1d, ?_⟩, ⟨hr0, hr1d, ?_⟩, ⟨hs0, hs1d, ?_⟩⟩
    · exact hd2d.congr_deriv (by ring)
    · exact hr2d.congr_deriv (by ring)
    · exact hs2d.congr_deriv (by ring)
  · intro a a' a'' dL dL' t0 d1 d2 hac hap ha' ha'' ha'_pos hdL1 hd1 hd2 hmatch
    exact (dL_general_flrw_hubble_decel hac hap ha' ha'' ha'_pos hdL1 hd1 hd2 hmatch).2

/-! ## §3. Cross-Sector Planck Locking (`CRY-101`) & Atomic Nucleus `SU(4)_{SI}` + Nilsson Magic Numbers (`CRY-158`) -/

/-! ### §3.1 Universal 6-Sector Planck Locking (`CRY-101`) -/

/-- Parameterized two-level Jaynes-Cummings maximum Rabi population-transfer amplitude
`g_c^2 / (g_c^2 + (h_spin * omega - h_EM * omega)^2 / 4)` with unsealed spin quantum `h_spin`
and EM photon quantum `h_EM`. -/
noncomputable def rabiMaxAmp (g_c h_spin h_EM ω : ℝ) : ℝ :=
  g_c ^ 2 / (g_c ^ 2 + (h_spin * ω - h_EM * ω) ^ 2 / 4)

/-- Generalized `FCC12` wavefunction local `U(1)` phase factor `exp(i q Lambda(x) / h_walk)`. -/
noncomputable def walkGaugePhase (h_walk q : ℝ) (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ)
    (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12) : ℂ :=
  Complex.exp (Complex.I * ((q * Λ x / h_walk : ℝ) : ℂ))

/-- Generalized `FCC12` Peierls link `U_Lambda(x, e)` with independent EM action quantum `h_EM`. -/
noncomputable def peierlsLink (h_EM q : ℝ) (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ)
    (U : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → Fin 12 → ℂ)
    (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12) (e : Fin 12) : ℂ :=
  PathIntegralAndAharonovBohm.gaugeAct (walkGaugePhase h_EM q Λ) U x e

/-- Canonical `E_{12}` spin-`1/2` operators `S_a = (hbar / 2) weylPauli2 a` from `BellAndSpeedLimit.weylPauli2`. -/
noncomputable def spinOpE12 (hbar : ℝ) (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((hbar / 2 : ℝ) : ℂ) • BellAndSpeedLimit.weylPauli2 a

private lemma rabiMaxAmp_resonance_iff {g_c h_spin h_EM ω : ℝ}
    (hg : 0 < g_c) (hω : 0 < ω) :
    rabiMaxAmp g_c h_spin h_EM ω ≤ 1 ∧
    (rabiMaxAmp g_c h_spin h_EM ω = 1 ↔ h_spin = h_EM) := by
  have hg2 : 0 < g_c ^ 2 := sq_pos_of_pos hg
  have hden : 0 < g_c ^ 2 + (h_spin * ω - h_EM * ω) ^ 2 / 4 := by positivity
  refine ⟨div_le_one_of_le₀ (by linarith [sq_nonneg (h_spin * ω - h_EM * ω)]) hden.le, ?_⟩
  constructor
  · intro heq
    unfold rabiMaxAmp at heq
    rw [div_eq_one_iff_eq hden.ne'] at heq
    have hsq0 : (h_spin * ω - h_EM * ω) ^ 2 = 0 := by linarith
    have hlin : (h_spin - h_EM) * ω = 0 := by
      have := sq_eq_zero_iff.mp hsq0
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hω.ne')
  · rintro rfl
    unfold rabiMaxAmp
    simp [hg2.ne']

private lemma peierls_gauge_lock_iff {h_walk h_EM : ℝ} (hw : h_walk ≠ 0) (he : h_EM ≠ 0) :
    ((∀ (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ) (q : ℝ)
        (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
        walkGaugePhase h_walk q Λ x * star (walkGaugePhase h_EM q Λ x) = 1) ↔
      h_walk = h_EM) ∧
    (h_walk = h_EM →
      ∀ (q : ℝ) (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ)
        (U : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → Fin 12 → ℂ)
        (ψ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℂ)
        (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
        PathIntegralAndAharonovBohm.covHop (peierlsLink h_EM q Λ U)
          (fun y => walkGaugePhase h_walk q Λ y * ψ y) x =
          walkGaugePhase h_walk q Λ x * PathIntegralAndAharonovBohm.covHop U ψ x) := by
  have hnorm : ∀ h q Λ x, ‖walkGaugePhase h q Λ x‖ = 1 := by
    intro h q Λ x
    simpa [walkGaugePhase, mul_comm] using Complex.norm_exp_ofReal_mul_I (q * Λ x / h)
  have hcov : h_walk = h_EM →
      ∀ (q : ℝ) (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ)
        (U : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → Fin 12 → ℂ)
        (ψ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℂ)
        (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
        PathIntegralAndAharonovBohm.covHop (peierlsLink h_EM q Λ U)
          (fun y => walkGaugePhase h_walk q Λ y * ψ y) x =
          walkGaugePhase h_walk q Λ x * PathIntegralAndAharonovBohm.covHop U ψ x := by
    rintro rfl q Λ U ψ x
    unfold PathIntegralAndAharonovBohm.covHop peierlsLink PathIntegralAndAharonovBohm.gaugeAct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hmul : star (walkGaugePhase h_walk q Λ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e)) *
        walkGaugePhase h_walk q Λ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hnorm, one_pow, Complex.ofReal_one]
    calc (walkGaugePhase h_walk q Λ x * U x e *
            star (walkGaugePhase h_walk q Λ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e))) *
          (walkGaugePhase h_walk q Λ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e) *
            ψ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e))
        = walkGaugePhase h_walk q Λ x * U x e *
            (star (walkGaugePhase h_walk q Λ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e)) *
              walkGaugePhase h_walk q Λ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e)) *
            ψ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e) := by ring
      _ = walkGaugePhase h_walk q Λ x *
            (U x e * ψ (x + Physics.SpaceTime.E12ParityAndS1WaveBridge.fccShiftVec e)) := by
          rw [hmul, mul_one]; ring
  refine ⟨?_, hcov⟩
  constructor
  · intro hall
    by_contra hne
    have hdiff : (1 / h_walk - 1 / h_EM) ≠ 0 := by
      intro h0; apply hne
      field_simp [hw, he] at h0; linarith
    let q0 : ℝ := (Real.pi / 2) / (1 / h_walk - 1 / h_EM)
    have h1 := hall (fun _ => 1) q0 0
    have hstar : star (walkGaugePhase h_EM q0 (fun _ => 1) 0) =
        Complex.exp (-Complex.I * ((q0 * 1 / h_EM : ℝ) : ℂ)) := by
      unfold walkGaugePhase
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hstar, walkGaugePhase, ← Complex.exp_add] at h1
    have hexp : Complex.I * ((q0 * 1 / h_walk : ℝ) : ℂ) + -Complex.I * ((q0 * 1 / h_EM : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      have hsub_r : h_EM - h_walk ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hsub_c : ((h_EM : ℂ) - (h_walk : ℂ)) ≠ 0 := by
        intro h0; apply hsub_r
        exact Complex.ofReal_inj.mp (by push_cast; exact h0)
      dsimp [q0]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hw, Complex.ofReal_ne_zero.mpr he, hsub_c]
      ring
    rw [hexp, Complex.exp_ofReal_mul_I] at h1
    have hre := congrArg Complex.re h1
    simp [Real.cos_pi_div_two] at hre
  · rintro rfl Λ q x
    rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]

private lemma six_sector_planck_lock_and_nonabelian {h_walk h_EM h_spin h_JC h_rad h_hor : ℝ}
    (hw : 0 < h_walk) (he : 0 < h_EM) (_hs : 0 < h_spin) (hj : 0 < h_JC)
    (_hr : 0 < h_rad) (hh : 0 < h_hor) :
    ((∀ g_c ω : ℝ, 0 < g_c → 0 < ω → rabiMaxAmp g_c h_spin h_EM ω = 1) ∧
      (∀ ω : ℝ, 0 < ω → h_EM * ω / h_JC = ω) ∧
      (∀ (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ) (q : ℝ)
        (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
        walkGaugePhase h_walk q Λ x * star (walkGaugePhase h_EM q Λ x) = 1) ∧
      (∀ a ω : ℝ, 0 < a → 0 < ω →
        Real.exp (-(h_spin * ω) / (h_hor * a / (2 * Real.pi))) = Real.exp (-2 * Real.pi * ω / a) ∧
        Real.exp (h_rad * ω / (h_hor * a / (2 * Real.pi))) = Real.exp (2 * Real.pi * ω / a)) →
      h_walk = h_EM ∧ h_spin = h_EM ∧ h_JC = h_EM ∧ h_rad = h_EM ∧ h_hor = h_EM) ∧
    (∀ hbar : ℝ,
      spinOpE12 hbar 1 * spinOpE12 hbar 2 - spinOpE12 hbar 2 * spinOpE12 hbar 1 =
        (Complex.I * (hbar : ℂ)) • spinOpE12 hbar 0 ∧
      (spinOpE12 hbar 1 * spinOpE12 hbar 2 - spinOpE12 hbar 2 * spinOpE12 hbar 1 ≠ 0 → hbar ≠ 0) ∧
      (0 < hbar → spinOpE12 hbar 1 * spinOpE12 hbar 2 - spinOpE12 hbar 2 * spinOpE12 hbar 1 ≠ 0)) := by
  constructor
  · rintro ⟨hrabi, hjc, hpeierls, hkms⟩
    have hsp_em : h_spin = h_EM :=
      (rabiMaxAmp_resonance_iff one_pos one_pos).2.mp (hrabi 1 1 one_pos one_pos)
    have hjc_em : h_JC = h_EM := by
      have h1 := hjc 1 one_pos
      field_simp [hj.ne'] at h1
      linarith
    have hw_em : h_walk = h_EM :=
      (peierls_gauge_lock_iff hw.ne' he.ne').1.mp hpeierls
    have hkms1 := hkms 1 1 one_pos one_pos
    have hsp_h : -(h_spin * 1) / (h_hor * 1 / (2 * Real.pi)) = -2 * Real.pi * 1 / 1 :=
      Real.exp_injective hkms1.1
    have hrad_h : h_rad * 1 / (h_hor * 1 / (2 * Real.pi)) = 2 * Real.pi * 1 / 1 :=
      Real.exp_injective hkms1.2
    have hhh_sp : h_hor = h_spin := by
      field_simp [hh.ne', Real.pi_ne_zero] at hsp_h; linarith
    have hrad_hh : h_rad = h_hor := by
      field_simp [hh.ne', Real.pi_ne_zero] at hrad_h; linarith
    exact ⟨hw_em, hsp_em, hjc_em, by rw [hrad_hh, hhh_sp, hsp_em], by rw [hhh_sp, hsp_em]⟩
  · intro hbar
    obtain ⟨_, _, _, _, _, _, hp0, hp1, hp2⟩ := BellAndSpeedLimit.W_chiral_unitary_and_pauli
    have hcomm : spinOpE12 hbar 1 * spinOpE12 hbar 2 - spinOpE12 hbar 2 * spinOpE12 hbar 1 =
        (Complex.I * (hbar : ℂ)) • spinOpE12 hbar 0 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [spinOpE12, hp0, hp1, hp2, BellAndSpeedLimit.matSZZ_3, BellAndSpeedLimit.matSXZ_3,
          BellAndSpeedLimit.matJ2_3, Matrix.map, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring
    refine ⟨hcomm, ?_, ?_⟩
    · intro hnz h0
      apply hnz
      rw [h0]
      simp [spinOpE12]
    · intro hpos heq
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) heq
      rw [hcomm] at h00
      simp [spinOpE12, hp0, BellAndSpeedLimit.matSZZ_3, Matrix.map] at h00
      nlinarith

/-! ### §3.2 Atomic Nucleus `SU(4)_{SI}` + Pauli Obstruction + Liquid Drop + Nilsson Magic Numbers (`CRY-158`) -/

/-- Index swap `1 <-> 2` on `Fin 4` representing spin/isospin exchange of two particles (`Fin 2 x Fin 2`). -/
def swapIdx4 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

/-- Exact integer `4 x 4` Pauli dot product `sigma_1 . sigma_2 = 2 P_swap - I_4`. -/
def sigmaDotZ4 (i j : Fin 4) : ℤ :=
  2 * (if i = swapIdx4 j then 1 else 0) - (if i = j then 1 else 0)

/-- Exact integer `16 x 16` `(sigma_1 . sigma_2)` acting on 2-nucleon spin `x` isospin space. -/
def sigmaDotZ16 : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j =>
    (if i.val % 4 = j.val % 4 then (1 : ℤ) else 0) *
      sigmaDotZ4 ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩
                 ⟨j.val / 4, Nat.div_lt_of_lt_mul j.isLt⟩

/-- Exact integer `16 x 16` spin-isospin operator `(sigma_1 . sigma_2)(tau_1 . tau_2)`. -/
def sigmaTauZ16 : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j =>
    sigmaDotZ4 ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩
               ⟨j.val / 4, Nat.div_lt_of_lt_mul j.isLt⟩ *
    sigmaDotZ4 ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
               ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Cleared integer projector `4 * P_{(S=1, I=0)} = (I_4 + P_swap) x (I_4 - P_swap)` (`16 x 16`). -/
def P01_Z4 : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j =>
    let s1 : Fin 4 := ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩
    let s2 : Fin 4 := ⟨j.val / 4, Nat.div_lt_of_lt_mul j.isLt⟩
    let t1 : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    let t2 : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    ((if s1 = s2 then (1 : ℤ) else 0) + (if s1 = swapIdx4 s2 then 1 else 0)) *
    ((if t1 = t2 then (1 : ℤ) else 0) - (if t1 = swapIdx4 t2 then 1 else 0))

/-- Cleared integer projector `4 * P_{(S=0, I=1)} = (I_4 - P_swap) x (I_4 + P_swap)` (`16 x 16`). -/
def P10_Z4 : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j =>
    let s1 : Fin 4 := ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩
    let s2 : Fin 4 := ⟨j.val / 4, Nat.div_lt_of_lt_mul j.isLt⟩
    let t1 : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
    let t2 : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    ((if s1 = s2 then (1 : ℤ) else 0) - (if s1 = swapIdx4 s2 then 1 else 0)) *
    ((if t1 = t2 then (1 : ℤ) else 0) + (if t1 = swapIdx4 t2 then 1 else 0))

/-- Complex Kronecker tensor product `(Fin 2 x Fin 2) -> Matrix (Fin 4) (Fin 4) ℂ`. -/
def kron2to4 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    A ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩ *
    B ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Complex Kronecker tensor product `(Fin 4 x Fin 4) -> Matrix (Fin 16) (Fin 16) ℂ`. -/
def kron4to16 (A B : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 16) (Fin 16) ℂ :=
  fun i j =>
    A ⟨i.val / 4, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / 4, Nat.div_lt_of_lt_mul j.isLt⟩ *
    B ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Explicit Pauli spin-dot operator `sum_{a=1}^3 sigma_a x sigma_a` built from `weylPauli2`. -/
noncomputable def sigmaDotC4 : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ a : Fin 3, kron2to4 (BellAndSpeedLimit.weylPauli2 a) (BellAndSpeedLimit.weylPauli2 a)

/-- Explicit spin-isospin operator `(sigma_1 . sigma_2)(tau_1 . tau_2)` on `ℂ^16`. -/
noncomputable def sigmaTauC16 : Matrix (Fin 16) (Fin 16) ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    kron4to16 (kron2to4 (BellAndSpeedLimit.weylPauli2 a) (BellAndSpeedLimit.weylPauli2 a))
              (kron2to4 (BellAndSpeedLimit.weylPauli2 b) (BellAndSpeedLimit.weylPauli2 b))

/-- Scaled integer spin-isospin matrix check (`decide +kernel` with zero free variables!). -/
private lemma su4_a2_matrix_chk :
    (sigmaDotZ16 * P01_Z4 = P01_Z4 ∧
     sigmaDotZ16 * P10_Z4 = (-3 : ℤ) • P10_Z4 ∧
     sigmaTauZ16 * P01_Z4 = (-3 : ℤ) • P01_Z4 ∧
     sigmaTauZ16 * P10_Z4 = (-3 : ℤ) • P10_Z4 ∧
     P01_Z4 * P01_Z4 = (4 : ℤ) • P01_Z4 ∧
     P10_Z4 * P10_Z4 = (4 : ℤ) • P10_Z4 ∧
     P01_Z4 * P10_Z4 = 0 ∧
     P01_Z4.trace = 12 ∧
     P10_Z4.trace = 12) ∧
    (Nat.choose 6 3 = 20 ∧ Nat.choose 4 3 = 4 ∧ 20 + 40 + 4 = (64 : ℕ) ∧ 2 * 2 + 4 * 4 = (20 : ℕ) ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).flatMap fun j =>
          (List.finRange 4).filter (fun k => decide (i.val ≤ j.val ∧ j.val ≤ k.val))).length = 20 ∧
      ((List.finRange 4).flatMap fun i =>
        (List.finRange 4).flatMap fun j =>
          (List.finRange 4).filter (fun k => decide (i.val < j.val ∧ j.val < k.val))).length = 4 ∧
      (∀ S I : Fin 2,
        ((if (0 + S.val + I.val) % 2 = 0 then (1 : ℤ) else -1) = -1 ↔
          (S.val = 1 ∧ I.val = 0) ∨ (S.val = 0 ∧ I.val = 1)))) := by
  decide +kernel

private def kron2to4Z (A B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j =>
    A ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩ *
    B ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩

private lemma sigmaDotZ4_from_pauli :
    kron2to4Z BellAndSpeedLimit.matSZZ_3 BellAndSpeedLimit.matSZZ_3 +
    kron2to4Z BellAndSpeedLimit.matSXZ_3 BellAndSpeedLimit.matSXZ_3 -
    kron2to4Z BellAndSpeedLimit.matJ2_3 BellAndSpeedLimit.matJ2_3 =
      Matrix.of sigmaDotZ4 := by
  decide +kernel

private lemma sigmaDotC4_eq_cast :
    sigmaDotC4 = (Matrix.of sigmaDotZ4).map (Int.cast : ℤ → ℂ) := by
  obtain ⟨_, _, _, _, _, _, hp0, hp1, hp2⟩ := BellAndSpeedLimit.W_chiral_unitary_and_pauli
  have hsum : sigmaDotC4 =
      kron2to4 (BellAndSpeedLimit.matSZZ_3.map (Int.cast : ℤ → ℂ))
        (BellAndSpeedLimit.matSZZ_3.map (Int.cast : ℤ → ℂ)) +
      kron2to4 (BellAndSpeedLimit.matSXZ_3.map (Int.cast : ℤ → ℂ))
        (BellAndSpeedLimit.matSXZ_3.map (Int.cast : ℤ → ℂ)) -
      kron2to4 (BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ))
        (BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ)) := by
    have hk2 : kron2to4 (Complex.I • BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ))
        (Complex.I • BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ)) =
        -(kron2to4 (BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ))
          (BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ))) := by
      ext i j
      simp only [kron2to4, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination Complex.I_sq *
        (BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ)
          ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩ *
         BellAndSpeedLimit.matJ2_3.map (Int.cast : ℤ → ℂ)
          ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
    unfold sigmaDotC4
    rw [Fin.sum_univ_three]
    change kron2to4 (BellAndSpeedLimit.weylPauli2 0) (BellAndSpeedLimit.weylPauli2 0) +
      kron2to4 (BellAndSpeedLimit.weylPauli2 1) (BellAndSpeedLimit.weylPauli2 1) +
      kron2to4 (BellAndSpeedLimit.weylPauli2 2) (BellAndSpeedLimit.weylPauli2 2) = _
    rw [hp0, hp1, hp2, hk2, sub_eq_add_neg, add_assoc]
  rw [hsum, ← sigmaDotZ4_from_pauli]
  ext i j
  simp [kron2to4, kron2to4Z]

private lemma sigmaTauC16_eq_cast :
    sigmaTauC16 = sigmaTauZ16.map (Int.cast : ℤ → ℂ) := by
  have hfac : sigmaTauC16 = kron4to16 sigmaDotC4 sigmaDotC4 := by
    ext i j
    simp only [sigmaTauC16, sigmaDotC4, kron4to16, Matrix.sum_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [hfac, sigmaDotC4_eq_cast]
  ext i j
  simp [sigmaTauZ16, kron4to16]

/-- Semi-empirical Weizsacker liquid-drop mass excess `E(A, Z)` (`shape, not a result`). -/
noncomputable def E_LDM (aV aS aC aA A Z : ℝ) : ℝ :=
  -aV * A + aS * A ^ ((2 : ℝ) / 3) + aC * Z ^ 2 / A ^ ((1 : ℝ) / 3) + aA * (A - 2 * Z) ^ 2 / A

/-- Beta-stability valley charge `Z*(A) = A / (2 + (aC / (2 aA)) A^{2/3})`. -/
noncomputable def Z_beta (aC aA A : ℝ) : ℝ :=
  A / (2 + (aC / (2 * aA)) * A ^ ((2 : ℝ) / 3))

/-- Second-order quadrupole fission energy coefficient `(2/5) aS A^{2/3} - (1/5) aC Z^2 / A^{1/3}`. -/
noncomputable def fissCoeff (aS aC A Z : ℝ) : ℝ :=
  (2 / 5 : ℝ) * aS * A ^ ((2 : ℝ) / 3) - (1 / 5 : ℝ) * aC * Z ^ 2 / A ^ ((1 : ℝ) / 3)

private lemma ldm_beta_valley_and_fission {aV aS aC aA A Z : ℝ}
    (_haS : 0 < aS) (haC : 0 < aC) (haA : 0 < aA) (hA : 0 < A) :
    let dE := fun z => 2 * aC * z / A ^ ((1 : ℝ) / 3) - 4 * aA * (A - 2 * z) / A
    HasDerivAt (fun z => E_LDM aV aS aC aA A z) (dE Z) Z ∧
    HasDerivAt dE (2 * aC / A ^ ((1 : ℝ) / 3) + 8 * aA / A) Z ∧
    0 < 2 * aC / A ^ ((1 : ℝ) / 3) + 8 * aA / A ∧
    (dE Z = 0 ↔ Z = Z_beta aC aA A) ∧
    (0 < Z_beta aC aA A ∧ Z_beta aC aA A < A / 2) ∧
    (fissCoeff aS aC A Z < 0 ↔ 2 * aS / aC < Z ^ 2 / A) := by
  intro dE
  have hA13 : 0 < A ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hA _
  have hA23 : 0 < A ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hA _
  have hid := hasDerivAt_id Z
  have hd1 : HasDerivAt (fun z => E_LDM aV aS aC aA A z) (dE Z) Z := by
    have hz2 : HasDerivAt (fun z : ℝ => aC * z ^ 2 / A ^ ((1 : ℝ) / 3))
        (2 * aC * Z / A ^ ((1 : ℝ) / 3)) Z := by
      have h := (((hid.fun_pow 2).const_mul aC).div_const (A ^ ((1 : ℝ) / 3)))
      refine h.congr_deriv ?_; simp [Nat.cast_ofNat]; ring
    have ha2 : HasDerivAt (fun z : ℝ => aA * (A - 2 * z) ^ 2 / A)
        (-4 * aA * (A - 2 * Z) / A) Z := by
      have hlin : HasDerivAt (fun z : ℝ => A - 2 * z) (-2) Z := by
        simpa using ((hid.const_mul 2).const_sub A)
      have h := ((hlin.fun_pow 2).const_mul aA).div_const A
      refine h.congr_deriv ?_; simp [Nat.cast_ofNat]; ring
    have h0 : HasDerivAt (fun _ : ℝ => -aV * A + aS * A ^ ((2 : ℝ) / 3)) 0 Z :=
      hasDerivAt_const Z _
    refine ((h0.fun_add hz2).fun_add ha2).congr_deriv ?_
    dsimp [dE]; ring
  have hd2 : HasDerivAt dE (2 * aC / A ^ ((1 : ℝ) / 3) + 8 * aA / A) Z := by
    have h1 : HasDerivAt (fun z => 2 * aC * z / A ^ ((1 : ℝ) / 3))
        (2 * aC / A ^ ((1 : ℝ) / 3)) Z := by
      simpa using ((hid.const_mul (2 * aC)).div_const (A ^ ((1 : ℝ) / 3)))
    have h2 : HasDerivAt (fun z => 4 * aA * (A - 2 * z) / A) (-(8 * aA / A)) Z := by
      have hlin := ((hid.const_mul 2).const_sub A)
      refine ((hlin.const_mul (4 * aA)).div_const A).congr_deriv ?_; ring
    refine (h1.fun_sub h2).congr_deriv ?_; ring
  have hcurv : 0 < 2 * aC / A ^ ((1 : ℝ) / 3) + 8 * aA / A := by positivity
  have hmin : dE Z = 0 ↔ Z = Z_beta aC aA A := by
    have hden_pos : 0 < 2 + (aC / (2 * aA)) * A ^ ((2 : ℝ) / 3) := by positivity
    have hpow : A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) = A := by
      rw [← Real.rpow_add hA]; norm_num
    have hinv_eq : 1 / A ^ ((1 : ℝ) / 3) = A ^ ((2 : ℝ) / 3) / A := by
      calc 1 / A ^ ((1 : ℝ) / 3)
          = A ^ ((2 : ℝ) / 3) / (A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 3)) := by
              field_simp [hA13.ne', hA23.ne']
        _ = A ^ ((2 : ℝ) / 3) / A := by rw [hpow]
    have hdE_rew : dE Z = 2 * aC * Z * (A ^ ((2 : ℝ) / 3) / A) - 4 * aA * (A - 2 * Z) / A := by
      dsimp [dE]
      rw [show 2 * aC * Z / A ^ ((1 : ℝ) / 3) = 2 * aC * Z * (1 / A ^ ((1 : ℝ) / 3)) by ring, hinv_eq]
    rw [hdE_rew]
    dsimp [Z_beta]
    constructor
    · intro h0
      field_simp [hA.ne', haA.ne', hden_pos.ne'] at h0 ⊢
      linarith
    · intro hZ
      rw [hZ]
      field_simp [hA.ne', haA.ne', hden_pos.ne']
      all_goals ring
  have hzbounds : 0 < Z_beta aC aA A ∧ Z_beta aC aA A < A / 2 := by
    have hden_pos : 0 < 2 + (aC / (2 * aA)) * A ^ ((2 : ℝ) / 3) := by positivity
    have hgt2 : 2 < 2 + (aC / (2 * aA)) * A ^ ((2 : ℝ) / 3) := by
      linarith [mul_pos (div_pos haC (mul_pos two_pos haA)) hA23]
    refine ⟨div_pos hA hden_pos, ?_⟩
    unfold Z_beta
    exact (div_lt_div_iff₀ hden_pos two_pos).mpr (by nlinarith)
  have hfiss : fissCoeff aS aC A Z < 0 ↔ 2 * aS / aC < Z ^ 2 / A := by
    have hpow : A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) = A := by
      rw [← Real.rpow_add hA]; norm_num
    unfold fissCoeff
    constructor
    · intro hlt
      have h1 : 2 * aS * A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) < aC * Z ^ 2 := by
        have hm : (2 / 5 : ℝ) * aS * A ^ ((2 : ℝ) / 3) < (1 / 5 : ℝ) * aC * Z ^ 2 / A ^ ((1 : ℝ) / 3) := by
          linarith
        have hmul := mul_lt_mul_of_pos_right hm hA13
        rw [div_mul_cancel₀ _ hA13.ne'] at hmul
        linarith
      rw [mul_assoc, hpow] at h1
      exact (div_lt_div_iff₀ haC hA).mpr (by linarith)
    · intro hlt
      have hlt' := (div_lt_div_iff₀ haC hA).mp hlt
      have h1 : 2 * aS * (A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 3)) < aC * Z ^ 2 := by
        rw [hpow]; linarith
      have h2 : (2 / 5 : ℝ) * aS * A ^ ((2 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) < (1 / 5 : ℝ) * aC * Z ^ 2 := by
        linarith
      have hdiv := (lt_div_iff₀ hA13).mpr h2
      linarith
  exact ⟨hd1, hd2, hcurv, hmin, hzbounds, hfiss⟩

/-- Rational `3D` Nilsson energy `E = (N + 3/2) - alpha_SO <l.s> - beta_l (l(l+1) - N(N+3)/2)`
in units of `hbar * omega_0` (`two_j = 2*j`, `two_ls = l` for `j = l + 1/2`, `-(l + 1)` for `j = l - 1/2`). -/
def E_nilsson (aSO bl : ℚ) (N l two_j : ℕ) : ℚ :=
  let two_ls : ℤ := if two_j = 2 * l + 1 then (l : ℤ) else -((l : ℤ) + 1)
  (N : ℚ) + (3 / 2 : ℚ) - aSO * (two_ls : ℚ) / 2 -
    bl * ((l : ℚ) * ((l : ℚ) + 1) - (N : ℚ) * ((N : ℚ) + 3) / 2)

/-- Exact integer `2000 * E_nilsson (13/100) (23/1000)` for fast kernel evaluation. -/
def nilssonZ (N l two_j : ℕ) : ℤ :=
  let two_ls : ℤ := if two_j = 2 * l + 1 then (l : ℤ) else -((l : ℤ) + 1)
  2000 * (N : ℤ) + 3000 - 130 * two_ls -
    23 * (2 * (l : ℤ) * ((l : ℤ) + 1) - (N : ℤ) * ((N : ℤ) + 3))

private lemma E_nilsson_eq_nilssonZ (N l two_j : ℕ) :
    E_nilsson (13 / 100) (23 / 1000) N l two_j = (nilssonZ N l two_j : ℚ) / 2000 := by
  unfold E_nilsson nilssonZ
  push_cast
  split_ifs <;> ring

/-- Pure `3D` harmonic oscillator (`aSO = 0, bl = 0`) scaled energy `2 * E_HO = 2 N + 3`. -/
def hoZ (N : ℕ) : ℤ :=
  2 * (N : ℤ) + 3

/-- Canonical Nilsson subshell table `N = 0..7`, returning `(energyZ, deg, N, l, two_j)`. -/
def nilssonShells (useParams : Bool) : List (ℤ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun N =>
    ((List.range (N + 1)).filter fun l => decide ((N - l) % 2 = 0)).flatMap fun l =>
      let jList : List ℕ := if l = 0 then [1] else [2 * l + 1, 2 * l - 1]
      jList.map fun two_j =>
        let eZ := if useParams then nilssonZ N l two_j else hoZ N
        (eZ, two_j + 1, N, l, two_j)

private def insertShell (x : ℤ × ℕ × ℕ × ℕ × ℕ) :
    List (ℤ × ℕ × ℕ × ℕ × ℕ) → List (ℤ × ℕ × ℕ × ℕ × ℕ)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertShell x ys

/-- Sort Nilsson/HO subshells by ascending scaled energy. -/
def sortShells : List (ℤ × ℕ × ℕ × ℕ × ℕ) → List (ℤ × ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | x :: xs => insertShell x (sortShells xs)

/-- Accumulate subshell degeneracies and emit positive shell gaps below cumulative occupation `150`. -/
def cumGapsAux (acc : ℕ) : List (ℤ × ℕ × ℕ × ℕ × ℕ) → List (ℤ × ℕ)
  | [] => []
  | [_] => []
  | x :: y :: rest =>
      let acc' := acc + x.2.1
      let g := y.1 - x.1
      (if acc' < 150 && g > 0 then [(g, acc')] else []) ++ cumGapsAux acc' (y :: rest)

private def insertGap (x : ℤ × ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => [x]
  | y :: ys =>
      if x.1 > y.1 || (x.1 = y.1 && x.2 ≤ y.2) then x :: y :: ys else y :: insertGap x ys

/-- Sort shell gaps by descending gap size (tie-breaking by ascending cumulative occupation). -/
def sortGapsDesc : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => []
  | x :: xs => insertGap x (sortGapsDesc xs)

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

/-- Sort cumulative magic numbers in ascending order. -/
def sortNats : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNats xs)

/-- Sorted top-`7` shell gaps below cumulative occupation `150` yield `[2, 8, 20, 28, 50, 82, 126]`,
with smallest magic gap `714 / 2000` strictly exceeding the largest non-magic gap `622 / 2000` (`40`);
pure 3D harmonic oscillator `(0, 0)` yields `[2, 8, 20, 40, 70, 112]`. -/
private lemma nilsson_magic_numbers_chk :
    let nilGaps := sortGapsDesc (cumGapsAux 0 (sortShells (nilssonShells true)))
    let hoGaps := sortGapsDesc (cumGapsAux 0 (sortShells (nilssonShells false)))
    sortNats ((nilGaps.take 7).map Prod.snd) = [2, 8, 20, 28, 50, 82, 126] ∧
    nilGaps.length ≥ 8 ∧
    (nilGaps.getD 6 (0, 0)).1 = 714 ∧
    (nilGaps.getD 7 (0, 0)).1 = 622 ∧
    (nilGaps.getD 7 (0, 0)).2 = 40 ∧
    sortNats (hoGaps.map Prod.snd) = [2, 8, 20, 40, 70, 112] := by
  decide +kernel

/-- **Section 3 Theorem (`PlanckLocking_And_AtomicNucleus`):**
1. **`CRY-101` Cross-Sector Planck Locking:** Positive independent action constants
   `(h_walk, h_EM, h_spin, h_JC, h_rad, h_hor)` are locked identically (`= hbar`) by Jaynes-Cummings
   Rabi + Heisenberg frequency resonance, Peierls phase matching (`walkGaugePhase`) and forward
   `covHop` gauge covariance, and Rindler KMS / Planck / `E_{12}` detector detailed balance;
   non-commuting `[S_x, S_y] = i hbar S_z` on `weylPauli2` forces `hbar != 0` alongside the discrete
   `(U64 10 * U64 11)^3 = -1` spin-`1/2` turn.
2. **`CRY-158` Atomic Nucleus (`SU(4)_{SI}`, Pauli, LDM, Nilsson):**
   - `dim Sym^3(ℂ^4) = 20 = 2*2 + 4*4` (`64 = 20 + 40 + 4`), matching `psiBaryon` `SU(3)_c` color singlet;
   - `A = 2, L = 0` Pauli antisymmetry selects `(S=1, I=0)` or `(S=0, I=1)`, and `sigmaTauC16` equals
     `sigmaTauZ16.map Int.cast` with identical `-3` eigenvalue on both `(0,1)` and `(1,0)` (`4 P` trace `12`)
     while `sigmaDotZ16` splits `+1` vs `-3`;
   - `HasDerivAt` liquid-drop beta-stability valley `Z*(A) = A / (2 + (aC/(2 aA)) A^{2/3}) < A/2`
     (strict minimum) and Bohr-Wheeler fission instability `Z^2 / A > 2 aS / aC`;
   - Nilsson `(13/100, 23/1000)` shell closures `[2, 8, 20, 28, 50, 82, 126]` (`min magic gap 714/2000 > 622/2000`)
     versus pure 3D harmonic oscillator `[2, 8, 20, 40, 70, 112]`. -/
theorem PlanckLocking_And_AtomicNucleus :
    ((∀ h_walk h_EM h_spin h_JC h_rad h_hor : ℝ,
        0 < h_walk → 0 < h_EM → 0 < h_spin → 0 < h_JC → 0 < h_rad → 0 < h_hor →
        ((((∀ g_c ω : ℝ, 0 < g_c → 0 < ω → rabiMaxAmp g_c h_spin h_EM ω = 1) ∧
          (∀ ω : ℝ, 0 < ω → h_EM * ω / h_JC = ω) ∧
          (∀ (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ) (q : ℝ)
            (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
            walkGaugePhase h_walk q Λ x * star (walkGaugePhase h_EM q Λ x) = 1) ∧
          (∀ a ω : ℝ, 0 < a → 0 < ω →
            Real.exp (-(h_spin * ω) / (h_hor * a / (2 * Real.pi))) = Real.exp (-2 * Real.pi * ω / a) ∧
            Real.exp (h_rad * ω / (h_hor * a / (2 * Real.pi))) = Real.exp (2 * Real.pi * ω / a))) →
         h_walk = h_EM ∧ h_spin = h_EM ∧ h_JC = h_EM ∧ h_rad = h_EM ∧ h_hor = h_EM) ∧
        (h_walk = h_EM →
          ∀ (q : ℝ) (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ)
            (U : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → Fin 12 → ℂ)
            (ψ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℂ)
            (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
            PathIntegralAndAharonovBohm.covHop (peierlsLink h_EM q Λ U)
              (fun y => walkGaugePhase h_walk q Λ y * ψ y) x =
              walkGaugePhase h_walk q Λ x * PathIntegralAndAharonovBohm.covHop U ψ x))) ∧
      (∀ hbar : ℝ,
        spinOpE12 hbar 1 * spinOpE12 hbar 2 - spinOpE12 hbar 2 * spinOpE12 hbar 1 =
          (Complex.I * (hbar : ℂ)) • spinOpE12 hbar 0 ∧
        (spinOpE12 hbar 1 * spinOpE12 hbar 2 - spinOpE12 hbar 2 * spinOpE12 hbar 1 ≠ 0 → hbar ≠ 0) ∧
        (0 < hbar → spinOpE12 hbar 1 * spinOpE12 hbar 2 - spinOpE12 hbar 2 * spinOpE12 hbar 1 ≠ 0)) ∧
      (SpinorAndDirac.U64 10 * SpinorAndDirac.U64 11) ^ 3 = -1) ∧
    ((StrongForce.C2_3x3x3 StrongForce.psiBaryon = 0 ∧
        Nat.choose 6 3 = 20 ∧ Nat.choose 4 3 = 4 ∧ 20 + 40 + 4 = (64 : ℕ) ∧ 2 * 2 + 4 * 4 = (20 : ℕ) ∧
        (∀ S I : ℕ, S ≤ 1 → I ≤ 1 →
          ((if (0 + S + I) % 2 = 0 then (1 : ℤ) else -1) = -1 ↔ (S = 1 ∧ I = 0) ∨ (S = 0 ∧ I = 1)))) ∧
      (sigmaTauC16 = sigmaTauZ16.map (Int.cast : ℤ → ℂ) ∧
        sigmaDotZ16 * P01_Z4 = P01_Z4 ∧
        sigmaDotZ16 * P10_Z4 = (-3 : ℤ) • P10_Z4 ∧
        sigmaTauC16 * P01_Z4.map (Int.cast : ℤ → ℂ) = (-3 : ℂ) • P01_Z4.map (Int.cast : ℤ → ℂ) ∧
        sigmaTauC16 * P10_Z4.map (Int.cast : ℤ → ℂ) = (-3 : ℂ) • P10_Z4.map (Int.cast : ℤ → ℂ) ∧
        P01_Z4.trace = 12 ∧ P10_Z4.trace = 12) ∧
      (∀ aV aS aC aA A Z : ℝ, 0 < aS → 0 < aC → 0 < aA → 0 < A →
        let dE := fun z => 2 * aC * z / A ^ ((1 : ℝ) / 3) - 4 * aA * (A - 2 * z) / A
        HasDerivAt (fun z => E_LDM aV aS aC aA A z) (dE Z) Z ∧
        0 < 2 * aC / A ^ ((1 : ℝ) / 3) + 8 * aA / A ∧
        HasDerivAt dE (2 * aC / A ^ ((1 : ℝ) / 3) + 8 * aA / A) Z ∧
        (dE Z = 0 ↔ Z = Z_beta aC aA A) ∧
        (0 < Z_beta aC aA A ∧ Z_beta aC aA A < A / 2) ∧
        (fissCoeff aS aC A Z < 0 ↔ 2 * aS / aC < Z ^ 2 / A)) ∧
      ((∀ N l two_j : ℕ, E_nilsson (13 / 100) (23 / 1000) N l two_j = (nilssonZ N l two_j : ℚ) / 2000) ∧
        sortNats (((sortGapsDesc (cumGapsAux 0 (sortShells (nilssonShells true)))).take 7).map Prod.snd) =
          [2, 8, 20, 28, 50, 82, 126] ∧
        ((sortGapsDesc (cumGapsAux 0 (sortShells (nilssonShells true)))).getD 7 (0, 0)).1 <
          ((sortGapsDesc (cumGapsAux 0 (sortShells (nilssonShells true)))).getD 6 (0, 0)).1 ∧
        sortNats ((sortGapsDesc (cumGapsAux 0 (sortShells (nilssonShells false)))).map Prod.snd) =
          [2, 8, 20, 40, 70, 112])) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h_walk h_EM h_spin h_JC h_rad h_hor hw he hs hj hr hh
    exact ⟨(six_sector_planck_lock_and_nonabelian hw he hs hj hr hh).1,
      (peierls_gauge_lock_iff hw.ne' he.ne').2⟩
  · intro hbar
    exact (six_sector_planck_lock_and_nonabelian one_pos one_pos one_pos one_pos one_pos one_pos).2 hbar
  · exact SpinorAndDirac.E12_SU64_Factorization_T9Bridge_SpinHalf_And_Spin13_Dirac.2.2.2.2.1.1
  · refine ⟨StrongForce.su3_3x3x3_baryon_singlet_uniqueness_and_gap.2.1.1, ?_⟩
    rcases su4_a2_matrix_chk with ⟨_, h20, h4, h64, h2244, _, _, hpauli⟩
    exact ⟨h20, h4, h64, h2244, fun S I hS hI =>
      hpauli ⟨S, Nat.lt_succ_of_le hS⟩ ⟨I, Nat.lt_succ_of_le hI⟩⟩
  · rcases su4_a2_matrix_chk with ⟨⟨hsd01, hsd10, hst01, hst10, _, _, _, htr01, htr10⟩, _⟩
    have hmap01 : sigmaTauC16 * P01_Z4.map (Int.cast : ℤ → ℂ) =
        (-3 : ℂ) • P01_Z4.map (Int.cast : ℤ → ℂ) := by
      rw [sigmaTauC16_eq_cast]
      ext i j
      have h := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℤ => M i j) hst01
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
      have hc := congrArg (Int.cast : ℤ → ℂ) h
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using hc
    have hmap10 : sigmaTauC16 * P10_Z4.map (Int.cast : ℤ → ℂ) =
        (-3 : ℂ) • P10_Z4.map (Int.cast : ℤ → ℂ) := by
      rw [sigmaTauC16_eq_cast]
      ext i j
      have h := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℤ => M i j) hst10
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
      have hc := congrArg (Int.cast : ℤ → ℂ) h
      simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using hc
    exact ⟨sigmaTauC16_eq_cast, hsd01, hsd10, hmap01, hmap10, htr01, htr10⟩
  · intro aV aS aC aA A Z haS haC haA hA
    obtain ⟨hd1, hd2, hcurv, hmin, hz, hfiss⟩ := ldm_beta_valley_and_fission (aV := aV) (Z := Z) haS haC haA hA
    exact ⟨hd1, hcurv, hd2, hmin, hz, hfiss⟩
  · rcases nilsson_magic_numbers_chk with ⟨hmag, _, h6, h7, _, hho⟩
    refine ⟨E_nilsson_eq_nilssonZ, hmag, ?_, hho⟩
    rw [h6, h7]
    decide

/-! ## §4. Bundled Master Theorem & Standard-Axiom Audits -/

/-- **Master Headline Theorem (`ClassicGR_KerrRNBirkhoff_Quadrupole_PlanckLocking_And_Nucleus_master`):**
Bundles the three standalone clean-crystal headline pillars:
1. `ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring` (`CRY-104`, `CRY-148`, `CRY-146`, `CRY-073`)
2. `Perihelion_Quadrupole_And_FLRWKillingHubble` (`CRY-144`, `CRY-074`, `CRY-136`, `CRY-137`)
3. `PlanckLocking_And_AtomicNucleus` (`CRY-101`, `CRY-158`). -/
theorem ClassicGR_KerrRNBirkhoff_Quadrupole_PlanckLocking_And_Nucleus_master :
    (∀ e2a e2b a_t ar bt br att atr arr btt btr brr r θ : ℝ,
      e2a ≠ 0 → e2b ≠ 0 → r ≠ 0 → Real.sin θ ≠ 0 →
      gSphTD4 e2a e2b r θ * gSphTD4Inv e2a e2b r θ = 1 ∧
      einstein4 (gSphTD4 e2a e2b r θ) (gSphTD4Inv e2a e2b r θ)
        (gammaSphTD4 e2a e2b a_t ar bt br r θ)
        (dgammaSphTD4 e2a e2b a_t ar bt br att atr arr btt btr brr r θ) 0 1 = (2 / r) * bt) ∧
    (∀ G M Q r θ : ℝ, r ≠ 0 → Real.sin θ ≠ 0 → fRN G M Q r ≠ 0 →
      ∀ mu nu : Fin 4,
        einstein4 (gRN4 G M Q r θ) (gRN4Inv G M Q r θ)
          (gammaSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 (fRN' G M Q r / (2 * fRN G M Q r))
            0 (-(fRN' G M Q r / (2 * fRN G M Q r))) r θ)
          (dgammaSphTD4 (fRN G M Q r) (fRN G M Q r)⁻¹ 0 (fRN' G M Q r / (2 * fRN G M Q r))
            0 (-(fRN' G M Q r / (2 * fRN G M Q r))) 0 0
            ((fRN G M Q r * fRN'' G M Q r - fRN' G M Q r ^ 2) / (2 * fRN G M Q r ^ 2)) 0 0
            (-((fRN G M Q r * fRN'' G M Q r - fRN' G M Q r ^ 2) / (2 * fRN G M Q r ^ 2))) r θ)
          mu nu =
          8 * Real.pi * G * maxwellTEM4 (gRN4 G M Q r θ) (gRN4Inv G M Q r θ) (F_RN Q r) mu nu) ∧
    (∀ G M a θ : ℝ, 0 < G → 0 < M → a ^ 2 ≤ G ^ 2 * M ^ 2 →
      M = 2 * tempHKerr G M a * entropyKerr G M a + 2 * omegaHKerr G M a * (M * a) ∧
      rKerrPlus G M a ≤ rKerrErgo G M a θ) ∧
    (∀ (p e k : ℝ), p ≠ 0 → e ≠ 0 →
      ((∀ φ : ℝ, HasDerivAt (fun ε => binetResidualPL p e ε k φ) 0 0) ↔ k = 3)) ∧
    (∀ (G mu R omega t : ℝ),
      (G / 5 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, Qbin_ddd mu R omega t i j ^ 2) =
        (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6 ∧
      (∫ x in (-1 : ℝ)..1, f_quad x = 32 / 5)) ∧
    (∀ (a a' : ℝ) (x : Fin 4 → ℝ),
      (∀ (i : Fin 3) (mu nu : Fin 4),
        lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a') (kTransFLRW i) 0 mu nu = 0) ∧
      (∀ (i : Fin 3) (mu nu : Fin 4),
        lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a') (kRotFLRW i x) (dkRotFLRW i) mu nu = 0) ∧
      lieDeriv4 (DiscreteCosmology.gFLRW4 a) (DiscreteCosmology.dgFLRW4 a a') kTimeFLRW 0 1 1 = 2 * a * a') ∧
    (∀ h_walk h_EM h_spin h_JC h_rad h_hor : ℝ,
      0 < h_walk → 0 < h_EM → 0 < h_spin → 0 < h_JC → 0 < h_rad → 0 < h_hor →
      ((∀ g_c ω : ℝ, 0 < g_c → 0 < ω → rabiMaxAmp g_c h_spin h_EM ω = 1) ∧
        (∀ ω : ℝ, 0 < ω → h_EM * ω / h_JC = ω) ∧
        (∀ (Λ : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12 → ℝ) (q : ℝ)
          (x : Physics.SpaceTime.E12ParityAndS1WaveBridge.FCC12),
          walkGaugePhase h_walk q Λ x * star (walkGaugePhase h_EM q Λ x) = 1) ∧
        (∀ a ω : ℝ, 0 < a → 0 < ω →
          Real.exp (-(h_spin * ω) / (h_hor * a / (2 * Real.pi))) = Real.exp (-2 * Real.pi * ω / a) ∧
          Real.exp (h_rad * ω / (h_hor * a / (2 * Real.pi))) = Real.exp (2 * Real.pi * ω / a))) →
      h_walk = h_EM ∧ h_spin = h_EM ∧ h_JC = h_EM ∧ h_rad = h_EM ∧ h_hor = h_EM) ∧
    (sortNats (((sortGapsDesc (cumGapsAux 0 (sortShells (nilssonShells true)))).take 7).map Prod.snd) =
        [2, 8, 20, 28, 50, 82, 126] ∧
      sigmaTauC16 * P01_Z4.map (Int.cast : ℤ → ℂ) = (-3 : ℂ) • P01_Z4.map (Int.cast : ℤ → ℂ) ∧
      sigmaTauC16 * P10_Z4.map (Int.cast : ℤ → ℂ) = (-3 : ℂ) • P10_Z4.map (Int.cast : ℤ → ℂ)) := by
  rcases ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring with
    ⟨⟨hEng, hRN, _⟩, _, ⟨hKerr, _⟩⟩
  rcases Perihelion_Quadrupole_And_FLRWKillingHubble with
    ⟨⟨_, hPL⟩, _, ⟨hKill, _, _⟩⟩
  rcases PlanckLocking_And_AtomicNucleus with
    ⟨⟨hLock, _, _⟩, ⟨_, ⟨_, _, _, h01, h10, _, _⟩, _, ⟨_, hMag, _, _⟩⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha hb hr hs
    obtain ⟨hinv, _, h01g, _⟩ := hEng e2a e2b a_t ar bt br att atr arr btt btr brr r θ ha hb hr hs
    exact ⟨hinv, h01g⟩
  · intro G M Q r θ hr hs hf
    exact (hRN G M Q r θ hr hs hf).2.2.1
  · intro G M a θ hG hM ha
    obtain ⟨_, _, hle, _, _, _, _, _, hsm, _⟩ := hKerr G M a θ hG hM ha
    exact ⟨hsm, hle⟩
  · intro p e k hp he
    exact (hPL p e k hp he).1.2
  · intro G mu R omega t
    have hpow : (G / 5 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, Qbin_ddd mu R omega t i j ^ 2) =
        (32 / 5 : ℝ) * G * mu ^ 2 * R ^ 4 * omega ^ 6 := by
      rw [(qbin_trace_and_ddd_sq mu R omega t).2]; ring
    exact ⟨hpow, (quad_waveform_and_angular_integral 1 1 1 1 1 0 0 0).2.2.2.2.2.1⟩
  · intro a a' x
    obtain ⟨htr, hrot, _, htime, _⟩ := hKill a a' x
    exact ⟨htr, hrot, htime⟩
  · intro h_walk h_EM h_spin h_JC h_rad h_hor hw he hs hj hr hh hcond
    exact (hLock h_walk h_EM h_spin h_JC h_rad h_hor hw he hs hj hr hh).1 hcond
  · exact ⟨hMag, h01, h10⟩

#print axioms ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring
#print axioms Perihelion_Quadrupole_And_FLRWKillingHubble
#print axioms PlanckLocking_And_AtomicNucleus
#print axioms ClassicGR_KerrRNBirkhoff_Quadrupole_PlanckLocking_And_Nucleus_master

end Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking

