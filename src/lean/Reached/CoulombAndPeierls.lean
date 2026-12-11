import Mathlib
import Physics.SpaceTime.Core
import Reached.LightConeAndLocality
import Reached.DiscreteMaxwellFCC
import Reached.PathIntegralAndAharonovBohm

/-!
# Lorentz Force, `FCC12` Peierls Flux, Boris Pusher, and `FCC12` Coulomb-Poisson

**Records:** CRY-105, CRY-432
**Shows:**
- Proves the main results (fccOpp12_invol5, fccShiftVec_neg_opp5, fcc_sum_addRight5, covShift_laws, U_z2Flux_props, boris_rot_midpoint, boris_lorentz_laws, fcc_connected_const) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CoulombAndPeierls] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from the.
**Rests on:** none (mathematics only)
-/

namespace Reached.CoulombAndPeierls

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.SpaceTime.Core
  Reached.LightConeAndLocality
  Reached.DiscreteMaxwellFCC
  Reached.PathIntegralAndAharonovBohm

/-! ## Local Lattice Shift Helpers -/

private lemma fccOpp12_invol5 (e : Fin 12) : fccOpp12 (fccOpp12 e) = e := by
  fin_cases e <;> rfl

private lemma fccShiftVec_neg_opp5 (e : Fin 12) :
    fccShiftVec (fccOpp12 e) = -fccShiftVec e := by
  ext i; fin_cases e <;> fin_cases i <;> decide


private lemma fcc_sum_addRight5 {R : Type*} [AddCommMonoid R] (s : FCC12) (f : FCC12 → R) :
    (∑ x : FCC12, f (x + s)) = ∑ x : FCC12, f x :=
  Fintype.sum_equiv (Equiv.addRight s) (fun x => f (x + s)) f (fun _ => rfl)


/-! ## §6 Lorentz Force, `FCC12` Peierls Flux, Boris Pusher, and `FCC12` Coulomb-Poisson (`CRY-107` / `MAT-032`, `CRY-105` / `MAT-010`) -/

/-- Single covariant lattice shift `(covShift U e ψ) x = U x e * ψ (x + fccShiftVec e)` on `FCC12`. -/
def covShift (U : FCC12 → Fin 12 → ℂ) (e : Fin 12) (ψ : FCC12 → ℂ) (x : FCC12) : ℂ :=
  U x e * ψ (x + fccShiftVec e)

/-- Explicit `Z_2` flux bond connection on `FCC12` (`-1` on undirected bond `(0, 0) <-> (s_0, 6)`, `+1` elsewhere). -/
def U_z2Flux (x : FCC12) (e : Fin 12) : ℂ :=
  if (x = 0 ∧ e = 0) ∨ (x = fccShiftVec 0 ∧ e = 6) then -1 else 1

/-- Standard `3D` cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Classical Lorentz force `q (E + v × B)` on `Fin 3 → ℝ`. -/
def lorentzForce (q : ℝ) (E B v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => q * (E i + cross3 v B i)

/-- Symplectic Boris velocity pusher (exact Rodrigues rotation about `B` between half-steps of `E`). -/
noncomputable def borisStep (q m dt : ℝ) (E B v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let α := q * dt / (2 * m)
  let vMinus : Fin 3 → ℝ := fun i => v i + α * E i
  let tVec : Fin 3 → ℝ := fun i => α * B i
  let sScale : ℝ := 2 / (1 + dot3R tVec tVec)
  let sVec : Fin 3 → ℝ := fun i => sScale * tVec i
  let c1 := cross3 vMinus tVec
  let vPrime : Fin 3 → ℝ := fun i => vMinus i + c1 i
  let c2 := cross3 vPrime sVec
  let vPlus : Fin 3 → ℝ := fun i => vMinus i + c2 i
  fun i => vPlus i + α * E i

/-- Discrete `FCC12` Poisson / Laplacian operator `lapFCC φ x = divFCC (d0FCC φ) x`. -/
def lapFCC (φ : FCC12 → ℝ) (x : FCC12) : ℝ :=
  divFCC (d0FCC φ) x

/-- Point-source electrostatic potential `Pi.single 0 1` on `FCC12` (`864` sites). -/
def phiPoint0FCC : FCC12 → ℝ :=
  Pi.single 0 1

/-- Radial `3D` Coulomb field magnitude `Q / (4 π r^2)`. -/
noncomputable def E_coul (Q r : ℝ) : ℝ :=
  Q / (4 * Real.pi * r ^ 2)

/-- Radial `3D` Coulomb electrostatic potential `Q / (4 π r)`. -/
noncomputable def Phi_coul (Q r : ℝ) : ℝ :=
  Q / (4 * Real.pi * r)

/-- Slice `x ↦ 1 / √(x^2 + y^2 + z^2)` for `3D` Cartesian harmonicity. -/
noncomputable def invR_x (b c a : ℝ) : ℝ :=
  1 / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)

/-- First partial derivative `-x / ((x^2 + y^2 + z^2) √(x^2 + y^2 + z^2))` of `1 / r`. -/
noncomputable def d1InvR_x (b c a : ℝ) : ℝ :=
  -a / ((a ^ 2 + b ^ 2 + c ^ 2) * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))

private lemma covShift_laws (U : FCC12 → Fin 12 → ℂ) (hU : IsU1Conn U) :
    (∀ (e : Fin 12) (ψ : FCC12 → ℂ), cNormSq (covShift U e ψ) = cNormSq ψ) ∧
    (∀ (e : Fin 12) (φ ψ : FCC12 → ℂ), cInner (covShift U e φ) ψ = cInner φ (covShift U (fccOpp12 e) ψ)) ∧
    (∀ (e1 e2 e3 : Fin 12), IsFccTri e1 e2 e3 → ∀ (ψ : FCC12 → ℂ) (x : FCC12),
      covShift U e1 (covShift U e2 (covShift U e3 ψ)) x = triHol U x e1 e2 e3 * ψ x) := by
  refine ⟨fun e ψ => ?_, fun e φ ψ => ?_, fun e1 e2 e3 htri ψ x => ?_⟩
  · unfold cNormSq covShift
    have hterm : ∀ x : FCC12, ‖U x e * ψ (x + fccShiftVec e)‖ ^ 2 = ‖ψ (x + fccShiftVec e)‖ ^ 2 := fun x => by
      rw [norm_mul, hU.1 x e, one_mul]
    simp_rw [hterm]
    exact fcc_sum_addRight5 (fccShiftVec e) (fun y => ‖ψ y‖ ^ 2)
  · unfold cInner covShift
    rw [← fcc_sum_addRight5 (fccShiftVec e) (fun y => star (φ y) * (U y (fccOpp12 e) * ψ (y + fccShiftVec (fccOpp12 e))))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_assoc, fccShiftVec_neg_opp5, add_neg_cancel, add_zero, hU.2 x e, star_mul']
    ring
  · unfold covShift triHol
    have hcyc : x + fccShiftVec e1 + fccShiftVec e2 + fccShiftVec e3 = x := by
      rw [add_assoc x (fccShiftVec e1) (fccShiftVec e2),
        add_assoc x (fccShiftVec e1 + fccShiftVec e2) (fccShiftVec e3), htri, add_zero]
    rw [hcyc]
    ring

private lemma U_z2Flux_props :
    IsU1Conn U_z2Flux ∧
    triHol U_z2Flux 0 0 8 11 = -1 ∧
    covShift U_z2Flux 0 (covShift U_z2Flux 8 (covShift U_z2Flux 11 (fun _ => 1))) 0 = -1 ∧
    covShift U_z2Flux 0 (covShift U_z2Flux 8 (covShift U_z2Flux 11 (fun _ => 1))) 0 ≠ (1 : ℂ) := by
  have hs0 : fccShiftVec 0 ≠ 0 := fun h => absurd (congrArg Subtype.val h) (by decide)
  have hback : fccShiftVec 0 + fccShiftVec 6 = 0 := Subtype.ext (by decide)
  have hopp0 : ∀ e : Fin 12, fccOpp12 e = 0 → e = 6 := by decide
  have hopp6 : ∀ e : Fin 12, fccOpp12 e = 6 → e = 0 := by decide
  have hn : ∀ x e, ‖U_z2Flux x e‖ = 1 := fun x e => by
    unfold U_z2Flux; split_ifs <;> simp
  have hsk : ∀ x e, U_z2Flux (x + fccShiftVec e) (fccOpp12 e) = star (U_z2Flux x e) := by
    intro x e
    have hstar : star (U_z2Flux x e) = U_z2Flux x e := by
      unfold U_z2Flux; split_ifs <;> simp
    rw [hstar]
    unfold U_z2Flux
    have hiff : ((x + fccShiftVec e = 0 ∧ fccOpp12 e = 0) ∨
        (x + fccShiftVec e = fccShiftVec 0 ∧ fccOpp12 e = 6)) ↔
        ((x = 0 ∧ e = 0) ∨ (x = fccShiftVec 0 ∧ e = 6)) := by
      constructor
      · rintro (⟨hx, he⟩ | ⟨hx, he⟩)
        · have he6 : e = 6 := hopp0 e he; subst he6
          right
          refine ⟨?_, rfl⟩
          calc x = x + (fccShiftVec 6 + fccShiftVec 0) := by rw [add_comm (fccShiftVec 6), hback, add_zero]
            _ = (x + fccShiftVec 6) + fccShiftVec 0 := (add_assoc _ _ _).symm
            _ = fccShiftVec 0 := by rw [hx, zero_add]
        · have he0 : e = 0 := hopp6 e he; subst he0
          left
          refine ⟨?_, rfl⟩
          calc x = x + fccShiftVec 0 - fccShiftVec 0 := (add_sub_cancel_right _ _).symm
            _ = 0 := by rw [hx, sub_self]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · right; exact ⟨by rw [zero_add], rfl⟩
        · left; exact ⟨hback, rfl⟩
    by_cases h : (x = 0 ∧ e = 0) ∨ (x = fccShiftVec 0 ∧ e = 6)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · have h' : ¬ ((x + fccShiftVec e = 0 ∧ fccOpp12 e = 0) ∨
          (x + fccShiftVec e = fccShiftVec 0 ∧ fccOpp12 e = 6)) := fun hx => h (hiff.mp hx)
      rw [if_neg h', if_neg h]
  have hU : IsU1Conn U_z2Flux := ⟨hn, hsk⟩
  have hhol : triHol U_z2Flux 0 0 8 11 = -1 := by
    unfold triHol U_z2Flux
    have h8 : (8 : Fin 12) ≠ 0 ∧ (8 : Fin 12) ≠ 6 := by decide
    have h11 : (11 : Fin 12) ≠ 0 ∧ (11 : Fin 12) ≠ 6 := by decide
    simp [h8, h11]
  have htri : IsFccTri 0 8 11 :=
    CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.1.2.1 (0, 8, 11)
      CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.1.2.2.1
  have hshift : covShift U_z2Flux 0 (covShift U_z2Flux 8 (covShift U_z2Flux 11 (fun _ => 1))) 0 = -1 := by
    rw [(covShift_laws U_z2Flux hU).2.2 0 8 11 htri (fun _ => 1) 0, hhol, mul_one]
  exact ⟨hU, hhol, hshift, by rw [hshift]; norm_num⟩

private lemma boris_rot_midpoint (tVec vMinus : Fin 3 → ℝ) :
    let sScale := 2 / (1 + dot3R tVec tVec)
    let sVec := fun i => sScale * tVec i
    let c1 := cross3 vMinus tVec
    let vPrime := fun i => vMinus i + c1 i
    let c2 := cross3 vPrime sVec
    let vPlus := fun i => vMinus i + c2 i
    ∀ i : Fin 3, vPlus i - vMinus i = cross3 (fun j => vMinus j + vPlus j) tVec i := by
  intro sScale sVec c1 vPrime c2 vPlus i
  have hden : 1 + dot3R tVec tVec ≠ 0 := by
    have hnn : 0 ≤ dot3R tVec tVec := by
      unfold dot3R; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
    linarith
  dsimp only [vPlus, c2, sVec, sScale, vPrime, c1, cross3, dot3R] at hden ⊢
  simp only [Fin.sum_univ_three] at hden ⊢
  fin_cases i <;> (simp [cross3]; field_simp [hden]; ring)

private lemma boris_lorentz_laws (q m dt : ℝ) (hm : m ≠ 0) (E B v : Fin 3 → ℝ) :
    dot3R v (cross3 v B) = 0 ∧
    dot3R v (lorentzForce q E B v) = q * dot3R v E ∧
    (let v' := borisStep q m dt E B v
     let vMid : Fin 3 → ℝ := fun i => (1 / 2 : ℝ) * (v i + v' i)
     (∀ i : Fin 3, v' i - v i = (dt / m) * lorentzForce q E B vMid i) ∧
     (dot3R v' v' - dot3R v v = (2 * q * dt / m) * dot3R E vMid)) ∧
    (let vMag := borisStep q m dt 0 B v
     dot3R vMag vMag = dot3R v v ∧ dot3R vMag B = dot3R v B) ∧
    (∀ Bz : ℝ,
      let ω_c := q * dt * Bz / (2 * m)
      let vCyc := borisStep q m dt 0 ![0, 0, Bz] v
      vCyc 0 = ((1 - ω_c ^ 2) / (1 + ω_c ^ 2)) * v 0 + (2 * ω_c / (1 + ω_c ^ 2)) * v 1 ∧
      vCyc 1 = -(2 * ω_c / (1 + ω_c ^ 2)) * v 0 + ((1 - ω_c ^ 2) / (1 + ω_c ^ 2)) * v 1 ∧
      vCyc 2 = v 2) := by
  have hvc : ∀ w u : Fin 3 → ℝ, dot3R w (cross3 w u) = 0 := by
    intro w u; unfold dot3R cross3; simp [Fin.sum_univ_three]; ring
  have hlf : dot3R v (lorentzForce q E B v) = q * dot3R v E := by
    unfold dot3R lorentzForce
    simp only [Fin.sum_univ_three]
    have h0 := hvc v B
    unfold dot3R at h0
    simp only [Fin.sum_univ_three] at h0
    linear_combination q * h0
  have hmid_all : ∀ (E' : Fin 3 → ℝ) (i : Fin 3), borisStep q m dt E' B v i - v i =
      (dt / m) * lorentzForce q E' B (fun j => (1 / 2 : ℝ) * (v j + borisStep q m dt E' B v j)) i := by
    intro E' i
    let α := q * dt / (2 * m)
    let vMinus : Fin 3 → ℝ := fun j => v j + α * E' j
    let tVec : Fin 3 → ℝ := fun j => α * B j
    let sScale : ℝ := 2 / (1 + dot3R tVec tVec)
    let sVec : Fin 3 → ℝ := fun j => sScale * tVec j
    let vPrime : Fin 3 → ℝ := fun j => vMinus j + cross3 vMinus tVec j
    let vPlus : Fin 3 → ℝ := fun j => vMinus j + cross3 vPrime sVec j
    have hrot := boris_rot_midpoint tVec vMinus i
    have hv_eq : borisStep q m dt E' B v = fun j => vPlus j + α * E' j := rfl
    have hsum : (fun j => (1 / 2 : ℝ) * (v j + borisStep q m dt E' B v j)) =
        fun j => (1 / 2 : ℝ) * (vMinus j + vPlus j) := by
      ext j; rw [hv_eq]; dsimp only [vMinus]; ring
    rw [hsum]
    by_cases hα : α = 0
    · have hqdt : q * dt = 0 := (div_eq_zero_iff.mp hα).resolve_right (mul_ne_zero (by norm_num) hm)
      have hq0 : q = 0 ∨ dt = 0 := mul_eq_zero.mp hqdt
      have hstep : borisStep q m dt E' B v i = v i := by
        unfold borisStep
        change vPlus i + α * E' i = v i
        dsimp only [vPlus, vPrime, vMinus, sVec, sScale, tVec]
        simp only [hα, zero_mul, add_zero]
        fin_cases i <;> simp [cross3]
      rw [hstep, sub_self]
      rcases hq0 with rfl | rfl
      · simp [lorentzForce]
      · simp
    · have hl_cross : cross3 (fun j => (1 / 2 : ℝ) * (vMinus j + vPlus j)) B i =
          (1 / (2 * α)) * cross3 (fun j => vMinus j + vPlus j) tVec i := by
        unfold cross3; dsimp only [tVec]
        fin_cases i <;> (simp; field_simp [hα])
      rw [hv_eq]
      have hdiff : vPlus i + α * E' i - v i = (vPlus i - vMinus i) + 2 * α * E' i := by
        dsimp only [vMinus]; ring
      rw [hdiff, hrot]
      unfold lorentzForce
      rw [hl_cross]
      have hdt : (dt / m) * q = 2 * α := by dsimp only [α]; field_simp [hm]
      calc cross3 (fun j => vMinus j + vPlus j) tVec i + 2 * α * E' i
          = (2 * α) * (E' i + (1 / (2 * α)) * cross3 (fun j => vMinus j + vPlus j) tVec i) := by
            field_simp [hα]; ring
        _ = (dt / m) * (q * (E' i + (1 / (2 * α)) * cross3 (fun j => vMinus j + vPlus j) tVec i)) := by
            rw [← hdt]; ring
  have hew_all : ∀ E' : Fin 3 → ℝ,
      dot3R (borisStep q m dt E' B v) (borisStep q m dt E' B v) - dot3R v v =
      (2 * q * dt / m) * dot3R E' (fun j => (1 / 2 : ℝ) * (v j + borisStep q m dt E' B v j)) := by
    intro E'
    let v' := borisStep q m dt E' B v
    let vMid : Fin 3 → ℝ := fun j => (1 / 2 : ℝ) * (v j + v' j)
    have hsum : dot3R v' v' - dot3R v v =
        ∑ i : Fin 3, (v' i - v i) * (2 * vMid i) := by
      unfold dot3R
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [vMid]; ring
    have hterm : ∀ i : Fin 3, (v' i - v i) * (2 * vMid i) =
        (2 * q * dt / m) * (E' i * vMid i) + (2 * q * dt / m) * (vMid i * cross3 vMid B i) := by
      intro i
      have hm_i : v' i - v i = (dt / m) * lorentzForce q E' B vMid i := hmid_all E' i
      rw [hm_i]
      unfold lorentzForce
      field_simp [hm]
    rw [hsum]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 := hvc vMid B
    unfold dot3R at h0 ⊢
    rw [h0, mul_zero, add_zero]
  have hmag : (let vMag := borisStep q m dt 0 B v; dot3R vMag vMag = dot3R v v ∧ dot3R vMag B = dot3R v B) := by
    intro vMag
    have h0 := hew_all 0
    simp only [dot3R, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero] at h0
    have hpar : dot3R vMag B = dot3R v B := by
      have hd : dot3R vMag B - dot3R v B = ∑ i : Fin 3, (vMag i - v i) * B i := by
        unfold dot3R; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      let vMid : Fin 3 → ℝ := fun j => (1 / 2 : ℝ) * (v j + vMag j)
      have hterm : ∀ i : Fin 3, (vMag i - v i) * B i = (q * dt / m) * (B i * cross3 vMid B i) := fun i => by
        have hm_i : vMag i - v i = (dt / m) * lorentzForce q 0 B vMid i := hmid_all 0 i
        rw [hm_i]
        unfold lorentzForce; simp; ring
      have hdiff0 : dot3R vMag B - dot3R v B = 0 := by
        rw [hd]
        simp_rw [hterm, ← Finset.mul_sum]
        have hbc : dot3R B (cross3 vMid B) = 0 := by
          unfold dot3R cross3; simp [Fin.sum_univ_three]; ring
        unfold dot3R at hbc
        rw [hbc, mul_zero]
      linarith
    exact ⟨by dsimp only [vMag]; unfold dot3R; linarith, hpar⟩
  have hcyc : ∀ Bz : ℝ,
      let ω_c := q * dt * Bz / (2 * m)
      let vCyc := borisStep q m dt 0 ![0, 0, Bz] v
      vCyc 0 = ((1 - ω_c ^ 2) / (1 + ω_c ^ 2)) * v 0 + (2 * ω_c / (1 + ω_c ^ 2)) * v 1 ∧
      vCyc 1 = -(2 * ω_c / (1 + ω_c ^ 2)) * v 0 + ((1 - ω_c ^ 2) / (1 + ω_c ^ 2)) * v 1 ∧
      vCyc 2 = v 2 := by
    intro Bz ω_c vCyc
    have hden : 1 + ω_c ^ 2 ≠ 0 := by positivity
    have hd3 : dot3R (fun i : Fin 3 => (q * dt / (2 * m)) * (![0, 0, Bz] : Fin 3 → ℝ) i)
        (fun i : Fin 3 => (q * dt / (2 * m)) * (![0, 0, Bz] : Fin 3 → ℝ) i) = ω_c ^ 2 := by
      unfold dot3R; simp [Fin.sum_univ_three]; dsimp only [ω_c]; ring
    dsimp only [vCyc, borisStep]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    rw [hd3]
    have hden' : 1 + (q * dt * Bz / (2 * m)) ^ 2 ≠ 0 := hden
    refine ⟨?_, ?_, ?_⟩
    · simp [cross3]; dsimp only [ω_c]; field_simp [hden', hm]; ring
    · simp [cross3]; dsimp only [ω_c]; field_simp [hden', hm]; ring
    · simp [cross3]
  exact ⟨hvc v B, hlf, ⟨hmid_all E, hew_all E⟩, hmag, hcyc⟩

private lemma fcc_connected_const (f : FCC12 → ℝ) (hf : ∀ x e, f (x + fccShiftVec e) = f x) :
    ∀ x : FCC12, f x = f 0 := by
  have hns : ∀ (y : FCC12) (e : Fin 12) (n : ℕ), f (y + n • fccShiftVec e) = f y := by
    intro y e n
    induction n with
    | zero => simp
    | succ n ih => rw [add_nsmul, one_nsmul, ← add_assoc, hf, ih]
  have hdecomp : ∀ a b : ZMod 12, halfMod12 (a + b) = 0 →
      ((2 * (a.val / 2) + a.val % 2 : ℕ) : ZMod 12) = a ∧
      ((2 * (b.val / 2) + a.val % 2 : ℕ) : ZMod 12) = b := by
    have hchk : ((List.finRange 12).all fun a : ZMod 12 => (List.finRange 12).all fun b : ZMod 12 =>
        !(halfMod12 (a + b) == 0) ||
          ((((2 * (a.val / 2) + a.val % 2 : ℕ) : ZMod 12) == a) &&
           (((2 * (b.val / 2) + a.val % 2 : ℕ) : ZMod 12) == b))) = true := by decide
    intro a b hab
    have h1 := List.all_eq_true.mp hchk a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    have hbeq : (halfMod12 (a + b) == 0) = true := beq_iff_eq.mpr hab
    simp only [hbeq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h2
    exact h2
  intro x
  let a : ZMod 12 := x.1 0 - x.1 2
  let b : ZMod 12 := x.1 1
  have hab : halfMod12 (a + b) = 0 := by
    have hx : halfMod12 (x.1 0 + x.1 1 + x.1 2) = 0 := x.2
    have hneg : ∀ z : ZMod 12, halfMod12 (-z) = halfMod12 z := by decide
    have heq : a + b = (x.1 0 + x.1 1 + x.1 2) + (-x.1 2 + -x.1 2) := by dsimp only [a, b]; ring
    have hadd : ∀ p q : ZMod 12, halfMod12 (p + q) = halfMod12 p + halfMod12 q := by decide
    have h2z : ∀ z : ZMod 12, halfMod12 (z + z) = 0 := by decide
    rw [heq, hadd, hx, zero_add, h2z]
  obtain ⟨ha, hb⟩ := hdecomp a b hab
  let u := a.val / 2
  let v := b.val / 2
  let w := a.val % 2
  let z0 : FCC12 := w • fccShiftVec 0
  let z1 : FCC12 := z0 + u • fccShiftVec 0 + u • fccShiftVec 1
  let z2 : FCC12 := z1 + v • fccShiftVec 0 + v • fccShiftVec 7
  let z3 : FCC12 := z2 + (x.1 2).val • fccShiftVec 2
  have hz3_eq : z3 = x := by
    apply Subtype.ext
    ext i
    have hs0 : fccShifts12 0 = ![1, 1, 0] := rfl
    have hs1 : fccShifts12 1 = ![1, -1, 0] := rfl
    have hs2 : fccShifts12 2 = ![1, 0, 1] := rfl
    have hs7 : fccShifts12 7 = ![-1, 1, 0] := rfl
    simp only [z3, z2, z1, z0, AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply,
      Pi.smul_apply, nsmul_eq_mul, fccShiftVec]
    fin_cases i
    · change (w : ZMod 12) * fccShifts12 0 0 + (u : ZMod 12) * fccShifts12 0 0 +
          (u : ZMod 12) * fccShifts12 1 0 + (v : ZMod 12) * fccShifts12 0 0 +
          (v : ZMod 12) * fccShifts12 7 0 + ((x.1 2).val : ZMod 12) * fccShifts12 2 0 = x.1 0
      rw [hs0, hs1, hs2, hs7]
      simp only [Matrix.cons_val_zero, mul_one, mul_neg, ZMod.natCast_zmod_val]
      have ha' : (2 * (u : ZMod 12) + (w : ZMod 12)) = a := by
        simpa [u, w, Nat.cast_add, Nat.cast_mul] using ha
      calc (w : ZMod 12) + (u : ZMod 12) + (u : ZMod 12) + (v : ZMod 12) + -(v : ZMod 12) + x.1 2
          = (2 * (u : ZMod 12) + (w : ZMod 12)) + x.1 2 := by ring
        _ = a + x.1 2 := by rw [ha']
        _ = x.1 0 := by dsimp only [a]; ring
    · change (w : ZMod 12) * fccShifts12 0 1 + (u : ZMod 12) * fccShifts12 0 1 +
          (u : ZMod 12) * fccShifts12 1 1 + (v : ZMod 12) * fccShifts12 0 1 +
          (v : ZMod 12) * fccShifts12 7 1 + ((x.1 2).val : ZMod 12) * fccShifts12 2 1 = x.1 1
      rw [hs0, hs1, hs2, hs7]
      simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one, mul_neg, mul_zero,
        add_zero]
      have hb' : (2 * (v : ZMod 12) + (w : ZMod 12)) = b := by
        simpa [v, w, Nat.cast_add, Nat.cast_mul] using hb
      calc (w : ZMod 12) + (u : ZMod 12) + -(u : ZMod 12) + (v : ZMod 12) + (v : ZMod 12)
          = (2 * (v : ZMod 12) + (w : ZMod 12)) := by ring
        _ = b := hb'
        _ = x.1 1 := rfl
    · change (w : ZMod 12) * fccShifts12 0 2 + (u : ZMod 12) * fccShifts12 0 2 +
          (u : ZMod 12) * fccShifts12 1 2 + (v : ZMod 12) * fccShifts12 0 2 +
          (v : ZMod 12) * fccShifts12 7 2 + ((x.1 2).val : ZMod 12) * fccShifts12 2 2 = x.1 2
      rw [hs0, hs1, hs2, hs7]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_zero, add_zero, zero_add, mul_one, ZMod.natCast_zmod_val]
  calc f x = f z3 := by rw [hz3_eq]
    _ = f z2 := hns z2 2 (x.1 2).val
    _ = f (z1 + v • fccShiftVec 0) := hns (z1 + v • fccShiftVec 0) 7 v
    _ = f z1 := hns z1 0 v
    _ = f (z0 + u • fccShiftVec 0) := hns (z0 + u • fccShiftVec 0) 1 u
    _ = f z0 := hns z0 0 u
    _ = f (0 + w • fccShiftVec 0) := by rw [zero_add]
    _ = f 0 := hns 0 0 w

private lemma edgeInner_d0_eq_div5 (φ : FCC12 → ℝ) (F : FCC12 → Fin 12 → ℝ) (hskew : IsSkew1Form F) :
    edgeInner (d0FCC φ) F = -2 * ∑ x : FCC12, φ x * divFCC F x := by
  unfold edgeInner d0FCC divFCC
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hfirst : (∑ x : FCC12, ∑ e : Fin 12, φ (x + fccShiftVec e) * F x e) =
      -∑ x : FCC12, ∑ e : Fin 12, φ x * F x e := by
    rw [Finset.sum_comm]
    let eOpp : Fin 12 ≃ Fin 12 := ⟨fccOpp12, fccOpp12, fccOpp12_invol5, fccOpp12_invol5⟩
    rw [← Equiv.sum_comp eOpp (fun e => ∑ x : FCC12, φ (x + fccShiftVec e) * F x e)]
    have hterm : ∀ e : Fin 12,
        (∑ x : FCC12, φ (x + fccShiftVec (fccOpp12 e)) * F x (fccOpp12 e)) =
          -(∑ x : FCC12, φ x * F x e) := by
      intro e
      rw [← fcc_sum_addRight5 (fccShiftVec e) (fun y => φ (y + fccShiftVec (fccOpp12 e)) * F y (fccOpp12 e))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_assoc, fccShiftVec_neg_opp5, add_neg_cancel, add_zero, hskew x e]
      ring
    have hmap : ∀ e : Fin 12, eOpp e = fccOpp12 e := fun _ => rfl
    simp_rw [hmap, hterm]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
  have hmul : (∑ x : FCC12, φ x * ∑ e : Fin 12, F x e) =
      ∑ x : FCC12, ∑ e : Fin 12, φ x * F x e :=
    Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  rw [hfirst, hmul]
  ring

private lemma fcc_poisson_and_dipole_laws :
    (∀ φ ψ : FCC12 → ℝ,
      ∑ x : FCC12, φ x * (-lapFCC ψ x) = (1 / 2 : ℝ) * edgeInner (d0FCC φ) (d0FCC ψ)) ∧
    (∀ φ : FCC12 → ℝ, 0 ≤ ∑ x : FCC12, φ x * (-lapFCC φ x)) ∧
    (∀ φ : FCC12 → ℝ, ∑ x : FCC12, (-lapFCC φ x) = 0) ∧
    (∀ φ₁ φ₂ : FCC12 → ℝ, (∀ x : FCC12, lapFCC φ₁ x = lapFCC φ₂ x) →
      ∃ c : ℝ, ∀ x : FCC12, φ₁ x - φ₂ x = c) ∧
    ((-lapFCC phiPoint0FCC 0 = 12) ∧
      (∀ e₀ : Fin 12, -lapFCC phiPoint0FCC (fccShiftVec e₀) = -1) ∧
      (∀ x : FCC12, x ≠ 0 → ¬ fccAdj 0 x → -lapFCC phiPoint0FCC x = 0)) := by
  have hskew : ∀ φ : FCC12 → ℝ, IsSkew1Form (d0FCC φ) :=
    fun φ => CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.2.1 φ
  have hdiv0 : ∀ E : FCC12 → Fin 12 → ℝ, IsSkew1Form E → ∑ x : FCC12, divFCC E x = 0 :=
    fun E hE => CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.2.2.2.2.2.2 E hE
  have hgreen : ∀ φ ψ : FCC12 → ℝ,
      ∑ x : FCC12, φ x * (-lapFCC ψ x) = (1 / 2 : ℝ) * edgeInner (d0FCC φ) (d0FCC ψ) := by
    intro φ ψ
    have h1 := edgeInner_d0_eq_div5 φ (d0FCC ψ) (hskew ψ)
    unfold lapFCC
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hnn : ∀ φ : FCC12 → ℝ, 0 ≤ ∑ x : FCC12, φ x * (-lapFCC φ x) := by
    intro φ
    rw [hgreen]
    unfold edgeInner
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun e _ => mul_self_nonneg _)
  have hzero_sum : ∀ φ : FCC12 → ℝ, ∑ x : FCC12, (-lapFCC φ x) = 0 := by
    intro φ
    unfold lapFCC
    rw [Finset.sum_neg_distrib, hdiv0 (d0FCC φ) (hskew φ), neg_zero]
  have huniq : ∀ φ₁ φ₂ : FCC12 → ℝ, (∀ x : FCC12, lapFCC φ₁ x = lapFCC φ₂ x) →
      ∃ c : ℝ, ∀ x : FCC12, φ₁ x - φ₂ x = c := by
    intro φ₁ φ₂ hlap
    let δ : FCC12 → ℝ := fun x => φ₁ x - φ₂ x
    have hlap0 : ∀ x : FCC12, lapFCC δ x = 0 := by
      intro x
      unfold lapFCC divFCC d0FCC
      have heq : (∑ e : Fin 12, (δ (x + fccShiftVec e) - δ x)) = lapFCC φ₁ x - lapFCC φ₂ x := by
        unfold lapFCC divFCC d0FCC
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by dsimp only [δ]; ring
      rw [heq, hlap x, sub_self]
    have hsum0 : (∑ x : FCC12, ∑ e : Fin 12, d0FCC δ x e * d0FCC δ x e) = 0 := by
      have hg := hgreen δ δ
      have h0 : ∑ x : FCC12, δ x * (-lapFCC δ x) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hlap0 x, neg_zero, mul_zero]
      rw [h0] at hg
      unfold edgeInner at hg
      linarith
    have hxe0 : ∀ x : FCC12, ∀ e : Fin 12, d0FCC δ x e = 0 := by
      have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        Finset.sum_nonneg fun e _ => mul_self_nonneg (d0FCC δ x e)).mp hsum0
      intro x e
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
        mul_self_nonneg (d0FCC δ x e')).mp (houter x (Finset.mem_univ x))
      exact mul_self_eq_zero.mp (hinner e (Finset.mem_univ e))
    have hshift : ∀ x e, δ (x + fccShiftVec e) = δ x := fun x e => by
      have h := hxe0 x e; unfold d0FCC at h; linarith
    exact ⟨δ 0, fun x => fcc_connected_const δ hshift x⟩
  have hsnz : ∀ e : Fin 12, fccShiftVec e ≠ 0 := by
    intro e h; have hv := congrArg Subtype.val h; fin_cases e <;> exact absurd hv (by decide)
  have hsinj : Function.Injective fccShiftVec := by
    intro a b h
    have hv := congrArg Subtype.val h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
  have hd0 : -lapFCC phiPoint0FCC 0 = 12 := by
    unfold lapFCC divFCC d0FCC phiPoint0FCC
    rw [← Finset.sum_neg_distrib]
    have hterm : ∀ e : Fin 12, -((Pi.single (0 : FCC12) (1 : ℝ) : FCC12 → ℝ) (0 + fccShiftVec e) -
        (Pi.single (0 : FCC12) (1 : ℝ) : FCC12 → ℝ) 0) = 1 := by
      intro e
      rw [zero_add, Pi.single_eq_same, Pi.single_eq_of_ne (hsnz e)]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hd1 : ∀ e₀ : Fin 12, -lapFCC phiPoint0FCC (fccShiftVec e₀) = -1 := by
    intro e₀
    unfold lapFCC divFCC d0FCC phiPoint0FCC
    rw [← Finset.sum_neg_distrib]
    have hterm : ∀ e : Fin 12, -((Pi.single (0 : FCC12) (1 : ℝ) : FCC12 → ℝ) (fccShiftVec e₀ + fccShiftVec e) -
        (Pi.single (0 : FCC12) (1 : ℝ) : FCC12 → ℝ) (fccShiftVec e₀)) =
        if e = fccOpp12 e₀ then -1 else 0 := by
      intro e
      rw [Pi.single_eq_of_ne (hsnz e₀), sub_zero]
      by_cases he : e = fccOpp12 e₀
      · subst he
        rw [fccShiftVec_neg_opp5, add_neg_cancel, Pi.single_eq_same]
        simp
      · have hne : fccShiftVec e₀ + fccShiftVec e ≠ 0 := by
          intro hz
          have hopp : fccShiftVec e = fccShiftVec (fccOpp12 e₀) := by
            rw [fccShiftVec_neg_opp5]
            exact eq_neg_of_add_eq_zero_right hz
          exact he (hsinj hopp)
        rw [Pi.single_eq_of_ne hne, neg_zero, if_neg he]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hd2 : ∀ x : FCC12, x ≠ 0 → ¬ fccAdj 0 x → -lapFCC phiPoint0FCC x = 0 := by
    intro x hx0 hnad
    unfold lapFCC divFCC d0FCC phiPoint0FCC
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Pi.single_eq_of_ne hx0, sub_zero]
    have hne : x + fccShiftVec e ≠ 0 := by
      intro hz
      apply hnad
      refine ⟨fccOpp12 e, ?_⟩
      rw [zero_add, fccShiftVec_neg_opp5]
      exact eq_neg_of_add_eq_zero_left hz
    rw [Pi.single_eq_of_ne hne, neg_zero]
  exact ⟨hgreen, hnn, hzero_sum, huniq, hd0, hd1, hd2⟩

private lemma invR_derivs (a b c : ℝ) (hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    HasDerivAt (invR_x b c) (d1InvR_x b c a) a ∧
    HasDerivAt (d1InvR_x b c)
      ((2 * a ^ 2 - b ^ 2 - c ^ 2) / ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a := by
  let s : ℝ → ℝ := fun u => u ^ 2 + b ^ 2 + c ^ 2
  have hs_val : s a = a ^ 2 + b ^ 2 + c ^ 2 := rfl
  have hs_pos : 0 < s a := hpos
  have hr_pos : 0 < Real.sqrt (s a) := Real.sqrt_pos.mpr hs_pos
  have hs : HasDerivAt s (2 * a) a := by
    have hp : HasDerivAt (fun u : ℝ => u ^ 2) ((2 : ℝ) * a ^ (2 - 1)) a := hasDerivAt_pow 2 a
    have hp' : HasDerivAt (fun u : ℝ => u ^ 2) (2 * a) a := by simpa using hp
    exact (hp'.add_const (b ^ 2)).add_const (c ^ 2)
  have hsqrt : HasDerivAt (fun u => Real.sqrt (s u)) (2 * a / (2 * Real.sqrt (s a))) a :=
    hs.sqrt hs_pos.ne'
  have h1 : HasDerivAt (invR_x b c) (d1InvR_x b c a) a := by
    have hd := (hasDerivAt_const a (1 : ℝ)).fun_div hsqrt hr_pos.ne'
    have hval : (0 * Real.sqrt (s a) - 1 * (2 * a / (2 * Real.sqrt (s a)))) / Real.sqrt (s a) ^ 2 =
        d1InvR_x b c a := by
      unfold d1InvR_x
      rw [← hs_val]
      have hsq : Real.sqrt (s a) ^ 2 = s a := Real.sq_sqrt hs_pos.le
      field_simp [hs_pos.ne', hr_pos.ne']
      rw [hsq]
      ring
    rwa [hval] at hd
  have h2 : HasDerivAt (d1InvR_x b c)
      ((2 * a ^ 2 - b ^ 2 - c ^ 2) / ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2))) a := by
    have hden_d : HasDerivAt (fun u => s u * Real.sqrt (s u))
        (2 * a * Real.sqrt (s a) + s a * (2 * a / (2 * Real.sqrt (s a)))) a := hs.mul hsqrt
    have hnum_d : HasDerivAt (fun u : ℝ => -u) (-1) a := (hasDerivAt_id' a).neg
    have hden_ne : s a * Real.sqrt (s a) ≠ 0 := mul_ne_zero hs_pos.ne' hr_pos.ne'
    have hd := hnum_d.fun_div hden_d hden_ne
    have hval : (-1 * (s a * Real.sqrt (s a)) -
          -a * (2 * a * Real.sqrt (s a) + s a * (2 * a / (2 * Real.sqrt (s a))))) /
          (s a * Real.sqrt (s a)) ^ 2 =
        (2 * a ^ 2 - b ^ 2 - c ^ 2) / ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) := by
      have hsq : Real.sqrt (s a) ^ 2 = s a := Real.sq_sqrt hs_pos.le
      field_simp [hs_pos.ne', hr_pos.ne']
      rw [← hs_val]
      rw [show Real.sqrt (s a) ^ 3 = Real.sqrt (s a) ^ 2 * Real.sqrt (s a) by ring, hsq]
      rw [hs_val]
      ring
    rwa [hval] at hd
  exact ⟨h1, h2⟩

/-- **Headline Theorem 6 (`CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson`, `CRY-107` / `MAT-032`, `CRY-105` / `MAT-010`, `shape, not a result`):**
1. **Discrete `FCC12` Peierls Magnetic Commutator (`CRY-107`):**
   - Covariant single-shift `covShift U e` is unitary (preserves `cNormSq`) and satisfies exact
     triangle holonomy `(covShift U e1 ∘ covShift U e2 ∘ covShift U e3) ψ x = triHol U x e1 e2 e3 * ψ x`.
   - Explicit `Z_2` flux connection `U_z2Flux` has `IsU1Conn`, `triHol U_z2Flux 0 0 8 11 = -1`, and
     nontrivial Peierls shift defect `(covShift U_z2Flux 0 ∘ covShift 8 ∘ covShift 11) 1 0 = -1 ≠ 1`.
2. **Exact `ℝ^3` Lorentz Force & Symplectic Boris Pusher (`CRY-107`):**
   - Zero magnetic work: `dot3R v (cross3 v B) = 0` and `dot3R v (lorentzForce q E B v) = q * dot3R v E`.
   - For ALL `q, m ≠ 0, dt, E, B, v`, `v' = borisStep q m dt E B v` solves the exact implicit
     midpoint Lorentz equation `v' - v = (dt / m) lorentzForce q E B ((v + v') / 2)`, satisfies the
     exact energy-work theorem `dot3R v' v' - dot3R v v = (2 q dt / m) dot3R E ((v + v') / 2)`,
     preserves kinetic energy and `v · B` identically at `E = 0`, and realizes exact `SO(2)`
     cyclotron rotation for `B = ![0, 0, Bz]`.
3. **Discrete `FCC12` Coulomb-Poisson & `3D` Radial Gauss `1/r^2` Law + Harmonicity (`CRY-105`):**
   - Exact `FCC12` Green's identity `∑ φ (-lapFCC ψ) = (1/2) edgeInner (d0FCC φ) (d0FCC ψ) ≥ 0`,
     zero net charge `∑ (-lapFCC φ) = 0`, uniqueness of Poisson solutions up to an additive constant
     via `FCC12` connectedness (`864` sites), and explicit point-dipole solution `phiPoint0FCC`
     (`12` at `0`, `-1` on all `12` neighbors, total `0`).
   - Radial Coulomb law (`r > 0`, `λ > 0`): exact spherical Gauss flux `4 π r^2 E_coul Q r = Q`,
     inverse-square scaling `E_coul Q (λ r) = E_coul Q r / λ^2`, `HasDerivAt (Phi_coul Q) (-E_coul Q r) r`,
     and exact `3D` Cartesian harmonicity `∂_x²(1/r) + ∂_y²(1/r) + ∂_z²(1/r) = 0` for all `(x,y,z) ≠ 0`. -/
theorem CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson :
    ((∀ (U : FCC12 → Fin 12 → ℂ), IsU1Conn U →
        (∀ (e : Fin 12) (ψ : FCC12 → ℂ), cNormSq (covShift U e ψ) = cNormSq ψ) ∧
        (∀ (e1 e2 e3 : Fin 12), IsFccTri e1 e2 e3 → ∀ (ψ : FCC12 → ℂ) (x : FCC12),
          covShift U e1 (covShift U e2 (covShift U e3 ψ)) x = triHol U x e1 e2 e3 * ψ x ∧
          covShift U e1 (covShift U e2 (covShift U e3 ψ)) x - ψ x = (triHol U x e1 e2 e3 - 1) * ψ x)) ∧
      (IsU1Conn U_z2Flux ∧ triHol U_z2Flux 0 0 8 11 = -1 ∧
        covShift U_z2Flux 0 (covShift U_z2Flux 8 (covShift U_z2Flux 11 (fun _ => 1))) 0 = -1 ∧
        covShift U_z2Flux 0 (covShift U_z2Flux 8 (covShift U_z2Flux 11 (fun _ => 1))) 0 ≠ (1 : ℂ))) ∧
    (∀ (q m dt : ℝ), m ≠ 0 → ∀ (E B v : Fin 3 → ℝ),
      dot3R v (cross3 v B) = 0 ∧
      dot3R v (lorentzForce q E B v) = q * dot3R v E ∧
      (let v' := borisStep q m dt E B v
       let vMid : Fin 3 → ℝ := fun i => (1 / 2 : ℝ) * (v i + v' i)
       (∀ i : Fin 3, v' i - v i = (dt / m) * lorentzForce q E B vMid i) ∧
       dot3R v' v' - dot3R v v = (2 * q * dt / m) * dot3R E vMid) ∧
      (let vMag := borisStep q m dt 0 B v
       dot3R vMag vMag = dot3R v v ∧ dot3R vMag B = dot3R v B) ∧
      (∀ Bz : ℝ,
        let ω_c := q * dt * Bz / (2 * m)
        let vCyc := borisStep q m dt 0 ![0, 0, Bz] v
        vCyc 0 = ((1 - ω_c ^ 2) / (1 + ω_c ^ 2)) * v 0 + (2 * ω_c / (1 + ω_c ^ 2)) * v 1 ∧
        vCyc 1 = -(2 * ω_c / (1 + ω_c ^ 2)) * v 0 + ((1 - ω_c ^ 2) / (1 + ω_c ^ 2)) * v 1 ∧
        vCyc 2 = v 2)) ∧
    (((∀ φ ψ : FCC12 → ℝ,
        ∑ x : FCC12, φ x * (-lapFCC ψ x) = (1 / 2 : ℝ) * edgeInner (d0FCC φ) (d0FCC ψ)) ∧
      (∀ φ : FCC12 → ℝ, 0 ≤ ∑ x : FCC12, φ x * (-lapFCC φ x)) ∧
      (∀ φ : FCC12 → ℝ, ∑ x : FCC12, (-lapFCC φ x) = 0) ∧
      (∀ φ₁ φ₂ : FCC12 → ℝ, (∀ x : FCC12, lapFCC φ₁ x = lapFCC φ₂ x) →
        ∃ c : ℝ, ∀ x : FCC12, φ₁ x - φ₂ x = c) ∧
      (-lapFCC phiPoint0FCC 0 = 12 ∧
        (∀ e₀ : Fin 12, -lapFCC phiPoint0FCC (fccShiftVec e₀) = -1) ∧
        (∀ x : FCC12, x ≠ 0 → ¬ fccAdj 0 x → -lapFCC phiPoint0FCC x = 0))) ∧
      (∀ (Q r lam : ℝ), 0 < r → 0 < lam →
        4 * Real.pi * r ^ 2 * E_coul Q r = Q ∧
        E_coul Q (lam * r) = E_coul Q r / lam ^ 2 ∧
        HasDerivAt (Phi_coul Q) (-E_coul Q r) r) ∧
      (∀ x y z : ℝ, 0 < x ^ 2 + y ^ 2 + z ^ 2 →
        HasDerivAt (invR_x y z) (d1InvR_x y z x) x ∧
        HasDerivAt (invR_x x z) (d1InvR_x x z y) y ∧
        HasDerivAt (invR_x x y) (d1InvR_x x y z) z ∧
        deriv^[2] (fun u => 1 / Real.sqrt (u ^ 2 + y ^ 2 + z ^ 2)) x +
        deriv^[2] (fun v => 1 / Real.sqrt (x ^ 2 + v ^ 2 + z ^ 2)) y +
        deriv^[2] (fun w => 1 / Real.sqrt (x ^ 2 + y ^ 2 + w ^ 2)) z = 0)) := by
  have hSecond : ∀ a b c : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 →
      deriv^[2] (invR_x b c) a =
        (2 * a ^ 2 - b ^ 2 - c ^ 2) / ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) := by
    intro a b c hpos
    let U : Set ℝ := {u | 0 < u ^ 2 + b ^ 2 + c ^ 2}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (((continuous_pow 2).add continuous_const).add continuous_const)
    have hev : deriv (invR_x b c) =ᶠ[nhds a] d1InvR_x b c :=
      Filter.eventually_of_mem (hU_open.mem_nhds hpos) fun u hu => (invR_derivs u b c hu).1.deriv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
      Filter.EventuallyEq.deriv_eq hev, (invR_derivs a b c hpos).2.deriv]
  refine ⟨⟨fun U hU => ⟨(covShift_laws U hU).1, fun e1 e2 e3 ht ψ x => ?_⟩, U_z2Flux_props⟩,
    fun q m dt hm E B v => boris_lorentz_laws q m dt hm E B v,
    ⟨fcc_poisson_and_dipole_laws, fun Q r lam hr hlam => ?_, fun x y z hxyz => ?_⟩⟩
  · have htri := (covShift_laws U hU).2.2 e1 e2 e3 ht ψ x
    exact ⟨htri, by rw [htri]; ring⟩
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 : 4 * Real.pi * r ^ 2 * E_coul Q r = Q := by
      unfold E_coul; field_simp [hr.ne', hpi.ne']
    have h2 : E_coul Q (lam * r) = E_coul Q r / lam ^ 2 := by
      unfold E_coul; field_simp [hr.ne', hlam.ne', hpi.ne']
    have h3 : HasDerivAt (Phi_coul Q) (-E_coul Q r) r := by
      unfold Phi_coul E_coul
      have hden : HasDerivAt (fun u : ℝ => 4 * Real.pi * u) (4 * Real.pi) r :=
        hasDerivAt_const_mul (4 * Real.pi)
      have hdiv := (hasDerivAt_const r Q).fun_div hden (by positivity)
      have hval : (0 * (4 * Real.pi * r) - Q * (4 * Real.pi)) / (4 * Real.pi * r) ^ 2 =
          -(Q / (4 * Real.pi * r ^ 2)) := by
        field_simp [hr.ne', hpi.ne']; ring
      rwa [hval] at hdiv
    exact ⟨h1, h2, h3⟩
  · have hyxz : 0 < y ^ 2 + x ^ 2 + z ^ 2 := by linarith
    have hzxy : 0 < z ^ 2 + x ^ 2 + y ^ 2 := by linarith
    have hd1 := invR_derivs x y z hxyz
    have hd2 := invR_derivs y x z hyxz
    have hd3 := invR_derivs z x y hzxy
    have hx2 := hSecond x y z hxyz
    have hy2 := hSecond y x z hyxz
    have hz2 := hSecond z x y hzxy
    have hxy_swap : (fun v : ℝ => 1 / Real.sqrt (x ^ 2 + v ^ 2 + z ^ 2)) = invR_x x z := by
      funext v; unfold invR_x; rw [add_comm (x ^ 2) (v ^ 2)]
    have hxz_swap : (fun w : ℝ => 1 / Real.sqrt (x ^ 2 + y ^ 2 + w ^ 2)) = invR_x x y := by
      funext w; unfold invR_x; congr 2; ring
    have hx_eq : (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + y ^ 2 + z ^ 2)) = invR_x y z := rfl
    have h2_sum : (2 * x ^ 2 - y ^ 2 - z ^ 2) / ((x ^ 2 + y ^ 2 + z ^ 2) ^ 2 * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) +
        (2 * y ^ 2 - x ^ 2 - z ^ 2) / ((y ^ 2 + x ^ 2 + z ^ 2) ^ 2 * Real.sqrt (y ^ 2 + x ^ 2 + z ^ 2)) +
        (2 * z ^ 2 - x ^ 2 - y ^ 2) / ((z ^ 2 + x ^ 2 + y ^ 2) ^ 2 * Real.sqrt (z ^ 2 + x ^ 2 + y ^ 2)) = 0 := by
      rw [show y ^ 2 + x ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring,
          show z ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring]
      ring
    refine ⟨hd1.1, hd2.1, hd3.1, ?_⟩
    rw [hx_eq, hxy_swap, hxz_swap, hx2, hy2, hz2]
    exact h2_sum


/-! ## Axiom check -/

#print axioms CleanCrystal_LorentzForce_PeierlsFlux_BorisPush_And_FCC12_CoulombPoisson

end Reached.CoulombAndPeierls
