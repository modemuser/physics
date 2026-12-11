import Mathlib
import Physics.PutIns
import Physics.SpaceTime.WalkOnLinksLaw
import Reached.SpecialRelativity
import Reached.QuantumMotionAndTunnelling

/-!
# First attachment of a parked target to the model's walk law

**Records:** CRY-145, CRY-149, CRY-570, CRY-592, CRY-595, CRY-598
**Shows:**
- The quarantined targets `SpecialRelativity` (CRY-145, CRY-149) and `Quantum Motion And Tunnelling` (CRY-090) are stated about `E_lat μ k = arccos (cos μ cos k)` and `dispSq k μ = sin² k + (cos k sin μ)²` (the 1D `DwellFlip_8D` walk). the model's walk law `cos ω = F a b c ν` (`WalkOnLinksLaw`) contains that law EXACTLY:
- `ωT_eq` : on a coordinate line (`b = c = 0`), `ωT ν a := arccos (F a 0 0 ν) = E_lat ν a` for all `ν, a`: the identification is `μ = ν` (the time momentum) and `k = a = kx/2` (the half-angle), with no further freedom; no approximation.
- `eq_ωT`, `plane_eq_E_lat` : any `ω ∈ [0,π]` with `cos ω = F a 0 0 ν` is `ωT ν a`; in a coordinate plane `ω = E_lat ν E₀` with `cos E₀ = cos a cos b`.
- `sin_ωT_sq` : `sin² ωT = dispSq a ν`.
- `chain clock` : the target's CRY-149 clock facts hold for the model's `ωT`: `ωT ν 0 = ν`, group velocity `∂ωT/∂a = v_g_lat`, clock rate `∂ωT/∂ν = tickRate_lat`, `tickRate = cos a · √(1 - v_g²)`, and the continuum scaling limits `(ν,a) = (εm, εp)`.
**Does not show:**
- That the model's walk has this dispersion (`WalkOnLinksLaw` NOT-shown list); anything for three-dimensional directions off a coordinate plane (there `F` has the extra term `- sin a sin b sin c sin ν` and no `E_lat` form); explicit error bounds in the scaling limits (the targets give limits only).
**Rests on:** WalkDispersion1D, WalkDispersion3D
-/

namespace Reached.TargetsAttachFirst

open Real Filter Topology Physics.PutIns
open Physics.SpaceTime.WalkOnLinksLaw
open Reached.SpecialRelativity
open Physics.SpaceTime.Core

/-- The tower's walk phase on a coordinate line, principal branch. -/
noncomputable def ωT (ν a : ℝ) : ℝ := arccos (F a 0 0 ν)

lemma F_line (a ν : ℝ) : F a 0 0 ν = cos ν * cos a := by
  rw [plane_F]; simp

/-- Exact identification with the target's lattice walk angle. -/
theorem ωT_eq (ν a : ℝ) : ωT ν a = E_lat ν a := by
  unfold ωT E_lat; rw [F_line]

theorem eq_ωT {ν a ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ π) (hcos : WalkDispersion3D (F a 0 0 ν) ω) :
    ω = ωT ν a := by
  unfold ωT; rw [← hcos, arccos_cos h0 h1]

/-- In a coordinate plane the walk angle is the target's `E_lat ν E₀`. -/
theorem plane_eq_E_lat {a b ν E E₀ : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ π)
    (hcosE₀ : WalkDispersion1D a b E₀) (hcos : WalkDispersion3D (F a b 0 ν) E) :
    E = E_lat ν E₀ := by
  unfold E_lat
  rw [hcosE₀, ← plane_F a b ν, ← hcos, arccos_cos hE0 hE1]

theorem sin_ωT_sq (ν a : ℝ) : sin (ωT ν a) ^ 2 = dispSq a ν := by
  rw [ωT_eq]
  have hb1 : -1 ≤ cos ν * cos a := by
    nlinarith [cos_le_one ν, neg_one_le_cos ν, cos_le_one a, neg_one_le_cos a]
  have hb2 : cos ν * cos a ≤ 1 := by
    nlinarith [cos_le_one ν, neg_one_le_cos ν, cos_le_one a, neg_one_le_cos a]
  have h : cos (E_lat ν a) = cos ν * cos a := by
    unfold E_lat
    exact Real.cos_arccos hb1 hb2
  have := sin_sq_add_cos_sq (E_lat ν a)
  rw [h] at this
  unfold dispSq
  nlinarith [sin_sq_add_cos_sq ν, sin_sq_add_cos_sq a]

/-- The target's CRY-149 clock facts, for the tower's walk phase. -/
theorem tower_clock :
    (∀ ν a : ℝ, 0 < ν → ν < π / 2 → 0 ≤ a → a < π / 2 →
      ωT ν 0 = ν ∧ tickRate_lat ν 0 = 1 ∧ v_g_lat ν 0 = 0 ∧
      HasDerivAt (fun x => ωT ν x) (v_g_lat ν a) a ∧
      HasDerivAt (fun x => ωT x a) (tickRate_lat ν a) ν ∧
      tickRate_lat ν a = cos a * sqrt (1 - v_g_lat ν a ^ 2) ∧
      (0 < a → 0 < tickRate_lat ν a ∧ tickRate_lat ν a < 1)) ∧
    (∀ m p : ℝ, 0 < m →
      let v := p / sqrt (m ^ 2 + p ^ 2)
      Tendsto (fun ε : ℝ => v_g_lat (ε * m) (ε * p)) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (fun ε : ℝ => tickRate_lat (ε * m) (ε * p)) (𝓝[>] 0)
        (𝓝 (m / sqrt (m ^ 2 + p ^ 2)))) := by
  have H := TimeDilation_LightClock_MovingWalk_LengthContraction_And_TwinParadox.2.1
  have e : ∀ x y, ωT x y = E_lat x y := ωT_eq
  refine ⟨fun ν a h1 h2 h3 h4 => ?_, fun m p hm => ?_⟩
  · simp only [e]; exact H.1 ν a h1 h2 h3 h4
  · obtain ⟨h1, h2, -⟩ := H.2 m p hm
    exact ⟨h1, h2⟩

/-- The target's CRY-090 kinetic identity with exact remainder, for `E_s = sin ωT`. -/
theorem tower_kinetic (ν a : ℝ) (hs : 0 < sin ν) (ha : sin (ωT ν a) = sqrt (dispSq a ν)) :
    sin ν ≤ sin (ωT ν a) ∧
    sin (ωT ν a) - sin ν = (cos ν ^ 2 / (2 * sin ν)) * sin a ^ 2
        - (sin (ωT ν a) - sin ν) ^ 2 / (2 * sin ν) ∧
    0 ≤ (sin (ωT ν a) - sin ν) ^ 2 / (2 * sin ν) ∧
    (sin (ωT ν a) - sin ν) ^ 2 / (2 * sin ν) ≤ (cos ν ^ 4 / (8 * sin ν ^ 3)) * sin a ^ 4 := by
  have H := (Reached.QuantumMotionAndTunnelling.CleanCrystal_Schrodinger_Emc2_And_FCC_LorentzViolation).2.1.2.2 a ν hs
  simpa [ha] using H

/-- `sin ωT ≥ 0` on `[0, π]`-valued `ωT`, so `sin ωT = √(dispSq)` always. -/
theorem sin_ωT (ν a : ℝ) : sin (ωT ν a) = sqrt (dispSq a ν) := by
  rw [← sin_ωT_sq ν a, sqrt_sq]
  exact sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)

theorem tower_kinetic' (ν a : ℝ) (hs : 0 < sin ν) :
    sin ν ≤ sin (ωT ν a) ∧
    sin (ωT ν a) - sin ν = (cos ν ^ 2 / (2 * sin ν)) * sin a ^ 2
        - (sin (ωT ν a) - sin ν) ^ 2 / (2 * sin ν) ∧
    0 ≤ (sin (ωT ν a) - sin ν) ^ 2 / (2 * sin ν) ∧
    (sin (ωT ν a) - sin ν) ^ 2 / (2 * sin ν) ≤ (cos ν ^ 4 / (8 * sin ν ^ 3)) * sin a ^ 4 :=
  tower_kinetic ν a hs (sin_ωT ν a)

/-- Continuum `E_rel` of CRY-145 part 1 against the tower's walk (units `c = 1/2` in `k`,
`p = (a,b,c) = k/2`, mass `ν`): the same fourth-order bound as `walk_law`. -/
theorem walk_to_E_rel (a b c ν ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hcos : WalkDispersion3D (F a b c ν) ω)
    (h1 : |p1 a b c ν| ≤ 1) (h2 : |p2 a b c ν| ≤ 1) (h3 : |p3 a b c ν| ≤ 1)
    (h4 : |p4 a b c ν| ≤ 1) :
    |ω ^ 2 - E_rel ν 1 ![a, b, c] ^ 2|
      ≤ 5 / 48 * ω ^ 4 + 5 / 192 * (p1 a b c ν ^ 4 + p2 a b c ν ^ 4 + p3 a b c ν ^ 4 + p4 a b c ν ^ 4) := by
  have hn : 0 ≤ ν ^ 2 * 1 ^ 4 + (a ^ 2 + b ^ 2 + c ^ 2) * 1 ^ 2 := by positivity
  have : E_rel ν 1 ![a, b, c] ^ 2 = ν ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) := by
    unfold E_rel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [sq_sqrt (by positivity)]; ring
  rw [this]; exact walk_law a b c ν ω hω0 hω1 hcos h1 h2 h3 h4

/-- Rest energy equals mass, for any `ω ∈ [0,π]` of the walk (restated from `rest`). -/
theorem rest_energy (ν ω : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ π) (hω0 : 0 ≤ ω) (hω : ω ≤ π)
    (hcos : WalkDispersion3D (F 0 0 0 ν) ω) : ω = ν := rest ν ω h0 h1 hω0 hω hcos

end Reached.TargetsAttachFirst
