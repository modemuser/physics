import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Stack.CoilReturnsOneFrameOn
import Physics.World.TheSameMapOnTheStack
import Physics.Counts.ThreeCoordinates
import Physics.World.TheStackOnTheHinge

/-!
# One variable through nine

**Records:** CRY-1347
**Shows:**
- Proves the main results (ringAngle_return, root_through_nine, gen_circle_line_hyperbola_identity, hasDerivAt_genS, hasDerivAt_genC, unified_formula_three_regimes) on the module's objects.
**Does not show:**
- E8/E9 do not determine the E10+ boost amplitudes `(cp, cm)` or identify the ring angle `θ_ring` with the share circle angle `Hinge.theta`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.OneVariableThroughNine

open Real Filter Topology
open Physics.Stack.Nine
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (turn9c)
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Stack.TurnHoldsOneHop
open Physics.Stack.CoilReturnsOneFrameOn
open Physics.World.TheSameMapOnTheStack
open Physics.Counts.ThreeCoordinates
open Physics.World.TheStackOnTheHinge

/-! ## §1 Root orbit across E8, E9, and E10+ -/

/-- Discrete ring angle `2π k / ringLen α` of root `α` after `k` turns on E8. -/
noncomputable def ringAngle (α : V) (k : ℕ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (ringLen α : ℝ)

theorem ringAngle_return (α : V) (hα : α ∈ rl) :
    ringAngle α (ringLen α) = 2 * Real.pi ∧
    (Wf^[ringLen α]) α = α ∧
    (Wf^[30]) α = α := by
  have hr_pos : 0 < ringLen α := by
    by_cases hf : pairD Tvec α = 0
    · obtain ⟨h235, _⟩ := coil_at_rest_stays_in_frame α hα hf
      rcases h235 with h | h | h <;> omega
    · obtain ⟨⟨_, hr_ge, _⟩, _⟩ := coil_returns_one_frame_on α hα hf
      omega
  have hr_ne : (ringLen α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  refine ⟨?_, ?_, Wf_iter_thirty α⟩
  · unfold ringAngle
    field_simp [hr_ne]
  · by_cases hf : pairD Tvec α = 0
    · exact (coil_at_rest_stays_in_frame α hα hf).2.2.1
    · exact (coil_returns_one_frame_on α hα hf).2.1.1

/-- For any E8 root `α ∈ rl` with `f = pairD Tvec α`, one `30`-turn day returns `Wf^[30] α = α`
below 9, shifts the E9 level linearly by `± f`, and at E10+ maps the boost plane `(cp ρ^t, cm ρ^{-t})`
to `stackHinge ρ cp cm t : Hinge` with `phi = t ln ρ + (1/2) ln(cp/cm)`. -/
theorem root_through_nine (α : V) (hα : α ∈ rl) (n : ℤ)
    (ρ cp cm t : ℝ) (_hρ : 1 < ρ) (hcp : 0 < cp) (hcm : 0 < cm) :
    let f := pairD Tvec α
    let h := stackHinge ρ cp cm t hcp hcm
    -- E8 (below 9): finite return and 30-turn day closure
    ((Wf^[ringLen α]) α = α ∧ (Wf^[30]) α = α ∧ ringAngle α 30 = 2 * Real.pi * (30 / (ringLen α : ℝ))) ∧
    -- E9 (at 9): pure linear level shift along `delta`
    (turn9c^[30] (ofPair α n) = ofPair α (n - f) ∧
     turnBack^[30] (ofPair α n) = ofPair α (n + f)) ∧
    -- E10+ (above 9): boost coordinate on `Hinge`
    (h.u = u_stack ρ cp cm t ∧
     h.N = N_stack ρ cp cm t ∧
     h.phi = t * Real.log ρ + Real.log (cp / cm) / 2 ∧
     Real.sin h.theta = Real.tanh h.phi) := by
  refine ⟨⟨(ringAngle_return α hα).2.1, Wf_iter_thirty α, ?_⟩,
    ⟨thirty_turns_frames α n, thirty_turnBack_frames α n⟩,
    ⟨stackHinge_u ρ cp cm t hcp hcm, stackHinge_N ρ cp cm t hcp hcm,
     stackHinge_phi ρ cp cm t hcp hcm, ?_⟩⟩
  · unfold ringAngle; ring
  · rw [(stackHinge ρ cp cm t hcp hcm).sin_theta, (stackHinge ρ cp cm t hcp hcm).tanh_phi]

/-! ## §2 One-parameter generator family across the sign of `9 - n` -/

/-- Generalized cosine `C_κ(t)` solving `y'' + κ y = 0` with `y(0) = 1, y'(0) = 0`. -/
noncomputable def genC (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.cos (Real.sqrt κ * t)
  else if κ = 0 then 1
  else Real.cosh (Real.sqrt (-κ) * t)

/-- Generalized sine `S_κ(t)` solving `y'' + κ y = 0` with `y(0) = 0, y'(0) = 1`. -/
noncomputable def genS (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.sin (Real.sqrt κ * t) / Real.sqrt κ
  else if κ = 0 then t
  else Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ)

theorem gen_circle_line_hyperbola_identity (κ t : ℝ) :
    genC κ t ^ 2 + κ * genS κ t ^ 2 = 1 := by
  by_cases hpos : 0 < κ
  · simp only [genC, genS, hpos, ↓reduceIte]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hpos.le
    have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have htrig := Real.cos_sq_add_sin_sq (Real.sqrt κ * t)
    have hdiv : κ * (Real.sin (Real.sqrt κ * t) / Real.sqrt κ) ^ 2 = Real.sin (Real.sqrt κ * t) ^ 2 := by
      rw [div_pow]
      field_simp [hne]
      rw [hsq]
    rw [hdiv]
    exact htrig
  · by_cases hzero : κ = 0
    · simp [genC, genS, hzero]
    · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
      have hnpos : 0 < -κ := neg_pos.mpr hneg
      simp only [genC, genS, hpos, hzero, ↓reduceIte]
      have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt hnpos.le
      have hne : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
      have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt (-κ) * t)
      calc Real.cosh (Real.sqrt (-κ) * t) ^ 2 + κ * (Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ)) ^ 2
          = Real.cosh (Real.sqrt (-κ) * t) ^ 2 -
              (-κ) * (Real.sinh (Real.sqrt (-κ) * t) ^ 2 / Real.sqrt (-κ) ^ 2) := by
            rw [div_pow]; ring
        _ = Real.cosh (Real.sqrt (-κ) * t) ^ 2 - Real.sinh (Real.sqrt (-κ) * t) ^ 2 := by
            rw [hsq]; field_simp [hne]
        _ = 1 := hhyp

theorem hasDerivAt_genS (κ t : ℝ) : HasDerivAt (genS κ) (genC κ t) t := by
  by_cases hpos : 0 < κ
  · have heq : genS κ = fun x => Real.sin (Real.sqrt κ * x) / Real.sqrt κ := by
      ext x; simp [genS, hpos]
    have hC : genC κ t = Real.cos (Real.sqrt κ * t) := by simp [genC, hpos]
    rw [heq, hC]
    have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hlin : HasDerivAt (fun x : ℝ => Real.sqrt κ * x) (Real.sqrt κ) t := by
      simpa using (hasDerivAt_id' t).const_mul (Real.sqrt κ)
    have hd := ((Real.hasDerivAt_sin (Real.sqrt κ * t)).comp t hlin).div_const (Real.sqrt κ)
    convert hd using 1
    · ext x; rfl
    · field_simp [hne]
  · by_cases hzero : κ = 0
    · have heq : genS κ = fun x => x := by ext x; simp [genS, hzero]
      have hC : genC κ t = 1 := by simp [genC, hzero]
      rw [heq, hC]
      exact hasDerivAt_id' t
    · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
      have hnpos : 0 < -κ := neg_pos.mpr hneg
      have heq : genS κ = fun x => Real.sinh (Real.sqrt (-κ) * x) / Real.sqrt (-κ) := by
        ext x; simp [genS, hpos, hzero]
      have hC : genC κ t = Real.cosh (Real.sqrt (-κ) * t) := by simp [genC, hpos, hzero]
      rw [heq, hC]
      have hne : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
      have hlin : HasDerivAt (fun x : ℝ => Real.sqrt (-κ) * x) (Real.sqrt (-κ)) t := by
        simpa using (hasDerivAt_id' t).const_mul (Real.sqrt (-κ))
      have hd := ((Real.hasDerivAt_sinh (Real.sqrt (-κ) * t)).comp t hlin).div_const (Real.sqrt (-κ))
      convert hd using 1
      · ext x; rfl
      · field_simp [hne]

theorem hasDerivAt_genC (κ t : ℝ) : HasDerivAt (genC κ) (-κ * genS κ t) t := by
  by_cases hpos : 0 < κ
  · have heq : genC κ = fun x => Real.cos (Real.sqrt κ * x) := by
      ext x; simp [genC, hpos]
    have hS : genS κ t = Real.sin (Real.sqrt κ * t) / Real.sqrt κ := by simp [genS, hpos]
    rw [heq, hS]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hpos.le
    have hne : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hlin : HasDerivAt (fun x : ℝ => Real.sqrt κ * x) (Real.sqrt κ) t := by
      simpa using (hasDerivAt_id' t).const_mul (Real.sqrt κ)
    have hd := (Real.hasDerivAt_cos (Real.sqrt κ * t)).comp t hlin
    convert hd using 1
    · ext x; rfl
    · calc -κ * (Real.sin (Real.sqrt κ * t) / Real.sqrt κ)
          = -(Real.sqrt κ ^ 2) * (Real.sin (Real.sqrt κ * t) / Real.sqrt κ) := by rw [hsq]
        _ = -Real.sin (Real.sqrt κ * t) * Real.sqrt κ := by field_simp [hne]
  · by_cases hzero : κ = 0
    · have heq : genC κ = fun _ => 1 := by ext x; simp [genC, hzero]
      rw [heq, hzero, neg_zero, zero_mul]
      exact hasDerivAt_const t (1 : ℝ)
    · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
      have hnpos : 0 < -κ := neg_pos.mpr hneg
      have heq : genC κ = fun x => Real.cosh (Real.sqrt (-κ) * x) := by
        ext x; simp [genC, hpos, hzero]
      have hS : genS κ t = Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ) := by
        simp [genS, hpos, hzero]
      rw [heq, hS]
      have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt hnpos.le
      have hne : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
      have hlin : HasDerivAt (fun x : ℝ => Real.sqrt (-κ) * x) (Real.sqrt (-κ)) t := by
        simpa using (hasDerivAt_id' t).const_mul (Real.sqrt (-κ))
      have hd := (Real.hasDerivAt_cosh (Real.sqrt (-κ) * t)).comp t hlin
      convert hd using 1
      · ext x; rfl
      · calc -κ * (Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ))
            = Real.sqrt (-κ) ^ 2 * (Real.sinh (Real.sqrt (-κ) * t) / Real.sqrt (-κ)) := by rw [hsq]
          _ = Real.sinh (Real.sqrt (-κ) * t) * Real.sqrt (-κ) := by field_simp [hne]

/-- Matching the three regimes on `(genC κ t, genS κ t)` to the model's objects:
- `κ = ω^2 > 0` (`ω = 2π / ringLen α`): circular angle `ω t` (`ringAngle α k` at integer `t = k`).
- `κ = 0`: linear shift `n + f * t` (matching `turnBack^[30]` at `t = 1` day).
- `κ = -(ln ρ)^2 < 0` (`ρ > 1`): `stackHinge ρ 1 1 t` has `phi = t ln ρ` and
  `u_stack = (ln ρ) * genS κ t / genC κ t = tanh(t ln ρ)`. -/
theorem unified_formula_three_regimes (α : V) (hα : α ∈ rl) (n : ℤ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) :
    let ω := 2 * Real.pi / (ringLen α : ℝ)
    let γ := Real.log ρ
    -- (1) Below 9: circular regime `κ = ω^2 > 0`
    (genC (ω ^ 2) t = Real.cos (ω * t) ∧
     (∀ k : ℕ, ω * (k : ℝ) = ringAngle α k) ∧
     (Wf^[30]) α = α) ∧
    -- (2) At 9: flat linear regime `κ = 0`
    (genC 0 t = 1 ∧ genS 0 t = t ∧
     turnBack^[30] (ofPair α n) = ofPair α (n + pairD Tvec α)) ∧
    -- (3) Above 9: hyperbolic regime `κ = -γ^2 < 0` joined to `stackHinge`
    (genC (-(γ ^ 2)) t = Real.cosh (γ * t) ∧
     γ * genS (-(γ ^ 2)) t / genC (-(γ ^ 2)) t =
       (stackHinge ρ 1 1 t one_pos one_pos).u ∧
     (stackHinge ρ 1 1 t one_pos one_pos).phi = γ * t ∧
     Real.sin (stackHinge ρ 1 1 t one_pos one_pos).theta = Real.tanh (γ * t)) := by
  have hω_pos : 0 < 2 * Real.pi / (ringLen α : ℝ) := by
    have hr_pos : 0 < ringLen α := by
      by_cases hf : pairD Tvec α = 0
      · obtain ⟨h235, _⟩ := coil_at_rest_stays_in_frame α hα hf
        rcases h235 with h | h | h <;> omega
      · obtain ⟨⟨_, hr_ge, _⟩, _⟩ := coil_returns_one_frame_on α hα hf
        omega
    exact div_pos (by positivity) (Nat.cast_pos.mpr hr_pos)
  have hγ_pos : 0 < Real.log ρ := Real.log_pos hρ
  have hκ1 : 0 < (2 * Real.pi / (ringLen α : ℝ)) ^ 2 := sq_pos_of_pos hω_pos
  have hκ3 : -(Real.log ρ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hγ_pos)
  refine ⟨⟨?_, ?_, Wf_iter_thirty α⟩, ⟨by simp [genC], by simp [genS], thirty_turnBack_frames α n⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [genC, hκ1, Real.sqrt_sq hω_pos.le]
  · intro k; unfold ringAngle; ring
  · simp [genC, hκ3.not_gt, hκ3.ne, Real.sqrt_sq hγ_pos.le]
  · simp only [genC, genS, hκ3.not_gt, hκ3.ne, ↓reduceIte, neg_neg, Real.sqrt_sq hγ_pos.le]
    have hne : Real.log ρ ≠ 0 := hγ_pos.ne'
    have hdiv : Real.log ρ * (Real.sinh (Real.log ρ * t) / Real.log ρ) / Real.cosh (Real.log ρ * t) =
        Real.tanh (Real.log ρ * t) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hne]
    rw [hdiv]
    have hphi : (stackHinge ρ 1 1 t one_pos one_pos).phi = Real.log ρ * t := by
      rw [stackHinge_phi ρ 1 1 t one_pos one_pos]
      simp [Real.log_one]; ring
    have htanh := (stackHinge ρ 1 1 t one_pos one_pos).tanh_phi
    rw [hphi] at htanh
    exact htanh
  · rw [stackHinge_phi ρ 1 1 t one_pos one_pos]
    simp [Real.log_one]; ring
  · rw [(stackHinge ρ 1 1 t one_pos one_pos).sin_theta,
      ← (stackHinge ρ 1 1 t one_pos one_pos).tanh_phi,
      stackHinge_phi ρ 1 1 t one_pos one_pos]
    simp [Real.log_one]; ring_nf

end Physics.Counts.OneVariableThroughNine

#print axioms Physics.Counts.OneVariableThroughNine.ringAngle_return
#print axioms Physics.Counts.OneVariableThroughNine.root_through_nine
#print axioms Physics.Counts.OneVariableThroughNine.gen_circle_line_hyperbola_identity
#print axioms Physics.Counts.OneVariableThroughNine.hasDerivAt_genS
#print axioms Physics.Counts.OneVariableThroughNine.hasDerivAt_genC
#print axioms Physics.Counts.OneVariableThroughNine.unified_formula_three_regimes