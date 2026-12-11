import Mathlib
import Physics.Counts.ThreeCoordinates
import Physics.Counts.TheHalfOfTheTickOnTheHinge

/-!
# Crowd Temperature on the Hinge

**Records:** CRY-1382
**Shows:**
- All identities (`invTc_eq_log_N`, `invTc_eq_neg_two_phi`, sign iff lemmas) and finite counts on `seeds23` (`decide` / `norm num`; no `sorry`, no `native_decide`).
**Does not show:**
- `Hinge`, `wholeFramePlainHinge`, `wholeFrameMeanSqHinge`, `ringPlainHinge`, `seeds23`. Equilibrium Boltzmann weights or observer detector temperature `T_obs` (`T1`, `T3`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Thermo.CrowdTemperatureOnTheHinge

open Real Matrix
open Physics.Counts.ThreeCoordinates
open Physics.Counts.EmptyTicksOfARing (Vec8 seeds23 ringOf emptyCountFast)
open Physics.Counts.TheHalfOfTheTickOnTheHinge
  (wholeFramePlainHinge wholeFrameMeanSqHinge wholeFrameMeanSqHinge_equator
   plainOmegaRing ringPlainHinge ring_zero_boundary)

set_option maxHeartbeats 4000000

/-- Inverse crowd temperature `β_c = 1 / T_c = log(α / ω)` on `Hinge`. -/
noncomputable def invTc (h : Hinge) : ℝ := Real.log (h.alpha / h.omega)

/-- Crowd temperature `T_c = 1 / β_c` on `Hinge` (`0` by division convention at `ω = 1/2`). -/
noncomputable def Tc (h : Hinge) : ℝ := 1 / invTc h

theorem invTc_eq_log_N (h : Hinge) : invTc h = Real.log h.N := rfl

theorem invTc_eq_neg_two_phi (h : Hinge) : invTc h = -2 * h.phi := by
  unfold invTc Hinge.phi
  have hdiv : 0 < h.alpha / h.omega := div_pos h.alpha_pos h.omega_pos
  have hinv : h.alpha / h.omega = (h.omega / h.alpha)⁻¹ := by rw [inv_div]
  rw [hinv, Real.log_inv]
  ring

theorem N_eq_exp_invTc (h : Hinge) : h.N = Real.exp (invTc h) := by
  rw [invTc_eq_neg_two_phi, h.N_eq_exp_neg_two_phi]

theorem exp_neg_invTc (h : Hinge) : Real.exp (-invTc h) = h.omega / h.alpha := by
  rw [invTc_eq_neg_two_phi, show -(-2 * h.phi) = 2 * h.phi by ring]
  unfold Hinge.phi
  rw [show 2 * ((1 / 2) * Real.log (h.omega / h.alpha)) = Real.log (h.omega / h.alpha) by ring,
    Real.exp_log (div_pos h.omega_pos h.alpha_pos)]

theorem invTc_pos_iff_cold (h : Hinge) : 0 < invTc h ↔ h.omega < 1 / 2 := by
  unfold invTc
  have hratio : 1 < h.alpha / h.omega ↔ h.omega < h.alpha := by
    rw [one_lt_div h.omega_pos]
  rw [Real.log_pos_iff (div_pos h.alpha_pos h.omega_pos).le, hratio]
  constructor <;> intro hk <;> linarith [h.sum_one]

theorem invTc_zero_iff_equator (h : Hinge) : invTc h = 0 ↔ h.omega = 1 / 2 := by
  unfold invTc
  have hne : h.alpha / h.omega ≠ 0 := (div_pos h.alpha_pos h.omega_pos).ne'
  have hpm : h.alpha / h.omega ≠ -1 := by linarith [div_pos h.alpha_pos h.omega_pos]
  rw [Real.log_eq_zero]
  simp only [hne, hpm, false_or, or_false]
  rw [div_eq_one_iff_eq h.omega_pos.ne']
  constructor <;> intro hk <;> linarith [h.sum_one]

theorem invTc_neg_iff_hot (h : Hinge) : invTc h < 0 ↔ 1 / 2 < h.omega := by
  unfold invTc
  have hpos : 0 < h.alpha / h.omega := div_pos h.alpha_pos h.omega_pos
  rw [Real.log_neg_iff hpos, div_lt_one h.omega_pos]
  constructor <;> intro hk <;> linarith [h.sum_one]

theorem Tc_pos_iff_cold (h : Hinge) : 0 < Tc h ↔ h.omega < 1 / 2 := by
  unfold Tc
  rw [one_div_pos, invTc_pos_iff_cold]

theorem Tc_neg_iff_hot (h : Hinge) : Tc h < 0 ↔ 1 / 2 < h.omega := by
  unfold Tc
  rw [div_neg_iff, invTc_neg_iff_hot]
  constructor
  · rintro (⟨_, h1⟩ | ⟨h2, _⟩)
    · exact h1
    · linarith
  · intro h1; exact Or.inl ⟨zero_lt_one, h1⟩

theorem wholeFrameMeanSq_equator_invTc : invTc wholeFrameMeanSqHinge = 0 := by
  rw [invTc_zero_iff_equator]
  unfold wholeFrameMeanSqHinge; norm_num

theorem wholeFramePlain_cold_invTc : 0 < invTc wholeFramePlainHinge := by
  rw [invTc_pos_iff_cold]
  unfold wholeFramePlainHinge; norm_num

/-! ## §2 Classification of the `22` interior `W`-rings (`12` cold, `6` equator, `4` hot) -/

def ringMarksFast (p : Vec8 × ℕ) : ℤ := (p.2 : ℤ) - (emptyCountFast (ringOf p) : ℤ)

def isColdRing (p : Vec8 × ℕ) : Bool := decide (2 * ringMarksFast p < (p.2 : ℤ))
def isEquatorRing (p : Vec8 × ℕ) : Bool := decide (2 * ringMarksFast p = (p.2 : ℤ))
def isHotRing (p : Vec8 × ℕ) : Bool := decide ((p.2 : ℤ) < 2 * ringMarksFast p)

theorem seeds23_plain_temp_counts :
    seeds23.length = 23 ∧
    seeds23.tail.length = 22 ∧
    (seeds23.tail.filter isColdRing).length = 12 ∧
    (seeds23.tail.filter isEquatorRing).length = 6 ∧
    (seeds23.tail.filter isHotRing).length = 4 := by
  exact ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma emptyCount_eq_fast_local (L : List Vec8) :
    Physics.Counts.EmptyTicksOfARing.emptyCount L = emptyCountFast L := by
  unfold Physics.Counts.EmptyTicksOfARing.emptyCount emptyCountFast
  congr 1
  refine List.filter_congr fun a _ => ?_
  have hg : Physics.Counts.EmptyTicksOfARing.g a =
      Physics.Counts.EmptyTicksOfARing.gFast a := by
    unfold Physics.Counts.EmptyTicksOfARing.g Physics.Counts.EmptyTicksOfARing.gFast
      Physics.E8.Roof.pair Physics.Counts.EmptyTicksOfARing.pair8
    have hmul : Physics.Tick.TickIsThreeClocks.W *ᵥ a =
        Physics.Counts.EmptyTicksOfARing.mulVec8
          Physics.Tick.TickIsThreeClocks.W a := by
      ext r
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        Physics.Counts.EmptyTicksOfARing.mulVec8]
      ring
    rw [hmul]
    apply Finset.sum_congr rfl; intro i _
    congr 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hg]

theorem interior_ring_cold_iff (p : Vec8 × ℕ) (hp : p ∈ seeds23.tail) :
    (isColdRing p = true ↔ 0 < invTc (ringPlainHinge p hp)) ∧
    (isEquatorRing p = true ↔ invTc (ringPlainHinge p hp) = 0) ∧
    (isHotRing p = true ↔ invTc (ringPlainHinge p hp) < 0) := by
  have hp_pos : (0 : ℚ) < (p.2 : ℚ) := by
    have hchk : (seeds23.tail.all fun q => decide (0 < q.2)) = true := by decide
    exact Nat.cast_pos.mpr (decide_eq_true_iff.mp (List.all_eq_true.mp hchk p hp))
  have homega_eq : (ringPlainHinge p hp).omega = (ringMarksFast p : ℝ) / (p.2 : ℝ) := by
    change (plainOmegaRing p : ℝ) = _
    unfold plainOmegaRing ringMarksFast
    rw [emptyCount_eq_fast_local]
    push_cast; rfl
  have hp_r : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp_pos
  have hcast_lt : 2 * ringMarksFast p < (p.2 : ℤ) ↔ (2 * ringMarksFast p : ℝ) < (p.2 : ℝ) := by
    norm_cast
  have hcast_eq : 2 * ringMarksFast p = (p.2 : ℤ) ↔ (2 * ringMarksFast p : ℝ) = (p.2 : ℝ) := by
    norm_cast
  have hcast_gt : (p.2 : ℤ) < 2 * ringMarksFast p ↔ (p.2 : ℝ) < (2 * ringMarksFast p : ℝ) := by
    norm_cast
  have hmul_lt : 2 * ringMarksFast p < (p.2 : ℤ) ↔ (ringPlainHinge p hp).omega < 1 / 2 := by
    rw [hcast_lt, homega_eq, div_lt_iff₀ hp_r]
    constructor <;> intro h <;> linarith
  have hmul_eq : 2 * ringMarksFast p = (p.2 : ℤ) ↔ (ringPlainHinge p hp).omega = 1 / 2 := by
    rw [hcast_eq, homega_eq, div_eq_iff hp_r.ne']
    constructor <;> intro h <;> linarith
  have hmul_gt : (p.2 : ℤ) < 2 * ringMarksFast p ↔ 1 / 2 < (ringPlainHinge p hp).omega := by
    rw [hcast_gt, homega_eq, lt_div_iff₀ hp_r]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [invTc_pos_iff_cold, ← hmul_lt]; simp [isColdRing]
  · rw [invTc_zero_iff_equator, ← hmul_eq]; simp [isEquatorRing]
  · rw [invTc_neg_iff_hot, ← hmul_gt]; simp [isHotRing]

end Physics.Thermo.CrowdTemperatureOnTheHinge

#print axioms Physics.Thermo.CrowdTemperatureOnTheHinge.invTc_eq_neg_two_phi
#print axioms Physics.Thermo.CrowdTemperatureOnTheHinge.invTc_pos_iff_cold
#print axioms Physics.Thermo.CrowdTemperatureOnTheHinge.seeds23_plain_temp_counts
#print axioms Physics.Thermo.CrowdTemperatureOnTheHinge.interior_ring_cold_iff
