import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Counts.HalfInTheTick
import Physics.Counts.EmptyTicksOfARing
import Physics.Counts.ThreeCoordinates

/-!
# The half of the tick on the hinge

**Records:** CRY-1351
**Shows:**
- Proves the main results (mulVec8_eq_local, pair_eq_pair8_local, g_eq_gFast_local, emptyCount_eq_local, msQ_eq_div_900_local, whole_frame_counts, wholeFramePlainHinge_coords, wholeFrameMeanSqHinge_equator) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.TheHalfOfTheTickOnTheHinge

open Real Matrix
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Counts.EmptyTicksOfARing
open Physics.Counts.ThreeCoordinates

set_option maxHeartbeats 4000000

private lemma mulVec8_eq_local (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

private lemma pair_eq_pair8_local (u v : Vec8) :
    Physics.E8.Roof.pair u v = pair8 u v := by
  simp only [Physics.E8.Roof.pair, pair8]
  apply Finset.sum_congr rfl; intro i _
  congr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

private lemma g_eq_gFast_local (a : Vec8) : g a = gFast a := by
  simp only [g, gFast, mulVec8_eq_local, pair_eq_pair8_local]

private lemma emptyCount_eq_local (R : List Vec8) : emptyCount R = emptyCountFast R := by
  simp only [emptyCount, emptyCountFast, g_eq_gFast_local]

private lemma msQ_eq_div_900_local (a : Vec8) : msQ a = (ms900 a : ℚ) / 900 := by
  simp only [msQ, ms900, pair_eq_pair8_local, mulVec8_eq_local]
  push_cast; ring

/-! ## §1 Whole-frame plain share (`19/40`) and mean-square share (`1/2`) on `Hinge` -/

theorem whole_frame_counts :
    rl.length = 240 ∧
    (rl.filter fun a => g a != 0).length = 114 ∧
    (rl.filter fun a => g a == 0).length = 126 ∧
    ((rl.filter fun a => g a != 0).length : ℚ) / (rl.length : ℚ) = 19 / 40 ∧
    ((rl.map fun a => ((g a : ℚ) ^ 2)).sum) / (rl.length : ℚ) = 1 / 2 := by
  have hm := Physics.Counts.HalfInTheTick.g_multiplicities
  have h240 : rl.length = 240 := hm.1
  have h114 : (rl.filter fun a => g a != 0).length = 114 := by
    have hchk : (rl.filter fun a => gFast a != 0).length = 114 := by decide +kernel
    have hc : (rl.filter fun a => g a != 0) = (rl.filter fun a => gFast a != 0) :=
      List.filter_congr fun a _ => by rw [g_eq_gFast_local]
    rw [hc, hchk]
  have h126 : (rl.filter fun a => g a == 0).length = 126 := hm.2.2.2.1
  refine ⟨h240, h114, h126, ?_, Physics.Counts.HalfInTheTick.g_sq_mean⟩
  rw [h240, h114]
  norm_num

/-- Whole-frame plain share hinge point: `(alpha, omega) = (21/40, 19/40)`. -/
noncomputable def wholeFramePlainHinge : Hinge where
  alpha := 21 / 40
  omega := 19 / 40
  alpha_pos := by norm_num
  omega_pos := by norm_num
  sum_one := by norm_num

/-- Whole-frame mean-square hinge point: `(alpha, omega) = (1/2, 1/2)` (the equator). -/
noncomputable def wholeFrameMeanSqHinge : Hinge where
  alpha := 1 / 2
  omega := 1 / 2
  alpha_pos := by norm_num
  omega_pos := by norm_num
  sum_one := by norm_num

theorem wholeFramePlainHinge_coords :
    wholeFramePlainHinge.u = -1 / 20 ∧
    wholeFramePlainHinge.N = 21 / 19 ∧
    wholeFramePlainHinge.phi = (1 / 2) * Real.log (19 / 21) ∧
    Real.sin wholeFramePlainHinge.theta = -1 / 20 ∧
    Real.cos wholeFramePlainHinge.theta = Real.sqrt 399 / 20 ∧
    Real.tan wholeFramePlainHinge.lambda = Real.sqrt (19 / 21) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Hinge.u wholeFramePlainHinge; norm_num
  · unfold Hinge.N wholeFramePlainHinge; norm_num
  · unfold Hinge.phi wholeFramePlainHinge
    norm_num
  · rw [wholeFramePlainHinge.sin_theta]
    unfold Hinge.u wholeFramePlainHinge; norm_num
  · rw [wholeFramePlainHinge.cos_theta]
    unfold wholeFramePlainHinge
    have h1 : (21 / 40 : ℝ) * (19 / 40) = 399 / 1600 := by norm_num
    change 2 * Real.sqrt ((21 / 40 : ℝ) * (19 / 40)) = Real.sqrt 399 / 20
    rw [h1, Real.sqrt_div (by norm_num), show (1600 : ℝ) = 40 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  · rw [wholeFramePlainHinge.tan_lambda_eq_exp_phi]
    have hphi : wholeFramePlainHinge.phi = Real.log (Real.sqrt (19 / 21)) := by
      change (1 / 2 : ℝ) * Real.log ((19 / 40 : ℝ) / (21 / 40)) = Real.log (Real.sqrt (19 / 21))
      rw [show (19 / 40 : ℝ) / (21 / 40) = 19 / 21 by norm_num, Real.log_sqrt (by norm_num)]
      ring
    rw [hphi, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]

theorem wholeFrameMeanSqHinge_equator :
    wholeFrameMeanSqHinge.u = 0 ∧
    wholeFrameMeanSqHinge.N = 1 ∧
    wholeFrameMeanSqHinge.phi = 0 ∧
    wholeFrameMeanSqHinge.theta = 0 ∧
    wholeFrameMeanSqHinge.lambda = Real.pi / 4 := by
  have heq : wholeFrameMeanSqHinge.alpha = wholeFrameMeanSqHinge.omega := by
    unfold wholeFrameMeanSqHinge; norm_num
  have h0 := (Hinge.empty_space_iff wholeFrameMeanSqHinge).mp heq
  have hu : wholeFrameMeanSqHinge.u = 0 := by unfold Hinge.u; linarith
  exact ⟨hu, h0.2.2.2, h0.2.2.1, h0.2.1, h0.1⟩

/-! ## §2 All 23 rings: boundary ring 0 vs 22 interior rings on `Hinge` -/

noncomputable def plainOmegaRing (p : Vec8 × ℕ) : ℚ :=
  ((p.2 : ℚ) - (emptyCount (ringOf p) : ℚ)) / (p.2 : ℚ)

noncomputable def msOmegaRing (p : Vec8 × ℕ) : ℚ :=
  msQ p.1

/-- Ring `0` (`L = 2`) has zero empty ticks (`alpha = 0`, `omega = 1`) in both plain and mean-square
counts: it lies on the boundary `u = 1` outside `Hinge`. -/
theorem ring_zero_boundary :
    let p0 := (![-1, -2, -2, -3, -2, -2, -1, -1], 2)
    p0 ∈ seeds23 ∧
    emptyCount (ringOf p0) = 0 ∧
    plainOmegaRing p0 = 1 ∧
    msOmegaRing p0 = 1 := by
  have hm : (![-1, -2, -2, -3, -2, -2, -1, -1], 2) ∈ seeds23 := by simp [seeds23]
  have he : emptyCount (ringOf (![-1, -2, -2, -3, -2, -2, -1, -1], 2)) = 0 := by
    rw [emptyCount_eq_local]
    decide +kernel
  have hms : msQ (![-1, -2, -2, -3, -2, -2, -1, -1] : Vec8) = 1 := by
    have h1 := ms_formula_on_all_rings _ hm
    have h2 : (((ringOf (![-1, -2, -2, -3, -2, -2, -1, -1], 2)).map fun a =>
        ((g a : ℚ) ^ 2)).sum) / (2 : ℚ) = 1 := by
      have hchk : ((ringOf (![-1, -2, -2, -3, -2, -2, -1, -1], 2)).map fun a =>
          (gFast a) ^ 2).sum = 2 := by decide +kernel
      have hmap : ((ringOf (![-1, -2, -2, -3, -2, -2, -1, -1], 2)).map fun a =>
          ((g a : ℚ) ^ 2)).sum =
          (((ringOf (![-1, -2, -2, -3, -2, -2, -1, -1], 2)).map fun a =>
            (gFast a) ^ 2).sum : ℚ) := by
        rw [Int.cast_list_sum, List.map_map]
        congr 1
      rw [hmap, hchk]
      norm_num
    exact h1.symm.trans h2
  refine ⟨hm, he, ?_, hms⟩
  unfold plainOmegaRing
  rw [he]
  norm_num

private lemma interior_rings_bounds :
    ∀ p ∈ seeds23.tail,
      0 < plainOmegaRing p ∧ plainOmegaRing p < 1 ∧
      0 < msOmegaRing p ∧ msOmegaRing p < 1 := by
  have hchk1 : (seeds23.tail.all fun p =>
      decide (0 < (p.2 : ℤ) - (emptyCountFast (ringOf p) : ℤ) ∧
              0 < (emptyCountFast (ringOf p) : ℤ) ∧
              0 < ms900 p.1 ∧ ms900 p.1 < 900)) = true := by decide +kernel
  have hpos : (seeds23.tail.all fun p => decide (0 < p.2)) = true := by decide
  intro p hp
  have h1 := decide_eq_true_iff.mp (List.all_eq_true.mp hchk1 p hp)
  have hp0 : (0 : ℚ) < (p.2 : ℚ) := Nat.cast_pos.mpr (decide_eq_true_iff.mp (List.all_eq_true.mp hpos p hp))
  have hem : emptyCount (ringOf p) = emptyCountFast (ringOf p) := emptyCount_eq_local _
  have hms_eq : msQ p.1 = (ms900 p.1 : ℚ) / 900 := msQ_eq_div_900_local p.1
  have hpo : plainOmegaRing p = ((p.2 : ℚ) - (emptyCountFast (ringOf p) : ℚ)) / (p.2 : ℚ) := by
    unfold plainOmegaRing; rw [hem]
  rw [hpo, show msOmegaRing p = msQ p.1 from rfl, hms_eq]
  have ha : (0 : ℚ) < (p.2 : ℚ) - (emptyCountFast (ringOf p) : ℚ) := by exact_mod_cast h1.1
  have hb : (0 : ℚ) < (emptyCountFast (ringOf p) : ℚ) := by exact_mod_cast h1.2.1
  have hc : (0 : ℚ) < (ms900 p.1 : ℚ) := by exact_mod_cast h1.2.2.1
  have hd : (ms900 p.1 : ℚ) < 900 := by exact_mod_cast h1.2.2.2
  refine ⟨div_pos ha hp0, ?_, by linarith, by linarith⟩
  rw [div_lt_one hp0]; linarith

/-- Hinge point of any interior ring `p ∈ seeds23.tail` using its plain share. -/
noncomputable def ringPlainHinge (p : Vec8 × ℕ) (hp : p ∈ seeds23.tail) : Hinge where
  alpha := 1 - (plainOmegaRing p : ℝ)
  omega := (plainOmegaRing p : ℝ)
  alpha_pos := by
    have hlt : (plainOmegaRing p : ℝ) < 1 := by exact_mod_cast (interior_rings_bounds p hp).2.1
    linarith
  omega_pos := by exact_mod_cast (interior_rings_bounds p hp).1
  sum_one := by ring

/-- Hinge point of any interior ring `p ∈ seeds23.tail` using its mean-square share `msQ p.1`. -/
noncomputable def ringMsHinge (p : Vec8 × ℕ) (hp : p ∈ seeds23.tail) : Hinge where
  alpha := 1 - (msOmegaRing p : ℝ)
  omega := (msOmegaRing p : ℝ)
  alpha_pos := by
    have hlt : (msOmegaRing p : ℝ) < 1 := by exact_mod_cast (interior_rings_bounds p hp).2.2.2
    linarith
  omega_pos := by exact_mod_cast (interior_rings_bounds p hp).2.2.1
  sum_one := by ring

/-- On all `22` interior rings, exact `Hinge` coordinates (`u`, `N`, `phi`, `sin theta`, `tan lambda`),
equality of `ringPlainHinge` and `ringMsHinge` off `±theta` (`20` rings), and the exact `8/15` vs `19/30`
split on the two `±theta` rings of length `30`. -/
theorem interior_rings_on_hinge (p : Vec8 × ℕ) (hp : p ∈ seeds23.tail) :
    let hp_full : p ∈ seeds23 := List.mem_of_mem_tail hp
    let hp_plain := ringPlainHinge p hp
    let hp_ms := ringMsHinge p hp
    (hp_ms.omega = (((ringOf p).map fun a => ((g a : ℚ) ^ 2)).sum / (p.2 : ℚ) : ℚ)) ∧
    (hp_plain.phi = (1 / 2) * Real.log (hp_plain.omega / hp_plain.alpha)) ∧
    (hp_ms.phi = (1 / 2) * Real.log (hp_ms.omega / hp_ms.alpha)) ∧
    (Real.sin hp_plain.theta = 2 * hp_plain.omega - 1) ∧
    (Real.sin hp_ms.theta = 2 * hp_ms.omega - 1) ∧
    (holdsTheta (ringOf p) = false → hp_plain = hp_ms) ∧
    (holdsTheta (ringOf p) = true →
      p.2 = 30 ∧ hp_plain.omega = 8 / 15 ∧ hp_plain.N = 7 / 8 ∧
      hp_ms.omega = 19 / 30 ∧ hp_ms.N = 11 / 19) := by
  intro hp_full hp_plain hp_ms
  have hms_f := ms_formula_on_all_rings p hp_full
  have hemp_f := empty_ticks_of_ring p hp_full
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (msOmegaRing p : ℝ) = _
    unfold msOmegaRing
    rw [← hms_f]
  · unfold Hinge.phi; ring_nf
  · unfold Hinge.phi; ring_nf
  · rw [hp_plain.sin_theta, hp_plain.u_eq_two_omega_sub_one]
  · rw [hp_ms.sin_theta, hp_ms.u_eq_two_omega_sub_one]
  · intro hfalse
    have hp0 : (p.2 : ℚ) ≠ 0 := by
      have : 0 < (p.2 : ℚ) := by
        have hpos : (seeds23.tail.all fun q => decide (0 < q.2)) = true := by decide
        exact Nat.cast_pos.mpr (decide_eq_true_iff.mp (List.all_eq_true.mp hpos p hp))
      exact this.ne'
    have hq : plainOmegaRing p = msOmegaRing p := by
      unfold plainOmegaRing msOmegaRing
      dsimp only at hemp_f
      rw [hfalse] at hemp_f
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hemp_f
      rw [hemp_f]
      field_simp [hp0]
      ring
    ext
    · change 1 - (plainOmegaRing p : ℝ) = 1 - (msOmegaRing p : ℝ)
      rw [hq]
    · change (plainOmegaRing p : ℝ) = (msOmegaRing p : ℝ)
      rw [hq]
  · intro htrue
    have hchk : (seeds23.tail.all fun q =>
        if holdsTheta (ringOf q) then
          decide (q.2 = 30 ∧ 900 * (q.2 : ℤ) - 900 * (emptyCountFast (ringOf q) : ℤ) = 480 * (q.2 : ℤ) ∧
                  ms900 q.1 = 570)
        else true) = true := by decide +kernel
    have hq := List.all_eq_true.mp hchk p hp
    simp only [htrue, ↓reduceIte, decide_eq_true_eq] at hq
    have hp30 : p.2 = 30 := hq.1
    have hem : emptyCount (ringOf p) = emptyCountFast (ringOf p) := emptyCount_eq_local _
    have hpo : plainOmegaRing p = 8 / 15 := by
      unfold plainOmegaRing
      rw [hem, hp30]
      have hz : (900 : ℤ) * 30 - 900 * (emptyCountFast (ringOf p) : ℤ) = 480 * 30 := by
        simpa [hp30] using hq.2.1
      have he14 : emptyCountFast (ringOf p) = 14 := by omega
      rw [he14]; norm_num
    have hmo : msOmegaRing p = 19 / 30 := by
      unfold msOmegaRing
      rw [msQ_eq_div_900_local p.1, hq.2.2]; norm_num
    refine ⟨hp30, ?_, ?_, ?_, ?_⟩
    · change (plainOmegaRing p : ℝ) = 8 / 15; rw [hpo]; norm_num
    · change (1 - (plainOmegaRing p : ℝ)) / (plainOmegaRing p : ℝ) = 7 / 8; rw [hpo]; norm_num
    · change (msOmegaRing p : ℝ) = 19 / 30; rw [hmo]; norm_num
    · change (1 - (msOmegaRing p : ℝ)) / (msOmegaRing p : ℝ) = 11 / 19; rw [hmo]; norm_num

end Physics.Counts.TheHalfOfTheTickOnTheHinge

#print axioms Physics.Counts.TheHalfOfTheTickOnTheHinge.whole_frame_counts
#print axioms Physics.Counts.TheHalfOfTheTickOnTheHinge.wholeFramePlainHinge_coords
#print axioms Physics.Counts.TheHalfOfTheTickOnTheHinge.wholeFrameMeanSqHinge_equator
#print axioms Physics.Counts.TheHalfOfTheTickOnTheHinge.ring_zero_boundary
#print axioms Physics.Counts.TheHalfOfTheTickOnTheHinge.interior_rings_on_hinge