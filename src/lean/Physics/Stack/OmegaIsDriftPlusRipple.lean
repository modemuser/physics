import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ThreeRings
import Physics.Stack.ParsevalRootByRoot
import Physics.Stack.OwnTimeIsTheEmptyTicks

/-!
# Omega Is Drift Plus Ripple (`OmegaIsDriftPlusRipple`)

**Records:** CRY-1652
**Shows:**
- Proves the main results (class_table_fast, two_roots_sum_sq_fast, list_countP_eq_sum_ite, carryCount_eq_sum_ite, omega_is_drift_plus_ripple) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.OmegaIsDriftPlusRipple

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.CountsOfARoot
open Physics.Tick.ThreeRings
open Physics.Stack.ParsevalRootByRoot
open Physics.Stack.OwnTimeIsTheEmptyTicks

def driftSq (r : Vec8) : ℚ := (daySum r : ℚ) ^ 2 / 900

def ripple (r : Vec8) : ℚ :=
  ringNormSq P2 r / 2 + ringNormSq P3 r / 3 + ringNormSq P5 r / 5

def omegaQ (r : Vec8) : ℚ := (carryCount r : ℚ) / 30

private def rippleInt900V8 (u : V8) : ℤ :=
  let r := ofV8 u
  15 * (r ⬝ᵥ ((E8 * P2_30) *ᵥ r)) +
  10 * (r ⬝ᵥ ((E8 * P3_30) *ᵥ r)) +
  6 * (r ⬝ᵥ ((E8 * P5_30) *ᵥ r))

private lemma class_table_fast :
    rl.all (fun r =>
      let u := toV8 r
      let E := emptyV8 u
      let Q := carryV8 u
      let f := dotV8 u bDualV8
      let f2 := f * f
      let rip := rippleInt900V8 u
      decide (0 < rip) &&
      ((decide (E = 0 ∧ Q = 30 ∧ f2 = 0 ∧ rip = 900)) ||
       (decide (E = 10 ∧ Q = 20 ∧ f2 = 0 ∧ rip = 600)) ||
       (decide (E = 14 ∧ Q = 16 ∧ f2 = 1 ∧ rip = 569)) ||
       (decide (E = 15 ∧ Q = 15 ∧ f2 = 9 ∧ rip = 441)) ||
       (decide (E = 15 ∧ Q = 15 ∧ f2 = 25 ∧ rip = 425)) ||
       (decide (E = 16 ∧ Q = 14 ∧ f2 = 4 ∧ rip = 416)) ||
       (decide (E = 18 ∧ Q = 12 ∧ f2 = 0 ∧ rip = 360)) ||
       (decide (E = 18 ∧ Q = 12 ∧ f2 = 16 ∧ rip = 344)) ||
       (decide (E = 24 ∧ Q = 6 ∧ f2 = 36 ∧ rip = 144)))) = true := by
  decide +kernel

private def hasSizeTwoV8 (u : V8) : Bool :=
  (List.finRange 30).any fun t => decide (Int.natAbs (dotV8 u (thetaDualV8 t)) = 2)

private lemma two_roots_sum_sq_fast :
    (rl.filter (fun r => hasSizeTwoV8 (toV8 r))).all (fun r =>
      let u := toV8 r
      decide ((∑ t : Fin 30, dotV8 u (thetaDualV8 t) ^ 2 : ℤ) = (carryV8 u : ℤ) + 3)) = true := by
  decide +kernel

private lemma list_countP_eq_sum_ite {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (l.map fun a => if p a then (1 : ℕ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp <;> omega

private lemma carryCount_eq_sum_ite (r : Vec8) :
    (carryCount r : ℚ) = ∑ t : Fin 30, (if bit r t ≠ 0 then (1 : ℚ) else 0) := by
  unfold carryCount bitsOf
  rw [List.countP_map, list_countP_eq_sum_ite]
  simp only [Function.comp_apply, decide_eq_true_eq]
  have heq : (∑ t : Fin 30, if bit r t ≠ 0 then (1 : ℚ) else 0) =
      (((List.finRange 30).map fun a => if bit r a ≠ 0 then (1 : ℕ) else 0).sum : ℕ) := by
    rw [Fin.sum_univ_def, Nat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> simp
  exact heq.symm

/-- **Main theorem (`CRY-1556`, `CRY-1557`, `CRY-1568`, `W8`):**
    1. `(∑ t, (bit r t : ℚ)²) / 30 = driftSq r + ripple r` for every `r : Vec8`.
    2. `0 < ripple r` for every root `r ∈ rl`.
    3. For all `180` small-bit roots (`isSmallBit r`), `ω = driftSq + ripple`.
    4. For all `60` size-two roots (`!isSmallBit r`), `driftSq + ripple - ω = 1/10`.
    5. Exact `(driftSq, ripple, ω)` table by count class `(E, Q)` across all `240` roots. -/
theorem omega_is_drift_plus_ripple :
    (∀ r : Vec8, (∑ t : Fin 30, (bit r t : ℚ) ^ 2) / 30 = driftSq r + ripple r) ∧
    (∀ r ∈ rl, 0 < ripple r) ∧
    (∀ r ∈ rl, isSmallBit r → omegaQ r = driftSq r + ripple r) ∧
    (∀ r ∈ rl, !isSmallBit r → driftSq r + ripple r - omegaQ r = 1 / 10) ∧
    (∀ r ∈ rl,
      (emptyCount r = 0 ∧ carryCount r = 30 → driftSq r = 0 ∧ ripple r = 1 ∧ omegaQ r = 1) ∧
      (emptyCount r = 10 ∧ carryCount r = 20 → driftSq r = 0 ∧ ripple r = 2 / 3 ∧ omegaQ r = 2 / 3) ∧
      (emptyCount r = 14 ∧ carryCount r = 16 →
        driftSq r = 1 / 900 ∧ ripple r = 569 / 900 ∧ omegaQ r = 8 / 15) ∧
      (emptyCount r = 15 ∧ carryCount r = 15 →
        ((driftSq r = 1 / 100 ∧ ripple r = 49 / 100) ∨
         (driftSq r = 1 / 36 ∧ ripple r = 17 / 36)) ∧ omegaQ r = 1 / 2) ∧
      (emptyCount r = 16 ∧ carryCount r = 14 →
        driftSq r = 1 / 225 ∧ ripple r = 104 / 225 ∧ omegaQ r = 7 / 15) ∧
      (emptyCount r = 18 ∧ carryCount r = 12 →
        ((driftSq r = 0 ∧ ripple r = 2 / 5) ∨
         (driftSq r = 4 / 225 ∧ ripple r = 86 / 225)) ∧ omegaQ r = 2 / 5) ∧
      (emptyCount r = 24 ∧ carryCount r = 6 →
        driftSq r = 1 / 25 ∧ ripple r = 4 / 25 ∧ omegaQ r = 1 / 5)) := by
  have hmean : ∀ r : Vec8, (∑ t : Fin 30, (bit r t : ℚ) ^ 2) / 30 = driftSq r + ripple r := by
    intro r
    have hp := parseval_root_by_root.1 r
    unfold driftSq ripple
    linarith
  have hrip_eq : ∀ r : Vec8, ripple r = (rippleInt900V8 (toV8 r) : ℚ) / 900 := by
    intro r
    have h2 := ringNormSq_eq_int P2_30 ring_proj_self_int.1 r
    have h3 := ringNormSq_eq_int P3_30 ring_proj_self_int.2.1 r
    have h5 := ringNormSq_eq_int P5_30 ring_proj_self_int.2.2 r
    change 30 * ringNormSq P2 r = _ at h2
    change 30 * ringNormSq P3 r = _ at h3
    change 30 * ringNormSq P5 r = _ at h5
    have hof : ofV8 (toV8 r) = r := by funext i; fin_cases i <;> rfl
    unfold ripple rippleInt900V8
    simp only [hof, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linarith
  have hf_eq : ∀ r : Vec8, daySum r = dotV8 (toV8 r) bDualV8 := fun r =>
    (bDualV8_eq r).symm
  refine ⟨hmean, fun r hr => ?_, fun r _ hsm => ?_, fun r hr hn => ?_, fun r hr => ?_⟩
  · have hrow := List.all_eq_true.mp class_table_fast r hr
    have hpos_int : 0 < rippleInt900V8 (toV8 r) :=
      decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrow).1
    rw [hrip_eq]
    have : (0 : ℚ) < (rippleInt900V8 (toV8 r) : ℚ) := by exact_mod_cast hpos_int
    linarith
  · rw [← hmean r]
    unfold omegaQ
    rw [carryCount_eq_sum_ite]
    have hsq : ∑ t : Fin 30, (bit r t : ℚ) ^ 2 = ∑ t : Fin 30, (if bit r t ≠ 0 then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hle : Int.natAbs (bit r t) ≤ 1 := by
        have ha := List.all_eq_true.mp hsm t (List.mem_finRange t)
        exact decide_eq_true_eq.mp ha
      have hc : bit r t = -1 ∨ bit r t = 0 ∨ bit r t = 1 := by omega
      rcases hc with h | h | h <;> (rw [h]; norm_num)
    rw [hsq]
  · rw [← hmean r]
    unfold omegaQ
    have hst : hasSizeTwoV8 (toV8 r) = true := by
      obtain ⟨t₀, ht0_sq, _, _⟩ := own_time_is_empty_ticks.2.2.2 r hr hn
      have ht0_r : (bit r t₀ : ℝ) ^ 2 = 4 := by linarith
      have ht0_z : bit r t₀ ^ 2 = 4 := by exact_mod_cast ht0_r
      have habs : Int.natAbs (dotV8 (toV8 r) (thetaDualV8 t₀)) = 2 := by
        rw [← bit_eq_dotV8]
        have hc : (bit r t₀ - 2) * (bit r t₀ + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hc with h | h <;> omega
      exact List.any_eq_true.mpr ⟨t₀, List.mem_finRange t₀, decide_eq_true_eq.mpr habs⟩
    have hm := List.all_eq_true.mp two_roots_sum_sq_fast r (List.mem_filter.mpr ⟨hr, hst⟩)
    simp only [decide_eq_true_eq, ← bit_eq_dotV8, ← carryCount_eq] at hm
    have hq : ∑ t : Fin 30, (bit r t : ℚ) ^ 2 = (carryCount r : ℚ) + 3 := by
      exact_mod_cast hm
    rw [hq]
    ring
  · have hrow := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp class_table_fast r hr)).2
    have hE := emptyCount_eq r
    have hQ := carryCount_eq r
    have hf := hf_eq r
    have hdr : driftSq r = (dotV8 (toV8 r) bDualV8 : ℚ) ^ 2 / 900 := by
      unfold driftSq; rw [hf]
    rw [hrip_eq, hdr]
    unfold omegaQ
    rw [← hE, ← hQ] at hrow
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    all_goals
      obtain ⟨hEeq, hQeq, hf2, hrip⟩ := h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro ⟨hE0, hQ0⟩
        first
        | (exfalso; omega)
        | (rw [hrip, hQeq]
           have hfq : (dotV8 (toV8 r) bDualV8 : ℚ) ^ 2 =
               ((dotV8 (toV8 r) bDualV8 * dotV8 (toV8 r) bDualV8 : ℤ) : ℚ) := by
             push_cast; ring
           rw [hfq, hf2]
           norm_num)

end Physics.Stack.OmegaIsDriftPlusRipple
