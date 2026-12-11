import Mathlib
import Physics.Particles.FourSeats
import Physics.Tick.TheSquareOfTheCopies

/-!
# The Square on the Stack (`TheSquareOnTheStack`)

**Records:** CRY-1529
**Shows:**
- §1 `C4_E9_ofPair`, `C4_E9_level`, `C4_E9_pow_4`: `C4_E9^4 = id` on every `(h, n)`.
- §2 `C4_E9_matter_steps`: on copies `1..4` (`Families.lab`), single turns shift `n` by `(1,-1,0,0)`, `(0,1,-1,0)`, `(0,0,1,-1)`, and `(-1,0,0,1)`.
- §3 `latch_E9_fixes_n`: E9 lifts of `s_1, s_2` keep `frameOf` unchanged.
**Does not show:**
- `FourSeats` E9 mirrors `node 6`, `node 7`, `closing`, `w6`, `level`, and `C4` from S1.
- Explicit 27-pattern histogram over all 240 roots (recorded in `sims/earlier stage/S9_TheSquareOnTheStack/results.json`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheSquareOnTheStack

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.Families (lab)
open Physics.Particles.ThreeAndFamilies (cp)
open Physics.Stack.Nine (ofPair wOf frameOf wOf_ofPair frameOf_ofPair)
open Physics.Tick.HopAndDay (mirrorR)
open Physics.Stack.LineOfSix (mir n7 n8 closing_frame node_mirrors_keep_frames)
open Physics.Particles.FourSeats
  (level level_ofPair level_kept node7_ofPair node8_ofPair seats_finitec seam_copies)
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Stack.TheStoreysWeylGroups (Vec8 mulVec8 mulVec8_eq pair8 pair_eq_pair8 E8Tab E8_eq_E8Tab)
open Physics.Tick.TheSquareOfTheCopies
  (C4 C4_2 C4inv C4_2_eq_sq C4inv_eq_cube C4_mulVec_eq_mir C4_pow_4 pairD_eq_pair theta_eq_FourSeats)

set_option maxHeartbeats 4000000

/-! ## §1 E9 lift of `C4`, level invariance, and exact order 4 -/

def C4_E9 (x : Fin 9 → ℤ) : Fin 9 → ℤ :=
  mirrorR (ofPair (-θ) 1) (mirrorR (ofPair n8 0) (mirrorR (ofPair n7 0) x))

def c4DeltaN (h : V) : ℤ := pair (mir n8 (mir n7 h)) Physics.E8.Storeys.θ

theorem C4_E9_ofPair (h : V) (n : ℤ) :
    C4_E9 (ofPair h n) = ofPair (C4 *ᵥ h) (n + c4DeltaN h) := by
  simp only [C4_E9]
  rw [node7_ofPair, node8_ofPair, closing_frame, C4_mulVec_eq_mir, c4DeltaN, pairD_eq_pair]

theorem C4_E9_level (h : V) (n : ℤ) : level (C4_E9 (ofPair h n)) = level (ofPair h n) := by
  simp only [C4_E9]
  rw [node7_ofPair, node8_ofPair]
  have h3 := (level_kept (mir n8 (mir n7 h)) n).2.2
  have h2 := (level_kept (mir n7 h) n).2.1
  have h1 := (level_kept h n).1
  rw [node7_ofPair] at h1
  rw [node8_ofPair] at h2
  rw [h3, h2, h1]

theorem C4_E9_pow_4 (h : V) (n : ℤ) : C4_E9^[4] (ofPair h n) = ofPair h n := by
  have hstep : ∀ k : ℕ, ∃ nk : ℤ, C4_E9^[k] (ofPair h n) = ofPair ((C4 ^ k) *ᵥ h) nk := by
    intro k
    induction k with
    | zero => exact ⟨n, by simp⟩
    | succ k ih =>
      obtain ⟨nk, hnk⟩ := ih
      rw [Function.iterate_succ_apply', hnk, C4_E9_ofPair, Matrix.mulVec_mulVec, ← pow_succ']
      exact ⟨nk + c4DeltaN ((C4 ^ k) *ᵥ h), rfl⟩
  obtain ⟨n4, hn4⟩ := hstep 4
  have hlev : level (C4_E9^[4] (ofPair h n)) = level (ofPair h n) := by
    have hinv : ∀ m : ℕ, level (C4_E9^[m] (ofPair h n)) = level (ofPair h n) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        obtain ⟨nm, hnm⟩ := hstep m
        rw [Function.iterate_succ_apply', hnm, C4_E9_level, ← hnm, ih]
    exact hinv 4
  rw [hn4, C4_pow_4, Matrix.one_mulVec, level_ofPair, level_ofPair] at hlev
  have hn_eq : n4 = n := by linarith
  rw [hn4, hn_eq, C4_pow_4, Matrix.one_mulVec]

/-! ## §2 Matter copy level steps and latch neutrality on the stack -/

def c4StepTuple (h : V) : ℤ × ℤ × ℤ × ℤ :=
  (c4DeltaN h, c4DeltaN (C4 *ᵥ h), c4DeltaN ((C4 ^ 2) *ᵥ h), c4DeltaN ((C4 ^ 3) *ᵥ h))

private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0

private lemma pair8_add_left (a b w : Vec8) : pair8 (a + b) w = pair8 a w + pair8 b w := by
  simp only [pair8, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma pair8_smul_left (c : ℤ) (a w : Vec8) : pair8 (c • a) w = c * pair8 a w := by
  simp only [pair8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma pair8_expand_left (u w : Vec8) :
    pair8 u w = ∑ j : Fin 8, u j * pair8 (e8 j) w := by
  have hu : u = ∑ j : Fin 8, u j • e8 j := by ext k; simp [e8, Finset.sum_apply]
  have hs : ∀ s : Finset (Fin 8), ∀ f : Fin 8 → Vec8,
      pair8 (∑ j ∈ s, f j) w = ∑ j ∈ s, pair8 (f j) w := by
    intro s f; classical
    induction s using Finset.induction with
    | empty => simp [pair8]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair8_add_left, ih]
  conv_lhs => rw [hu, hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pair8_smul_left]

private lemma pair_theta_basis (j : Fin 8) :
    pair8 (e8 j) Physics.E8.Storeys.θ = if j = 7 then 1 else 0 := by
  fin_cases j <;> decide

private lemma pair_n7_basis (j : Fin 8) :
    pair8 (e8 j) n7 = (if j = 5 then -1 else if j = 6 then 2 else if j = 7 then -1 else 0) := by
  fin_cases j <;> decide

private lemma pair_n8_basis (j : Fin 8) :
    pair8 (e8 j) n8 = (if j = 6 then -1 else if j = 7 then 2 else 0) := by
  fin_cases j <;> decide

private lemma pair_theta_val (u : V) : pair u Physics.E8.Storeys.θ = u 7 := by
  rw [pair_eq_pair8, pair8_expand_left]
  simp [pair_theta_basis]

private lemma pair_n7_val (u : V) : pairD u n7 = -u 5 + 2 * u 6 - u 7 := by
  rw [pairD_eq_pair, pair_eq_pair8, pair8_expand_left]
  simp only [pair_n7_basis, Fin.sum_univ_eight, Fin.isValue]
  norm_num; ring

private lemma pair_n8_val (u : V) : pairD u n8 = -u 6 + 2 * u 7 := by
  rw [pairD_eq_pair, pair_eq_pair8, pair8_expand_left]
  simp only [pair_n8_basis, Fin.sum_univ_eight, Fin.isValue]
  norm_num; ring

private lemma c4DeltaN_eq (h : V) : c4DeltaN h = h 5 - h 6 := by
  rw [c4DeltaN, pair_theta_val]
  have h8 : mir n8 (mir n7 h) 7 = mir n7 h 7 - pairD (mir n7 h) n8 * 1 := by
    simp [mir, n8]
  have h7_6 : mir n7 h 6 = h 6 - pairD h n7 * 1 := by
    simp [mir, n7]
  have h7_7 : mir n7 h 7 = h 7 := by
    simp [mir, n7]
  rw [h8, pair_n8_val, h7_6, h7_7, pair_n7_val]
  ring

theorem C4_E9_matter_steps :
    ∀ i : Fin 4, ∀ h ∈ cp (lab i),
      c4StepTuple h =
        match i with
        | 0 => (1, -1, 0, 0)
        | 1 => (0, 1, -1, 0)
        | 2 => (0, 0, 1, -1)
        | 3 => (-1, 0, 0, 1) := by
  have hc4 : ∀ h : V,
      c4StepTuple h =
        (h 5 - h 6, (mulVec8 C4 h) 5 - (mulVec8 C4 h) 6,
         (mulVec8 C4_2 h) 5 - (mulVec8 C4_2 h) 6, (mulVec8 C4inv h) 5 - (mulVec8 C4inv h) 6) := by
    intro h
    have hcube : C4 ^ 3 = C4inv := by
      rw [C4inv_eq_cube]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have hsq : C4 ^ 2 = C4_2 := by
      rw [C4_2_eq_sq]; simp only [pow_succ, pow_zero, one_mul]
    simp only [c4StepTuple, c4DeltaN_eq, mulVec8_eq, hsq, hcube]
  have hcheck :
      (cp (lab 0)).all (fun h => decide (c4StepTuple h = (1, -1, 0, 0))) = true ∧
      (cp (lab 1)).all (fun h => decide (c4StepTuple h = (0, 1, -1, 0))) = true ∧
      (cp (lab 2)).all (fun h => decide (c4StepTuple h = (0, 0, 1, -1))) = true ∧
      (cp (lab 3)).all (fun h => decide (c4StepTuple h = (-1, 0, 0, 1))) = true := by
    simp only [hc4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
  intro i h hh
  fin_cases i
  · exact of_decide_eq_true (List.all_eq_true.mp hcheck.1 h hh)
  · exact of_decide_eq_true (List.all_eq_true.mp hcheck.2.1 h hh)
  · exact of_decide_eq_true (List.all_eq_true.mp hcheck.2.2.1 h hh)
  · exact of_decide_eq_true (List.all_eq_true.mp hcheck.2.2.2 h hh)

theorem latch_E9_fixes_n (h : V) (n : ℤ) :
    frameOf (mirrorR (ofPair (node 0) 0) (ofPair h n)) = n ∧
    frameOf (mirrorR (ofPair (node 1) 0) (ofPair h n)) = n := by
  have h0 : node 0 = Pi.single (0 : Fin 8) (1 : ℤ) := by ext k; fin_cases k <;> decide
  have h1 : node 1 = Pi.single (1 : Fin 8) (1 : ℤ) := by ext k; fin_cases k <;> decide
  rw [h0, node_mirrors_keep_frames 0 h n, frameOf_ofPair,
      h1, node_mirrors_keep_frames 1 h n, frameOf_ofPair]
  exact ⟨rfl, rfl⟩

end Physics.Tick.TheSquareOnTheStack
