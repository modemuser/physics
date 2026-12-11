import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot

/-!
# Every Root Meets Half (`EveryRootMeetsHalf`)

**Records:** CRY-1645
**Shows:**
- Proves the main results (rlV8_len, hist_slice_0, hist_slice_1, hist_slice_2, hist_slice_3, hist_slice_4, hist_slice_5, hist_slice_6) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.EveryRootMeetsHalf

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot (Vec8 V8 toV8 dotV8)

private def rlV8 : List V8 := rl.map toV8
private def e8RlV8 : List V8 := rl.map (fun b => toV8 (E8 *ᵥ b))

private def histStep (u : V8) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (ev : V8) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let p := dotV8 u ev
  if p = 2 then (acc.1 + 1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2 + 1)
  else if p = -2 then (acc.1, acc.2.1 + 1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2 + 1)
  else if p = 1 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2 + 1)
  else if p = -1 then (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1 + 1, acc.2.2.2.2.1, acc.2.2.2.2.2 + 1)
  else if p = 0 then (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1 + 1, acc.2.2.2.2.2)
  else (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2 + 1)

private def rowHist (u : V8) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  e8RlV8.foldl (histStep u) (0, 0, 0, 0, 0, 0)

private def splitOkV8 (u : V8) : Bool :=
  decide (rowHist u = (1, 1, 56, 56, 126, 114))

private lemma rlV8_len : rlV8.length = 240 := by decide +kernel

private lemma hist_slice_0 : ((rlV8.drop 0).take 30).all splitOkV8 = true := by decide +kernel
private lemma hist_slice_1 : ((rlV8.drop 30).take 30).all splitOkV8 = true := by decide +kernel
private lemma hist_slice_2 : ((rlV8.drop 60).take 30).all splitOkV8 = true := by decide +kernel
private lemma hist_slice_3 : ((rlV8.drop 90).take 30).all splitOkV8 = true := by decide +kernel
private lemma hist_slice_4 : ((rlV8.drop 120).take 30).all splitOkV8 = true := by decide +kernel
private lemma hist_slice_5 : ((rlV8.drop 150).take 30).all splitOkV8 = true := by decide +kernel
private lemma hist_slice_6 : ((rlV8.drop 180).take 30).all splitOkV8 = true := by decide +kernel
private lemma hist_slice_7 : ((rlV8.drop 210).take 30).all splitOkV8 = true := by decide +kernel

private lemma all_240_split_fast :
    rlV8.all splitOkV8 = true := by
  rw [List.all_eq_true]
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  rw [rlV8_len] at hi
  have hslice : ((rlV8.drop (30 * (i / 30))).take 30).all splitOkV8 = true := by
    have hsplit : i / 30 = 0 ∨ i / 30 = 1 ∨ i / 30 = 2 ∨ i / 30 = 3 ∨
        i / 30 = 4 ∨ i / 30 = 5 ∨ i / 30 = 6 ∨ i / 30 = 7 := by omega
    rcases hsplit with h | h | h | h | h | h | h | h <;> rw [h]
    · exact hist_slice_0
    · exact hist_slice_1
    · exact hist_slice_2
    · exact hist_slice_3
    · exact hist_slice_4
    · exact hist_slice_5
    · exact hist_slice_6
    · exact hist_slice_7
  have hm : rlV8[i] ∈ (rlV8.drop (30 * (i / 30))).take 30 := by
    have h1 : i = 30 * (i / 30) + i % 30 := by omega
    have h2 : i % 30 < ((rlV8.drop (30 * (i / 30))).take 30).length := by
      simp [List.length_take, List.length_drop, rlV8_len]; omega
    have hm0 := List.getElem_mem h2
    simp only [List.getElem_take, List.getElem_drop, ← h1] at hm0
    exact hm0
  exact List.all_eq_true.mp hslice _ hm

private lemma dotV8_toV8_pair (a b : Vec8) :
    dotV8 (toV8 a) (toV8 (E8 *ᵥ b)) = pair a b := by
  simp only [dotV8, toV8, pair, dotProduct, Fin.sum_univ_eight]

private lemma foldl_histStep (u : V8) (l : List V8) (init : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    l.foldl (histStep u) init =
      (init.1 + (l.map (dotV8 u)).count 2,
       init.2.1 + (l.map (dotV8 u)).count (-2),
       init.2.2.1 + (l.map (dotV8 u)).count 1,
       init.2.2.2.1 + (l.map (dotV8 u)).count (-1),
       init.2.2.2.2.1 + (l.map (dotV8 u)).count 0,
       init.2.2.2.2.2 + (l.filter (fun ev => decide (dotV8 u ev ≠ 0))).length) := by
  induction l generalizing init with
  | nil => simp
  | cons ev tl ih =>
    rcases init with ⟨a, b, c, d, e, f⟩
    rw [List.foldl_cons, ih]
    simp only [histStep, List.map_cons, List.count_cons, List.filter_cons]
    by_cases h2 : dotV8 u ev = 2
    · simp only [h2, ↓reduceIte, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; try omega)
    · by_cases hm2 : dotV8 u ev = -2
      · simp only [hm2, ↓reduceIte, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; try omega)
      · by_cases h1 : dotV8 u ev = 1
        · simp only [h1, ↓reduceIte, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; try omega)
        · by_cases hm1 : dotV8 u ev = -1
          · simp only [hm1, ↓reduceIte, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; try omega)
          · by_cases h0 : dotV8 u ev = 0
            · simp only [h0, ↓reduceIte, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq]
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; try omega)
            · simp only [h2, hm2, h1, hm1, h0, ↓reduceIte, beq_iff_eq, decide_eq_true_eq,
                ne_eq, not_false_eq_true, Prod.mk.injEq]
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; try omega)

private lemma rowHist_spec (a : Vec8) :
    rowHist (toV8 a) =
      ((rl.map (fun b => pair a b)).count 2,
       (rl.map (fun b => pair a b)).count (-2),
       (rl.map (fun b => pair a b)).count 1,
       (rl.map (fun b => pair a b)).count (-1),
       (rl.map (fun b => pair a b)).count 0,
       (rl.filter (fun b => decide (pair a b ≠ 0))).length) := by
  unfold rowHist
  rw [foldl_histStep (toV8 a) e8RlV8 (0, 0, 0, 0, 0, 0)]
  have hm : e8RlV8.map (dotV8 (toV8 a)) = rl.map (fun b => pair a b) := by
    unfold e8RlV8; rw [List.map_map]; congr 1; ext b; exact dotV8_toV8_pair a b
  have hf : (e8RlV8.filter (fun ev => decide (dotV8 (toV8 a) ev ≠ 0))).length =
      (rl.filter (fun b => decide (pair a b ≠ 0))).length := by
    unfold e8RlV8; rw [List.filter_map, List.length_map]; congr 2; ext b
    simp only [Function.comp_apply, dotV8_toV8_pair]
  simp only [Nat.zero_add, hm, hf]

/-- **Main theorem (`D2`, `CRY-1562`, `CRY-1573`, `CRY-1565`):**
    For every E8 root `a ∈ rl`:
    * `pair a ·` hits `2` once, `-2` once, `1` `56` times, `-1` `56` times, and `0` `126` times;
    * hence `pair a b ≠ 0` holds for `114` of the `240` roots (mean meeting share `114 / 240 = 19 / 40`). -/
theorem every_root_meets_half :
    ∀ a ∈ rl,
      (rl.map (fun b => pair a b)).count 2 = 1 ∧
      (rl.map (fun b => pair a b)).count (-2) = 1 ∧
      (rl.map (fun b => pair a b)).count 1 = 56 ∧
      (rl.map (fun b => pair a b)).count (-1) = 56 ∧
      (rl.map (fun b => pair a b)).count 0 = 126 ∧
      (rl.filter (fun b => decide (pair a b ≠ 0))).length = 114 ∧
      ((rl.filter (fun b => decide (pair a b ≠ 0))).length : ℚ) / (rl.length : ℚ) = 19 / 40 := by
  intro a ha
  have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp all_240_split_fast (toV8 a) (List.mem_map.mpr ⟨a, ha, rfl⟩))
  rw [rowHist_spec a] at h1
  injection h1 with hc2 h1'
  injection h1' with hcm2 h1''
  injection h1'' with hc1 h1'''
  injection h1''' with hcm1 h1''''
  injection h1'''' with hc0 hnz
  refine ⟨hc2, hcm2, hc1, hcm1, hc0, hnz, ?_⟩
  have hlen : rl.length = 240 := by decide +kernel
  rw [hnz, hlen]
  norm_num

end Physics.Tick.EveryRootMeetsHalf
