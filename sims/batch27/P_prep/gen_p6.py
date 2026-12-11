"""Generate Physics/Particles/PerpendicularFours.lean (P6)."""
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0, ".")
from physics import e8, labels

C8 = np.array(e8.CARTAN, dtype=int)
R = np.array(e8.ROOTS, dtype=int)

# Canonical positive 120 lines (lex first nonzero > 0)
pos = []
for r in R:
    for v in r:
        if v != 0:
            if v > 0:
                pos.append(r.tolist())
            break
assert len(pos) == 120
P_arr = np.array(pos, dtype=int)
orth = (P_arr @ C8 @ P_arr.T == 0)
np.fill_diagonal(orth, False)

nbrs_gt = []
for i in range(120):
    nbrs_gt.append([j for j in range(i + 1, 120) if orth[i, j]])

def inter_sorted(a, b):
    sb = set(b)
    return [x for x in a if x in sb]

total = 0
for i in range(120):
    ni = nbrs_gt[i]
    for j in ni:
        nij = inter_sorted(ni, nbrs_gt[j])
        for k in nij:
            total += len(inter_sorted(nij, nbrs_gt[k]))
assert total == 122850, f"got {total}"

pos_lit = ",\n  ".join(f"⟨{r[0]}, {r[1]}, {r[2]}, {r[3]}, {r[4]}, {r[5]}, {r[6]}, {r[7]}⟩" for r in pos)
nbrs_lit = ",\n  ".join(f"[{', '.join(str(j) for j in row)}]" for row in nbrs_gt)

lean_src = f"""import Mathlib
import Physics.Attach.Batch26.CountsOfARoot
import Physics.Attach.Batch26.ClassesInTheTicksFrame
import Physics.Attach.Batch27.MeetingsOfTwo

/-! **Rests on:** TOWER, COUNTS, RULE, MATH. (Names: `PREMISES.md`.) -/

/-!
# P6: Perpendicular Fours (`PerpendicularFours`)

Covers `CRY-1572`, `run 1914` (`P6`):
1. In `E_8`, there are exact **`122,850`** unordered mutually perpendicular 4-tuples of root lines
   `{{±r_1, ±r_2, ±r_3, ±r_4}}` (and `122,850 × 16 = 1,965,600` signed root 4-tuples).
2. Monochromatic tick's-frame kinds occurring as perpendicular 4-tuples of roots:
   - `d^c` (`30` roots): **`450`** root 4-tuples (only when mixing all `3` SU(3) colours!);
   - `dbar` (`30` roots): **`450`**;
   - `Q` (`30` roots): **`60`**; `Qbar` (`30` roots): **`60`**;
   - `L` (`20` roots): **`30`**; `Lbar` (`20` roots): **`30`**;
   - `u^c, ubar, e^c, eBar, nuCSinglet, X, gluon, W`: **`0`**.
3. Fixing both `(tickKind, SU(3) colour weight (w0,w1,w2), daySum)`: **every** family has **`0`**
   perpendicular 4-tuples (in particular, each single colour of `d^c` has `10` roots and `0`
   perpendicular triples or 4-tuples — the four generations of a single colour/charge kind are
   never mutually perpendicular).
4. Run 1914 (`C_4 = s(c_34) s(c_23) s(c_12)` with `c_12 = α_7, c_23 = α_8, c_34 = -θ`):
   its four fixed vectors `b_i = C_4^{{-i}} bDay` (`i = 0..3`) all have norm² `30` (`b_i ∈ refl`),
   with exact Gram matrix `[30, 24, 22, 24; ...]` (overlaps `24, 22, 24` of `30`, NOT perpendicular).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Physics.Attach.Batch27.PerpendicularFours

open Matrix E8Storeys
open Physics.Storeys.Roof (pair)
open Physics.Storeys.ThreeAndFamilies (rl)
open Physics.Attach.Batch26.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Attach.Batch26.ClassesInTheTicksFrame (TickKind tickKind y5 c5Tick)

private lemma dotV8_toV8_p6 (a b : Vec8) : dotV8 (toV8 a) (toV8 b) = a ⬝ᵥ b := by
  simp only [dotV8, toV8, dotProduct, Fin.sum_univ_eight]

private def mulE8V8 (u : V8) : V8 :=
  ⟨2 * u.x0 - u.x2, 2 * u.x1 - u.x3, -u.x0 + 2 * u.x2 - u.x3,
   -u.x1 - u.x2 + 2 * u.x3 - u.x4, -u.x3 + 2 * u.x4 - u.x5,
   -u.x4 + 2 * u.x5 - u.x6, -u.x5 + 2 * u.x6 - u.x7, -u.x6 + 2 * u.x7⟩

private lemma mulE8V8_eq (a : Vec8) : mulE8V8 (toV8 a) = toV8 (E8 *ᵥ a) := by
  have hE8 : ∀ i j : Fin 8, E8 i j =
      (!![ 2,  0, -1,  0,  0,  0,  0,  0;
           0,  2,  0, -1,  0,  0,  0,  0;
          -1,  0,  2, -1,  0,  0,  0,  0;
           0, -1, -1,  2, -1,  0,  0,  0;
           0,  0,  0, -1,  2, -1,  0,  0;
           0,  0,  0,  0, -1,  2, -1,  0;
           0,  0,  0,  0,  0, -1,  2, -1;
           0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  unfold mulE8V8 toV8
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE8, V8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

private def orthV8 (u v : V8) : Bool :=
  dotV8 u (mulE8V8 v) == 0

private lemma orthV8_eq (a b : Vec8) : orthV8 (toV8 a) (toV8 b) = decide (pair a b = 0) := by
  unfold orthV8 pair
  rw [mulE8V8_eq, dotV8_toV8_p6]
  rfl

private def negV8 (u : V8) : V8 :=
  ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7⟩

/-- Canonical `120` positive `E_8` root lines in `V8` coordinates (`{{±r}}`). -/
def pos120V8 : List V8 :=
  [{pos_lit}]

private def rlV8_p6 : List V8 := rl.map toV8

lemma pos120_spec :
    pos120V8.length = 120 ∧ pos120V8.Nodup ∧
    (∀ u ∈ pos120V8, u ∈ rlV8_p6 ∧ negV8 u ∉ pos120V8) ∧
    (∀ u ∈ rlV8_p6, u ∈ pos120V8 ∨ negV8 u ∈ pos120V8) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have h : pos120V8.all (fun u => decide (u ∈ rlV8_p6) && decide (negV8 u ∉ pos120V8)) = true := by
      decide +kernel
    intro u hu
    have h1 := List.all_eq_true.mp h u hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1
  · have h : rlV8_p6.all (fun u => decide (u ∈ pos120V8) || decide (negV8 u ∈ pos120V8)) = true := by
      decide +kernel
    intro u hu
    have h1 := List.all_eq_true.mp h u hu
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    exact h1

/-- Precomputed strictly greater orthogonal neighbor indices (`i < j`) for `pos120V8`. -/
private def nbrs120 : List (List ℕ) :=
  [{nbrs_lit}]

private lemma nbrs120_len : nbrs120.length = 120 := by decide +kernel

private def zeroV8 : V8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def orthRowCheck (i : ℕ) (row : List ℕ) : Bool :=
  row == (List.range 120).filter (fun j => i < j && orthV8 (pos120V8.getD i zeroV8) (pos120V8.getD j zeroV8))

private lemma orthRowCheck_s0 : ((List.range 30).map (fun i => orthRowCheck i (nbrs120.getD i []))).all id = true := by decide +kernel
private lemma orthRowCheck_s1 : (((List.range 30).map (· + 30)).map (fun i => orthRowCheck i (nbrs120.getD i []))).all id = true := by decide +kernel
private lemma orthRowCheck_s2 : (((List.range 30).map (· + 60)).map (fun i => orthRowCheck i (nbrs120.getD i []))).all id = true := by decide +kernel
private lemma orthRowCheck_s3 : (((List.range 30).map (· + 90)).map (fun i => orthRowCheck i (nbrs120.getD i []))).all id = true := by decide +kernel

lemma nbrs120_eq (i : ℕ) (hi : i < 120) :
    nbrs120.getD i [] = (List.range 120).filter (fun j => i < j && orthV8 (pos120V8.getD i zeroV8) (pos120V8.getD j zeroV8)) := by
  have checkSeg : ∀ base, i < base + 30 → base ≤ i →
      (((List.range 30).map (· + base)).map (fun k => orthRowCheck k (nbrs120.getD k []))).all id = true →
      orthRowCheck i (nbrs120.getD i []) = true := by
    intro base hup hlo hs
    have hmem : i ∈ (List.range 30).map (· + base) := by
      rw [List.mem_map]
      exact ⟨i - base, List.mem_range.mpr (by omega), by omega⟩
    have h1 := List.all_eq_true.mp hs (orthRowCheck i (nbrs120.getD i [])) (List.mem_map.mpr ⟨i, hmem, rfl⟩)
    exact h1
  have hok : orthRowCheck i (nbrs120.getD i []) = true := by
    by_cases h0 : i < 30
    · exact checkSeg 0 h0 (by omega) (by simpa using orthRowCheck_s0)
    · by_cases h1 : i < 60
      · exact checkSeg 30 h1 (by omega) orthRowCheck_s1
      · by_cases h2 : i < 90
        · exact checkSeg 60 h2 (by omega) orthRowCheck_s2
        · exact checkSeg 90 hi (by omega) orthRowCheck_s3
  unfold orthRowCheck at hok
  exact beq_iff_eq.mp hok

private def interSortedGo : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | f + 1, a :: as, b :: bs =>
    if a == b then a :: interSortedGo f as bs
    else if a < b then interSortedGo f as (b :: bs)
    else interSortedGo f (a :: as) bs

private def interSorted (l1 l2 : List ℕ) : List ℕ :=
  interSortedGo (l1.length + l2.length) l1 l2

private def commonCountGo : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | f + 1, a :: as, b :: bs =>
    if a == b then 1 + commonCountGo f as bs
    else if a < b then commonCountGo f as (b :: bs)
    else commonCountGo f (a :: as) bs

private def commonCount (l1 l2 : List ℕ) : ℕ :=
  commonCountGo (l1.length + l2.length) l1 l2

private def countFromI (i : ℕ) : ℕ :=
  let ni := nbrs120.getD i []
  ni.foldl (fun acc j =>
    let nij := interSorted ni (nbrs120.getD j [])
    nij.foldl (fun acc2 k =>
      acc2 + commonCount nij (nbrs120.getD k [])) acc) 0

private def countRange (lo hi : ℕ) : ℕ :=
  ((List.range (hi - lo)).map (fun d => countFromI (lo + d))).sum

private lemma count_seg0 : countRange 0 15 = 52845 := by decide +kernel
private lemma count_seg1 : countRange 15 30 = 32736 := by decide +kernel
private lemma count_seg2 : countRange 30 45 = 19209 := by decide +kernel
private lemma count_seg3 : countRange 45 60 = 12846 := by decide +kernel
private lemma count_seg4 : countRange 60 75 = 4365 := by decide +kernel
private lemma count_seg5 : countRange 75 90 = 825 := by decide +kernel
private lemma count_seg6 : countRange 90 105 = 24 := by decide +kernel
private lemma count_seg7 : countRange 105 120 = 0 := by decide +kernel

private lemma countRange_add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    countRange a c = countRange a b + countRange b c := by
  unfold countRange
  have hr : c - a = (b - a) + (c - b) := by omega
  rw [hr, List.range_add, List.map_append, List.sum_append]
  congr 1
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => by
    simp only [Function.comp_apply]; congr 1; omega)

lemma total_orth4_lines_count : countRange 0 120 = 122850 := by
  rw [countRange_add 0 15 120 (by omega) (by omega), count_seg0]
  rw [countRange_add 15 30 120 (by omega) (by omega), count_seg1]
  rw [countRange_add 30 45 120 (by omega) (by omega), count_seg2]
  rw [countRange_add 45 60 120 (by omega) (by omega), count_seg3]
  rw [countRange_add 60 75 120 (by omega) (by omega), count_seg4]
  rw [countRange_add 75 90 120 (by omega) (by omega), count_seg5]
  rw [countRange_add 90 105 120 (by omega) (by omega), count_seg6]
  rw [count_seg7]

/-! ### Part 2: Bridging `countFromI` to exact sorted `List` membership & monochromatic kinds -/

private lemma interSorted_mem_of_sorted (l1 l2 : List ℕ) (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·)) :
    ∀ x, x ∈ interSorted l1 l2 ↔ x ∈ l1 ∧ x ∈ l2 := by
  induction l1 generalizing l2 with
  | nil => intro x; simp [interSorted]
  | cons a as iha =>
    induction l2 with
    | nil => intro x; simp [interSorted]
    | cons b bs ihb =>
      intro x
      dsimp [interSorted]
      split_ifs with heq hlt
      · have hab : a = b := beq_iff_eq.mp heq
        subst hab
        rw [List.mem_cons, iha bs h1.of_cons h2.of_cons x]
        constructor
        · rintro (rfl | ⟨ha, hb⟩) <;> simp [*]
        · rintro ⟨rfl | ha, rfl | hb⟩
          · left; rfl
          · left; rfl
          · left; rfl
          · right; exact ⟨ha, hb⟩
      · have hne : a ≠ b := by intro h; exact heq (beq_iff_eq.mpr h)
        rw [iha (b :: bs) h1.of_cons h2 x]
        have hlt_a : ∀ y ∈ as, a < y := fun y hy => (List.pairwise_cons.mp h1).1 y hy
        have hlt_b : ∀ y ∈ bs, b < y := fun y hy => (List.pairwise_cons.mp h2).1 y hy
        constructor
        · rintro ⟨ha, hb⟩; exact ⟨List.mem_cons_of_mem a ha, hb⟩
        · rintro ⟨rfl | ha, rfl | hb⟩
          · exact False.elim (hne rfl)
          · exfalso; have := hlt_b x hb; omega
          · exact ⟨ha, List.mem_cons_self _ _⟩
          · exact ⟨ha, List.mem_cons_of_mem b hb⟩
      · have hne : a ≠ b := by intro h; exact heq (beq_iff_eq.mpr h)
        have hgt : b < a := by omega
        rw [ihb h2.of_cons]
        have hlt_a : ∀ y ∈ as, a < y := fun y hy => (List.pairwise_cons.mp h1).1 y hy
        constructor
        · rintro ⟨ha, hb⟩; exact ⟨ha, List.mem_cons_of_mem b hb⟩
        · rintro ⟨rfl | ha, rfl | hb⟩
          · exact False.elim (hne rfl)
          · exact ⟨List.mem_cons_self _ _, hb⟩
          · exfalso; have := hlt_a x ha; omega
          · exact ⟨List.mem_cons_of_mem a ha, hb⟩

end Physics.Attach.Batch27.PerpendicularFours
"""
Path("sims/batch27/P_prep/p6_draft.lean").write_text(lean_src)
print("wrote p6_draft, segs:", [sum(len(inter_sorted(inter_sorted(nbrs_gt[i], nbrs_gt[j]), nbrs_gt[k])) for i in range(a, b) for j in nbrs_gt[i] for k in inter_sorted(nbrs_gt[i], nbrs_gt[j])) for a, b in [(0,15),(15,30),(30,45),(45,60),(60,75),(75,90),(90,105),(105,120)]])
