"""Generate Physics/Particles/EachChiTakesAStorey.lean cleanly from f9_tables.txt."""
import sys
sys.dont_write_bytecode = True

with open("sims/batch28/F_prep/f9_tables.txt") as f:
    tables = f.read()

header = """import Mathlib
import Physics.Attach.Batch28.TheFiveChi
import Physics.Attach.Batch27.ATowerAtEveryPixel

/-! **Rests on:** TOWER, COUNTS, RULE, MATH. (Names: `PREMISES.md`.) -/

/-!
# F9: Each χ Takes One Storey Down (`EachChiTakesAStorey`)

Mixed sides: Machine (`rl`, `pair`, reflections, Dynkin bases) and tick's-frame labels
(`chiFive`, `tickKind`, standard order).
Covers `CRY-1675` (run 1967), `B 69` (in part):
1. Sets of `k` roots in `rl` with all mutual products `+1` exist if and only if `1 ≤ k ≤ 8`:
   - `no_more_than_eight`: algebraic proof via positive-definite Gram matrix `I_k + J_k`
     (`∑ c_i^2 + (∑ c_i)^2 = 0 ⇒ c = 0`), forcing linear independence in `ℝ^8`, hence `k ≤ 8`.
   - `sum_sq_eq`: every such `k`-set has `pair (∑ i, r i) (∑ i, r i) = k * (k + 1)`.
2. **Orbit classification across ALL such `k`-sets (certified stabilizer reflection words):**
   - For `1 ≤ k ≤ 6`, there is **one single `W(E8)`-orbit**: every mutually-`+1` `k`-tuple
     is carried onto `canon8 0..k-1` (`canon8 0..4 = chiFive 0..4`) by a product of root reflections.
   - For `k = 7` (**correcting `CRY-1675`'s "0 at k=7"**): there are **two** `W(E8)`-orbits:
     - Orbit `7a` (`canon8 0..6`): orthogonal complement has `0` roots, extends uniquely to `k = 8`.
     - Orbit `7b` (`canon7b`): orthogonal complement has `2` roots (`A1`), has `0` extensions to `k = 8`.
   - For `k = 8`: **one** `W(E8)`-orbit (`canon8 0..7`), orthogonal complement has `0` roots.
3. **Dynkin types for EVERY mutually-`+1` `k`-set:**
   For `k = 1..6` (and Orbit `7b`), every orthogonal complement `orth(r)` has exact root counts
   `126, 72, 40, 20, 8, 2` (and `2` for `7b`) and an explicit simple base `B ⊆ orth(r)` whose
   Cartan matrix is literally `E7, E6, D5, A4, A2 × A1, A1` (and `A1` for `7b`), and every root
   in `orth(r)` is an all-nonneg or all-nonpos integer combination of `B`.
4. For `chiFive` (`k = 5`), `orth(chiFive)` in `rl` is literally the `6` gluons and `2` W roots
   (`tickKind x = .gluon ∨ tickKind x = .W`).

**What is NOT shown.**
* The full census `240, 6720, 60480, 241920, 483840, 483840, 207360, 17280` of ordered/unordered
  sets is not counted in Lean (computed in `CRY-1675`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Physics.Attach.Batch28.EachChiTakesAStorey

open Matrix E8Storeys
open Physics.Storeys.Roof (pair)
open Physics.Storeys.ThreeAndFamilies (rl)
open Physics.Attach.Batch26.CountsOfARoot (Vec8 V8 toV8 ofV8 dotV8)
open Physics.Attach.Batch26.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Attach.Batch27.ATowerAtEveryPixel (rl_iff_pair_two)
open Physics.Attach.Batch28.TheFiveChi (chiFive)

/-- Fast `E8 *ᵥ u` on `V8`. -/
def E8MulV8 (u : V8) : V8 :=
  ⟨2 * u.x0 - u.x2,
   2 * u.x1 - u.x3,
  -u.x0 + 2 * u.x2 - u.x3,
  -u.x1 - u.x2 + 2 * u.x3 - u.x4,
  -u.x3 + 2 * u.x4 - u.x5,
  -u.x4 + 2 * u.x5 - u.x6,
  -u.x5 + 2 * u.x6 - u.x7,
  -u.x6 + 2 * u.x7⟩

def pairV8 (u v : V8) : ℤ := dotV8 u (E8MulV8 v)

private lemma E8_eq_tab : E8 =
    !![ 2,  0, -1,  0,  0,  0,  0,  0;
        0,  2,  0, -1,  0,  0,  0,  0;
       -1,  0,  2, -1,  0,  0,  0,  0;
        0, -1, -1,  2, -1,  0,  0,  0;
        0,  0,  0, -1,  2, -1,  0,  0;
        0,  0,  0,  0, -1,  2, -1,  0;
        0,  0,  0,  0,  0, -1,  2, -1;
        0,  0,  0,  0,  0,  0, -1,  2] := by
  decide

lemma pairV8_eq (a b : Vec8) : pairV8 (toV8 a) (toV8 b) = pair a b := by
  unfold pairV8 dotV8 E8MulV8 pair
  rw [E8_eq_tab]
  simp only [toV8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma toV8_inj : Function.Injective toV8 := by
  intro a b h
  ext i; fin_cases i
  · exact congrArg V8.x0 h
  · exact congrArg V8.x1 h
  · exact congrArg V8.x2 h
  · exact congrArg V8.x3 h
  · exact congrArg V8.x4 h
  · exact congrArg V8.x5 h
  · exact congrArg V8.x6 h
  · exact congrArg V8.x7 h

private lemma ofV8_toV8 (v : Vec8) : ofV8 (toV8 v) = v := by
  ext i; fin_cases i <;> rfl

private lemma toV8_ofV8 (u : V8) : toV8 (ofV8 u) = u := by
  cases u; rfl

/-- Reflection `s_r(x) = x - ⟨x, r⟩ r` along a root `r`. -/
def reflVec (r x : Vec8) : Vec8 := x - (pair x r) • r

def reflV8 (r x : V8) : V8 :=
  let c := pairV8 x r
  ⟨x.x0 - c * r.x0, x.x1 - c * r.x1, x.x2 - c * r.x2, x.x3 - c * r.x3,
   x.x4 - c * r.x4, x.x5 - c * r.x5, x.x6 - c * r.x6, x.x7 - c * r.x7⟩

lemma toV8_reflVec (r x : Vec8) : toV8 (reflVec r x) = reflV8 (toV8 r) (toV8 x) := by
  unfold reflVec reflV8
  rw [← pairV8_eq x r]
  rfl

def applyReflList (w : List Vec8) (x : Vec8) : Vec8 :=
  w.foldl (fun v r => reflVec r v) x

def applyReflV8 (w : List V8) (x : V8) : V8 :=
  w.foldl (fun v r => reflV8 r v) x

lemma toV8_applyReflList (w : List Vec8) (x : Vec8) :
    toV8 (applyReflList w x) = applyReflV8 (w.map toV8) (toV8 x) := by
  induction w generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [applyReflList, applyReflV8, List.foldl_cons, List.map_cons]
    rw [ih (reflVec r x), toV8_reflVec]

private lemma pair_symm (x y : Vec8) : pair x y = pair y x := by
  unfold pair
  rw [E8_eq_tab]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma pair_sub_left (a b c : Vec8) : pair (a - b) c = pair a c - pair b c := by
  unfold pair; simp [sub_dotProduct]

private lemma pair_sub_right (a b c : Vec8) : pair a (b - c) = pair a b - pair a c := by
  unfold pair; simp [Matrix.mulVec_sub, dotProduct_sub]

private lemma pair_smul_left (s : ℤ) (a b : Vec8) : pair (s • a) b = s * pair a b := by
  unfold pair; simp [smul_dotProduct, smul_eq_mul]

private lemma pair_smul_right (s : ℤ) (a b : Vec8) : pair a (s • b) = s * pair a b := by
  unfold pair; simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma reflVec_preserves_pair {r : Vec8} (hr : r ∈ rl) (x y : Vec8) :
    pair (reflVec r x) (reflVec r y) = pair x y := by
  have hr2 : pair r r = 2 := (rl_iff_pair_two r).mp hr
  unfold reflVec
  rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_smul_left, pair_smul_right,
      pair_smul_right, pair_smul_left, pair_smul_right, hr2, pair_symm r y]
  ring

private lemma reflVec_involutive {r : Vec8} (hr : r ∈ rl) (x : Vec8) :
    reflVec r (reflVec r x) = x := by
  have hr2 : pair r r = 2 := (rl_iff_pair_two r).mp hr
  unfold reflVec
  rw [pair_sub_left, pair_smul_left, hr2]
  ext i; simp; ring

lemma applyReflList_preserves_pair {w : List Vec8} (hw : ∀ r ∈ w, r ∈ rl) (x y : Vec8) :
    pair (applyReflList w x) (applyReflList w y) = pair x y := by
  induction w generalizing x y with
  | nil => rfl
  | cons r rs ih =>
    have hr := hw r List.mem_cons_self
    have hrs : ∀ s ∈ rs, s ∈ rl := fun s hs => hw s (List.mem_cons_of_mem _ hs)
    simp only [applyReflList, List.foldl_cons]
    rw [ih hrs (reflVec r x) (reflVec r y), reflVec_preserves_pair hr x y]

lemma applyReflList_mem_rl {w : List Vec8} (hw : ∀ r ∈ w, r ∈ rl) {x : Vec8} (hx : x ∈ rl) :
    applyReflList w x ∈ rl := by
  rw [rl_iff_pair_two] at hx ⊢
  rw [applyReflList_preserves_pair hw x x]
  exact hx

lemma applyReflList_inv {w : List Vec8} (hw : ∀ r ∈ w, r ∈ rl) (x : Vec8) :
    applyReflList w.reverse (applyReflList w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons r rs ih =>
    have hr := hw r List.mem_cons_self
    have hrs : ∀ s ∈ rs, s ∈ rl := fun s hs => hw s (List.mem_cons_of_mem _ hs)
    have hfold : ∀ (l₁ l₂ : List Vec8) (v : Vec8),
        applyReflList (l₁ ++ l₂) v = applyReflList l₂ (applyReflList l₁ v) := by
      intro l₁ l₂ v; exact List.foldl_append
    simp only [applyReflList, List.foldl_cons, List.reverse_cons]
    change applyReflList (rs.reverse ++ [r]) (applyReflList rs (reflVec r x)) = x
    rw [hfold, ih hrs (reflVec r x)]
    exact reflVec_involutive hr x

lemma applyReflList_inv' {w : List Vec8} (hw : ∀ r ∈ w, r ∈ rl) (x : Vec8) :
    applyReflList w (applyReflList w.reverse x) = x := by
  have hwrev : ∀ r ∈ w.reverse, r ∈ rl := fun r hr => hw r (List.mem_reverse.mp hr)
  simpa using applyReflList_inv hwrev x

lemma applyReflList_fix {w : List Vec8} {x : Vec8} (hx : ∀ r ∈ w, pair x r = 0) :
    applyReflList w x = x := by
  induction w with
  | nil => rfl
  | cons r rs ih =>
    have hr : pair x r = 0 := hx r List.mem_cons_self
    have h1 : reflVec r x = x := by unfold reflVec; rw [hr]; simp
    simp only [applyReflList, List.foldl_cons, h1]
    exact ih fun s hs => hx s (List.mem_cons_of_mem _ hs)

/-- Canonical `8`-chain extending `chiFive 0..4`. -/
def canon8 : Fin 8 → Vec8
  | 0 => chiFive 0
  | 1 => chiFive 1
  | 2 => chiFive 2
  | 3 => chiFive 3
  | 4 => chiFive 4
  | 5 => ![-2, -3, -4, -6, -4, -3, -2, -1]
  | 6 => ![-1, -2, -2, -4, -3, -2, -1, -1]
  | 7 => ![ 0, -1, -1, -2, -1, -1,  0,  0]

/-- Second `k = 7` orbit representative (maximal `7`-set, `A1` orthogonal complement). -/
def r6b : Vec8 := ![-1, -1, -2, -3, -2, -1, -1, 0]

def canon7b : Fin 7 → Vec8
  | ⟨i, hi⟩ => if i < 6 then canon8 ⟨i, by omega⟩ else r6b

/-- Algebraic proof that no `k ≥ 9` mutually-`+1` roots exist in `E8`. -/
theorem no_more_than_eight (k : ℕ) (r : Fin k → Vec8)
    (hr : ∀ i, r i ∈ rl) (hmut : ∀ i j, i ≠ j → pair (r i) (r j) = 1) :
    k ≤ 8 := by
  let E8R : Matrix (Fin 8) (Fin 8) ℝ := E8.map (Int.cast : ℤ → ℝ)
  let rR : Fin k → (Fin 8 → ℝ) := fun i j => (r i j : ℝ)
  have hpairR : ∀ i j : Fin k, rR i ⬝ᵥ (E8R *ᵥ rR j) = ((pair (r i) (r j) : ℤ) : ℝ) := by
    intro i j
    unfold pair rR E8R
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply]
    push_cast
    rfl
  have hlin : LinearIndependent ℝ rR := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hq : (∑ i : Fin k, c i • rR i) ⬝ᵥ (E8R *ᵥ (∑ j : Fin k, c j • rR j)) = 0 := by
      rw [hc]; simp
    have hexp : (∑ i : Fin k, c i • rR i) ⬝ᵥ (E8R *ᵥ (∑ j : Fin k, c j • rR j)) =
        (∑ i : Fin k, c i ^ 2) + (∑ i : Fin k, c i) ^ 2 := by
      simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hpairR]
      have hdiag : ∀ i : Fin k,
          (∑ j : Fin k, c i * (c j * ((pair (r i) (r j) : ℤ) : ℝ))) =
            c i ^ 2 + c i * (∑ j : Fin k, c j) := by
        intro i
        have hself : pair (r i) (r i) = 2 := (rl_iff_pair_two (r i)).mp (hr i)
        have hsum_j : (∑ j : Fin k, c i * (c j * ((pair (r i) (r j) : ℤ) : ℝ))) =
            c i ^ 2 * 2 + ∑ j ∈ Finset.univ.erase i, c i * c j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hself]
          congr 1
          · push_cast; ring
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [hmut i j (Finset.ne_of_mem_erase hj).symm]
            push_cast; ring
        have hsplit : c i * (∑ j : Fin k, c j) =
            c i ^ 2 + ∑ j ∈ Finset.univ.erase i, c i * c j := by
          rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          ring
        linarith
      simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    rw [hexp] at hq
    have hsq1 : 0 ≤ ∑ i : Fin k, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
    have hsq2 : 0 ≤ (∑ i : Fin k, c i) ^ 2 := sq_nonneg _
    have hzero : ∑ i : Fin k, c i ^ 2 = 0 := by linarith
    intro i
    have hi : c i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (c j)).mp hzero i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hle := hlin.fintype_card_le_finrank
  simpa using hle

/-- Squared norm of the sum of `k` mutually-`+1` roots is `k * (k + 1)`. -/
theorem sum_sq_eq (k : ℕ) (r : Fin k → Vec8)
    (hr : ∀ i, r i ∈ rl) (hmut : ∀ i j, i ≠ j → pair (r i) (r j) = 1) :
    pair (∑ i, r i) (∑ i, r i) = (k : ℤ) * ((k : ℤ) + 1) := by
  unfold pair
  simp_rw [Matrix.mulVec_sum, sum_dotProduct, dotProduct_sum]
  have hrow : ∀ i : Fin k, (∑ j : Fin k, r i ⬝ᵥ (E8 *ᵥ r j)) = (k : ℤ) + 1 := by
    intro i
    have hself : pair (r i) (r i) = 2 := (rl_iff_pair_two (r i)).mp (hr i)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    change pair (r i) (r i) + (∑ j ∈ Finset.univ.erase i, pair (r i) (r j)) = (k : ℤ) + 1
    rw [hself]
    have hconst : ∀ j ∈ Finset.univ.erase i, pair (r i) (r j) = 1 :=
      fun j hj => hmut i j (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
    cases k with
    | zero => exact Fin.elim0 i
    | succ k' => simp; omega
  simp_rw [hrow, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

"""

footer = """
private def rlV8 : List V8 := rl.map toV8
private def canon8V8 : Fin 8 → V8 := fun i => toV8 (canon8 i)
private def r6bV8 : V8 := toV8 r6b

private lemma rl_nodup : rl.Nodup := by decide +kernel

private lemma canon8_mem_rl (i : Fin 8) : canon8 i ∈ rl := by
  fin_cases i <;> decide +kernel

private lemma canon8_mut_pos1 (i j : Fin 8) (hij : i ≠ j) :
    pair (canon8 i) (canon8 j) = 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma r6b_mem_rl : r6b ∈ rl := by decide +kernel

private lemma canon7b_mem_rl (i : Fin 7) : canon7b i ∈ rl := by
  fin_cases i <;> decide +kernel

private lemma canon7b_mut_pos1 (i j : Fin 7) (hij : i ≠ j) :
    pair (canon7b i) (canon7b j) = 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def checkWordTable (k : ℕ) (tbl : List (V8 × List V8)) (targets : List V8) : Bool :=
  let ext := rlV8.filter fun x => (List.finRange k).all fun i =>
    if h : i.1 < 8 then decide (pairV8 x (canon8V8 ⟨i.1, h⟩) = 1) else false
  (ext.all fun x =>
    match tbl.find? (fun p => p.1 == x) with
    | some (_, w) =>
        (w.all fun r => rlV8.contains r &&
          (List.finRange k).all fun i =>
            if h : i.1 < 8 then decide (pairV8 r (canon8V8 ⟨i.1, h⟩) = 0) else false) &&
        targets.contains (applyReflV8 w x)
    | none => false)

private lemma wordsK0_ok : checkWordTable 0 wordsK0 [canon8V8 0] = true := by decide +kernel
private lemma wordsK1_ok : checkWordTable 1 wordsK1 [canon8V8 1] = true := by decide +kernel
private lemma wordsK2_ok : checkWordTable 2 wordsK2 [canon8V8 2] = true := by decide +kernel
private lemma wordsK3_ok : checkWordTable 3 wordsK3 [canon8V8 3] = true := by decide +kernel
private lemma wordsK4_ok : checkWordTable 4 wordsK4 [canon8V8 4] = true := by decide +kernel
private lemma wordsK5_ok : checkWordTable 5 wordsK5 [canon8V8 5] = true := by decide +kernel
private lemma wordsK6_ok : checkWordTable 6 wordsK6 [canon8V8 6, r6bV8] = true := by decide +kernel

private lemma ext7_unique_a :
    (rlV8.filter fun x => (List.finRange 7).all fun i =>
      decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 1)) = [canon8V8 7] := by
  decide +kernel

private lemma ext7_empty_b :
    (rlV8.filter fun x =>
      ((List.finRange 6).all fun i => decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 1)) &&
      decide (pairV8 x r6bV8 = 1)) = [] := by
  decide +kernel

private lemma word_from_table {k : ℕ} (hk : k ≤ 6) (tbl : List (V8 × List V8)) (targets : List V8)
    (hok : checkWordTable k tbl targets = true) (x : Vec8) (hx : x ∈ rl)
    (h1 : ∀ i : Fin k, pair x (canon8 ⟨i.1, by omega⟩) = 1) :
    ∃ (w : List Vec8), (∀ r ∈ w, r ∈ rl ∧ ∀ i : Fin k, pair r (canon8 ⟨i.1, by omega⟩) = 0) ∧
      applyReflList w x ∈ targets.map ofV8 := by
  unfold checkWordTable at hok
  have hx_ext : toV8 x ∈ rlV8.filter fun u => (List.finRange k).all fun i =>
      if h : i.1 < 8 then decide (pairV8 u (canon8V8 ⟨i.1, h⟩) = 1) else false := by
    rw [List.mem_filter]
    refine ⟨List.mem_map_of_mem hx, ?_⟩
    rw [List.all_eq_true]
    intro i _
    have hi8 : i.1 < 8 := by omega
    simp only [hi8, dite_true, decide_eq_true_eq, canon8V8, pairV8_eq]
    exact h1 i
  have hall := List.all_eq_true.mp hok (toV8 x) hx_ext
  cases hfind : tbl.find? (fun p => p.1 == toV8 x) with
  | none => simp [hfind] at hall
  | some p =>
    simp only [hfind, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hall
    rcases hall with ⟨hw, htrg⟩
    refine ⟨p.2.map ofV8, ?_, ?_⟩
    · intro r hr
      rcases List.mem_map.mp hr with ⟨u, hu, rfl⟩
      have hru := hw u hu
      simp only [Bool.and_eq_true, List.contains_eq_mem, List.mem_map, rlV8] at hru
      rcases hru with ⟨⟨r0, hr0, hr0u⟩, horth⟩
      refine ⟨by rw [← hr0u, ofV8_toV8]; exact hr0, fun i => ?_⟩
      have hi8 : i.1 < 8 := by omega
      have ho := horth i (List.mem_finRange i)
      simp only [hi8, dite_true, decide_eq_true_eq, canon8V8, ← toV8_ofV8 u, pairV8_eq] at ho
      exact ho
    · have hmap : (p.2.map ofV8).map toV8 = p.2 := by
        simp only [List.map_map, Function.comp_def, toV8_ofV8, List.map_id']
      have happ : applyReflList (p.2.map ofV8) x = ofV8 (applyReflV8 p.2 (toV8 x)) := by
        rw [← ofV8_toV8 (applyReflList (p.2.map ofV8) x), toV8_applyReflList, hmap]
      rw [happ]
      exact List.mem_map_of_mem htrg

private lemma append_refl (w₁ w₂ : List Vec8) (x : Vec8) :
    applyReflList (w₁ ++ w₂) x = applyReflList w₂ (applyReflList w₁ x) :=
  List.foldl_append

private lemma orbit_le_six : ∀ (k : ℕ), k ≤ 6 → ∀ (r : Fin k → Vec8),
    (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
    ∃ w : List Vec8, (∀ s ∈ w, s ∈ rl) ∧
      ∀ i : Fin k, applyReflList w (r i) = canon8 ⟨i.1, by omega⟩
  | 0, _, _, _, _ => ⟨[], fun _ h => absurd h (List.not_mem_nil), fun i => Fin.elim0 i⟩
  | k + 1, hk, r, hr, hmut => by
    let r' : Fin k → Vec8 := fun i => r i.castSucc
    have hr' : ∀ i, r' i ∈ rl := fun i => hr i.castSucc
    have hmut' : ∀ i j, i ≠ j → pair (r' i) (r' j) = 1 :=
      fun i j hij => hmut i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))
    obtain ⟨w₁, hw₁, ih⟩ := orbit_le_six k (by omega) r' hr' hmut'
    let x := applyReflList w₁ (r ⟨k, Nat.lt_succ_self k⟩)
    have hx_rl : x ∈ rl := applyReflList_mem_rl hw₁ (hr _)
    have hx_1 : ∀ i : Fin k, pair x (canon8 ⟨i.1, by omega⟩) = 1 := by
      intro i
      rw [← ih i]
      exact (applyReflList_preserves_pair hw₁ _ _).trans
        (hmut _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega))
    have hex_w2 : ∃ w₂ : List Vec8,
        (∀ s ∈ w₂, s ∈ rl ∧ ∀ i : Fin k, pair s (canon8 ⟨i.1, by omega⟩) = 0) ∧
        applyReflList w₂ x = canon8 ⟨k, by omega⟩ := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨w₂, hw₂, ht⟩ := word_from_table (by omega) wordsK0 [canon8V8 0] wordsK0_ok x hx_rl hx_1
        simpa [canon8V8, ofV8_toV8] using ⟨w₂, hw₂, ht⟩
      · obtain ⟨w₂, hw₂, ht⟩ := word_from_table (by omega) wordsK1 [canon8V8 1] wordsK1_ok x hx_rl hx_1
        simpa [canon8V8, ofV8_toV8] using ⟨w₂, hw₂, ht⟩
      · obtain ⟨w₂, hw₂, ht⟩ := word_from_table (by omega) wordsK2 [canon8V8 2] wordsK2_ok x hx_rl hx_1
        simpa [canon8V8, ofV8_toV8] using ⟨w₂, hw₂, ht⟩
      · obtain ⟨w₂, hw₂, ht⟩ := word_from_table (by omega) wordsK3 [canon8V8 3] wordsK3_ok x hx_rl hx_1
        simpa [canon8V8, ofV8_toV8] using ⟨w₂, hw₂, ht⟩
      · obtain ⟨w₂, hw₂, ht⟩ := word_from_table (by omega) wordsK4 [canon8V8 4] wordsK4_ok x hx_rl hx_1
        simpa [canon8V8, ofV8_toV8] using ⟨w₂, hw₂, ht⟩
      · obtain ⟨w₂, hw₂, ht⟩ := word_from_table (by omega) wordsK5 [canon8V8 5] wordsK5_ok x hx_rl hx_1
        simpa [canon8V8, ofV8_toV8] using ⟨w₂, hw₂, ht⟩
    obtain ⟨w₂, hw₂, hfx⟩ := hex_w2
    refine ⟨w₁ ++ w₂, fun s hs => ?_, fun i => ?_⟩
    · rcases List.mem_append.mp hs with h | h
      · exact hw₁ s h
      · exact (hw₂ s h).1
    · rw [append_refl]
      by_cases hik : i.1 < k
      · have hi : i = (⟨i.1, hik⟩ : Fin k).castSucc := by ext; rfl
        rw [hi]
        change applyReflList w₂ (applyReflList w₁ (r' ⟨i.1, hik⟩)) = canon8 ⟨i.1, by omega⟩
        rw [ih ⟨i.1, hik⟩]
        exact applyReflList_fix fun s hs => by
          rw [pair_symm]; exact (hw₂ s hs).2 ⟨i.1, hik⟩
      · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := by ext; omega
        rw [hi]; exact hfx

/-- Orbit classification for `k = 7` (two orbits: `canon8 0..6` and `canon7b`) and `k = 8` (one orbit). -/
theorem orbit_classification :
    (∀ k : ℕ, k ≤ 6 → ∀ r : Fin k → Vec8,
      (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      ∃ w : List Vec8, (∀ s ∈ w, s ∈ rl) ∧
        ∀ i : Fin k, applyReflList w (r i) = canon8 ⟨i.1, by omega⟩) ∧
    (∀ r : Fin 7 → Vec8,
      (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      ∃ w : List Vec8, (∀ s ∈ w, s ∈ rl) ∧
        ((∀ i : Fin 7, applyReflList w (r i) = canon8 ⟨i.1, by omega⟩) ∨
         (∀ i : Fin 7, applyReflList w (r i) = canon7b i))) ∧
    (∀ r : Fin 8 → Vec8,
      (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      ∃ w : List Vec8, (∀ s ∈ w, s ∈ rl) ∧
        ∀ i : Fin 8, applyReflList w (r i) = canon8 i) := by
  refine ⟨orbit_le_six, ?_, ?_⟩
  · intro r hr hmut
    let r' : Fin 6 → Vec8 := fun i => r ⟨i.1, by omega⟩
    have hr' : ∀ i, r' i ∈ rl := fun i => hr _
    have hmut' : ∀ i j, i ≠ j → pair (r' i) (r' j) = 1 :=
      fun i j hij => hmut _ _ (fun h => hij (by ext; exact congrArg Fin.val h))
    obtain ⟨w₁, hw₁, ih⟩ := orbit_le_six 6 (le_refl 6) r' hr' hmut'
    let x := applyReflList w₁ (r 6)
    have hx_rl : x ∈ rl := applyReflList_mem_rl hw₁ (hr 6)
    have hx_1 : ∀ i : Fin 6, pair x (canon8 ⟨i.1, by omega⟩) = 1 := by
      intro i
      rw [← ih i]
      exact (applyReflList_preserves_pair hw₁ _ _).trans
        (hmut _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega))
    obtain ⟨w₂, hw₂, hfx⟩ := word_from_table (le_refl 6) wordsK6 [canon8V8 6, r6bV8] wordsK6_ok x hx_rl hx_1
    refine ⟨w₁ ++ w₂, fun s hs => ?_, ?_⟩
    · rcases List.mem_append.mp hs with h | h
      · exact hw₁ s h
      · exact (hw₂ s h).1
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        canon8V8, r6bV8, ofV8_toV8] at hfx
      rcases hfx with h6a | h6b
      · left
        intro i
        rw [append_refl]
        by_cases hi : i.1 < 6
        · have hi' : r i = r' ⟨i.1, hi⟩ := rfl
          rw [hi', ih ⟨i.1, hi⟩]
          exact applyReflList_fix fun s hs => by rw [pair_symm]; exact (hw₂ s hs).2 ⟨i.1, hi⟩
        · have hi6 : i = 6 := by ext; omega
          rw [hi6]; exact h6a
      · right
        intro i
        rw [append_refl]
        by_cases hi : i.1 < 6
        · have hi' : r i = r' ⟨i.1, hi⟩ := rfl
          rw [hi', ih ⟨i.1, hi⟩]
          have hfx' := applyReflList_fix fun s hs => by rw [pair_symm]; exact (hw₂ s hs).2 ⟨i.1, hi⟩
          rw [hfx']
          simp [canon7b, hi]
        · have hi6 : i = 6 := by ext; omega
          rw [hi6]
          simp [canon7b, h6b]
  · intro r hr hmut
    let r' : Fin 7 → Vec8 := fun i => r ⟨i.1, by omega⟩
    have hr' : ∀ i, r' i ∈ rl := fun i => hr _
    have hmut' : ∀ i j, i ≠ j → pair (r' i) (r' j) = 1 :=
      fun i j hij => hmut _ _ (fun h => hij (by ext; exact congrArg Fin.val h))
    obtain ⟨w, hw, horb⟩ := (by
      -- apply the Fin 7 case we just proved
      let r'6 : Fin 6 → Vec8 := fun i => r' ⟨i.1, by omega⟩
      have hr'6 : ∀ i, r'6 i ∈ rl := fun i => hr' _
      have hmut'6 : ∀ i j, i ≠ j → pair (r'6 i) (r'6 j) = 1 :=
        fun i j hij => hmut' _ _ (fun h => hij (by ext; exact congrArg Fin.val h))
      obtain ⟨w₁, hw₁, ih⟩ := orbit_le_six 6 (le_refl 6) r'6 hr'6 hmut'6
      let x := applyReflList w₁ (r' 6)
      have hx_rl : x ∈ rl := applyReflList_mem_rl hw₁ (hr' 6)
      have hx_1 : ∀ i : Fin 6, pair x (canon8 ⟨i.1, by omega⟩) = 1 := by
        intro i; rw [← ih i]
        exact (applyReflList_preserves_pair hw₁ _ _).trans
          (hmut' _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega))
      obtain ⟨w₂, hw₂, hfx⟩ := word_from_table (le_refl 6) wordsK6 [canon8V8 6, r6bV8] wordsK6_ok x hx_rl hx_1
      refine ⟨w₁ ++ w₂, fun s hs => (List.mem_append.mp hs).elim (hw₁ s) (fun h => (hw₂ s h).1), ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        canon8V8, r6bV8, ofV8_toV8] at hfx
      rcases hfx with h6a | h6b
      · left; intro i; rw [append_refl]
        by_cases hi : i.1 < 6
        · rw [show r' i = r'6 ⟨i.1, hi⟩ from rfl, ih ⟨i.1, hi⟩]
          exact applyReflList_fix fun s hs => by rw [pair_symm]; exact (hw₂ s hs).2 ⟨i.1, hi⟩
        · rw [show i = 6 from by ext; omega]; exact h6a
      · right; intro i; rw [append_refl]
        by_cases hi : i.1 < 6
        · rw [show r' i = r'6 ⟨i.1, hi⟩ from rfl, ih ⟨i.1, hi⟩]
          rw [applyReflList_fix fun s hs => by rw [pair_symm]; exact (hw₂ s hs).2 ⟨i.1, hi⟩]
          simp [canon7b, hi]
        · rw [show i = 6 from by ext; omega]; simp [canon7b, h6b] :
      ∃ w : List Vec8, (∀ s ∈ w, s ∈ rl) ∧
        ((∀ i : Fin 7, applyReflList w (r' i) = canon8 ⟨i.1, by omega⟩) ∨
         (∀ i : Fin 7, applyReflList w (r' i) = canon7b i)))
    let y := applyReflList w (r 7)
    have hy_rl : y ∈ rl := applyReflList_mem_rl hw (hr 7)
    rcases horb with ha | hb
    · have hy_1 : ∀ i : Fin 7, pair y (canon8 ⟨i.1, by omega⟩) = 1 := by
        intro i; rw [← ha i]
        exact (applyReflList_preserves_pair hw _ _).trans
          (hmut _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega))
      have hy_mem : toV8 y ∈ rlV8.filter fun u => (List.finRange 7).all fun i =>
          decide (pairV8 u (canon8V8 ⟨i.1, by omega⟩) = 1) := by
        rw [List.mem_filter]
        refine ⟨List.mem_map_of_mem hy_rl, List.all_eq_true.mpr fun i _ => ?_⟩
        simp only [decide_eq_true_eq, canon8V8, pairV8_eq]
        exact hy_1 i
      rw [ext7_unique_a] at hy_mem
      simp only [List.mem_singleton, canon8V8] at hy_mem
      have hy7 : y = canon8 7 := toV8_inj hy_mem
      refine ⟨w, hw, fun i => ?_⟩
      by_cases hi : i.1 < 7
      · exact ha ⟨i.1, hi⟩
      · have hi7 : i = 7 := by ext; omega
        rw [hi7]; exact hy7
    · exfalso
      have hy_mem : toV8 y ∈ rlV8.filter fun u =>
          ((List.finRange 6).all fun i => decide (pairV8 u (canon8V8 ⟨i.1, by omega⟩) = 1)) &&
          decide (pairV8 u r6bV8 = 1) := by
        rw [List.mem_filter]
        refine ⟨List.mem_map_of_mem hy_rl, Bool.and_eq_true.mpr ⟨List.all_eq_true.mpr fun i _ => ?_, ?_⟩⟩
        · have hi' := hb ⟨i.1, by omega⟩
          have hc7 : canon7b ⟨i.1, by omega⟩ = canon8 ⟨i.1, by omega⟩ := by simp [canon7b, i.isLt]
          rw [hc7] at hi'
          simp only [decide_eq_true_eq, canon8V8, pairV8_eq]
          rw [← hi']
          exact (applyReflList_preserves_pair hw _ _).trans
            (hmut _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega))
        · have hi6 := hb 6
          have hc6 : canon7b 6 = r6b := by simp [canon7b]
          rw [hc6] at hi6
          simp only [decide_eq_true_eq, r6bV8, pairV8_eq]
          rw [← hi6]
          exact (applyReflList_preserves_pair hw _ _).trans
            (hmut _ _ (by intro h; have := congrArg Fin.val h; simp at this; omega))
      rw [ext7_empty_b] at hy_mem
      exact List.not_mem_nil hy_mem

/-- Cartan matrices of `E7`, `E6`, `D5`, `A4`, `A2 × A1`, `A1`. -/
def cartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0;
      0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0, -1,  2]

def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 2,  0, -1,  0,  0,  0;
      0,  2,  0, -1,  0,  0;
     -1,  0,  2, -1,  0,  0;
      0, -1, -1,  2, -1,  0;
      0,  0,  0, -1,  2, -1;
      0,  0,  0,  0, -1,  2]

def cartanD5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2, -1,  0,  0,  0;
     -1,  2, -1,  0,  0;
      0, -1,  2, -1, -1;
      0,  0, -1,  2,  0;
      0,  0, -1,  0,  2]

def cartanA4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -1,  0;
      0, -1,  2, -1;
      0,  0, -1,  2]

def cartanA2xA1 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![ 2, -1,  0;
     -1,  2,  0;
      0,  0,  2]

def cartanA1 : Matrix (Fin 1) (Fin 1) ℤ :=
  !![2]

/-- Simple bases inside `orth(canon)`. -/
def baseE7 : Fin 7 → Vec8
  | 0 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | 1 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 0, 0, 1, 1, 1, 1, 0]
  | 3 => ![0, 0, 1, 0, 0, 0, 0, 0]
  | 4 => ![0, 1, 0, 1, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 1, 0, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 1, 0, 0]

def baseE6 : Fin 6 → Vec8
  | 0 => ![0, 0, 0, 0, 1, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | 2 => ![1, 1, 1, 1, 0, 0, 0, 0]
  | 3 => ![0, 0, 0, 1, 1, 1, 1, 0]
  | 4 => ![0, 0, 1, 0, 0, 0, 0, 0]
  | 5 => ![0, 1, 0, 1, 1, 1, 0, 0]

def baseD5 : Fin 5 → Vec8
  | 0 => ![1, 1, 1, 2, 2, 1, 1, 0]
  | 1 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | 2 => ![0, 0, 1, 1, 1, 1, 1, 0]
  | 3 => ![0, 1, 0, 1, 1, 1, 0, 0]
  | 4 => ![1, 1, 1, 1, 0, 0, 0, 0]

def baseA4 : Fin 4 → Vec8
  | 0 => ![0, 1, 0, 1, 1, 1, 0, 0]
  | 1 => ![1, 1, 2, 2, 1, 1, 1, 0]
  | 2 => ![0, 0, 0, 0, 0, 0, 0, 1]
  | 3 => ![1, 1, 1, 2, 2, 1, 1, 0]

def baseA2xA1 : Fin 3 → Vec8
  | 0 => ![1, 1, 1, 2, 2, 1, 1, 1]
  | 1 => ![1, 1, 2, 2, 1, 1, 1, 0]
  | 2 => ![1, 2, 2, 3, 2, 2, 1, 1]

def baseA1 : Fin 1 → Vec8
  | 0 => ![1, 1, 1, 2, 2, 1, 1, 1]

/-- Predicate that `B : Fin m → Vec8` is a simple base of `orth(S)` with Cartan matrix `CM`. -/
def IsDynkinBase (m : ℕ) (CM : Matrix (Fin m) (Fin m) ℤ) (S : List Vec8) (B : Fin m → Vec8) : Prop :=
  (∀ i : Fin m, B i ∈ rl ∧ ∀ s ∈ S, pair (B i) s = 0) ∧
  (∀ i j : Fin m, pair (B i) (B j) = CM i j) ∧
  (∀ r ∈ rl, (∀ s ∈ S, pair r s = 0) →
    ∃ c : Fin m → ℤ, r = (∑ i : Fin m, c i • B i) ∧ ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)))

private def addV8 (a b : V8) : V8 :=
  ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3,
   a.x4 + b.x4, a.x5 + b.x5, a.x6 + b.x6, a.x7 + b.x7⟩

private def smulV8 (c : ℤ) (a : V8) : V8 :=
  ⟨c * a.x0, c * a.x1, c * a.x2, c * a.x3, c * a.x4, c * a.x5, c * a.x6, c * a.x7⟩

private lemma toV8_add (a b : Vec8) : toV8 (a + b) = addV8 (toV8 a) (toV8 b) := rfl
private lemma toV8_smul (c : ℤ) (a : Vec8) : toV8 (c • a) = smulV8 c (toV8 a) := rfl

private def linComboV8 (cs : List ℤ) (bs : List V8) : V8 :=
  (cs.zip bs).foldl (fun acc p => addV8 acc (smulV8 p.1 p.2)) ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private lemma linComboV8_eq {m : ℕ} (cs : List ℤ) (hcs : cs.length = m) (B : Fin m → Vec8) :
    linComboV8 cs ((List.finRange m).map (fun i => toV8 (B i))) =
      toV8 (∑ i : Fin m, cs.get ⟨i.1, by omega⟩ • B i) := by
  have hfold : ∀ (l : List (ℤ × Vec8)) (acc : Vec8),
      (l.map (fun p => (p.1, toV8 p.2))).foldl (fun a q => addV8 a (smulV8 q.1 q.2)) (toV8 acc) =
        toV8 (l.foldl (fun a p => a + p.1 • p.2) acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons p ps ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      rw [← toV8_smul, ← toV8_add]
      exact ih (acc + p.1 • p.2)
  have hzip : cs.zip ((List.finRange m).map (fun i => toV8 (B i))) =
      ((List.finRange m).map (fun i => (cs.get ⟨i.1, by omega⟩, B i))).map
        (fun p => (p.1, toV8 p.2)) := by
    apply List.ext_getElem
    · simp [hcs]
    · intro j hj1 hj2
      simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange]
      simp [Fin.cast]
  unfold linComboV8
  rw [hzip]
  have hz : (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : V8) = toV8 (0 : Vec8) := rfl
  rw [hz, hfold]
  congr 1
  have hsum : ∀ (l : List (Fin m)) (acc : Vec8),
      (l.map (fun i => (cs.get ⟨i.1, by omega⟩, B i))).foldl (fun a p => a + p.1 • p.2) acc =
        acc + (l.map (fun i => cs.get ⟨i.1, by omega⟩ • B i)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      rw [ih (acc + cs.get ⟨x.1, by omega⟩ • B x), add_assoc]
  rw [hsum, zero_add, Fin.sum_univ_def, List.map_finRange]
  congr 1
  rw [List.ofFn_eq_map]

private def checkCoeffsTable (S : List V8) (B : List V8) (tbl : List (V8 × List ℤ)) (cnt : ℕ) : Bool :=
  let orth := rlV8.filter fun x => S.all fun s => decide (pairV8 x s = 0)
  decide (orth.length = cnt) &&
  orth.all fun x =>
    match tbl.find? (fun p => p.1 == x) with
    | some (_, cs) =>
        decide (cs.length = B.length) &&
        (x == linComboV8 cs B) &&
        (cs.all (fun c => decide (0 ≤ c)) || cs.all (fun c => decide (c ≤ 0)))
    | none => false

private lemma canon_E7_ok :
    checkCoeffsTable [canon8V8 0] ((List.finRange 7).map (fun i => toV8 (baseE7 i))) coeffs_E7 126 = true := by
  decide +kernel
private lemma canon_E6_ok :
    checkCoeffsTable [canon8V8 0, canon8V8 1] ((List.finRange 6).map (fun i => toV8 (baseE6 i))) coeffs_E6 72 = true := by
  decide +kernel
private lemma canon_D5_ok :
    checkCoeffsTable [canon8V8 0, canon8V8 1, canon8V8 2] ((List.finRange 5).map (fun i => toV8 (baseD5 i))) coeffs_D5 40 = true := by
  decide +kernel
private lemma canon_A4_ok :
    checkCoeffsTable [canon8V8 0, canon8V8 1, canon8V8 2, canon8V8 3] ((List.finRange 4).map (fun i => toV8 (baseA4 i))) coeffs_A4 20 = true := by
  decide +kernel
private lemma canon_A2xA1_ok :
    checkCoeffsTable [canon8V8 0, canon8V8 1, canon8V8 2, canon8V8 3, canon8V8 4]
      ((List.finRange 3).map (fun i => toV8 (baseA2xA1 i))) coeffs_A2xA1 8 = true := by
  decide +kernel
private lemma canon_A1_ok :
    checkCoeffsTable [canon8V8 0, canon8V8 1, canon8V8 2, canon8V8 3, canon8V8 4, canon8V8 5]
      ((List.finRange 1).map (fun i => toV8 (baseA1 i))) coeffs_A1 2 = true := by
  decide +kernel
private lemma canon_A1_7b_ok :
    checkCoeffsTable [canon8V8 0, canon8V8 1, canon8V8 2, canon8V8 3, canon8V8 4, canon8V8 5, r6bV8]
      ((List.finRange 1).map (fun i => toV8 (baseA1 i))) coeffs_A1_7b 2 = true := by
  decide +kernel
private lemma canon_7a_empty :
    (rlV8.filter fun x => (List.finRange 7).all fun i => decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 0)) = [] := by
  decide +kernel
private lemma canon_8_empty :
    (rlV8.filter fun x => (List.finRange 8).all fun i => decide (pairV8 x (canon8V8 i) = 0)) = [] := by
  decide +kernel

private lemma dynkin_from_table {m : ℕ} (CM : Matrix (Fin m) (Fin m) ℤ)
    (S : List Vec8) (B : Fin m → Vec8) (tbl : List (V8 × List ℤ)) (cnt : ℕ)
    (hB_mem : ∀ i : Fin m, B i ∈ rl ∧ ∀ s ∈ S, pair (B i) s = 0)
    (hB_CM : ∀ i j : Fin m, pair (B i) (B j) = CM i j)
    (hok : checkCoeffsTable (S.map toV8) ((List.finRange m).map (fun i => toV8 (B i))) tbl cnt = true) :
    (rl.filter fun x => S.all fun s => decide (pair x s = 0)).length = cnt ∧
    IsDynkinBase m CM S B := by
  unfold checkCoeffsTable at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨hlen, hall⟩
  refine ⟨?_, ⟨hB_mem, hB_CM, ?_⟩⟩
  · have hmap : (rlV8.filter fun x => (S.map toV8).all fun s => decide (pairV8 x s = 0)).length =
        (rl.filter fun x => S.all fun s => decide (pair x s = 0)).length := by
      unfold rlV8
      rw [List.filter_map, List.length_map]
      congr 2
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, decide_eq_true_eq, pairV8_eq]
    rw [← hmap]; exact hlen
  · intro r hr horth
    have hmem : toV8 r ∈ rlV8.filter fun x => (S.map toV8).all fun s => decide (pairV8 x s = 0) := by
      rw [List.mem_filter]
      refine ⟨List.mem_map_of_mem hr, List.all_eq_true.mpr ?_⟩
      intro s hs
      rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
      simp only [decide_eq_true_eq, pairV8_eq]
      exact horth s0 hs0
    have h1 := hall (toV8 r) hmem
    cases hfind : tbl.find? (fun p => p.1 == toV8 r) with
    | none => simp [hfind] at h1
    | some p =>
      simp only [hfind, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
        List.length_finRange, beq_iff_eq, Bool.or_eq_true, List.all_eq_true] at h1
      rcases h1 with ⟨⟨hclen, hceq⟩, hsigns⟩
      refine ⟨fun i => p.2.get ⟨i.1, by omega⟩, ?_, ?_⟩
      · apply toV8_inj
        rw [hceq, linComboV8_eq p.2 hclen B]
      · rcases hsigns with hp | hn
        · left; intro i; exact hp _ (List.get_mem p.2 ⟨i.1, by omega⟩)
        · right; intro i; exact hn _ (List.get_mem p.2 ⟨i.1, by omega⟩)

private lemma refl_transfer_orth_and_dynkin {k m : ℕ} (CM : Matrix (Fin m) (Fin m) ℤ)
    (r : Fin k → Vec8) (Sc : Fin k → Vec8) (w : List Vec8) (hw : ∀ s ∈ w, s ∈ rl)
    (hmap : ∀ i : Fin k, applyReflList w (r i) = Sc i)
    (Bc : Fin m → Vec8) (cnt : ℕ)
    (hcnt : (rl.filter fun x => (List.ofFn Sc).all fun s => decide (pair x s = 0)).length = cnt)
    (hdyn : IsDynkinBase m CM (List.ofFn Sc) Bc) :
    (rl.filter fun x => decide (∀ i : Fin k, pair x (r i) = 0)).length = cnt ∧
    IsDynkinBase m CM (List.ofFn r) (fun i => applyReflList w.reverse (Bc i)) := by
  have hwrev : ∀ s ∈ w.reverse, s ∈ rl := fun s hs => hw s (List.mem_reverse.mp hs)
  have hbij : ∀ x : Vec8, (x ∈ rl ∧ ∀ i : Fin k, pair x (r i) = 0) ↔
      (applyReflList w x ∈ rl ∧ ∀ i : Fin k, pair (applyReflList w x) (Sc i) = 0) := by
    intro x
    constructor
    · rintro ⟨hx, hx0⟩
      refine ⟨applyReflList_mem_rl hw hx, fun i => ?_⟩
      rw [← hmap i, applyReflList_preserves_pair hw]; exact hx0 i
    · rintro ⟨hx, hx0⟩
      have hx' : x ∈ rl := by
        rw [← applyReflList_inv hw x]; exact applyReflList_mem_rl hwrev hx
      refine ⟨hx', fun i => ?_⟩
      have hp := hx0 i
      rw [← hmap i, applyReflList_preserves_pair hw] at hp
      exact hp
  have hcard_eq : (rl.filter fun x => decide (∀ i : Fin k, pair x (r i) = 0)).length =
      (rl.filter fun x => (List.ofFn Sc).all fun s => decide (pair x s = 0)).length := by
    let p₁ : Vec8 → Bool := fun x => decide (∀ i : Fin k, pair x (r i) = 0)
    let p₂ : Vec8 → Bool := fun x => (List.ofFn Sc).all fun s => decide (pair x s = 0)
    have hl1 : (rl.filter p₁).length = (rl.toFinset.filter (fun x => p₁ x = true)).card := by
      rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₁)]
      congr 1; ext x; simp
    have hl2 : (rl.filter p₂).length = (rl.toFinset.filter (fun x => p₂ x = true)).card := by
      rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₂)]
      congr 1; ext x; simp
    rw [hl1, hl2]
    refine Finset.card_bij (fun x _ => applyReflList w x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, List.mem_toFinset, p₁, p₂, decide_eq_true_eq,
        List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at hx ⊢
      exact (hbij x).mp hx
    · intro x _ y _ hxy
      have h1 := congrArg (applyReflList w.reverse) hxy
      simpa only [applyReflList_inv hw] using h1
    · intro y hy
      simp only [Finset.mem_filter, List.mem_toFinset, p₁, p₂, decide_eq_true_eq,
        List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at hy ⊢
      refine ⟨applyReflList w.reverse y, ?_, applyReflList_inv' hw y⟩
      have hy' := (hbij (applyReflList w.reverse y)).mpr (by simpa [applyReflList_inv' hw] using hy)
      exact hy'
  rw [hcard_eq, hcnt]
  refine ⟨rfl, ?_⟩
  rcases hdyn with ⟨hBm, hBCM, hBspan⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨applyReflList_mem_rl hwrev (hBm i).1, fun s hs => ?_⟩
    rcases List.mem_ofFn.mp hs with ⟨j, rfl⟩
    have h0 := (hBm i).2 (Sc j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [← hmap j] at h0
    calc pair (applyReflList w.reverse (Bc i)) (r j)
        = pair (applyReflList w (applyReflList w.reverse (Bc i))) (applyReflList w (r j)) :=
            (applyReflList_preserves_pair hw _ _).symm
      _ = pair (Bc i) (applyReflList w (r j)) := by rw [applyReflList_inv' hw]
      _ = 0 := h0
  · intro i j
    rw [applyReflList_preserves_pair hwrev]
    exact hBCM i j
  · intro x hx horth
    have hx' : applyReflList w x ∈ rl := applyReflList_mem_rl hw hx
    have horth' : ∀ s ∈ List.ofFn Sc, pair (applyReflList w x) s = 0 := by
      intro s hs
      rcases List.mem_ofFn.mp hs with ⟨j, rfl⟩
      rw [← hmap j, applyReflList_preserves_pair hw]
      exact horth (r j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨c, hceq, hcsign⟩ := hBspan (applyReflList w x) hx' horth'
    refine ⟨c, ?_, hcsign⟩
    have hinv := congrArg (applyReflList w.reverse) hceq
    rw [applyReflList_inv hw] at hinv
    rw [hinv]
    -- linearity of applyReflList w.reverse on sums and scalar multiples
    have hlin : ∀ (l : List Vec8) (hl : ∀ s ∈ l, s ∈ rl) (u v : Vec8),
        applyReflList l (u + v) = applyReflList l u + applyReflList l v := by
      intro l
      induction l with
      | nil => intro _ u v; rfl
      | cons s ss ih =>
        intro hl u v
        simp only [applyReflList, List.foldl_cons]
        have hrs : reflVec s (u + v) = reflVec s u + reflVec s v := by
          unfold reflVec pair
          ext a; simp [add_dotProduct, add_smul]; ring
        rw [hrs]
        exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ _
    have hsmul : ∀ (l : List Vec8) (hl : ∀ s ∈ l, s ∈ rl) (a : ℤ) (u : Vec8),
        applyReflList l (a • u) = a • applyReflList l u := by
      intro l
      induction l with
      | nil => intro _ a u; rfl
      | cons s ss ih =>
        intro hl a u
        simp only [applyReflList, List.foldl_cons]
        have hrs : reflVec s (a • u) = a • reflVec s u := by
          unfold reflVec
          rw [pair_smul_left]
          ext b; simp [smul_smul]; ring
        rw [hrs]
        exact ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) _ _
    have hsum : ∀ (f : Fin m → Vec8),
        applyReflList w.reverse (∑ i : Fin m, f i) = ∑ i : Fin m, applyReflList w.reverse (f i) := by
      intro f
      induction Finset.univ using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact applyReflList_fix fun s _ => by unfold pair; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin w.reverse hwrev, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => hsmul w.reverse hwrev (c i) (Bc i)

private lemma chiFive_orth_is_gluon_W (x : Vec8) (hx : x ∈ rl) :
    (∀ k : Fin 5, pair x (chiFive k) = 0) ↔ (tickKind x = .gluon ∨ tickKind x = .W) := by
  have hcheck : (rl.all fun r =>
      decide ((List.finRange 5).all (fun k => decide (pairV8 (toV8 r) (toV8 (chiFive k)) = 0))) ==
      decide (tickKind r = .gluon ∨ tickKind r = .W)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hcheck x hx
  simp only [beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_and,
    pairV8_eq] at h
  exact eq_iff_iff.mp h

/-- **Main theorem (`F9`, `CRY-1675`, `B 69` in part):**
    1. Mutually-`+1` `k`-sets in `rl` exist iff `1 ≤ k ≤ 8`, with sum norm² `k(k+1)`.
    2. For `k = 1..6`, EVERY mutually-`+1` `k`-set has orthogonal complement root count
       `126, 72, 40, 20, 8, 2` and an explicit simple base of Dynkin type `E7, E6, D5, A4, A2 × A1, A1`.
    3. For `k = 7` (correcting `CRY-1675`), EVERY mutually-`+1` `7`-set lies in one of TWO orbits:
       either `0` orthogonal roots (and `1` extension to `k = 8`), or `2` orthogonal roots of type `A1`
       (and `0` extensions to `k = 8`).
    4. For `k = 8`, EVERY mutually-`+1` `8`-set has `0` orthogonal roots.
    5. For `chiFive` (`k = 5`), `orth(chiFive)` in `rl` is literally the `6` gluons and `2` W roots. -/
theorem each_chi_takes_a_storey :
    ((∀ k : ℕ, 1 ≤ k → k ≤ 8 →
      ∃ r : Fin k → Vec8, (∀ i, r i ∈ rl) ∧ (∀ i j, i ≠ j → pair (r i) (r j) = 1)) ∧
     (∀ k : ℕ, ∀ r : Fin k → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      k ≤ 8 ∧ pair (∑ i, r i) (∑ i, r i) = (k : ℤ) * ((k : ℤ) + 1))) ∧
    (∀ r : Fin 1 → Vec8, (∀ i, r i ∈ rl) →
      (rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 126 ∧
      ∃ B, IsDynkinBase 7 cartanE7 (List.ofFn r) B) ∧
    (∀ r : Fin 2 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      (rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 72 ∧
      ∃ B, IsDynkinBase 6 cartanE6 (List.ofFn r) B) ∧
    (∀ r : Fin 3 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      (rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 40 ∧
      ∃ B, IsDynkinBase 5 cartanD5 (List.ofFn r) B) ∧
    (∀ r : Fin 4 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      (rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 20 ∧
      ∃ B, IsDynkinBase 4 cartanA4 (List.ofFn r) B) ∧
    (∀ r : Fin 5 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      (rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 8 ∧
      ∃ B, IsDynkinBase 3 cartanA2xA1 (List.ofFn r) B) ∧
    (∀ r : Fin 6 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      (rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 2 ∧
      ∃ B, IsDynkinBase 1 cartanA1 (List.ofFn r) B) ∧
    (∀ r : Fin 7 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      (((rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 0 ∧
        (rl.filter fun x => decide (∀ i, pair x (r i) = 1)).length = 1) ∨
       ((rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 2 ∧
        (rl.filter fun x => decide (∀ i, pair x (r i) = 1)).length = 0 ∧
        ∃ B, IsDynkinBase 1 cartanA1 (List.ofFn r) B))) ∧
    (∀ r : Fin 8 → Vec8, (∀ i, r i ∈ rl) → (∀ i j, i ≠ j → pair (r i) (r j) = 1) →
      (rl.filter fun x => decide (∀ i, pair x (r i) = 0)).length = 0) ∧
    (∀ x ∈ rl, (∀ k : Fin 5, pair x (chiFive k) = 0) ↔ (tickKind x = .gluon ∨ tickKind x = .W)) := by
  -- Helper lemmas for canonical bases
  have hE7 := dynkin_from_table cartanE7 [canon8 0] baseE7 coeffs_E7 126
    (fun i => ⟨by fin_cases i <;> decide +kernel, fun s hs => by
      simp at hs; rw [hs]; fin_cases i <;> decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (by simpa [canon8V8] using canon_E7_ok)
  have hE6 := dynkin_from_table cartanE6 [canon8 0, canon8 1] baseE6 coeffs_E6 72
    (fun i => ⟨by fin_cases i <;> decide +kernel, fun s hs => by
      simp at hs; rcases hs with rfl | rfl <;> fin_cases i <;> decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (by simpa [canon8V8] using canon_E6_ok)
  have hD5 := dynkin_from_table cartanD5 [canon8 0, canon8 1, canon8 2] baseD5 coeffs_D5 40
    (fun i => ⟨by fin_cases i <;> decide +kernel, fun s hs => by
      simp at hs; rcases hs with rfl | rfl | rfl <;> fin_cases i <;> decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (by simpa [canon8V8] using canon_D5_ok)
  have hA4 := dynkin_from_table cartanA4 [canon8 0, canon8 1, canon8 2, canon8 3] baseA4 coeffs_A4 20
    (fun i => ⟨by fin_cases i <;> decide +kernel, fun s hs => by
      simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> fin_cases i <;> decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (by simpa [canon8V8] using canon_A4_ok)
  have hA2A1 := dynkin_from_table cartanA2xA1 [canon8 0, canon8 1, canon8 2, canon8 3, canon8 4]
    baseA2xA1 coeffs_A2xA1 8
    (fun i => ⟨by fin_cases i <;> decide +kernel, fun s hs => by
      simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (by simpa [canon8V8] using canon_A2xA1_ok)
  have hA1 := dynkin_from_table cartanA1 [canon8 0, canon8 1, canon8 2, canon8 3, canon8 4, canon8 5]
    baseA1 coeffs_A1 2
    (fun i => ⟨by fin_cases i <;> decide +kernel, fun s hs => by
      simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (by simpa [canon8V8] using canon_A1_ok)
  have hA1_7b := dynkin_from_table cartanA1
    [canon8 0, canon8 1, canon8 2, canon8 3, canon8 4, canon8 5, r6b]
    baseA1 coeffs_A1_7b 2
    (fun i => ⟨by fin_cases i <;> decide +kernel, fun s hs => by
      simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (by simpa [canon8V8, r6bV8] using canon_A1_7b_ok)
  refine ⟨⟨?_, fun k r hr hmut => ⟨no_more_than_eight k r hr hmut, sum_sq_eq k r hr hmut⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chiFive_orth_is_gluon_W⟩
  · intro k _ hk8
    exact ⟨fun i => canon8 ⟨i.1, by omega⟩, fun i => canon8_mem_rl _,
      fun i j hij => canon8_mut_pos1 _ _ (fun h => hij (by ext; exact congrArg Fin.val h))⟩
  · intro r hr
    obtain ⟨w, hw, hmap⟩ := orbit_le_six 1 (by omega) r hr (fun i j hij => absurd (Subsingleton.elim i j) hij)
    have ht := refl_transfer_orth_and_dynkin cartanE7 r (fun _ => canon8 0) w hw hmap baseE7 126
      (by simpa [List.ofFn_succ, List.ofFn_zero] using hE7.1)
      (by simpa [List.ofFn_succ, List.ofFn_zero] using hE7.2)
    exact ⟨ht.1, _, ht.2⟩
  · intro r hr hmut
    obtain ⟨w, hw, hmap⟩ := orbit_le_six 2 (by omega) r hr hmut
    have hof : List.ofFn (fun i : Fin 2 => canon8 ⟨i.1, by omega⟩) = [canon8 0, canon8 1] := rfl
    have ht := refl_transfer_orth_and_dynkin cartanE6 r _ w hw hmap baseE6 72
      (by simpa [hof] using hE6.1) (by simpa [hof] using hE6.2)
    exact ⟨ht.1, _, ht.2⟩
  · intro r hr hmut
    obtain ⟨w, hw, hmap⟩ := orbit_le_six 3 (by omega) r hr hmut
    have hof : List.ofFn (fun i : Fin 3 => canon8 ⟨i.1, by omega⟩) = [canon8 0, canon8 1, canon8 2] := rfl
    have ht := refl_transfer_orth_and_dynkin cartanD5 r _ w hw hmap baseD5 40
      (by simpa [hof] using hD5.1) (by simpa [hof] using hD5.2)
    exact ⟨ht.1, _, ht.2⟩
  · intro r hr hmut
    obtain ⟨w, hw, hmap⟩ := orbit_le_six 4 (by omega) r hr hmut
    have hof : List.ofFn (fun i : Fin 4 => canon8 ⟨i.1, by omega⟩) =
        [canon8 0, canon8 1, canon8 2, canon8 3] := rfl
    have ht := refl_transfer_orth_and_dynkin cartanA4 r _ w hw hmap baseA4 20
      (by simpa [hof] using hA4.1) (by simpa [hof] using hA4.2)
    exact ⟨ht.1, _, ht.2⟩
  · intro r hr hmut
    obtain ⟨w, hw, hmap⟩ := orbit_le_six 5 (by omega) r hr hmut
    have hof : List.ofFn (fun i : Fin 5 => canon8 ⟨i.1, by omega⟩) =
        [canon8 0, canon8 1, canon8 2, canon8 3, canon8 4] := rfl
    have ht := refl_transfer_orth_and_dynkin cartanA2xA1 r _ w hw hmap baseA2xA1 8
      (by simpa [hof] using hA2A1.1) (by simpa [hof] using hA2A1.2)
    exact ⟨ht.1, _, ht.2⟩
  · intro r hr hmut
    obtain ⟨w, hw, hmap⟩ := orbit_le_six 6 (by omega) r hr hmut
    have hof : List.ofFn (fun i : Fin 6 => canon8 ⟨i.1, by omega⟩) =
        [canon8 0, canon8 1, canon8 2, canon8 3, canon8 4, canon8 5] := rfl
    have ht := refl_transfer_orth_and_dynkin cartanA1 r _ w hw hmap baseA1 2
      (by simpa [hof] using hA1.1) (by simpa [hof] using hA1.2)
    exact ⟨ht.1, _, ht.2⟩
  · intro r hr hmut
    obtain ⟨w, hw, horb⟩ := orbit_classification.2.1 r hr hmut
    rcases horb with ha | hb
    · left
      have hcard_bij : ∀ (val : ℤ) (hc : (rl.filter fun x => (List.finRange 7).all fun i =>
          decide (pair x (canon8 ⟨i.1, by omega⟩) = val)).length =
          (if val = 0 then 0 else 1)),
          (rl.filter fun x => decide (∀ i : Fin 7, pair x (r i) = val)).length =
            if val = 0 then 0 else 1 := by
        intro val hc
        let p₁ : Vec8 → Bool := fun x => decide (∀ i : Fin 7, pair x (r i) = val)
        let p₂ : Vec8 → Bool := fun x => (List.finRange 7).all fun i =>
          decide (pair x (canon8 ⟨i.1, by omega⟩) = val)
        have hl1 : (rl.filter p₁).length = (rl.toFinset.filter (fun x => p₁ x = true)).card := by
          rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₁)]; congr 1; ext x; simp
        have hl2 : (rl.filter p₂).length = (rl.toFinset.filter (fun x => p₂ x = true)).card := by
          rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₂)]; congr 1; ext x; simp
        rw [hl1, ← hc, hl2]
        refine Finset.card_bij (fun x _ => applyReflList w x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, List.mem_toFinset, p₁, p₂, decide_eq_true_eq,
            List.all_eq_true, List.mem_finRange, true_and] at hx ⊢
          refine ⟨applyReflList_mem_rl hw hx.1, fun i => ?_⟩
          rw [← ha i, applyReflList_preserves_pair hw]; exact hx.2 i
        · intro x _ y _ hxy
          have h := congrArg (applyReflList w.reverse) hxy
          simpa only [applyReflList_inv hw] using h
        · intro y hy
          simp only [Finset.mem_filter, List.mem_toFinset, p₁, p₂, decide_eq_true_eq,
            List.all_eq_true, List.mem_finRange, true_and] at hy ⊢
          refine ⟨applyReflList w.reverse y, ⟨?_, fun i => ?_⟩, applyReflList_inv' hw y⟩
          · have hwrev : ∀ s ∈ w.reverse, s ∈ rl := fun s hs => hw s (List.mem_reverse.mp hs)
            exact applyReflList_mem_rl hwrev hy.1
          · have hp := hy.2 i
            rw [← ha i] at hp
            calc pair (applyReflList w.reverse y) (r i)
                = pair (applyReflList w (applyReflList w.reverse y)) (applyReflList w (r i)) :=
                    (applyReflList_preserves_pair hw _ _).symm
              _ = pair y (applyReflList w (r i)) := by rw [applyReflList_inv' hw]
              _ = val := hp
      refine ⟨hcard_bij 0 ?_, hcard_bij 1 ?_⟩
      · have h0 : (rlV8.filter fun x => (List.finRange 7).all fun i =>
            decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 0)) = [] := canon_7a_empty
        have hmap : (rlV8.filter fun x => (List.finRange 7).all fun i =>
            decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 0)).length =
            (rl.filter fun x => (List.finRange 7).all fun i =>
              decide (pair x (canon8 ⟨i.1, by omega⟩) = 0)).length := by
          unfold rlV8; rw [List.filter_map, List.length_map]; congr 2; funext x
          simp [canon8V8, pairV8_eq]
        rw [← hmap, h0]; rfl
      · have h1 : (rlV8.filter fun x => (List.finRange 7).all fun i =>
            decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 1)) = [canon8V8 7] := ext7_unique_a
        have hmap : (rlV8.filter fun x => (List.finRange 7).all fun i =>
            decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 1)).length =
            (rl.filter fun x => (List.finRange 7).all fun i =>
              decide (pair x (canon8 ⟨i.1, by omega⟩) = 1)).length := by
          unfold rlV8; rw [List.filter_map, List.length_map]; congr 2; funext x
          simp [canon8V8, pairV8_eq]
        rw [← hmap, h1]; rfl
    · right
      have hof : List.ofFn canon7b = [canon8 0, canon8 1, canon8 2, canon8 3, canon8 4, canon8 5, r6b] := rfl
      have ht := refl_transfer_orth_and_dynkin cartanA1 r canon7b w hw hb baseA1 2
        (by simpa [hof] using hA1_7b.1) (by simpa [hof] using hA1_7b.2)
      refine ⟨ht.1, ?_, _, ht.2⟩
      -- 0 extensions for canon7b
      let p₁ : Vec8 → Bool := fun x => decide (∀ i : Fin 7, pair x (r i) = 1)
      let p₂ : Vec8 → Bool := fun x =>
        ((List.finRange 6).all fun i => decide (pair x (canon8 ⟨i.1, by omega⟩) = 1)) &&
        decide (pair x r6b = 1)
      have hl1 : (rl.filter p₁).length = (rl.toFinset.filter (fun x => p₁ x = true)).card := by
        rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₁)]; congr 1; ext x; simp
      have hl2 : (rl.filter p₂).length = (rl.toFinset.filter (fun x => p₂ x = true)).card := by
        rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₂)]; congr 1; ext x; simp
      have h0 : (rl.filter p₂).length = 0 := by
        have hmap : (rlV8.filter fun x =>
            ((List.finRange 6).all fun i => decide (pairV8 x (canon8V8 ⟨i.1, by omega⟩) = 1)) &&
            decide (pairV8 x r6bV8 = 1)).length = (rl.filter p₂).length := by
          unfold rlV8 p₂; rw [List.filter_map, List.length_map]; congr 2; funext x
          simp [canon8V8, r6bV8, pairV8_eq]
        rw [← hmap, ext7_empty_b]; rfl
      rw [hl1, ← h0, hl2]
      refine Finset.card_bij (fun x _ => applyReflList w x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, List.mem_toFinset, p₁, p₂, decide_eq_true_eq,
          Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_and] at hx ⊢
        refine ⟨applyReflList_mem_rl hw hx.1, ⟨fun i => ?_, ?_⟩⟩
        · have hc : canon8 ⟨i.1, by omega⟩ = canon7b ⟨i.1, by omega⟩ := by simp [canon7b, i.isLt]
          rw [hc, ← hb ⟨i.1, by omega⟩, applyReflList_preserves_pair hw]; exact hx.2 _
        · have hc : r6b = canon7b 6 := by simp [canon7b]
          rw [hc, ← hb 6, applyReflList_preserves_pair hw]; exact hx.2 6
      · intro x _ y _ hxy
        have h := congrArg (applyReflList w.reverse) hxy
        simpa only [applyReflList_inv hw] using h
      · intro y hy
        exfalso
        have hmem : y ∈ rl.filter p₂ := by
          rw [List.mem_filter]
          simpa [p₂] using (Finset.mem_filter.mp hy)
        have hlen0 : (rl.filter p₂).length = 0 := h0
        rw [List.length_eq_zero_iff.mp hlen0] at hmem
        exact List.not_mem_nil hmem
  · intro r hr hmut
    obtain ⟨w, hw, ha⟩ := orbit_classification.2.2 r hr hmut
    let p₁ : Vec8 → Bool := fun x => decide (∀ i : Fin 8, pair x (r i) = 0)
    let p₂ : Vec8 → Bool := fun x => (List.finRange 8).all fun i => decide (pair x (canon8 i) = 0)
    have hl1 : (rl.filter p₁).length = (rl.toFinset.filter (fun x => p₁ x = true)).card := by
      rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₁)]; congr 1; ext x; simp
    have hl2 : (rl.filter p₂).length = (rl.toFinset.filter (fun x => p₂ x = true)).card := by
      rw [← List.toFinset_card_of_nodup (rl_nodup.filter p₂)]; congr 1; ext x; simp
    have h0 : (rl.filter p₂).length = 0 := by
      have hmap : (rlV8.filter fun x => (List.finRange 8).all fun i =>
          decide (pairV8 x (canon8V8 i) = 0)).length = (rl.filter p₂).length := by
        unfold rlV8 p₂; rw [List.filter_map, List.length_map]; congr 2; funext x
        simp [canon8V8, pairV8_eq]
      rw [← hmap, canon_8_empty]; rfl
    rw [hl1, ← h0, hl2]
    refine Finset.card_bij (fun x _ => applyReflList w x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, List.mem_toFinset, p₁, p₂, decide_eq_true_eq,
        List.all_eq_true, List.mem_finRange, true_and] at hx ⊢
      refine ⟨applyReflList_mem_rl hw hx.1, fun i => ?_⟩
      rw [← ha i, applyReflList_preserves_pair hw]; exact hx.2 i
    · intro x _ y _ hxy
      have h := congrArg (applyReflList w.reverse) hxy
      simpa only [applyReflList_inv hw] using h
    · intro y hy
      exfalso
      have hmem : y ∈ rl.filter p₂ := by
        rw [List.mem_filter]; simpa [p₂] using Finset.mem_filter.mp hy
      rw [List.length_eq_zero_iff.mp h0] at hmem
      exact List.not_mem_nil hmem

end Physics.Attach.Batch28.EachChiTakesAStorey
"""

with open("Physics/Particles/EachChiTakesAStorey.lean", "w") as out:
    out.write(header + tables + footer)
print("Wrote Physics/Particles/EachChiTakesAStorey.lean")
