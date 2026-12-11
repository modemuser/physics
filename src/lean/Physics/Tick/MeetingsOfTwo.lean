import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ThreeRings

/-!
# Meetings of Two (`MeetingsOfTwo`)

**Records:** CRY-1644
**Shows:**
- Proves the main results (wStepV8_eq, w_slice_0, w_slice_1, w_slice_2, w_slice_3, w_slice_4, w_slice_5, w_slice_6) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.MeetingsOfTwo

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W P1_30 b theta W_pow_30)
open Physics.Tick.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum)

/-- Meeting product at tick `t` between `a` and `b`: `⟨W^t a, b⟩`. -/
def meetAt (a b : Vec8) (t : Fin 30) : ℤ :=
  pair ((W ^ t.1) *ᵥ a) b

private def wStepV8 (v : V8) : V8 :=
  ⟨-v.x1 - 2 * v.x2 + v.x3 + v.x4,
   -3 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x4,
   v.x0 - 3 * v.x1 - 4 * v.x2 + 3 * v.x3 + v.x4,
   -5 * v.x1 - 5 * v.x2 + 5 * v.x3 + v.x4,
   -4 * v.x1 - 4 * v.x2 + 4 * v.x3 + v.x5,
   -3 * v.x1 - 3 * v.x2 + 3 * v.x3 + v.x6,
   -2 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x7,
   -v.x1 - v.x2 + v.x3⟩

private lemma wStepV8_eq (v : Vec8) : wStepV8 (toV8 v) = toV8 (W *ᵥ v) := by
  have hW : ∀ i : Fin 8, ∀ j : Fin 8, W i j =
      (!![0, -1, -2, 1, 1, 0, 0, 0;
          0, -3, -2, 2, 1, 0, 0, 0;
          1, -3, -4, 3, 1, 0, 0, 0;
          0, -5, -5, 5, 1, 0, 0, 0;
          0, -4, -4, 4, 0, 1, 0, 0;
          0, -3, -3, 3, 0, 0, 1, 0;
          0, -2, -2, 2, 0, 0, 0, 1;
          0, -1, -1, 1, 0, 0, 0, 0] : Mat8) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [wStepV8, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hW]
  congr 1 <;> norm_num <;> ring

private def rlV8 : List V8 := rl.map toV8
private def e8RlV8 : List V8 := rl.map (fun r => toV8 (E8 *ᵥ r))

private lemma w_slice_0 : ((rlV8.drop 0).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel
private lemma w_slice_1 : ((rlV8.drop 30).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel
private lemma w_slice_2 : ((rlV8.drop 60).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel
private lemma w_slice_3 : ((rlV8.drop 90).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel
private lemma w_slice_4 : ((rlV8.drop 120).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel
private lemma w_slice_5 : ((rlV8.drop 150).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel
private lemma w_slice_6 : ((rlV8.drop 180).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel
private lemma w_slice_7 : ((rlV8.drop 210).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by decide +kernel

private lemma rl_W_closed_fast :
    rlV8.all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by
  rw [List.all_eq_true]
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hlen : rlV8.length = 240 := by decide +kernel
  rw [hlen] at hi
  have hslice : ((rlV8.drop (30 * (i / 30))).take 30).all (fun u => decide (wStepV8 u ∈ rlV8)) = true := by
    have hsplit : i / 30 = 0 ∨ i / 30 = 1 ∨ i / 30 = 2 ∨ i / 30 = 3 ∨
        i / 30 = 4 ∨ i / 30 = 5 ∨ i / 30 = 6 ∨ i / 30 = 7 := by omega
    rcases hsplit with h | h | h | h | h | h | h | h <;> rw [h]
    · exact w_slice_0
    · exact w_slice_1
    · exact w_slice_2
    · exact w_slice_3
    · exact w_slice_4
    · exact w_slice_5
    · exact w_slice_6
    · exact w_slice_7
  have h2 : i % 30 < ((rlV8.drop (30 * (i / 30))).take 30).length := by
    simp [List.length_take, List.length_drop, hlen]; omega
  have hm := List.getElem_mem h2
  have h1 : i = 30 * (i / 30) + i % 30 := by omega
  simp only [List.getElem_take, List.getElem_drop, ← h1] at hm
  exact List.all_eq_true.mp hslice _ hm

private def rowPairOkV8 (u : V8) : Bool :=
  e8RlV8.all (fun ev =>
    let p := dotV8 u ev
    decide (-2 ≤ p ∧ p ≤ 2))

private lemma rlV8_len : rlV8.length = 240 := by decide +kernel

private lemma pair_slice_0 : ((rlV8.drop 0).take 30).all rowPairOkV8 = true := by decide +kernel
private lemma pair_slice_1 : ((rlV8.drop 30).take 30).all rowPairOkV8 = true := by decide +kernel
private lemma pair_slice_2 : ((rlV8.drop 60).take 30).all rowPairOkV8 = true := by decide +kernel
private lemma pair_slice_3 : ((rlV8.drop 90).take 30).all rowPairOkV8 = true := by decide +kernel
private lemma pair_slice_4 : ((rlV8.drop 120).take 30).all rowPairOkV8 = true := by decide +kernel
private lemma pair_slice_5 : ((rlV8.drop 150).take 30).all rowPairOkV8 = true := by decide +kernel
private lemma pair_slice_6 : ((rlV8.drop 180).take 30).all rowPairOkV8 = true := by decide +kernel
private lemma pair_slice_7 : ((rlV8.drop 210).take 30).all rowPairOkV8 = true := by decide +kernel

private lemma rl_pair_bounds_fast :
    rlV8.all rowPairOkV8 = true := by
  rw [List.all_eq_true]
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  rw [rlV8_len] at hi
  have hslice : ((rlV8.drop (30 * (i / 30))).take 30).all rowPairOkV8 = true := by
    have hsplit : i / 30 = 0 ∨ i / 30 = 1 ∨ i / 30 = 2 ∨ i / 30 = 3 ∨
        i / 30 = 4 ∨ i / 30 = 5 ∨ i / 30 = 6 ∨ i / 30 = 7 := by omega
    rcases hsplit with h | h | h | h | h | h | h | h <;> rw [h]
    · exact pair_slice_0
    · exact pair_slice_1
    · exact pair_slice_2
    · exact pair_slice_3
    · exact pair_slice_4
    · exact pair_slice_5
    · exact pair_slice_6
    · exact pair_slice_7
  have hm : rlV8[i] ∈ (rlV8.drop (30 * (i / 30))).take 30 := by
    have h1 : i = 30 * (i / 30) + i % 30 := by omega
    have h2 : i % 30 < ((rlV8.drop (30 * (i / 30))).take 30).length := by
      simp [List.length_take, List.length_drop, rlV8_len]; omega
    have hm0 := List.getElem_mem h2
    simp only [List.getElem_take, List.getElem_drop, ← h1] at hm0
    exact hm0
  exact List.all_eq_true.mp hslice _ hm

private lemma dotV8_toV8 (a b : Vec8) : dotV8 (toV8 a) (toV8 b) = a ⬝ᵥ b := by
  simp only [dotV8, toV8, dotProduct, Fin.sum_univ_eight]

private lemma sum_W_pow_eq_P1_30 :
    (∑ t : Fin 30, W ^ t.1) = P1_30 := by
  decide +kernel

/-- Outward day vector `bDay = -b = ![3, 6, 8, 15, 10, 6, 3, 1]` with `daySum r = pair r bDay`. -/
def bDay : Vec8 := -b

private lemma P1_30_eq_outer :
    P1_30 = Matrix.of (fun i j : Fin 8 => bDay i * (E8 *ᵥ bDay) j) := by
  decide +kernel

private lemma ofV8_toV8_d1 (v : Vec8) : ofV8 (toV8 v) = v := by
  funext i; fin_cases i <;> rfl

lemma W_mulVec_mem_rl {a : Vec8} (ha : a ∈ rl) : (W *ᵥ a) ∈ rl := by
  have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp rl_W_closed_fast (toV8 a)
    (List.mem_map.mpr ⟨a, ha, rfl⟩))
  rw [wStepV8_eq, rlV8, List.mem_map] at h1
  obtain ⟨u, hu, hue⟩ := h1
  have hua : u = W *ᵥ a := by
    have := congrArg ofV8 hue
    rwa [ofV8_toV8_d1, ofV8_toV8_d1] at this
  rwa [← hua]

lemma W_pow_mulVec_mem_rl {a : Vec8} (ha : a ∈ rl) (t : ℕ) : ((W ^ t) *ᵥ a) ∈ rl := by
  induction t with
  | zero => simp [ha]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact W_mulVec_mem_rl ih

private lemma pair_symm_d1 (x y : Vec8) : x ⬝ᵥ (E8 *ᵥ y) = y ⬝ᵥ (E8 *ᵥ x) := by
  have hE8T : E8ᵀ = E8 := by decide
  calc x ⬝ᵥ (E8 *ᵥ y) = (x ᵥ* E8) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (x ᵥ* E8ᵀ) ⬝ᵥ y := by rw [hE8T]
    _ = (E8 *ᵥ x) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
    _ = y ⬝ᵥ (E8 *ᵥ x) := by rw [dotProduct_comm]

/-- **Main theorem (`D1`, `CRY-1562`, `CRY-1573`, `CRY-1565`):**
    1. `∑ t : Fin 30, W ^ t.1 = Matrix.of (fun i j => bDay i * (E8 *ᵥ bDay) j)`.
    2. For all `a, b : Vec8`, `∑ t : Fin 30, meetAt a b t = daySum a * daySum b`.
    3. For all `a, b ∈ rl` and all `t : Fin 30`, `-2 ≤ meetAt a b t ∧ meetAt a b t ≤ 2`. -/
theorem meetings_of_two :
    (∑ t : Fin 30, W ^ t.1) = Matrix.of (fun i j : Fin 8 => bDay i * (E8 *ᵥ bDay) j) ∧
    (∀ a b : Vec8, ∑ t : Fin 30, meetAt a b t = daySum a * daySum b) ∧
    (∀ a ∈ rl, ∀ b ∈ rl, ∀ t : Fin 30, -2 ≤ meetAt a b t ∧ meetAt a b t ≤ 2) := by
  have hsumW : (∑ t : Fin 30, W ^ t.1) = Matrix.of (fun i j : Fin 8 => bDay i * (E8 *ᵥ bDay) j) :=
    sum_W_pow_eq_P1_30.trans P1_30_eq_outer
  refine ⟨hsumW, ?_, ?_⟩
  · intro a b0
    simp only [meetAt, pair]
    have hlin : (∑ t : Fin 30, ((W ^ t.1) *ᵥ a) ⬝ᵥ (E8 *ᵥ b0)) =
        ((∑ t : Fin 30, W ^ t.1) *ᵥ a) ⬝ᵥ (E8 *ᵥ b0) := by
      simp only [dotProduct, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hlin, hsumW]
    have hday : daySum a = ∑ j : Fin 8, (E8 *ᵥ bDay) j * a j := by
      unfold daySum pair bDay
      rw [dotProduct_comm]
      simp only [dotProduct, Matrix.mulVec_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have houter : (Matrix.of (fun i j : Fin 8 => bDay i * (E8 *ᵥ bDay) j) *ᵥ a) =
        daySum a • bDay := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      change (∑ j : Fin 8, bDay i * (E8 *ᵥ bDay) j * a j) = (daySum a • bDay) i
      simp only [Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← hday, mul_comm]
    rw [houter, smul_dotProduct]
    have hb2 : bDay ⬝ᵥ (E8 *ᵥ b0) = daySum b0 := by
      unfold daySum pair bDay
      rw [neg_dotProduct, pair_symm_d1]
    rw [smul_eq_mul, hb2]
  · intro a ha b0 hb0 t
    have hwt : (W ^ t.1) *ᵥ a ∈ rl := W_pow_mulVec_mem_rl ha t.1
    have hpair := List.all_eq_true.mp rl_pair_bounds_fast (toV8 ((W ^ t.1) *ᵥ a))
      (List.mem_map.mpr ⟨_, hwt, rfl⟩)
    unfold rowPairOkV8 at hpair
    have hpb := decide_eq_true_eq.mp (List.all_eq_true.mp hpair (toV8 (E8 *ᵥ b0))
      (List.mem_map.mpr ⟨b0, hb0, rfl⟩))
    rw [dotV8_toV8] at hpb
    exact hpb

end Physics.Tick.MeetingsOfTwo
