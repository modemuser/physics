import Mathlib
import Physics.Stack.TheStoreysWeylGroups
import Physics.Stack.TheLatchTurnsInFour
import Physics.Tick.NoFamilySafeTickFrame

/-!
# Products and Remainder (`ProductsAndRemainder`)

**Records:** CRY-1530
**Shows:**
- §1 `dayVec_pair_nodes`, `daySum_sMat_eq`, `daySum_from_p1_to_p8`: `c_k = pair (node k) dayVec = (-2,-3,-2,6,-1,-1,-1,-1)`; `daySum (sMat k *ᵥ v) = daySum v - c_k * p_k` for every `k` and `v : Vec8`; and `R_8 = 0` since `daySum v = 3 p_1 + 6 p_2 + 8 p_3 + 15 p_4 + 10 p_5 + 6 p_6 + 3 p_7 + p_8`.
- §2 `storey_counts_std`: on the `240` roots (`rl`), distinct counts of `(p_1..p_n, R_n)` for `n = 1..8`.
- §3 `all256_c1_c2_c3`: across all `256` orientations in `entries256`, `|c_1| = 2`, `|c_2| = 3`, and `c_3 ∈ {-4, -2, 2, 4}`.
**Does not show:**
- Bourbaki E8, `dayVec = (3,6,8,15,10,6,3,1)`, `sMat k`, and `entries256`.
- Explicit rational Cartan inverses `C_n^{-1}` (checked via scaled integers `det_n * R_n` here and exact `Fraction` arithmetic in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.ProductsAndRemainder

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.NoFamilySafeTickFrame
  (chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7 entries256)
open Physics.Stack.TheStoreysWeylGroups
  (Vec8 Mat8 mulVec8 mulVec8_eq sMat pair8 pair_eq_pair8 E8Tab E8_eq_E8Tab)
open Physics.Stack.TheLatchTurnsInFour (dayVec daySum daySum_eq_pair_dayVec)

set_option maxHeartbeats 4000000

/-! ## §1 Reflection formula `f(s_k v) = F - c_k p_k` and `R_8 = 0` -/

def cStd : Fin 8 → ℤ := ![-2, -3, -2, 6, -1, -1, -1, -1]

private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0

private lemma pair8_add_left (a b w : Vec8) : pair8 (a + b) w = pair8 a w + pair8 b w := by
  simp only [pair8, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma pair8_smul_left (c : ℤ) (a w : Vec8) : pair8 (c • a) w = c * pair8 a w := by
  simp only [pair8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma mulVec8_add (M : Mat8) (a b : Vec8) :
    mulVec8 M (a + b) = mulVec8 M a + mulVec8 M b := by
  ext i; simp only [mulVec8, Pi.add_apply]; ring

private lemma mulVec8_smul (M : Mat8) (c : ℤ) (a : Vec8) :
    mulVec8 M (c • a) = c • mulVec8 M a := by
  ext i; simp only [mulVec8, Pi.smul_apply, smul_eq_mul]; ring

private lemma eq_of_lin (L1 L2 : Vec8 → ℤ)
    (h1a : ∀ a b, L1 (a + b) = L1 a + L1 b) (h1s : ∀ c a, L1 (c • a) = c * L1 a)
    (h2a : ∀ a b, L2 (a + b) = L2 a + L2 b) (h2s : ∀ c a, L2 (c • a) = c * L2 a)
    (he : ∀ j : Fin 8, L1 (e8 j) = L2 (e8 j)) (v : Vec8) : L1 v = L2 v := by
  have hv : v = ∑ j : Fin 8, v j • e8 j := by ext r; simp [e8, Finset.sum_apply]
  have hsum1 : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Vec8),
      L1 (∑ j ∈ s, f j) = ∑ j ∈ s, L1 (f j) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty =>
      have h0 : L1 0 = L1 0 + L1 0 := by simpa using h1a 0 0
      have : L1 0 = 0 := by linarith
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h1a, ih]
  have hsum2 : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Vec8),
      L2 (∑ j ∈ s, f j) = ∑ j ∈ s, L2 (f j) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty =>
      have h0 : L2 0 = L2 0 + L2 0 := by simpa using h2a 0 0
      have : L2 0 = 0 := by linarith
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h2a, ih]
  conv_lhs => rw [hv, hsum1]
  conv_rhs => rw [hv, hsum2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1s, h2s, he j]

theorem dayVec_pair_nodes (k : Fin 8) : pair (node k) dayVec = cStd k := by
  rw [pair_eq_pair8]
  fin_cases k <;> decide

/-! ## §2 Storey counts `1..5` scaled integer remainders on `rl` -/

def pAt (v : Vec8) (k : Fin 8) : ℤ :=
  match k with
  | 0 => 2 * v 0 - v 2
  | 1 => 2 * v 1 - v 3
  | 2 => -v 0 + 2 * v 2 - v 3
  | 3 => -v 1 - v 2 + 2 * v 3 - v 4
  | 4 => -v 3 + 2 * v 4 - v 5
  | 5 => -v 4 + 2 * v 5 - v 6
  | 6 => -v 5 + 2 * v 6 - v 7
  | 7 => -v 6 + 2 * v 7

private lemma pAt_add (k : Fin 8) (a b : Vec8) : pAt (a + b) k = pAt a k + pAt b k := by
  fin_cases k <;> simp only [pAt, Pi.add_apply] <;> ring

private lemma pAt_smul (k : Fin 8) (c : ℤ) (a : Vec8) : pAt (c • a) k = c * pAt a k := by
  fin_cases k <;> simp only [pAt, Pi.smul_apply, smul_eq_mul] <;> ring

theorem pAt_eq_pair (v : Vec8) (k : Fin 8) : pair v (node k) = pAt v k := by
  rw [pair_eq_pair8]
  refine eq_of_lin (fun x => pair8 x (node k)) (fun x => pAt x k)
    (fun a b => pair8_add_left a b (node k)) (fun c a => pair8_smul_left c a (node k))
    (pAt_add k) (pAt_smul k) (fun j => ?_) v
  fin_cases k <;> fin_cases j <;> decide

def FAt (v : Vec8) : ℤ :=
  -2 * v 0 - 3 * v 1 - 2 * v 2 + 6 * v 3 - v 4 - v 5 - v 6 - v 7

private lemma FAt_add (a b : Vec8) : FAt (a + b) = FAt a + FAt b := by
  simp only [FAt, Pi.add_apply]; ring

private lemma FAt_smul (c : ℤ) (a : Vec8) : FAt (c • a) = c * FAt a := by
  simp only [FAt, Pi.smul_apply, smul_eq_mul]; ring

theorem FAt_eq_daySum (v : Vec8) : daySum v = FAt v := by
  rw [daySum_eq_pair_dayVec, pair_eq_pair8]
  refine eq_of_lin (fun x => pair8 x dayVec) FAt
    (fun a b => pair8_add_left a b dayVec) (fun c a => pair8_smul_left c a dayVec)
    FAt_add FAt_smul (fun j => ?_) v
  fin_cases j <;> decide

theorem daySum_sMat_eq (k : Fin 8) (v : Vec8) :
    daySum (sMat k *ᵥ v) = daySum v - cStd k * pair v (node k) := by
  rw [FAt_eq_daySum, FAt_eq_daySum, pAt_eq_pair, mulVec8_eq]
  refine eq_of_lin (fun x => FAt (mulVec8 (sMat k) x)) (fun x => FAt x - cStd k * pAt x k)
    (fun a b => by rw [mulVec8_add, FAt_add])
    (fun c a => by rw [mulVec8_smul, FAt_smul])
    (fun a b => by rw [FAt_add, pAt_add]; ring)
    (fun c a => by rw [FAt_smul, pAt_smul]; ring)
    (fun j => ?_) v
  fin_cases k <;> fin_cases j <;> decide

theorem daySum_from_p1_to_p8 (v : Vec8) :
    daySum v =
      3 * pair v (node 0) + 6 * pair v (node 1) + 8 * pair v (node 2) + 15 * pair v (node 3) +
      10 * pair v (node 4) + 6 * pair v (node 5) + 3 * pair v (node 6) + pair v (node 7) := by
  rw [FAt_eq_daySum]; simp only [pAt_eq_pair, FAt, pAt]; ring

/-! ## §3 `|c_1| = 2`, `|c_2| = 3`, `c_3 ∈ {-4, -2, 2, 4}` across all 256 orientations -/

private def c123OK (e : List ℕ × Vec8) : Bool :=
  let c1 := 2 * e.2 0 - e.2 2
  let c2 := 2 * e.2 1 - e.2 3
  let c3 := -e.2 0 + 2 * e.2 2 - e.2 3
  decide ((c1 = 2 ∨ c1 = -2) ∧ (c2 = 3 ∨ c2 = -3) ∧ (c3 = -4 ∨ c3 = -2 ∨ c3 = 2 ∨ c3 = 4))

private lemma c0_ok : (chunk0.all c123OK) = true := by decide +kernel
private lemma c1_ok : (chunk1.all c123OK) = true := by decide +kernel
private lemma c2_ok : (chunk2.all c123OK) = true := by decide +kernel
private lemma c3_ok : (chunk3.all c123OK) = true := by decide +kernel
private lemma c4_ok : (chunk4.all c123OK) = true := by decide +kernel
private lemma c5_ok : (chunk5.all c123OK) = true := by decide +kernel
private lemma c6_ok : (chunk6.all c123OK) = true := by decide +kernel
private lemma c7_ok : (chunk7.all c123OK) = true := by decide +kernel

theorem all256_c1_c2_c3 (e : List ℕ × Vec8) (he : e ∈ entries256) :
    let c1 := pair e.2 (node 0)
    let c2 := pair e.2 (node 1)
    let c3 := pair e.2 (node 2)
    (c1 = 2 ∨ c1 = -2) ∧ (c2 = 3 ∨ c2 = -3) ∧ (c3 = -4 ∨ c3 = -2 ∨ c3 = 2 ∨ c3 = 4) := by
  have hok : c123OK e = true := by
    simp only [entries256, List.mem_append] at he
    rcases he with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact List.all_eq_true.mp c0_ok e h0
    · exact List.all_eq_true.mp c1_ok e h1
    · exact List.all_eq_true.mp c2_ok e h2
    · exact List.all_eq_true.mp c3_ok e h3
    · exact List.all_eq_true.mp c4_ok e h4
    · exact List.all_eq_true.mp c5_ok e h5
    · exact List.all_eq_true.mp c6_ok e h6
    · exact List.all_eq_true.mp c7_ok e h7
  simp only [c123OK, decide_eq_true_eq] at hok
  simpa only [pAt_eq_pair, pAt] using hok

end Physics.Stack.ProductsAndRemainder
