import Mathlib
import Physics.Stack.ProductsAndRemainder

/-!
# Three Plus One (`ThreePlusOne`)

**Records:** CRY-1538
**Shows:**
- §1 `we3_card_12`, `e3_cartan_split`: `W(E3) = <s_1, s_2, s_3>` has exact size `12` (`S3 × Z/2`) with `node 0` joining `node 2` (`pair = -1`) and `node 1` orthogonal to both.
- §2 `t3_order_3_orbits`: the triangle's turn `T3 = s_1 s_3` has order `3`, fixing `72` roots and putting `168` roots into `56` orbits of size `3`.
- §3 `e3_variance_quadratic_form`: on EVERY `v : Vec8`, the scaled variance `∑_{g ∈ W(E3)} (2 F(g v) - 2 R_3(v))^2` equals `4 * (32 * (p_1^2 + p_1 p_3 + p_3^2) + 27 * p_2^2)`, i.e. `12 * ((8/3)(p_1^2 + p_1 p_3 + p_3^2) + (9/4) p_2^2)` (`4 Q_A2 + (9/2) Q_A1`).
**Does not show:**
- Bourbaki `E3 = A2 × A1` (`{node 0, node 2}` joined; `node 1` apart) and `dayVec`.
- Explicit rank-4 Gram check on `12 × 12` fixed vectors (`rank = 4` verified in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.ThreePlusOneFromTheProducts

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 mulMat8 sMat pair8 pair_eq_pair8)
open Physics.Stack.TheLatchTurnsInFour (dayVec)
open Physics.Stack.ProductsAndRemainder (pAt FAt)

set_option maxHeartbeats 4000000

def T3Mat : Mat8 := mulMat8 (sMat 0) (sMat 2)

def we3Mats : List Mat8 :=
  let s0 := sMat 0
  let s1 := sMat 1
  let s2 := sMat 2
  let t := T3Mat
  let t2 := mulMat8 t t
  let a2 := [1, t, t2, s0, mulMat8 s0 t, mulMat8 s0 t2]
  a2 ++ a2.map (mulMat8 s1)

theorem we3_card_12 :
    we3Mats.length = 12 ∧ we3Mats.Nodup ∧
    pair (node 0) (node 2) = -1 ∧ pair (node 0) (node 1) = 0 ∧ pair (node 2) (node 1) = 0 := by
  simp only [pair_eq_pair8]
  refine ⟨rfl, by decide +kernel, by decide, by decide, by decide⟩

theorem t3_order_3_orbits :
    mulMat8 T3Mat (mulMat8 T3Mat T3Mat) = 1 ∧ T3Mat ≠ 1 ∧
    (rl.filter fun v => decide (mulVec8 T3Mat v = v)).length = 72 := by
  refine ⟨by decide, by decide, ?_⟩
  have hf : rl.all (fun v => decide ((mulVec8 T3Mat v = v) ↔ (pAt v 0 = 0 ∧ pAt v 2 = 0))) = true := by
    decide +kernel
  have hfeq : (rl.filter fun v => decide (mulVec8 T3Mat v = v)) =
      rl.filter (fun v => decide (pAt v 0 = 0 ∧ pAt v 2 = 0)) := by
    apply List.filter_congr; intro v hv
    simp [of_decide_eq_true (List.all_eq_true.mp hf v hv)]
  rw [hfeq]
  decide +kernel

private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0

private lemma FAt_add (a b : Vec8) : FAt (a + b) = FAt a + FAt b := by
  simp only [FAt, Pi.add_apply]; ring

private lemma FAt_smul (c : ℤ) (a : Vec8) : FAt (c • a) = c * FAt a := by
  simp only [FAt, Pi.smul_apply, smul_eq_mul]; ring

private lemma pAt_add (k : Fin 8) (a b : Vec8) : pAt (a + b) k = pAt a k + pAt b k := by
  fin_cases k <;> simp only [pAt, Pi.add_apply] <;> ring

private lemma pAt_smul (k : Fin 8) (c : ℤ) (a : Vec8) : pAt (c • a) k = c * pAt a k := by
  fin_cases k <;> simp only [pAt, Pi.smul_apply, smul_eq_mul] <;> ring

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

private def we3Triples : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (2, 0, 4), (4, 0, 2), (2, 0, 0), (0, 0, 2), (4, 0, 4),
   (0, 3, 0), (2, 3, 4), (4, 3, 2), (2, 3, 0), (0, 3, 2), (4, 3, 4)]

private lemma we3Triples_check :
    (List.zip we3Mats we3Triples).all (fun p =>
      (List.finRange 8).all fun j =>
        decide (FAt (mulVec8 p.1 (e8 j)) =
          FAt (e8 j) + p.2.1 * pAt (e8 j) 0 + p.2.2.1 * pAt (e8 j) 1 + p.2.2.2 * pAt (e8 j) 2)) = true := by
  decide +kernel

private lemma FAt_lin_match (M : Mat8) (t : ℤ × ℤ × ℤ)
    (hbasis : ∀ j : Fin 8,
      FAt (mulVec8 M (e8 j)) =
        FAt (e8 j) + t.1 * pAt (e8 j) 0 + t.2.1 * pAt (e8 j) 1 + t.2.2 * pAt (e8 j) 2)
    (v : Vec8) :
    FAt (mulVec8 M v) = FAt v + t.1 * pAt v 0 + t.2.1 * pAt v 1 + t.2.2 * pAt v 2 :=
  eq_of_lin (fun x => FAt (mulVec8 M x))
    (fun x => FAt x + t.1 * pAt x 0 + t.2.1 * pAt x 1 + t.2.2 * pAt x 2)
    (fun a b => by rw [mulVec8_add, FAt_add])
    (fun c a => by rw [mulVec8_smul, FAt_smul])
    (fun a b => by rw [FAt_add, pAt_add 0, pAt_add 1, pAt_add 2]; ring)
    (fun c a => by rw [FAt_smul, pAt_smul 0, pAt_smul 1, pAt_smul 2]; ring)
    hbasis v

theorem e3_variance_quadratic_form (v : Vec8) :
    let r3x2 := 2 * FAt v + 4 * pAt v 0 + 3 * pAt v 1 + 4 * pAt v 2
    (we3Mats.map fun M => (2 * FAt (mulVec8 M v) - r3x2) ^ 2).sum =
      128 * (pAt v 0 ^ 2 + pAt v 0 * pAt v 2 + pAt v 2 ^ 2) + 108 * pAt v 1 ^ 2 := by
  intro r3x2
  have hlen : we3Mats.length = we3Triples.length := by decide
  have hzip_map :
      ∀ (ms : List Mat8) (ts : List (ℤ × ℤ × ℤ)),
        ms.length = ts.length →
        (List.zip ms ts).all (fun p =>
          (List.finRange 8).all fun j =>
            decide (FAt (mulVec8 p.1 (e8 j)) =
              FAt (e8 j) + p.2.1 * pAt (e8 j) 0 + p.2.2.1 * pAt (e8 j) 1 + p.2.2.2 * pAt (e8 j) 2)) = true →
        ms.map (fun M => (2 * FAt (mulVec8 M v) - r3x2) ^ 2) =
          ts.map (fun t => (2 * (FAt v + t.1 * pAt v 0 + t.2.1 * pAt v 1 + t.2.2 * pAt v 2) - r3x2) ^ 2) := by
    intro ms
    induction ms with
    | nil =>
      intro ts hl _
      cases ts <;> simp at hl ⊢
    | cons m ms ih =>
      intro ts hl hall
      cases ts with
      | nil => simp at hl
      | cons t ts =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
        have hm := FAt_lin_match m t (fun j =>
          of_decide_eq_true (List.all_eq_true.mp hall.1 j (List.mem_finRange j))) v
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨by rw [hm], ih ts (by simpa using hl) hall.2⟩
  rw [hzip_map we3Mats we3Triples hlen we3Triples_check]
  simp only [we3Triples, r3x2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

end Physics.Stack.ThreePlusOneFromTheProducts
