import Mathlib
import Physics.Tick.WhatStaysPut

/-!
# All Bit Sequences Differ (`AllBitSequencesDiffer`)

**Records:** CRY-1480
**Shows:**
- §1 `all_bit_sequences_differ`: the `240` bit sequences `(bit α 0, ..., bit α 29)` of `α ∈ rl` are pairwise distinct (`eraseDups.length = 240`).
- §2 `bit_shift_by_W`: for every `α : Vec8` and every `t : ℕ`, `bit (W *ᵥ α) t = bit α ((t + 1) % 30)` — on a `W`-ring, the bit sequence of `W α` is the bit sequence of `α` shifted by one tick.
**Does not show:**
- Bourbaki E8, `W` (`TickIsThreeClocks.W`, `W_pow_30`), `theta`, `rl` (`240` roots).
- Classification of the `23` `W`-rings (see `sims/earlier stage/F8_TheSquare/` and Part Q).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.AllBitSequencesDiffer

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W_pow_30 theta)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.TheOppositeIsTheSameTurn
open Physics.Tick.WhatStaysPut

set_option maxHeartbeats 4000000

def bitSeq (α : Vec8) : List ℤ :=
  (List.range 30).map fun t => bit α t

private abbrev T8 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def toT8 (v : Vec8) : T8 := (v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7)

private def dotT8 (a b : T8) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2.1 * b.2.2.2.1 +
  a.2.2.2.2.1 * b.2.2.2.2.1 + a.2.2.2.2.2.1 * b.2.2.2.2.2.1 +
  a.2.2.2.2.2.2.1 * b.2.2.2.2.2.2.1 + a.2.2.2.2.2.2.2 * b.2.2.2.2.2.2.2

private def bitFast (α : Vec8) (t : ℕ) : ℤ :=
  pair8 (mulVec8 ((W ^ (t + 1))) α) theta

private def basisRows30Go : ℕ → Mat8 → List T8
  | 0, _ => []
  | n + 1, M =>
    let nxt := mulMat8 W M
    let r : T8 :=
      (pair8 (nxt *ᵥ node 0) theta, pair8 (nxt *ᵥ node 1) theta,
       pair8 (nxt *ᵥ node 2) theta, pair8 (nxt *ᵥ node 3) theta,
       pair8 (nxt *ᵥ node 4) theta, pair8 (nxt *ᵥ node 5) theta,
       pair8 (nxt *ᵥ node 6) theta, pair8 (nxt *ᵥ node 7) theta)
    r :: basisRows30Go n nxt

-- Precomputed 30 rows using W-power iteration once on the 8 basis vectors
private def basisRows30 : List T8 := basisRows30Go 30 1

private lemma pair_mulVec_linear (N : Mat8) (α : Vec8) :
    pair (N *ᵥ α) theta = ∑ c : Fin 8, α c * pair (N *ᵥ node c) theta := by
  have hdec : α = ∑ c : Fin 8, α c • node c := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, node, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hdec]
  induction (Finset.univ : Finset (Fin 8)) using Finset.induction_on with
  | empty => simp [pair]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hadd : ∀ u v : Vec8, pair (u + v) theta = pair u theta + pair v theta := fun u v => by
      simp only [pair, add_dotProduct]
    have hsm : ∀ (c : ℤ) (u : Vec8), pair (c • u) theta = c * pair u theta := fun c u => by
      simp only [pair, smul_dotProduct, smul_eq_mul]
    rw [hadd, hsm, ih]

private lemma bit_eq_basisRows30 (α : Vec8) :
    bitSeq α = basisRows30.map (dotT8 (toT8 α)) := by
  have hgo : ∀ (k : ℕ) (M : Mat8),
      (List.range k).map (fun i =>
        pair ((W ^ (i + 1)) *ᵥ (M *ᵥ α)) theta) =
      (basisRows30Go k M).map (dotT8 (toT8 α)) := by
    intro k
    induction k with
    | zero => intro M; rfl
    | succ n ih =>
      intro M
      rw [List.range_succ_eq_map, List.map_cons, basisRows30Go, List.map_cons]
      congr 1
      · rw [zero_add, pow_one, Matrix.mulVec_mulVec, pair_mulVec_linear (W * M) α]
        simp only [Fin.sum_univ_eight, dotT8, toT8, pair_eq_pair8, ← mulMat8_eq]
      · have hsh : (List.map (Nat.succ) (List.range n)).map
            (fun i => pair ((W ^ (i + 1)) *ᵥ (M *ᵥ α)) theta) =
            (List.range n).map (fun i => pair ((W ^ (i + 1)) *ᵥ ((mulMat8 W M) *ᵥ α)) theta) := by
          rw [List.map_map]
          refine List.map_congr_left fun i _ => ?_
          dsimp [Function.comp_def]
          simp only [← mulMat8_eq, Matrix.mulVec_mulVec, pow_succ, Matrix.mul_assoc]
        rw [hsh]
        exact ih (mulMat8 W M)
  simpa [bitSeq, bit, basisRows30] using hgo 30 1

theorem all_bit_sequences_differ : (rl.map bitSeq).eraseDups.length = 240 := by
  have hrw : rl.map bitSeq = (rl.map toT8).map fun u => basisRows30.map (dotT8 u) := by
    rw [List.map_map]
    refine List.map_congr_left fun α _ => ?_
    exact bit_eq_basisRows30 α
  rw [hrw]
  decide +kernel

private lemma W_pow_mod30 (k : ℕ) : W ^ (k % 30) = W ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 30]
  rw [pow_add, pow_mul, W_pow_30, one_pow, one_mul]

theorem bit_shift_by_W (α : Vec8) (t : ℕ) : bit (W *ᵥ α) t = bit α ((t + 1) % 30) := by
  unfold bit
  rw [Matrix.mulVec_mulVec, ← pow_succ, ← W_pow_mod30 (t + 1 + 1)]
  have hm : (t + 1 + 1) % 30 = ((t + 1) % 30 + 1) % 30 := by omega
  rw [hm, W_pow_mod30 ((t + 1) % 30 + 1)]

end Physics.Tick.AllBitSequencesDiffer
