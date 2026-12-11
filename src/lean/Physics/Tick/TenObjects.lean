import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The tick as a permutation of ten objects (`A10a TenObjectsFixed` (repaired header copy of `earlier stage/TenObjects`))

**Records:** CRY-1078, CRY-1124
**Shows:**
- `ten_objects_gram`: `⟨5 cS_i, 5 cS_j⟩ = 25 δ - 5`, `⟨5 cT_a, 5 cT_b⟩ = 25 δ - 5`, `⟨5 cS_i, 5 cT_a⟩ = 0`, and `∑ cS_i = 0`, `∑ cT_a = 0`.
- `a4_pairs_20_20`: the `20` differences `cS_i - cS_j` and `20` differences `cT_a - cT_b` lie in `rl`, are pairwise distinct, and are fixed by `W^6` (still) / killed by `Φ_5(W)` (turning).
- `all_240_ten_objects`: the `20 + 20 + 200` list (`all240Ten`) has length `240`, no duplicates, and matches `rl` (`20 + 20 + 200 = 240`).
- `W_perm_ten_objects`: `W *ᵥ (5 cS_i) = 5 cS_{pS i}` with `pS = ![1, 2, 0, 4, 3]` (`(3)(2)`), and `W *ᵥ (5 cT_a) = 5 cT_{pT a}` with `pT = ![1, 2, 3, 4, 0]` (`(5)`).
- `pi10_order_30`, `W_induced_on_240`: `pi10` has exact order `30` on `Fin 10`, and for every `r ∈ rl` and every object `obj_k` (`k : Fin 10`), `⟨W *ᵥ r, obj_{pi10 k}⟩ = ⟨r, obj_k⟩`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`.
- Transcribed `fiveCS` (`5 • cS_i`) and `fiveCT` (`5 • cT_a`) from `sims/run1851/run.py` (via `sims/earlier stage/DataDump/dump.py`); Lean checks every identity directly.
- Outward reflection order only (`TickIsThreeClocks.W`).
- The representation reading of the `200` as `(5, 10̄) + ...` of `CRY-975` beyond the `200` count.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TenObjects

set_option maxHeartbeats 2000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W2 W6)

def fiveCS : Fin 5 → Fin 8 → ℤ
  | 0 => ![6, 7, 11, 15, 10, 7, 6, 2]
  | 1 => ![-4, -3, -4, -5, -5, -3, -4, -3]
  | 2 => ![1, 2, 1, 5, 5, 2, 1, 2]
  | 3 => ![-4, -8, -9, -15, -10, -8, -4, -3]
  | 4 => ![1, 2, 1, 0, 0, 2, 1, 2]

def fiveCT : Fin 5 → Fin 8 → ℤ
  | 0 => ![3, 6, 8, 10, 10, 6, 3, 1]
  | 1 => ![-2, -4, -7, -10, -10, -9, -7, -4]
  | 2 => ![-2, -4, -2, -5, -5, -4, -2, 1]
  | 3 => ![-2, 1, -2, 0, 0, 1, 3, 1]
  | 4 => ![3, 1, 3, 5, 5, 6, 3, 1]

def tenObj : Fin 10 → Fin 8 → ℤ := fun k => if hk : k.1 < 5 then fiveCS ⟨k.1, hk⟩ else fiveCT ⟨k.1 - 5, by omega⟩

def pS : Fin 5 → Fin 5 := ![1, 2, 0, 4, 3]
def pT : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]
def pi10 : Fin 10 → Fin 10 := ![1, 2, 0, 4, 3, 6, 7, 8, 9, 5]

theorem ten_objects_gram :
    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      decide (pair (fiveCS i) (fiveCS j) = if i = j then 20 else -5)) = true ∧
    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      decide (pair (fiveCT i) (fiveCT j) = if i = j then 20 else -5)) = true ∧
    ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      decide (pair (fiveCS i) (fiveCT j) = 0)) = true ∧
    (∑ i : Fin 5, fiveCS i) = 0 ∧ (∑ i : Fin 5, fiveCT i) = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;> (ext k; fin_cases k <;> decide +kernel)

def stillPairs : List (Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun i => ((List.finRange 5).filter fun j => i != j).map fun j => (i, j)

def still20 : List (Fin 8 → ℤ) := stillPairs.map fun (i, j) => fun k => (fiveCS i k - fiveCS j k) / 5
def turn20 : List (Fin 8 → ℤ) := stillPairs.map fun (a, b) => fun k => (fiveCT a k - fiveCT b k) / 5

def mixedObjSPairT : List (Fin 8 → ℤ) :=
  ([1, -1] : List ℤ).flatMap fun s =>
    (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun a =>
      ((List.finRange 5).filter fun b => a < b).filterMap fun b =>
        let v5 : Fin 8 → ℤ := fun k => s * (fiveCS i k - (fiveCT a k + fiveCT b k))
        if ((List.finRange 8).all fun k => v5 k % 5 == 0) then
          some (fun k => v5 k / 5)
        else none

def mixedPairSObjT : List (Fin 8 → ℤ) :=
  ([1, -1] : List ℤ).flatMap fun s =>
    (List.finRange 5).flatMap fun i => ((List.finRange 5).filter fun j => i < j).flatMap fun j =>
      (List.finRange 5).filterMap fun a =>
        let v5 : Fin 8 → ℤ := fun k => s * (fiveCS i k + fiveCS j k + fiveCT a k)
        if ((List.finRange 8).all fun k => v5 k % 5 == 0) then
          some (fun k => v5 k / 5)
        else none

-- Explicit index tuples for mixed200:
def all240Ten : List (Fin 8 → ℤ) := still20 ++ turn20 ++ mixedObjSPairT ++ mixedPairSObjT

theorem a4_pairs_20_20 :
    still20.length = 20 ∧ turn20.length = 20 ∧
    (stillPairs.all fun (i, j) => decide (5 • (fun k => (fiveCS i k - fiveCS j k) / 5) = fiveCS i - fiveCS j)) = true ∧
    (stillPairs.all fun (a, b) => decide (5 • (fun k => (fiveCT a k - fiveCT b k) / 5) = fiveCT a - fiveCT b)) = true ∧
    (still20.all fun v => rl.contains v && decide (W6 *ᵥ v = v)) = true ∧
    (turn20.all fun v => rl.contains v && decide ((1 + W + W2 + W2 * W + W2 * W2) *ᵥ v = 0)) = true := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem all_240_ten_objects :
    mixedObjSPairT.length + mixedPairSObjT.length = 200 ∧
    all240Ten.length = 240 ∧ all240Ten.Nodup ∧
    (all240Ten.all fun v => rl.contains v) = true ∧
    (rl.all fun v => all240Ten.contains v) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem W_perm_ten_objects :
    ((List.finRange 5).all fun i => decide (W *ᵥ fiveCS i = fiveCS (pS i))) = true ∧
    ((List.finRange 5).all fun a => decide (W *ᵥ fiveCT a = fiveCT (pT a))) = true ∧
    ((List.finRange 10).all fun k => decide (W *ᵥ tenObj k = tenObj (pi10 k))) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem pi10_order_30 :
    (∀ k : Fin 10, (pi10^[30]) k = k) ∧
    (∀ m : ℕ, 1 ≤ m → m < 30 → ∃ k : Fin 10, (pi10^[m]) k ≠ k) := by
  refine ⟨fun k => by fin_cases k <;> decide, fun m hm1 hm30 => by interval_cases m <;> decide⟩

theorem W_induced_on_240 :
    (rl.all fun r => (List.finRange 10).all fun k =>
      decide (pair (W *ᵥ r) (tenObj (pi10 k)) = pair r (tenObj k))) = true := by
  decide +kernel

#print axioms ten_objects_gram
#print axioms a4_pairs_20_20
#print axioms all_240_ten_objects
#print axioms W_perm_ten_objects
#print axioms pi10_order_30
#print axioms W_induced_on_240

end Physics.Tick.TenObjects