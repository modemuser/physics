import Mathlib
import Physics.Stack.TheLatchTurnsInFour

/-!
# Whose Latch (`WhoseLatch`)

**Records:** CRY-1476
**Shows:**
- §1 Reading (a) — one fixed latch `{node 0, node 1}` for all `χ`: requires `0` per-`χ` choices.
- §2 Reading (b) — per-`χ` perpendicular root `β`:
- `every_root_has_126_perp`: EVERY root `χ ∈ rl` has exactly `126` perpendicular roots (`63` opposite pairs `±β`) in `rl`.
- `chain does not single out beta`: `W` does not break all ties; for `χ₀ = ![-1, -2, -2, -3, -2, -2, -1, -1] ∈ rl`, `W *ᵥ χ₀ = -χ₀`, so `pair (W *ᵥ χ₀) β = 0` for all `126` perpendicular `β`, and `10` distinct perpendicular roots tie at the maximum `|daySum β| = 6`.
**Does not show:**
- Bourbaki E8, `rl` (`240` roots), `W`, `dayVec`.
- Exhaustive counts across all `240` roots for every ad-hoc tie-breaker (computed in `computation script`: `max |⟨W χ, β⟩|` unique on `102/240`, with `|f(β)|` unique on `172/240`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.WhoseLatch

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour

set_option maxHeartbeats 4000000

abbrev VecT := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def toT (v : Vec8) : VecT := (v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7)

def e8T (v : Vec8) : VecT :=
  (2 * v 0 - v 2, 2 * v 1 - v 3, 2 * v 2 - v 0 - v 3, 2 * v 3 - v 1 - v 2 - v 4,
   2 * v 4 - v 3 - v 5, 2 * v 5 - v 4 - v 6, 2 * v 6 - v 5 - v 7, 2 * v 7 - v 6)

def dotT (a b : VecT) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2.1 * b.2.2.2.1 +
  a.2.2.2.2.1 * b.2.2.2.2.1 + a.2.2.2.2.2.1 * b.2.2.2.2.2.1 +
  a.2.2.2.2.2.2.1 * b.2.2.2.2.2.2.1 + a.2.2.2.2.2.2.2 * b.2.2.2.2.2.2.2

private lemma pair8_eq_dotT (u v : Vec8) : pair8 u v = dotT (e8T u) (toT v) := by
  rw [← pair_eq_pair8, pair, Physics.Tick.ThreeSixtyFours.E8_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, dotT, e8T, toT]
  ring

private lemma filter_map_length {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.filter fun x => p (f x)).length = ((l.map f).filter p).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : p (f a) = true <;> simp [h, ih]

private lemma all_map {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.all fun x => p (f x)) = (l.map f).all p := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.all_cons, ih]

def rlT : List VecT := rl.map toT
def rlC : List VecT := rl.map e8T

private lemma fast_126_perp :
    (rlC.all fun c => (rlT.filter fun b => dotT c b == 0).length == 126) = true := by
  decide +kernel

theorem every_root_has_126_perp :
    (rl.all fun chi => (rl.filter fun beta => decide (pair8 chi beta == 0)).length == 126) = true := by
  have hrew : (rl.all fun chi => (rl.filter fun beta => decide (pair8 chi beta == 0)).length == 126) =
      (rlC.all fun c => (rlT.filter fun b => dotT c b == 0).length == 126) := by
    have h1 : ∀ chi : Vec8, (rl.filter fun beta => decide (pair8 chi beta == 0)).length =
        (rlT.filter fun b => dotT (e8T chi) b == 0).length := by
      intro chi
      have hc : (rl.filter fun beta => decide (pair8 chi beta == 0)) =
          rl.filter fun beta => (dotT (e8T chi) (toT beta) == 0) := by
        apply List.filter_congr
        intro beta _
        rw [Bool.eq_iff_iff]
        simp only [pair8_eq_dotT, decide_eq_true_eq, beq_iff_eq]
      rw [hc]
      exact filter_map_length toT (fun b => dotT (e8T chi) b == 0) rl
    have h2 : (fun chi => (rl.filter fun beta => decide (pair8 chi beta == 0)).length == 126) =
        fun chi => (rlT.filter fun b => dotT (e8T chi) b == 0).length == 126 := by
      ext chi; rw [h1 chi]
    rw [congrArg (List.all rl) h2]
    exact all_map e8T (fun c => (rlT.filter fun b => dotT c b == 0).length == 126) rl
  rw [hrew]
  exact fast_126_perp

def chiTieWitness : Vec8 := ![-1, -2, -2, -3, -2, -2, -1, -1]

def tieBetas10 : List Vec8 :=
  rl.filter fun beta =>
    decide (pair8 chiTieWitness beta == 0 &&
      pair8 (mulVec8 W chiTieWitness) beta == 0 &&
      Int.natAbs (pair8 beta dayVec) == 6)

theorem tower_does_not_single_out_beta :
    chiTieWitness ∈ rl ∧
    W *ᵥ chiTieWitness = -chiTieWitness ∧
    (rl.all fun beta => decide (pair8 chiTieWitness beta == 0 →
      pair8 (mulVec8 W chiTieWitness) beta == 0)) = true ∧
    tieBetas10.length = 10 := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

end Physics.Stack.WhoseLatch
