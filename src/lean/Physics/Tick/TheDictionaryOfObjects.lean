import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# The dictionary of objects (`A10a TheDictionaryOfObjectsFixed` (repaired header copy of `earlier stage/TheDictionaryOfObjects`))

**Records:** CRY-1077, CRY-1124
**Shows:**
- `even_126_bijection`: the `56` `all56Steps` and `70` `all70Fours` are pairwise distinct, disjoint, and together form a bijection with `rl.filter (fun r => pair r gamma == 0)` (`126` roots).
- `odd_112_bijection`: the `112` vectors `s (e_i + e_j) + (ε/2) γ` (`i < j`, `s, ε ∈ {±1}`) are pairwise distinct and form a bijection with `rl.filter (fun r => pair r gamma == 1 ∨ pair r gamma == -1)`.
- `all_240_bijection`: `56 + 70 + 112 + 2 = 240`, every root in `rl` appears in `all240FromObjs` and vice versa.
- `pq_counts_240`: exact `(P, Q)` counts (`20, 15, 15, 6`; `5, 30, 30, 5`; `40, 60, 12`; `2`), sum `240`.
- `readingA_kind_counts`: dictionary counts agree with `run 1826` (`ν^c 20, u^c 15, ū 15, d^c 30, d̄ 30, L 20, L̄ 20, Q 30, Q̄ 30, e^c 5, ē 5, gluons 6, W 2, X 12`).
**Does not show:**
- `TheTicksEightObjects` (`eightE`, `stepVec`, `fourSets`, `fourVec`, `all56Steps`, `all70Fours`), `ThreeAndFamilies.rl`, `HalfDayIsMirror.gamma`.
- Reading A assignment of particle names to object choices (`CRY-1049`).
- Outward reflection order only (`TickIsThreeClocks.W`).
- Reading B: only the fourth copy is clean on the three (`CRY-1049 (5)`, computed in `run 1851`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheDictionaryOfObjects

set_option maxHeartbeats 2000000

open Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]

def eightE : Fin 8 → Fin 8 → ℤ
  | 0 => ![6, 12, 16, 22, 20, 12, 6, 2]
  | 1 => ![-2, -4, -8, -10, -12, -12, -10, -6]
  | 2 => ![-2, -4, 0, -2, -4, -4, -2, 2]
  | 3 => ![-2, 4, 0, 6, 4, 4, 6, 2]
  | 4 => ![6, 4, 8, 14, 12, 12, 6, 2]
  | 5 => ![6, 4, 8, 6, 4, 4, 6, 2]
  | 6 => ![-10, -12, -16, -26, -20, -12, -10, -6]
  | 7 => ![-2, -4, -8, -10, -4, -4, -2, 2]

def stepVec (i j : Fin 8) : Fin 8 → ℤ := fun k => (eightE i k - eightE j k) / 8

def all56Steps : List (Fin 8 → ℤ) :=
  (List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j => j != i).map fun j => stepVec i j

def fourSets : List (List (Fin 8)) :=
  (List.finRange 8).flatMap fun a =>
    (List.finRange 8).flatMap fun b =>
      (List.finRange 8).flatMap fun c =>
        (List.finRange 8).filterMap fun d =>
          if a < b ∧ b < c ∧ c < d then some [a, b, c, d] else none

def fourVec (S : List (Fin 8)) : Fin 8 → ℤ :=
  fun k => (S.map (fun i => eightE i k)).sum / 8

def all70Fours : List (Fin 8 → ℤ) := fourSets.map fourVec

def oddVec (i j : Fin 8) (s eps : ℤ) : Fin 8 → ℤ :=
  fun k => (s * (eightE i k + eightE j k) + 4 * eps * gamma k) / 8

def oddPairs : List (Fin 8 × Fin 8 × ℤ × ℤ) :=
  (List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j => i < j).flatMap fun j =>
      [1, -1].flatMap fun s =>
        [1, -1].map fun eps => (i, j, s, eps)

def all112Odd : List (Fin 8 → ℤ) :=
  oddPairs.map fun (i, j, s, eps) => oddVec i j s eps

def gammaPair : List (Fin 8 → ℤ) := [gamma, -gamma]

def all240FromObjs : List (Fin 8 → ℤ) :=
  all56Steps ++ all70Fours ++ all112Odd ++ gammaPair

private def even126RL : List (Fin 8 → ℤ) := rl.filter fun r => pair r gamma == 0
private def odd112RL : List (Fin 8 → ℤ) := rl.filter fun r => pair r gamma == 1 ∨ pair r gamma == -1

theorem even_126_bijection :
    (all56Steps ++ all70Fours).length = 126 ∧
    (all56Steps ++ all70Fours).Nodup ∧
    even126RL.length = 126 ∧
    ((all56Steps ++ all70Fours).all fun v => even126RL.contains v) = true ∧
    (even126RL.all fun v => (all56Steps ++ all70Fours).contains v) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem odd_112_bijection :
    all112Odd.length = 112 ∧
    all112Odd.Nodup ∧
    odd112RL.length = 112 ∧
    (oddPairs.all fun (i, j, s, eps) =>
      decide (8 • oddVec i j s eps = fun k => s * (eightE i k + eightE j k) + 4 * eps * gamma k)) = true ∧
    (all112Odd.all fun v => odd112RL.contains v) = true ∧
    (odd112RL.all fun v => all112Odd.contains v) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem all_240_bijection :
    all240FromObjs.length = 240 ∧
    all240FromObjs.Nodup ∧
    (all240FromObjs.all fun v => rl.contains v) = true ∧
    (rl.all fun v => all240FromObjs.contains v) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def isP (i : Fin 8) : Bool := i.1 < 5
private def isQ (i : Fin 8) : Bool := 5 ≤ i.1
private def stepPairs : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun i =>
    ((List.finRange 8).filter fun j => j != i).map fun j => (i, j)

theorem pq_counts_240 :
    (stepPairs.filter fun (i, j) => isP i && isP j).length = 20 ∧
    (stepPairs.filter fun (i, j) => isP i && isQ j).length = 15 ∧
    (stepPairs.filter fun (i, j) => isQ i && isP j).length = 15 ∧
    (stepPairs.filter fun (i, j) => isQ i && isQ j).length = 6 ∧
    (fourSets.filter fun S => (S.countP isP) == 4).length = 5 ∧
    (fourSets.filter fun S => (S.countP isP) == 3).length = 30 ∧
    (fourSets.filter fun S => (S.countP isP) == 2).length = 30 ∧
    (fourSets.filter fun S => (S.countP isP) == 1).length = 5 ∧
    (oddPairs.filter fun (i, j, _, _) => isP i && isP j).length = 40 ∧
    (oddPairs.filter fun (i, j, _, _) => isP i && isQ j).length = 60 ∧
    (oddPairs.filter fun (i, j, _, _) => isQ i && isQ j).length = 12 ∧
    20 + 15 + 15 + 6 + 5 + 30 + 30 + 5 + 40 + 60 + 12 + 2 = 240 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem readingA_kind_counts :
    -- nu^c = steps P->P (20), gluons = steps Q->Q (6), u^c = steps P->Q (15), ubar = Q->P (15)
    (stepPairs.filter fun (i, j) => isP i && isP j).length = 20 ∧
    (stepPairs.filter fun (i, j) => isQ i && isQ j).length = 6 ∧
    (stepPairs.filter fun (i, j) => isP i && isQ j).length = 15 ∧
    (stepPairs.filter fun (i, j) => isQ i && isP j).length = 15 ∧
    -- e^c = fours (4,0) (5), ebar = fours (1,3) (5), d^c = fours (3,1) (30), dbar = fours (2,2) (30)
    (fourSets.filter fun S => (S.countP isP) == 4).length = 5 ∧
    (fourSets.filter fun S => (S.countP isP) == 1).length = 5 ∧
    (fourSets.filter fun S => (S.countP isP) == 3).length = 30 ∧
    (fourSets.filter fun S => (S.countP isP) == 2).length = 30 ∧
    -- L / Lbar = odd(P,P) s=+1 / s=-1 (20, 20), Q / Qbar = odd(P,Q) s=+1 / s=-1 (30, 30), X = odd(Q,Q) (12), W = ±γ (2)
    (oddPairs.filter fun (i, j, s, _) => isP i && isP j && s == 1).length = 20 ∧
    (oddPairs.filter fun (i, j, s, _) => isP i && isP j && s == -1).length = 20 ∧
    (oddPairs.filter fun (i, j, s, _) => isP i && isQ j && s == 1).length = 30 ∧
    (oddPairs.filter fun (i, j, s, _) => isP i && isQ j && s == -1).length = 30 ∧
    (oddPairs.filter fun (i, j, _, _) => isQ i && isQ j).length = 12 ∧
    gammaPair.length = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms even_126_bijection
#print axioms odd_112_bijection
#print axioms all_240_bijection
#print axioms pq_counts_240
#print axioms readingA_kind_counts

end Physics.Tick.TheDictionaryOfObjects