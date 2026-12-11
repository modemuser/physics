import Mathlib
import Physics.Stack.TheLatchTurnsInFour
import Physics.Counts.HalfInTheTick

/-!
# The framework 120 (`HundredAndTwenty`)

**Records:** CRY-1475
**Shows:**
- §1 Candidate (i): `4 * 30 = 120` from the four fixed vectors `g *ᵥ dayVec` (`g ∈ latchCycle`, re-exported from `TheLatchTurnsInFour.fixedVecs_props`).
- §2 Candidate (ii): `|W(E4)| = 120` (`weyl4_card`) admits an explicit `120`-step Hamiltonian cycle `sjtCycleE4` changing by one simple reflection of `E4` (`nodes 0..3`) at each step, visiting all `120` distinct elements of `W(E4)` and returning to `1`, and producing `120` distinct orbit vectors `g *ᵥ dayVec` (and `120`.
- §3 Candidate (iii): the affine E8 squared marks `[1, 2, 3, 4, 6, 5, 4, 3, 2]` sum to `120`, and `∑_{a ∈ rl} g(a)² = 120` (re-exported from `TheHalfInTheTick.g_sq_sum`).
**Does not show:**
- Bourbaki E8, `W(E4)` (`A4`), `W`, `dayVec`, affine E8 marks `[1, 2, 3, 4, 6, 5, 4, 3, 2]`.
- Any dynamical rule making `W(E4)`'s `120` elements tick in a fixed order (the SJT cycle is one chosen Hamiltonian path among many on the Cayley graph of `S₅`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.HundredAndTwenty

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Counts.HalfInTheTick (g g_sq_sum)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour

set_option maxHeartbeats 4000000

/-! ## §1 Candidate (i): `4 × 30 = 120` -/

theorem cand1_four_by_thirty :
    (fixedVecs.map fun b_g => pair b_g b_g).sum = 120 :=
  fixedVecs_props.2.1

/-! ## §2 Candidate (ii): `|W(E4)| = 120`, Hamiltonian cycle, `120` distinct `g *ᵥ dayVec` -/

def sjtCycleE4 : List (Fin 4) := [
  1, 3, 2, 0, 1, 0, 2, 3, 1, 2, 1, 3, 2, 0, 2, 0, 2, 3, 1, 3,
  1, 3, 2, 0, 2, 0, 2, 3, 1, 2, 1, 3, 2, 0, 1, 0, 2, 3, 1, 0,
  1, 3, 2, 0, 1, 0, 2, 3, 1, 2, 1, 3, 2, 0, 2, 0, 2, 3, 1, 3,
  1, 3, 2, 0, 2, 0, 2, 3, 1, 2, 1, 3, 2, 0, 1, 0, 2, 3, 1, 0,
  1, 3, 2, 0, 1, 0, 2, 3, 1, 2, 1, 3, 2, 0, 2, 0, 2, 3, 1, 3,
  1, 3, 2, 0, 2, 0, 2, 3, 1, 2, 1, 3, 2, 0, 1, 0, 2, 3, 1, 0
]

def sjtPermStates : List (Equiv.Perm (Fin 5)) :=
  (sjtCycleE4.foldl (fun (acc : List (Equiv.Perm (Fin 5))) k =>
    match acc with
    | [] => [genPerm5 k]
    | h :: _ => (genPerm5 k * h) :: acc) [1]).reverse

def sjtMatStates : List Mat8 :=
  (sjtCycleE4.foldl (fun (acc : List Mat8) k =>
    match acc with
    | [] => [sMat ⟨k.1, by omega⟩]
    | h :: _ => mulMat8 (sMat ⟨k.1, by omega⟩) h :: acc) [1]).reverse

theorem sjt_hamiltonian_perm5 :
    sjtCycleE4.length = 120 ∧
    (sjtPermStates.dropLast.map perm5Key).Nodup ∧
    sjtPermStates.dropLast.length = 120 ∧
    sjtPermStates.getLast (by decide) = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · ext j; fin_cases j <;> decide +kernel

theorem sjt_orbit_dayVec_120_distinct :
    (sjtMatStates.dropLast.map fun M => vecKey (mulVec8 M dayVec)).Nodup := by
  decide +kernel

/-! ## §3 Candidate (iii): affine marks `120` vs `g²` sums -/

def affineMarks : List ℤ := [1, 2, 3, 4, 6, 5, 4, 3, 2]

theorem cand3_marks_and_gsq :
    (affineMarks.map fun m => m ^ 2).sum = 120 ∧
    (rl.map fun a => (g a) ^ 2).sum = 120 :=
  ⟨by decide, g_sq_sum⟩

def gSqDay (v : Vec8) : ℤ :=
  (List.range 30).foldl (fun (acc : ℤ × Vec8) _ =>
    let nxt := mulVec8 W acc.2
    (acc.1 + (pair8 nxt (Physics.E8.Storeys.θ)) ^ 2, nxt)) (0, v) |>.1

theorem latch_four_day_gsq_not_120 :
    let r0 : Vec8 := ![1, 2, 2, 4, 3, 2, 1, 0]
    r0 ∈ rl ∧
    (latchCycle.map fun h => gSqDay (mulVec8 h r0)).sum = 24 := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end Physics.Stack.HundredAndTwenty
