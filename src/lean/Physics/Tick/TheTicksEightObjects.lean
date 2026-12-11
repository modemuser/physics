import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The tick's eight objects

**Records:** CRY-1076
**Shows:**
- `obj_gram_int`, `obj_gram_rat`, `obj_sum_zero`, `obj_pair_gamma_zero`: `⟨e_i, e_j⟩ = δ_ij - 1/8`, `∑ e_i = 0`, `⟨gamma, e_i⟩ = 0`.
- `W_perm_objs`, `W_perm_rat`: `W *ᵥ e_i = e_{piObj i}` where `piObj = ![1,2,3,4,0,6,7,5]` (`(5)(3)`).
- `bPos_eq_four_sum`, `bPos_pair_objs`, `b Pos norm decomp`: `bPos = 4 ∑_{i<5} e_i`, `⟨bPos, e_i⟩ = 3/2` on `0..4`, `-5/2` on `5..7`, and `5*(9/4) + 3*(25/4) = 30 = ⟨bPos, bPos⟩`.
- `steps_56_in_rl`, `fours_70_in_rl`: all `56` differences `e_i - e_j` (`i ≠ j`) and all `70` four-element sums `e_S` (`|S| = 4`) lie in `ThreeAndFamilies.rl`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl` (`240` roots), `TickIsThreeClocks` (`W`, `b`), `HalfDayIsMirror.gamma`.
- Transcribed integer vectors `eight_e_0..eight_e_7` (`8 • e_i`) from `sims/run1851/run.py` section 2d (via `sims/earlier stage/DataDump/dump.py`); Lean checks all identities directly.
- Outward reflection order only (`TickIsThreeClocks.W`).
- That this `A7` is the unique `W`-stable one among the `36` `A7`s of `E7_gamma` (computed `run 1851`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheTicksEightObjects

set_option maxHeartbeats 2000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W b)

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

def eObj (i : Fin 8) : Fin 8 → ℚ := fun k => (eightE i k : ℚ) / 8

def E8Q : Matrix (Fin 8) (Fin 8) ℚ := E8.map (Int.castRingHom ℚ)
def WQ : Matrix (Fin 8) (Fin 8) ℚ := W.map (Int.castRingHom ℚ)
def bPos : Fin 8 → ℤ := -b
def bPosQ : Fin 8 → ℚ := fun k => (bPos k : ℚ)
def gammaQ : Fin 8 → ℚ := fun k => (gamma k : ℚ)
def pairQ (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)

def piObj : Fin 8 → Fin 8 := ![1, 2, 3, 4, 0, 6, 7, 5]

theorem obj_gram_int (i j : Fin 8) :
    pair (eightE i) (eightE j) = if i = j then 56 else -8 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem obj_gram_rat (i j : Fin 8) :
    pairQ (eObj i) (eObj j) = (if i = j then 1 else 0) - (1 / 8 : ℚ) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem obj_sum_zero : (∑ i : Fin 8, eObj i) = 0 := by
  ext k; fin_cases k <;> decide +kernel

theorem obj_pair_gamma_zero (i : Fin 8) : pairQ gammaQ (eObj i) = 0 := by
  fin_cases i <;> decide +kernel

theorem W_perm_objs (i : Fin 8) : W *ᵥ eightE i = eightE (piObj i) := by
  fin_cases i <;> decide +kernel

theorem W_perm_rat (i : Fin 8) : WQ *ᵥ eObj i = eObj (piObj i) := by
  fin_cases i <;> decide +kernel

theorem bPos_eq_four_sum :
    bPosQ = (4 : ℚ) • (eObj 0 + eObj 1 + eObj 2 + eObj 3 + eObj 4) := by
  ext k; fin_cases k <;> decide +kernel

theorem bPos_pair_objs (i : Fin 8) :
    pairQ bPosQ (eObj i) = if i.1 < 5 then (3 / 2 : ℚ) else (-5 / 2 : ℚ) := by
  fin_cases i <;> decide +kernel

theorem bPos_norm_decomp :
    pairQ bPosQ bPosQ = 30 ∧
    (5 : ℚ) * (3 / 2) ^ 2 + (3 : ℚ) * (-5 / 2) ^ 2 = 30 := by
  refine ⟨by decide +kernel, by norm_num⟩

/-- Integer `e_i - e_j` (`8` divides `eightE i - eightE j`). -/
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

theorem steps_56_in_rl :
    all56Steps.length = 56 ∧
    (all56Steps.all fun v => rl.contains v) = true ∧
    ((List.finRange 8).all fun i => (List.finRange 8).all fun j =>
      decide (8 • stepVec i j = eightE i - eightE j)) = true := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem fours_70_in_rl :
    all70Fours.length = 70 ∧
    (all70Fours.all fun v => rl.contains v) = true ∧
    (fourSets.all fun S =>
      decide (8 • fourVec S = fun k => (S.map (fun i => eightE i k)).sum)) = true := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

#print axioms obj_gram_int
#print axioms obj_gram_rat
#print axioms obj_sum_zero
#print axioms obj_pair_gamma_zero
#print axioms W_perm_objs
#print axioms W_perm_rat
#print axioms bPos_eq_four_sum
#print axioms bPos_pair_objs
#print axioms bPos_norm_decomp
#print axioms steps_56_in_rl
#print axioms fours_70_in_rl

end Physics.Tick.TheTicksEightObjects