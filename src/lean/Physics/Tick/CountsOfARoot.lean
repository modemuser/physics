import Mathlib
import Physics.Tick.DayOutFromHub
import Physics.Tick.TickIsThreeClocks
import Physics.Counts.HalfInTheTick

/-!
# The Thirty Bits and Seven Classes of a Root (`CountsOfARoot`)

**Records:** CRY-1586
**Shows:**
- Proves the main results (mulMat8_eq, E8_eq_E8Tab, WTab_eq, wpows_zero, wpows_step, wpows_eq, thetaDualV8_row7, E8Tab_mulVec_theta) on the module's objects.
**Does not show:**
- Only the outward/standard order `W` (`TickIsThreeClocks.W`) is proved here (see `OneTableTwoDictionaries` and `OrderOfTheNine` for the 256 orientations).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.CountsOfARoot

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.Nine (ofPair frameOf shiftBy)
open Physics.Tick.DayOutFromHub (Mc9 turn9c turn9c_eq thirty_is_shift_out)
open Physics.Tick.TickIsThreeClocks (W theta b W_pow_30 W_fixes_b)

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

/-- Fast unboxed 8-vector for kernel evaluation across all `240` E8 roots. -/
structure V8 where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  x7 : ℤ
  deriving DecidableEq

def toV8 (v : Vec8) : V8 :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩

def ofV8 (u : V8) : Vec8
  | 0 => u.x0 | 1 => u.x1 | 2 => u.x2 | 3 => u.x3
  | 4 => u.x4 | 5 => u.x5 | 6 => u.x6 | 7 => u.x7

def dotV8 (u v : V8) : ℤ :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7

private def mulMat8 (A B : Mat8) : Mat8 :=
  fun i j => ∑ k : Fin 8, A i k * B k j

private lemma mulMat8_eq (A B : Mat8) : mulMat8 A B = A * B := by
  ext i j; rfl

private def E8Tab : Mat8 :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0, -1,  2]

private lemma E8_eq_E8Tab : E8 = E8Tab := by decide

private def WTab : Mat8 :=
  !![0, -1, -2, 1, 1, 0, 0, 0;
     0, -3, -2, 2, 1, 0, 0, 0;
     1, -3, -4, 3, 1, 0, 0, 0;
     0, -5, -5, 5, 1, 0, 0, 0;
     0, -4, -4, 4, 0, 1, 0, 0;
     0, -3, -3, 3, 0, 0, 1, 0;
     0, -2, -2, 2, 0, 0, 0, 1;
     0, -1, -1, 1, 0, 0, 0, 0]

private lemma WTab_eq : WTab = W := by decide +kernel

private def WPowsNat : ℕ → Mat8
  | 0 => !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1]
  | 1 => !![0, -1, -2, 1, 1, 0, 0, 0; 0, -3, -2, 2, 1, 0, 0, 0; 1, -3, -4, 3, 1, 0, 0, 0; 0, -5, -5, 5, 1, 0, 0, 0; 0, -4, -4, 4, 0, 1, 0, 0; 0, -3, -3, 3, 0, 0, 1, 0; 0, -2, -2, 2, 0, 0, 0, 1; 0, -1, -1, 1, 0, 0, 0, 0]
  | 2 => !![-2, 0, 1, 1, -2, 1, 0, 0; -2, 1, 0, 2, -3, 1, 0, 0; -4, 1, 1, 2, -3, 1, 0, 0; -5, 1, 1, 4, -5, 1, 0, 0; -4, 1, 1, 3, -4, 0, 1, 0; -3, 1, 1, 2, -3, 0, 0, 1; -2, 1, 1, 1, -2, 0, 0, 0; -1, 1, 1, 0, -1, 0, 0, 0]
  | 3 => !![1, -1, 0, 1, 0, -2, 1, 0; 0, -2, 1, 1, 1, -3, 1, 0; 1, -3, 1, 2, 0, -3, 1, 0; 1, -4, 1, 3, 1, -5, 1, 0; 1, -3, 1, 2, 1, -4, 0, 1; 1, -2, 1, 1, 1, -3, 0, 0; 1, -1, 1, 0, 1, -2, 0, 0; 1, -1, 0, 0, 1, -1, 0, 0]
  | 4 => !![0, 1, -1, 0, 1, 0, -2, 1; 1, 1, -2, 1, 0, 1, -3, 1; 1, 2, -3, 1, 1, 0, -3, 1; 1, 2, -4, 2, 1, 1, -5, 1; 1, 2, -3, 1, 1, 1, -4, 0; 1, 2, -2, 0, 1, 1, -3, 0; 1, 1, -2, 0, 1, 1, -2, 0; 0, 1, -1, 0, 0, 1, -1, 0]
  | 5 => !![-1, -1, 1, 0, 0, 1, 0, -2; -2, -1, 1, 0, 1, 0, 1, -3; -3, -2, 2, 0, 1, 1, 0, -3; -4, -3, 2, 1, 1, 1, 1, -5; -3, -2, 2, 0, 1, 1, 1, -4; -2, -2, 1, 0, 1, 1, 1, -3; -2, -1, 1, 0, 0, 1, 1, -2; -1, -1, 1, 0, 0, 0, 1, -1]
  | 6 => !![1, 0, -1, 1, -1, 0, 1, 0; 1, -1, -1, 2, -2, 1, 0, 1; 2, -1, -2, 3, -3, 1, 1, 0; 2, -2, -3, 5, -4, 1, 1, 1; 2, -2, -3, 4, -3, 1, 1, 1; 1, -1, -2, 3, -3, 1, 1, 1; 1, -1, -1, 2, -2, 0, 1, 1; 1, 0, -1, 1, -1, 0, 0, 1]
  | 7 => !![-1, -1, -1, 1, 1, -1, 0, 1; -1, -1, -2, 2, 1, -2, 1, 0; -2, -1, -2, 2, 2, -3, 1, 1; -3, -2, -3, 4, 2, -4, 1, 1; -3, -1, -2, 3, 1, -3, 1, 1; -2, -1, -1, 2, 1, -3, 1, 1; -1, 0, -1, 1, 1, -2, 0, 1; -1, 0, 0, 0, 1, -1, 0, 0]
  | 8 => !![-1, 0, 1, 1, -2, 1, -1, 0; -2, 0, 2, 1, -2, 1, -2, 1; -2, -1, 2, 2, -3, 2, -3, 1; -3, -1, 3, 3, -4, 2, -4, 1; -2, -1, 3, 2, -3, 1, -3, 1; -1, 0, 2, 1, -2, 1, -3, 1; -1, 0, 2, 0, -1, 1, -2, 0; 0, 0, 1, 0, -1, 1, -1, 0]
  | 9 => !![1, 0, 0, 0, 1, -2, 1, -1; 2, -1, -1, 1, 1, -2, 1, -2; 2, 0, -1, 1, 1, -3, 2, -3; 3, -1, -2, 2, 2, -4, 2, -4; 3, 0, -2, 1, 2, -3, 1, -3; 2, 0, -1, 0, 2, -2, 1, -3; 2, 0, -1, 0, 1, -1, 1, -2; 1, 0, -1, 0, 1, -1, 1, -1]
  | 10 => !![0, 0, -1, 0, 1, 1, -2, 1; -1, 1, -1, 0, 1, 1, -2, 1; -1, 0, -1, 0, 2, 1, -3, 2; -2, 0, -2, 1, 2, 2, -4, 2; -2, 0, -1, 0, 2, 2, -3, 1; -1, 0, -1, 0, 1, 2, -2, 1; -1, 0, -1, 0, 1, 1, -1, 1; -1, 0, 0, 0, 0, 1, -1, 1]
  | 11 => !![-1, -1, 0, 1, -1, 1, 1, -2; -1, -3, 0, 2, -1, 1, 1, -2; -1, -3, -1, 3, -2, 2, 1, -3; -2, -5, -1, 5, -3, 2, 2, -4; -1, -4, -1, 4, -3, 2, 2, -3; -1, -3, -1, 3, -2, 1, 2, -2; -1, -2, 0, 2, -2, 1, 1, -1; 0, -1, 0, 1, -1, 0, 1, -1]
  | 12 => !![0, 0, 0, 1, -1, -1, 1, 1; 0, 1, -1, 2, -2, -1, 1, 1; -1, 1, 0, 2, -2, -2, 2, 1; -1, 1, -1, 4, -3, -3, 2, 2; -1, 1, -1, 3, -2, -3, 2, 2; -1, 1, 0, 2, -2, -2, 1, 2; 0, 1, 0, 1, -1, -2, 1, 1; 0, 1, 0, 0, 0, -1, 0, 1]
  | 13 => !![0, -1, -1, 1, 1, -1, -1, 1; -1, -2, 0, 1, 2, -2, -1, 1; 0, -3, -1, 2, 2, -2, -2, 2; -1, -4, -1, 3, 3, -3, -3, 2; -1, -3, 0, 2, 2, -2, -3, 2; 0, -2, 0, 1, 2, -2, -2, 1; 0, -1, 0, 0, 2, -1, -2, 1; 0, -1, 0, 0, 1, 0, -1, 0]
  | 14 => !![-1, 1, 1, 0, -1, 1, -1, -1; 0, 1, 0, 1, -2, 2, -2, -1; -1, 2, 0, 1, -2, 2, -2, -2; -1, 2, 0, 2, -3, 3, -3, -3; 0, 2, 0, 1, -2, 2, -2, -3; 0, 2, 0, 0, -1, 2, -2, -2; 0, 1, 0, 0, -1, 2, -1, -2; 0, 1, 0, 0, -1, 1, 0, -1]
  | 15 => !![1, -1, 0, 0, 1, -1, 1, -1; 0, -1, 0, 0, 2, -2, 2, -2; 0, -2, 1, 0, 2, -2, 2, -2; 0, -3, 0, 1, 3, -3, 3, -3; 0, -2, 0, 0, 3, -2, 2, -2; 0, -2, 0, 0, 2, -1, 2, -2; 0, -1, 0, 0, 1, -1, 2, -1; 0, -1, 0, 0, 1, -1, 1, 0]
  | 16 => !![0, 0, -2, 1, 0, 1, -1, 1; 0, -1, -2, 2, -1, 2, -2, 2; 1, -1, -4, 3, -1, 2, -2, 2; 0, -2, -5, 5, -2, 3, -3, 3; 0, -2, -4, 4, -2, 3, -2, 2; 0, -1, -3, 3, -2, 2, -1, 2; 0, -1, -2, 2, -1, 1, -1, 2; 0, 0, -1, 1, -1, 1, -1, 1]
  | 17 => !![-2, -1, 1, 1, -1, 0, 1, -1; -2, -1, 0, 2, -1, -1, 2, -2; -4, -1, 1, 2, -1, -1, 2, -2; -5, -2, 1, 4, -2, -2, 3, -3; -4, -1, 1, 3, -2, -2, 3, -2; -3, -1, 1, 2, -1, -2, 2, -1; -2, 0, 1, 1, -1, -1, 1, -1; -1, 0, 1, 0, 0, -1, 1, -1]
  | 18 => !![1, 0, 0, 1, -1, -1, 0, 1; 0, 0, 1, 1, -1, -1, -1, 2; 1, -1, 1, 2, -2, -1, -1, 2; 1, -1, 1, 3, -2, -2, -2, 3; 1, -1, 1, 2, -1, -2, -2, 3; 1, 0, 1, 1, -1, -1, -2, 2; 1, 0, 1, 0, 0, -1, -1, 1; 1, 0, 0, 0, 0, 0, -1, 1]
  | 19 => !![0, 0, -1, 0, 2, -1, -1, 0; 1, -1, -2, 1, 2, -1, -1, -1; 1, 0, -3, 1, 3, -2, -1, -1; 1, -1, -4, 2, 4, -2, -2, -2; 1, 0, -3, 1, 3, -1, -2, -2; 1, 0, -2, 0, 3, -1, -1, -2; 1, 0, -2, 0, 2, 0, -1, -1; 0, 0, -1, 0, 1, 0, 0, -1]
  | 20 => !![-1, 0, 1, 0, -1, 2, -1, -1; -2, 1, 1, 0, -1, 2, -1, -1; -3, 0, 2, 0, -1, 3, -2, -1; -4, 0, 2, 1, -2, 4, -2, -2; -3, 0, 2, 0, -1, 3, -1, -2; -2, 0, 1, 0, -1, 3, -1, -1; -2, 0, 1, 0, -1, 2, 0, -1; -1, 0, 1, 0, -1, 1, 0, 0]
  | 21 => !![1, -1, -1, 1, 0, -1, 2, -1; 1, -3, -1, 2, 0, -1, 2, -1; 2, -3, -2, 3, -1, -1, 3, -2; 2, -5, -3, 5, -1, -2, 4, -2; 2, -4, -3, 4, -1, -1, 3, -1; 1, -3, -2, 3, -1, -1, 3, -1; 1, -2, -1, 2, -1, -1, 2, 0; 1, -1, -1, 1, 0, -1, 1, 0]
  | 22 => !![-1, 0, -1, 1, 0, 0, -1, 2; -1, 1, -2, 2, -1, 0, -1, 2; -2, 1, -2, 2, 0, -1, -1, 3; -3, 1, -3, 4, -1, -1, -2, 4; -3, 1, -2, 3, -1, -1, -1, 3; -2, 1, -1, 2, -1, -1, -1, 3; -1, 1, -1, 1, 0, -1, -1, 2; -1, 1, 0, 0, 0, 0, -1, 1]
  | 23 => !![-1, -1, 1, 1, -1, 0, 0, -1; -2, -2, 2, 1, 0, -1, 0, -1; -2, -3, 2, 2, -1, 0, -1, -1; -3, -4, 3, 3, -1, -1, -1, -2; -2, -3, 3, 2, -1, -1, -1, -1; -1, -2, 2, 1, 0, -1, -1, -1; -1, -1, 2, 0, 0, 0, -1, -1; 0, -1, 1, 0, 0, 0, 0, -1]
  | 24 => !![1, 1, 0, 0, 0, -1, 0, 0; 2, 1, -1, 1, -1, 0, -1, 0; 2, 2, -1, 1, -1, -1, 0, -1; 3, 2, -2, 2, -1, -1, -1, -1; 3, 2, -2, 1, 0, -1, -1, -1; 2, 2, -1, 0, 0, 0, -1, -1; 2, 1, -1, 0, 0, 0, 0, -1; 1, 1, -1, 0, 0, 0, 0, 0]
  | 25 => !![0, -1, -1, 0, 2, 0, -1, 0; -1, -1, -1, 0, 3, -1, 0, -1; -1, -2, -1, 0, 4, -1, -1, 0; -2, -3, -2, 1, 5, -1, -1, -1; -2, -2, -1, 0, 4, 0, -1, -1; -1, -2, -1, 0, 3, 0, 0, -1; -1, -1, -1, 0, 2, 0, 0, 0; -1, -1, 0, 0, 1, 0, 0, 0]
  | 26 => !![-1, 0, 0, 1, -2, 2, 0, -1; -1, -1, 0, 2, -3, 3, -1, 0; -1, -1, -1, 3, -4, 4, -1, -1; -2, -2, -1, 5, -6, 5, -1, -1; -1, -2, -1, 4, -5, 4, 0, -1; -1, -1, -1, 3, -4, 3, 0, 0; -1, -1, 0, 2, -3, 2, 0, 0; 0, 0, 0, 1, -2, 1, 0, 0]
  | 27 => !![0, -1, 0, 1, 0, -2, 2, 0; 0, -1, -1, 2, 0, -3, 3, -1; -1, -1, 0, 2, 0, -4, 4, -1; -1, -2, -1, 4, 0, -6, 5, -1; -1, -1, -1, 3, 0, -5, 4, 0; -1, -1, 0, 2, 0, -4, 3, 0; 0, 0, 0, 1, 0, -3, 2, 0; 0, 0, 0, 0, 1, -2, 1, 0]
  | 28 => !![0, 0, -1, 1, 0, 0, -2, 2; -1, 0, 0, 1, 0, 0, -3, 3; 0, -1, -1, 2, 0, 0, -4, 4; -1, -1, -1, 3, 0, 0, -6, 5; -1, -1, 0, 2, 0, 0, -5, 4; 0, 0, 0, 1, 0, 0, -4, 3; 0, 0, 0, 0, 1, 0, -3, 2; 0, 0, 0, 0, 0, 1, -2, 1]
  | 29 => !![-1, 0, 1, 0, 0, 0, 0, -2; 0, -1, 0, 1, 0, 0, 0, -3; -1, 0, 0, 1, 0, 0, 0, -4; -1, -1, 0, 2, 0, 0, 0, -6; 0, 0, 0, 1, 0, 0, 0, -5; 0, 0, 0, 0, 1, 0, 0, -4; 0, 0, 0, 0, 0, 1, 0, -3; 0, 0, 0, 0, 0, 0, 1, -2]
  | _ => 1

private def WPows (t : Fin 30) : Mat8 := WPowsNat t.1

private lemma wpows_zero : WPows 0 = 1 := by decide +kernel

private lemma wpows_step (i : Fin 29) :
    mulMat8 WTab (WPows i.castSucc) = WPows i.succ := by
  fin_cases i <;> decide +kernel

private lemma wpows_eq : ∀ t : Fin 30, WPows t = W ^ (t : ℕ) := by
  intro ⟨k, hk⟩
  induction k with
  | zero => simp [wpows_zero]
  | succ k ih =>
    have hk29 : k < 29 := Nat.lt_of_succ_lt_succ hk
    have hstep := wpows_step ⟨k, hk29⟩
    rw [mulMat8_eq, WTab_eq] at hstep
    have h1 : WPows ⟨k + 1, hk⟩ = W * WPows ⟨k, Nat.lt_trans hk29 (by omega)⟩ := hstep.symm
    rw [h1, ih (Nat.lt_trans hk29 (by omega)), pow_succ']

private def thetaDualNat : ℕ → V8
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 1⟩
  | 1 => ⟨0, -1, -1, 1, 0, 0, 0, 0⟩
  | 2 => ⟨-1, 1, 1, 0, -1, 0, 0, 0⟩
  | 3 => ⟨1, -1, 0, 0, 1, -1, 0, 0⟩
  | 4 => ⟨0, 1, -1, 0, 0, 1, -1, 0⟩
  | 5 => ⟨-1, -1, 1, 0, 0, 0, 1, -1⟩
  | 6 => ⟨1, 0, -1, 1, -1, 0, 0, 1⟩
  | 7 => ⟨-1, 0, 0, 0, 1, -1, 0, 0⟩
  | 8 => ⟨0, 0, 1, 0, -1, 1, -1, 0⟩
  | 9 => ⟨1, 0, -1, 0, 1, -1, 1, -1⟩
  | 10 => ⟨-1, 0, 0, 0, 0, 1, -1, 1⟩
  | 11 => ⟨0, -1, 0, 1, -1, 0, 1, -1⟩
  | 12 => ⟨0, 1, 0, 0, 0, -1, 0, 1⟩
  | 13 => ⟨0, -1, 0, 0, 1, 0, -1, 0⟩
  | 14 => ⟨0, 1, 0, 0, -1, 1, 0, -1⟩
  | 15 => ⟨0, -1, 0, 0, 1, -1, 1, 0⟩
  | 16 => ⟨0, 0, -1, 1, -1, 1, -1, 1⟩
  | 17 => ⟨-1, 0, 1, 0, 0, -1, 1, -1⟩
  | 18 => ⟨1, 0, 0, 0, 0, 0, -1, 1⟩
  | 19 => ⟨0, 0, -1, 0, 1, 0, 0, -1⟩
  | 20 => ⟨-1, 0, 1, 0, -1, 1, 0, 0⟩
  | 21 => ⟨1, -1, -1, 1, 0, -1, 1, 0⟩
  | 22 => ⟨-1, 1, 0, 0, 0, 0, -1, 1⟩
  | 23 => ⟨0, -1, 1, 0, 0, 0, 0, -1⟩
  | 24 => ⟨1, 1, -1, 0, 0, 0, 0, 0⟩
  | 25 => ⟨-1, -1, 0, 0, 1, 0, 0, 0⟩
  | 26 => ⟨0, 0, 0, 1, -2, 1, 0, 0⟩
  | 27 => ⟨0, 0, 0, 0, 1, -2, 1, 0⟩
  | 28 => ⟨0, 0, 0, 0, 0, 1, -2, 1⟩
  | 29 => ⟨0, 0, 0, 0, 0, 0, 1, -2⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def thetaDualV8 (t : Fin 30) : V8 := thetaDualNat t.1

private lemma thetaDualV8_row7 (t : Fin 30) (j : Fin 8) :
    ofV8 (thetaDualV8 t) j = WPows t 7 j := by
  fin_cases t <;> fin_cases j <;> decide

private lemma E8Tab_mulVec_theta (i : Fin 8) :
    (E8Tab *ᵥ theta) i = if i = 7 then 1 else 0 := by
  fin_cases i <;> decide

private lemma pair_theta_eq_coord7 (u : Vec8) : pair u theta = u 7 := by
  rw [pair, E8_eq_E8Tab]
  simp only [dotProduct, Fin.sum_univ_eight, E8Tab_mulVec_theta]
  norm_num

/-- The tick's `t`-th bit (`t = 0..29`) of a vector `r`: `⟨W^t r, θ⟩`. -/
def bit (r : Vec8) (t : Fin 30) : ℤ := pair ((W ^ (t : ℕ)) *ᵥ r) theta

/-- The 30-element day word of a root `r`. -/
def bitsOf (r : Vec8) : List ℤ := (List.finRange 30).map (bit r)

/-- Number of empty ticks (`bit = 0`) in one day. -/
def emptyCount (r : Vec8) : ℕ := (bitsOf r).countP (fun x => decide (x = 0))

/-- Number of active ticks (`bit ≠ 0`) in one day. -/
def carryCount (r : Vec8) : ℕ := (bitsOf r).countP (fun x => decide (x ≠ 0))

/-- Signed day sum `f(r) = -⟨r, b⟩ = ∑_{t<30} bit r t` (matching `core/tick.py` `DAY`). -/
def daySum (r : Vec8) : ℤ := - pair r b

def bitsV8 (u : V8) : List ℤ := (List.finRange 30).map (fun t => dotV8 u (thetaDualV8 t))
def emptyV8 (u : V8) : ℕ := (bitsV8 u).countP (fun x => decide (x = 0))
def carryV8 (u : V8) : ℕ := (bitsV8 u).countP (fun x => decide (x ≠ 0))
def bDualV8 : V8 := ⟨-2, -3, -2, 6, -1, -1, -1, -1⟩

private lemma E8Tab_mulVec_b (i : Fin 8) :
    (E8Tab *ᵥ b) i = - ofV8 bDualV8 i := by
  fin_cases i <;> decide

lemma bDualV8_eq (r : Vec8) : dotV8 (toV8 r) bDualV8 = daySum r := by
  rw [daySum, pair, E8_eq_E8Tab]
  simp only [dotV8, toV8, bDualV8, ofV8, dotProduct, Fin.sum_univ_eight, E8Tab_mulVec_b]
  ring

lemma bit_eq_dotV8 (r : Vec8) (t : Fin 30) :
    bit r t = dotV8 (toV8 r) (thetaDualV8 t) := by
  rw [bit, ← wpows_eq t, pair_theta_eq_coord7]
  simp only [Matrix.mulVec, dotProduct, dotV8, toV8, Fin.sum_univ_eight]
  have h : ∀ j : Fin 8, ofV8 (thetaDualV8 t) j = WPows t 7 j := thetaDualV8_row7 t
  simp only [← h, ofV8]
  ring

lemma bitsOf_eq_bitsV8 (r : Vec8) : bitsOf r = bitsV8 (toV8 r) := by
  simp only [bitsOf, bitsV8]
  exact List.map_congr_left fun t _ => bit_eq_dotV8 r t

lemma emptyCount_eq (r : Vec8) : emptyCount r = emptyV8 (toV8 r) := by
  simp only [emptyCount, emptyV8, bitsOf_eq_bitsV8]

lemma carryCount_eq (r : Vec8) : carryCount r = carryV8 (toV8 r) := by
  simp only [carryCount, carryV8, bitsOf_eq_bitsV8]

/-- Relation between `bit` and `Batch17.TheHalfInTheTick.g`:
    `bit r (t+1) = g (W^t r)` for `t < 29`, and `bit r 0 = g (W^29 r)` (`W^30 = 1`). -/
theorem bit_succ_eq_g (r : Vec8) (t : Fin 29) :
    bit r t.succ = Physics.Counts.HalfInTheTick.g ((W ^ (t : ℕ)) *ᵥ r) := by
  simp only [bit, Physics.Counts.HalfInTheTick.g, Fin.val_succ, pow_succ',
    Matrix.mulVec_mulVec]

theorem bit_zero_eq_g_29 (r : Vec8) :
    bit r 0 = Physics.Counts.HalfInTheTick.g ((W ^ 29) *ᵥ r) := by
  simp only [bit, Physics.Counts.HalfInTheTick.g, Fin.val_zero, pow_zero, Matrix.one_mulVec]
  have h : W * W ^ 29 = 1 := by
    have hp : W ^ 30 = 1 := W_pow_30
    rwa [show (30 : ℕ) = 29 + 1 from rfl, pow_succ'] at hp
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

private lemma rl_all_check :
    (rl.all fun r =>
      let u := toV8 r
      let bs := bitsV8 u
      let E := emptyV8 u
      let Q := carryV8 u
      decide (bs.length = 30 ∧ E + Q = 30 ∧ bs.sum = dotV8 u bDualV8 ∧
        bs.all (fun x => decide (x ∈ ([-2, -1, 0, 1, 2] : List ℤ))))) = true := by
  decide +kernel

/-- Every E8 root has `30` integer bits in `{-2, -1, 0, 1, 2}`, `E + Q = 30`,
    and bit sum equals `daySum r = -⟨r, b⟩`; moreover `bitsOf (W *ᵥ r)` rotates `bitsOf r`. -/
theorem all_240_counts_and_sum :
    (∀ r ∈ rl,
      (bitsOf r).length = 30 ∧
      emptyCount r + carryCount r = 30 ∧
      (bitsOf r).sum = daySum r ∧
      ∀ x ∈ bitsOf r, x ∈ ([-2, -1, 0, 1, 2] : List ℤ)) ∧
    (∀ r : Vec8, ∀ t : Fin 29, bit (W *ᵥ r) t.castSucc = bit r t.succ) ∧
    (∀ r : Vec8, bit (W *ᵥ r) 29 = bit r 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hall := List.all_eq_true.mp rl_all_check r hr
    dsimp only at hall
    rw [decide_eq_true_iff] at hall
    rcases hall with ⟨hlen, hsum_cnt, hsum_day, hmem⟩
    rw [← bitsOf_eq_bitsV8] at hlen hsum_day hmem
    rw [← emptyCount_eq, ← carryCount_eq] at hsum_cnt
    rw [bDualV8_eq] at hsum_day
    refine ⟨hlen, hsum_cnt, hsum_day, ?_⟩
    intro x hx
    have hxm := List.all_eq_true.mp hmem x hx
    rwa [decide_eq_true_iff] at hxm
  · intro r t
    simp only [bit, Fin.val_castSucc, Fin.val_succ, Matrix.mulVec_mulVec, ← pow_succ]
  · intro r
    simp only [bit, Fin.val_zero, pow_zero, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have h : W ^ 29 * W = 1 := by
      have hp := W_pow_30
      rwa [show (30 : ℕ) = 29 + 1 from rfl, pow_succ] at hp
    change pair ((W ^ 29 * W) *ᵥ r) theta = pair r theta
    rw [h, Matrix.one_mulVec]

private lemma class_counts_check :
    (rl.filter fun r => decide (emptyV8 (toV8 r) = 0 ∧ carryV8 (toV8 r) = 30)).length = 2 ∧
    (rl.filter fun r => decide (emptyV8 (toV8 r) = 10 ∧ carryV8 (toV8 r) = 20)).length = 6 ∧
    (rl.filter fun r => decide (emptyV8 (toV8 r) = 14 ∧ carryV8 (toV8 r) = 16)).length = 60 ∧
    (rl.filter fun r => decide (emptyV8 (toV8 r) = 15 ∧ carryV8 (toV8 r) = 15)).length = 52 ∧
    (rl.filter fun r => decide (emptyV8 (toV8 r) = 16 ∧ carryV8 (toV8 r) = 14)).length = 60 ∧
    (rl.filter fun r => decide (emptyV8 (toV8 r) = 18 ∧ carryV8 (toV8 r) = 12)).length = 50 ∧
    (rl.filter fun r => decide (emptyV8 (toV8 r) = 24 ∧ carryV8 (toV8 r) = 6)).length = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The seven count classes `(E, Q)` partition the `240` E8 roots with sizes
    `2, 6, 60, 52, 60, 50, 10`. -/
theorem seven_classes_exact :
    (rl.filter fun r => decide (emptyCount r = 0 ∧ carryCount r = 30)).length = 2 ∧
    (rl.filter fun r => decide (emptyCount r = 10 ∧ carryCount r = 20)).length = 6 ∧
    (rl.filter fun r => decide (emptyCount r = 14 ∧ carryCount r = 16)).length = 60 ∧
    (rl.filter fun r => decide (emptyCount r = 15 ∧ carryCount r = 15)).length = 52 ∧
    (rl.filter fun r => decide (emptyCount r = 16 ∧ carryCount r = 14)).length = 60 ∧
    (rl.filter fun r => decide (emptyCount r = 18 ∧ carryCount r = 12)).length = 50 ∧
    (rl.filter fun r => decide (emptyCount r = 24 ∧ carryCount r = 6)).length = 10 := by
  simpa only [emptyCount_eq, carryCount_eq] using class_counts_check

private lemma abs_f_check :
    (rl.all fun r =>
      let f := dotV8 (toV8 r) bDualV8
      let E := emptyV8 (toV8 r)
      let Q := carryV8 (toV8 r)
      decide (f = 0 ∨
        ((f = 1 ∨ f = -1) ∧ E = 14 ∧ Q = 16) ∨
        ((f = 2 ∨ f = -2) ∧ E = 16 ∧ Q = 14) ∨
        ((f = 3 ∨ f = -3) ∧ E = 15 ∧ Q = 15) ∨
        ((f = 4 ∨ f = -4) ∧ E = 18 ∧ Q = 12) ∨
        ((f = 5 ∨ f = -5) ∧ E = 15 ∧ Q = 15) ∨
        ((f = 6 ∨ f = -6) ∧ E = 24 ∧ Q = 6))) = true := by
  decide +kernel

/-- When `daySum r ≠ 0`, `|daySum r| ∈ {1..6}` uniquely determines `(E, Q)`. -/
theorem class_determined_by_abs_f :
    ∀ r ∈ rl, daySum r ≠ 0 →
      (Int.natAbs (daySum r) = 1 → emptyCount r = 14 ∧ carryCount r = 16) ∧
      (Int.natAbs (daySum r) = 2 → emptyCount r = 16 ∧ carryCount r = 14) ∧
      (Int.natAbs (daySum r) = 3 → emptyCount r = 15 ∧ carryCount r = 15) ∧
      (Int.natAbs (daySum r) = 4 → emptyCount r = 18 ∧ carryCount r = 12) ∧
      (Int.natAbs (daySum r) = 5 → emptyCount r = 15 ∧ carryCount r = 15) ∧
      (Int.natAbs (daySum r) = 6 → emptyCount r = 24 ∧ carryCount r = 6) ∧
      1 ≤ Int.natAbs (daySum r) ∧ Int.natAbs (daySum r) ≤ 6 := by
  intro r hr hne
  have h := List.all_eq_true.mp abs_f_check r hr
  dsimp only at h
  rw [decide_eq_true_iff, bDualV8_eq, ← emptyCount_eq, ← carryCount_eq] at h
  rcases h with h0 | ⟨h1, hE, hQ⟩ | ⟨h2, hE, hQ⟩ | ⟨h3, hE, hQ⟩ |
    ⟨h4, hE, hQ⟩ | ⟨h5, hE, hQ⟩ | ⟨h6, hE, hQ⟩
  · exact absurd h0 hne
  · rcases h1 with h' | h' <;>
      exact ⟨fun _ => ⟨hE, hQ⟩, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        by simp [h'], by simp [h']⟩
  · rcases h2 with h' | h' <;>
      exact ⟨fun _ => by simp [h'] at *, fun _ => ⟨hE, hQ⟩, fun _ => by simp [h'] at *,
        fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        by simp [h'], by simp [h']⟩
  · rcases h3 with h' | h' <;>
      exact ⟨fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => ⟨hE, hQ⟩,
        fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        by simp [h'], by simp [h']⟩
  · rcases h4 with h' | h' <;>
      exact ⟨fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        fun _ => ⟨hE, hQ⟩, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        by simp [h'], by simp [h']⟩
  · rcases h5 with h' | h' <;>
      exact ⟨fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        fun _ => by simp [h'] at *, fun _ => ⟨hE, hQ⟩, fun _ => by simp [h'] at *,
        by simp [h'], by simp [h']⟩
  · rcases h6 with h' | h' <;>
      exact ⟨fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => by simp [h'] at *,
        fun _ => by simp [h'] at *, fun _ => by simp [h'] at *, fun _ => ⟨hE, hQ⟩,
        by simp [h'], by simp [h']⟩

private lemma zero_f_split_check :
    (rl.filter fun r => decide (dotV8 (toV8 r) bDualV8 = 0)).length = 28 ∧
    (rl.filter fun r => decide (dotV8 (toV8 r) bDualV8 = 0 ∧ emptyV8 (toV8 r) = 0)).length = 2 ∧
    (rl.filter fun r => decide (dotV8 (toV8 r) bDualV8 = 0 ∧ emptyV8 (toV8 r) = 10)).length = 6 ∧
    (rl.filter fun r => decide (dotV8 (toV8 r) bDualV8 = 0 ∧ emptyV8 (toV8 r) = 18)).length = 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The `28` roots with `daySum r = 0` split `2 + 6 + 20` across `(0,30)`, `(10,20)`, `(18,12)`. -/
theorem zero_day_sum_split :
    (rl.filter fun r => decide (daySum r = 0)).length = 28 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ emptyCount r = 0 ∧ carryCount r = 30)).length = 2 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ emptyCount r = 10 ∧ carryCount r = 20)).length = 6 ∧
    (rl.filter fun r => decide (daySum r = 0 ∧ emptyCount r = 18 ∧ carryCount r = 12)).length = 20 := by
  have h := zero_f_split_check
  simp only [bDualV8_eq, ← emptyCount_eq] at h
  refine ⟨h.1, ?_, ?_, ?_⟩
  · have ha : rl.filter (fun r => decide (daySum r = 0 ∧ emptyCount r = 0 ∧ carryCount r = 30)) =
        rl.filter (fun r => decide (daySum r = 0 ∧ emptyCount r = 0)) := by
      refine List.filter_congr fun r hr => ?_
      have h30 := (all_240_counts_and_sum.1 r hr).2.1
      simp only [decide_eq_decide]; omega
    rw [ha]; exact h.2.1
  · have ha : rl.filter (fun r => decide (daySum r = 0 ∧ emptyCount r = 10 ∧ carryCount r = 20)) =
        rl.filter (fun r => decide (daySum r = 0 ∧ emptyCount r = 10)) := by
      refine List.filter_congr fun r hr => ?_
      have h30 := (all_240_counts_and_sum.1 r hr).2.1
      simp only [decide_eq_decide]; omega
    rw [ha]; exact h.2.2.1
  · have ha : rl.filter (fun r => decide (daySum r = 0 ∧ emptyCount r = 18 ∧ carryCount r = 12)) =
        rl.filter (fun r => decide (daySum r = 0 ∧ emptyCount r = 18)) := by
      refine List.filter_congr fun r hr => ?_
      have h30 := (all_240_counts_and_sum.1 r hr).2.1
      simp only [decide_eq_decide]; omega
    rw [ha]; exact h.2.2.2

private lemma Mc9_row8_def : (fun j : Fin 9 => Mc9 8 j) = ![0, 1, 1, -1, 0, 0, 0, 0, 0] := by
  decide

private lemma Mc9_row8_eq (h : Vec8) (n : ℤ) :
    frameOf (Mc9 *ᵥ ofPair h n) = n - bit h 1 := by
  rw [bit_eq_dotV8 h 1]
  have hdot : dotV8 (toV8 h) (thetaDualV8 1) = -h 1 - h 2 + h 3 := by
    simp [dotV8, toV8, thetaDualV8, thetaDualNat]
    ring
  rw [hdot]
  have hrow : frameOf (Mc9 *ᵥ ofPair h n) = ![0, 1, 1, -1, 0, 0, 0, 0, 0] ⬝ᵥ ofPair h n := by
    change (Mc9 *ᵥ ofPair h n) 8 = _
    simp only [Matrix.mulVec]
    rw [show (fun j : Fin 9 => Mc9 8 j) = ![0, 1, 1, -1, 0, 0, 0, 0, 0] from Mc9_row8_def]
  rw [hrow]
  simp only [dotProduct, ofPair, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

private lemma wOf_ofPair_eq (h : Vec8) (n : ℤ) :
    Physics.Stack.Nine.wOf (ofPair h n) = h := by
  ext i
  fin_cases i <;>
    simp [Physics.Stack.Nine.wOf, ofPair]

private lemma delta_8_eq : Physics.Stack.Nine.delta 8 = 1 := by decide

/-- **Stack level shift**: one tick `DayOutFromHub.turn9c` shifts the level `n` by
    `- ⟨W h, θ⟩ = - bit h 1 = - g h`, and `30` ticks shift `n ↦ n - daySum h = n + pair h b`. -/
theorem stack_level_shifts (h : Vec8) (n : ℤ) :
    frameOf (turn9c (ofPair h n)) = n - bit h 1 ∧
    frameOf (turn9c (ofPair h n)) = n - Physics.Counts.HalfInTheTick.g h ∧
    frameOf ((turn9c^[30]) (ofPair h n)) = n - daySum h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [turn9c_eq, Mc9_row8_eq]
  · have hg0 := bit_succ_eq_g h 0
    simp only [Fin.val_zero, pow_zero, Matrix.one_mulVec] at hg0
    rw [turn9c_eq, Mc9_row8_eq, ← hg0]
    rfl
  · rw [thirty_is_shift_out]
    simp only [frameOf, shiftBy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wOf_ofPair_eq,
      delta_8_eq, mul_one, daySum, Physics.Tick.TickIsThreeClocks.b]
    change ofPair h n 8 + pair h Physics.Tick.DayOutFromHub.betaC =
      n - -pair h Physics.Tick.DayOutFromHub.betaC
    have h8 : ofPair h n 8 = n := rfl
    rw [h8]; ring

end Physics.Tick.CountsOfARoot
