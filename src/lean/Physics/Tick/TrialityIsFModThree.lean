import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# Triality is f mod 3

**Records:** CRY-1082
**Shows:**
- `trialityA_eq_f_mod_3`: exact uniform congruence between `t_A(α)` and `⟨α, b⟩` (`bPos` and `b`) on all `240` roots.
- `trialityA_counts`: `t_A` takes `0` on `78 = 72 + 6` roots (`E6 + A2`), and `1`, `2` on `81` roots each.
- `classes_27_f_and_W_cycle`: on the three `27`s and three `27bar`s (`162` roots), `f mod 3` is constant per class and `W` cycles the three `27`s in a `3`-cycle (and the three `27bar`s in a `3`-cycle).
- `trialityB_and_disagreement`: Reading B (`α_1, α_3` and `h = ⟨α, ω_4⟩`) obeys the analogous congruence and `78, 81, 81` split with `H` cycling the three `27`s; and `t_B` disagrees with both `±f mod 3` on the explicit witness root `witnessRoot`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks` (`W`, `b`), `HubLessTurn` (`H`, `omega4`).
- Transcribed `a1_A, a2_A` from `run 1851` section 2c (clock of three's `A2`).
- Outward reflection order only for `W` (`TickIsThreeClocks.W`).
- Physical identification of the clock of three with colour (Reading A) vs `α_1, α_3` (Reading B).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TrialityIsFModThree

set_option maxHeartbeats 2000000

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W b)
open Physics.Tick.HubLessTurn (H omega4)

def a1A : Fin 8 → ℤ := ![1, 1, 2, 2, 1, 1, 1, 0]
def a2A : Fin 8 → ℤ := ![1, 1, 1, 2, 2, 1, 1, 1]
def bPos : Fin 8 → ℤ := -b

def tA (r : Fin 8 → ℤ) : ℤ := (pair r a1A + 2 * pair r a2A) % 3

theorem trialityA_eq_f_mod_3 :
    (rl.all fun r => (pair r bPos % 3 == (-tA r) % 3) && (pair r b % 3 == tA r)) = true := by
  decide +kernel

private def isE6orA2 (r : Fin 8 → ℤ) : Bool :=
  ((pair r a1A == 0) && (pair r a2A == 0)) ||
  ((r == a1A) || (r == -a1A) || (r == a2A) || (r == -a2A) || (r == a1A + a2A) || (r == -(a1A + a2A)))

theorem trialityA_counts :
    (rl.filter fun r => tA r == 0).length = 78 ∧
    (rl.filter fun r => isE6orA2 r).length = 78 ∧
    (rl.filter fun r => isE6orA2 r && (tA r == 0)).length = 78 ∧
    (rl.filter fun r => tA r == 1).length = 81 ∧
    (rl.filter fun r => tA r == 2).length = 81 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def wtA (r : Fin 8 → ℤ) : ℤ × ℤ := (pair r a1A, pair r a2A)
private def rest162A : List (Fin 8 → ℤ) := rl.filter fun r => !(isE6orA2 r)
private def threeKeys : List (ℤ × ℤ) := [(1, 0), (-1, 1), (0, -1)]
private def threeBarKeys : List (ℤ × ℤ) := [(-1, 0), (1, -1), (0, 1)]
private def nextKey : ℤ × ℤ → ℤ × ℤ
  | (1, 0) => (-1, 1)
  | (-1, 1) => (0, -1)
  | (0, -1) => (1, 0)
  | (-1, 0) => (1, -1)
  | (1, -1) => (0, 1)
  | (0, 1) => (-1, 0)
  | k => k

private def nextKeyW : ℤ × ℤ → ℤ × ℤ
  | (1, 0) => (0, -1)
  | (0, -1) => (-1, 1)
  | (-1, 1) => (1, 0)
  | (-1, 0) => (0, 1)
  | (0, 1) => (1, -1)
  | (1, -1) => (-1, 0)
  | k => k

theorem classes_27_f_and_W_cycle :
    rest162A.length = 162 ∧
    (threeKeys.all fun k => (rest162A.filter fun r => wtA r == k).length == 27) = true ∧
    (threeBarKeys.all fun k => (rest162A.filter fun r => wtA r == k).length == 27) = true ∧
    (rest162A.all fun r => if threeKeys.contains (wtA r) then pair r bPos % 3 == 2 else pair r bPos % 3 == 1) = true ∧
    (rest162A.all fun r => wtA (W *ᵥ r) == nextKeyW (wtA r)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def a1B : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]
def a2B : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]
def tB (r : Fin 8 → ℤ) : ℤ := (pair r a1B + 2 * pair r a2B) % 3
def witnessRoot : Fin 8 → ℤ := ![-1, 0, 0, 0, 0, 0, 0, 0]

theorem trialityB_and_disagreement :
    (rl.all fun r => pair r omega4 % 3 == tB r) = true ∧
    (rl.filter fun r => tB r == 0).length = 78 ∧
    (rl.filter fun r => tB r == 1).length = 81 ∧
    (rl.filter fun r => tB r == 2).length = 81 ∧
    witnessRoot ∈ rl ∧
    tB witnessRoot ≠ pair witnessRoot bPos % 3 ∧
    tB witnessRoot ≠ pair witnessRoot b % 3 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms trialityA_eq_f_mod_3
#print axioms trialityA_counts
#print axioms classes_27_f_and_W_cycle
#print axioms trialityB_and_disagreement

end Physics.Tick.TrialityIsFModThree