import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The storeys' clocks on the ring

**Records:** CRY-1144
**Shows:**
- `embedded_turns_from_reflections`: `W6_8` (outward product on `nodes 1..6, theta6`) has order `6`, `W7_8` (outward product on `nodes 1..7, theta7`) has order `12`, `W7_4 = W7_8^4` and `W6_3 = W6_8^3` match the explicit integer matrices, preserve the `E8` Cartan form, and `W7_4` has order `3`.
- `W7_4_permutes_ten_objects`: `W7_4` fixes all five still objects `fiveCS 0..4` pointwise, and acts on the five turning objects `fiveCT 0..4` as the `3`-cycle `(0 1 2)` fixing `3, 4`.
- `W6_3_is_reflection_and_swaps`: `W6_3` equals the `E8` reflection in the explicit root `r_W63 = ![0, 1, 1, 1, 1, 0, 0, 0]` (`r_W63 ∈ rl`), fixes `fiveCS 0..4` pointwise, and swaps `fiveCT 1 ↔ fiveCT 2` while fixing `0, 3, 4` (`= refl (cT_1 - cT_2)/5`).
- `W_is_five_cycle`: `W` acts on `fiveCT 0..4` as the `5`-cycle `0 → 1 → 2 → 3 → 4 → 0`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`.
- Embedding of `E6` (`nodes 1..6`, highest root `theta6 = [1,2,2,3,2,1,0,0]`) and `E7` (`nodes 1..7`, highest root `theta7 = [2,2,3,4,3,2,1,0]`) in `E8` in outward order.
- Transcribed `fiveCS` (`5 * cS_i`) and `fiveCT` (`5 * cT_a`, `run 1866` / `TwoAdjacentObjectsMarkTheCharge` ring numbering where `W7^4 = (0 1 2)` and `W6^3 = (1 2)`).
- Other orders of `E7`'s (`128`) and `E6`'s (`64`) affine products (run 1866: only `2` of `128` give a `3`-cycle).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.TheStoreysClocksOnTheRing

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)

set_option maxHeartbeats 4000000

def reflVec (r : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (∑ k : Fin 8, E8 k j * r k)

def reflSimple (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then E8 k j else 0)

def theta6 : Fin 8 → ℤ := ![1, 2, 2, 3, 2, 1, 0, 0]
def theta7 : Fin 8 → ℤ := ![2, 2, 3, 4, 3, 2, 1, 0]

/-- Outward word `[4, 2, 3, 5, 1] ++ ... ++ [0]` (0-based simple nodes `[3, 1, 2, 4, 0, ...]`),
applied left-to-right from `l` to `r` as in `M := S[k] @ M`. -/
def W6_8 : Matrix (Fin 8) (Fin 8) ℤ :=
  reflVec theta6 * reflSimple 5 * reflSimple 0 * reflSimple 4 * reflSimple 2 * reflSimple 1 * reflSimple 3

def W7_8 : Matrix (Fin 8) (Fin 8) ℤ :=
  reflVec theta7 * reflSimple 6 * reflSimple 5 * reflSimple 0 * reflSimple 4 * reflSimple 2 * reflSimple 1 * reflSimple 3

def W7_4 : Matrix (Fin 8) (Fin 8) ℤ := W7_8 ^ 4
def W6_3 : Matrix (Fin 8) (Fin 8) ℤ := W6_8 ^ 3

def rW63 : Fin 8 → ℤ := ![0, 1, 1, 1, 1, 0, 0, 0]

def fiveCS : Fin 5 → Fin 8 → ℤ
  | 0 => ![6, 7, 11, 15, 10, 7, 6, 2]
  | 1 => ![-4, -3, -4, -5, -5, -3, -4, -3]
  | 2 => ![1, 2, 1, 5, 5, 2, 1, 2]
  | 3 => ![-4, -8, -9, -15, -10, -8, -4, -3]
  | 4 => ![1, 2, 1, 0, 0, 2, 1, 2]

def fiveCT : Fin 5 → Fin 8 → ℤ
  | 0 => ![2, -1, 2, 0, 0, -1, -3, -1]
  | 1 => ![-3, -1, -3, -5, -5, -6, -3, -1]
  | 2 => ![-3, -6, -8, -10, -10, -6, -3, -1]
  | 3 => ![2, 4, 7, 10, 10, 9, 7, 4]
  | 4 => ![2, 4, 2, 5, 5, 4, 2, -1]

def pi74 : Fin 5 → Fin 5 := ![1, 2, 0, 3, 4]
def pi63 : Fin 5 → Fin 5 := ![0, 2, 1, 3, 4]
def pi8  : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]

theorem embedded_turns_from_reflections :
    W6_8 ^ 6 = 1 ∧ W6_8 ^ 2 ≠ 1 ∧ W6_8 ^ 3 ≠ 1 ∧
    W7_8 ^ 12 = 1 ∧ W7_8 ^ 4 ≠ 1 ∧ W7_8 ^ 6 ≠ 1 ∧
    W7_4 ^ 3 = 1 ∧ W7_4 ≠ 1 ∧
    W7_4ᵀ * E8 * W7_4 = E8 ∧ W6_3ᵀ * E8 * W6_3 = E8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel⟩

theorem W7_4_permutes_ten_objects :
    ((List.finRange 5).all fun i => decide (W7_4 *ᵥ fiveCS i = fiveCS i)) = true ∧
    ((List.finRange 5).all fun a => decide (W7_4 *ᵥ fiveCT a = fiveCT (pi74 a))) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem W6_3_is_reflection_and_swaps :
    rl.contains rW63 = true ∧
    5 • rW63 = fiveCT 1 - fiveCT 2 ∧
    W6_3 = reflVec rW63 ∧
    W6_3 ^ 2 = 1 ∧
    ((List.finRange 5).all fun i => decide (W6_3 *ᵥ fiveCS i = fiveCS i)) = true ∧
    ((List.finRange 5).all fun a => decide (W6_3 *ᵥ fiveCT a = fiveCT (pi63 a))) = true := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel⟩

theorem W_is_five_cycle :
    ((List.finRange 5).all fun a => decide (W *ᵥ fiveCT a = fiveCT (pi8 a))) = true := by
  decide +kernel

#print axioms embedded_turns_from_reflections
#print axioms W7_4_permutes_ten_objects
#print axioms W6_3_is_reflection_and_swaps
#print axioms W_is_five_cycle

end Physics.Particles.TheStoreysClocksOnTheRing
