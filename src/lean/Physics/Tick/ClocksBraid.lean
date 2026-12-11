import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# The clocks braid

**Records:** CRY-1115
**Shows:**
- `clocks_powers_eq`: `a2 = W ^ 15`, `a3 = W ^ 10`, `a5 = W ^ 6`, `b2 = H ^ 15`, `b3 = H ^ 10`, `b5 = H ^ 6`, and the inverses `a3Inv = W ^ 20`, `b3Inv = H ^ 20`, `a5Inv = W ^ 24`, `b5Inv = H ^ 24`.
- `clocks_orders`: `a2 ^ 2 = 1`, `b2 ^ 2 = 1`, `a3 ^ 3 = 1`, `b3 ^ 3 = 1`, `a5 ^ 5 = 1`, `b5 ^ 5 = 1`, `a3 * a3Inv = 1`, `b3 * b3Inv = 1`, `a5 * a5Inv = 1`, `b5 * b5Inv = 1`, and none is `1` (step `a5 ^ 2 = 1`).
- `clocks_braid`: `a2 * b2 * a2 = b2 * a2 * b2`, `a3 * b3 * a3 = b3 * a3 * b3`, `a5 * b5 * a5 = b5 * a5 * b5`.
- `clocks_inv_no_braid`: for `p = 3, 5`, `(a_p, b_p⁻¹)` and `(a_p⁻¹, b_p)` do NOT braid (`≠`).
- `clocks_two_three_commute`: `a2 * b3 = b3 * a2` and `a3 * b2 = b2 * a3`.
**Does not show:**
- `TickIsThreeClocks.W`, `W6`, `W10`, `W15`, `W20`, `W24` (outward reflection order only).
- `HubLessTurn.H`, `H6`, `H10`, `H15`, `H20`, `H24` (the hub-less turn of earlier stage and earlier stage).
- Outward reflection order only (`TickIsThreeClocks.W`, not all 256 orders).
- `H` is the fixed hub-less turn of earlier stage/10; nothing is shown about the groups `<a_p, b_p>` generated.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ClocksBraid

open Matrix
open Physics.Tick.TickIsThreeClocks
  (W W6 W10 W15 W20 W24 W_pow_6 W_pow_10 W_pow_15 W_pow_20 W_pow_24)
open Physics.Tick.HubLessTurn
  (H H6 H10 H15 H20 H24 H_pow_6 H_pow_10 H_pow_15 H_pow_20 H_pow_24)

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def a2 : Mat8 := W15
def a3 : Mat8 := W10
def a5 : Mat8 := W6
def b2 : Mat8 := H15
def b3 : Mat8 := H10
def b5 : Mat8 := H6

def a3Inv : Mat8 := W20
def b3Inv : Mat8 := H20
def a5Inv : Mat8 := W24
def b5Inv : Mat8 := H24

theorem clocks_powers_eq :
    a2 = W ^ 15 ∧ a3 = W ^ 10 ∧ a5 = W ^ 6 ∧
    b2 = H ^ 15 ∧ b3 = H ^ 10 ∧ b5 = H ^ 6 ∧
    a3Inv = W ^ 20 ∧ b3Inv = H ^ 20 ∧ a5Inv = W ^ 24 ∧ b5Inv = H ^ 24 := by
  refine ⟨W_pow_15.symm, W_pow_10.symm, W_pow_6.symm,
          H_pow_15.symm, H_pow_10.symm, H_pow_6.symm,
          W_pow_20.symm, H_pow_20.symm, W_pow_24.symm, H_pow_24.symm⟩

theorem clocks_orders :
    a2 ^ 2 = 1 ∧ b2 ^ 2 = 1 ∧
    a3 ^ 3 = 1 ∧ b3 ^ 3 = 1 ∧
    a5 ^ 5 = 1 ∧ b5 ^ 5 = 1 ∧
    a3 * a3Inv = 1 ∧ b3 * b3Inv = 1 ∧
    a5 * a5Inv = 1 ∧ b5 * b5Inv = 1 ∧
    a2 ≠ 1 ∧ b2 ≠ 1 ∧ a3 ≠ 1 ∧ b3 ≠ 1 ∧ a5 ≠ 1 ∧ b5 ≠ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem clocks_braid :
    a2 * b2 * a2 = b2 * a2 * b2 ∧
    a3 * b3 * a3 = b3 * a3 * b3 ∧
    a5 * b5 * a5 = b5 * a5 * b5 := by
  exact ⟨by decide, by decide, by decide⟩

theorem clocks_inv_no_braid :
    a3 * b3Inv * a3 ≠ b3Inv * a3 * b3Inv ∧
    a3Inv * b3 * a3Inv ≠ b3 * a3Inv * b3 ∧
    a5 * b5Inv * a5 ≠ b5Inv * a5 * b5Inv ∧
    a5Inv * b5 * a5Inv ≠ b5 * a5Inv * b5 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem clocks_two_three_commute :
    a2 * b3 = b3 * a2 ∧ a3 * b2 = b2 * a3 := by
  exact ⟨by decide, by decide⟩

#print axioms clocks_powers_eq
#print axioms clocks_orders
#print axioms clocks_braid
#print axioms clocks_inv_no_braid
#print axioms clocks_two_three_commute

end Physics.Tick.ClocksBraid
