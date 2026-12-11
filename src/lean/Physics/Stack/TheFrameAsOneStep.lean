import Mathlib
import Physics.Stack.TheLatchTurnsInFour

/-!
# The Frame As One Step (`TheFrameAsOneStep`)

**Records:** CRY-1477
**Shows:**
- §1 `frameOperator_eq_one`: `sMat 1 * W ^ 30 * sMat 0 * W ^ 30 * sMat 1 * W ^ 30 * sMat 0 * W ^ 30 = 1`. Since `W ^ 30 = 1` and `sMat 0, sMat 1` are commuting involutions, the four-day frame with latch flips between days is a closed loop (`= 1`) whose only output is the four day sums.
- §2 `interleaved_single_tick_order_15`: interleaving single ticks `U₁ := sMat 1 * W * sMat 0 * W * sMat 1 * W * sMat 0 * W` gives an operator of exact order `15` (`U₁ ^ 15 = 1`, `U₁ ^ 3 ≠ 1`, `U₁ ^ 5 ≠ 1`), not `1`.
**Does not show:**
- `W` (`TickIsThreeClocks.W`), `sMat 0`, `sMat 1` (`E2` latch flips).
- Orders of `sMat 1 * W^k * sMat 0 * W^k * sMat 1 * W^k * sMat 0 * W^k` for intermediate `k` (computed in `computation script`: `15, 12, 9, 2, 6, 2, 1, 1` for `k | 30`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheFrameAsOneStep

open Matrix Physics.E8.Storeys
open Physics.Tick.TickIsThreeClocks (W W_pow_30)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour

set_option maxHeartbeats 4000000

def frameOperator : Mat8 :=
  sMat 1 * W ^ 30 * sMat 0 * W ^ 30 * sMat 1 * W ^ 30 * sMat 0 * W ^ 30

theorem frameOperator_eq_one : frameOperator = 1 := by
  unfold frameOperator
  rw [W_pow_30]
  simp only [Matrix.mul_one]
  have hcomm := e2_relations_and_exact.2.1
  calc sMat 1 * sMat 0 * sMat 1 * sMat 0
      = (sMat 0 * sMat 1) * sMat 1 * sMat 0 := by rw [hcomm]
    _ = sMat 0 * (sMat 1 * sMat 1) * sMat 0 := by simp only [Matrix.mul_assoc]
    _ = sMat 0 * sMat 0 := by rw [sMat_sq 1, Matrix.mul_one]
    _ = 1 := sMat_sq 0

def interleavedU1 : Mat8 :=
  sMat 1 * W * sMat 0 * W * sMat 1 * W * sMat 0 * W

theorem interleaved_single_tick_order_15 :
    interleavedU1 ^ 15 = 1 ∧ interleavedU1 ^ 3 ≠ 1 ∧ interleavedU1 ^ 5 ≠ 1 ∧
    ∀ k : ℕ, 1 ≤ k → k < 15 → interleavedU1 ^ k ≠ 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun k hk1 hk15 => ?_⟩
  interval_cases k <;> decide +kernel

end Physics.Stack.TheFrameAsOneStep
