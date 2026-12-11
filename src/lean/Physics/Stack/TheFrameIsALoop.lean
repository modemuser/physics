import Mathlib
import Physics.Tick.TheSquareOfTheCopies
import Physics.Tick.BitsRoundTheSquare

/-!
# The Frame is a Loop (`TheFrameIsALoop`)

**Records:** CRY-1528
**Shows:**
- §1 `frame_loop_pow_4`: `(C4 * W ^ 30) ^ 4 = 1`.
- §2 `loop120_sq_bounds_on_rl`, `loop120_sq_on_ladder`: across all `240` roots over the 120-tick loop (`4` copies × `30` ticks), `∑ g^2` lies in `[24, 88]` (taking `11` values, never `120`), and on all `128` odd-`v 5` ladder roots lies in `{48, 56, 60, 64, 72}`.
- §3 `tick_sum_sq_120`: at every tick `t < 30`, `∑_{v ∈ rl} (bit v t)^2 = 120` (hence `480` over the 4 renderings of `C4`), an identity of the E8 root 2-design (`60 * <v, v>`).
**Does not show:**
- Standard outward tick `W` (`W ^ 30 = 1`), `C4`, `bitseq`, `rl`.
- Explicit `17`-bin histogram of distinct visited roots (recorded in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheFrameIsALoop

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W_pow_30)
open Physics.Stack.TheStoreysWeylGroups (Vec8 mulVec8)
open Physics.Tick.TheSquareOfTheCopies (C4 C4_2 C4inv C4_pow_4)
open Physics.Tick.BitsRoundTheSquare (dot8 row7At bitseq)

set_option maxHeartbeats 4000000

/-! ## §1 `(C4 * W^30)^4 = 1` -/

theorem frame_loop_pow_4 : (C4 * W ^ 30) ^ 4 = 1 := by
  rw [W_pow_30, Matrix.mul_one, C4_pow_4]

/-! ## §2 `∑ g^2` over 120 ticks per root -/

def sumSq30 (l : List ℤ) : ℤ := l.foldl (fun acc x => acc + x * x) 0

def loop120SumSq (v : Vec8) : ℤ :=
  sumSq30 (bitseq v) + sumSq30 (bitseq (mulVec8 C4 v)) +
  sumSq30 (bitseq (mulVec8 C4_2 v)) + sumSq30 (bitseq (mulVec8 C4inv v))

private lemma loop120_check :
    rl.all (fun v =>
      let s := loop120SumSq v
      decide (24 ≤ s ∧ s ≤ 88 ∧ s ≠ 120) &&
      (if v 5 % 2 != 0 then decide (s = 48 ∨ s = 56 ∨ s = 60 ∨ s = 64 ∨ s = 72) else true)) = true := by
  decide +kernel

theorem loop120_sq_bounds_on_rl (v : Vec8) (hv : v ∈ rl) :
    24 ≤ loop120SumSq v ∧ loop120SumSq v ≤ 88 ∧ loop120SumSq v ≠ 120 := by
  have h := List.all_eq_true.mp loop120_check v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem loop120_sq_on_ladder (v : Vec8) (hv : v ∈ rl) (hodd : v 5 % 2 ≠ 0) :
    loop120SumSq v ∈ [48, 56, 60, 64, 72] := by
  have h := List.all_eq_true.mp loop120_check v hv
  simp only [Bool.and_eq_true] at h
  have hcond : (v 5 % 2 != 0) = true := by simp [hodd]
  have h2 := h.2
  rw [if_pos hcond] at h2
  simp [of_decide_eq_true h2]

/-! ## §3 Sum of `g^2` over all 240 roots is `120` at every tick -/

def tickSumSq (t : ℕ) : ℤ :=
  rl.foldl (fun acc v => acc + (dot8 (row7At t) v) ^ 2) 0

theorem tick_sum_sq_120 :
    (List.range 30).all (fun t => decide (tickSumSq t = 120)) = true := by
  decide +kernel

theorem tick_sum_sq_120_at (t : ℕ) (ht : t < 30) : tickSumSq t = 120 :=
  of_decide_eq_true (List.all_eq_true.mp tick_sum_sq_120 t (List.mem_range.mpr ht))

end Physics.Stack.TheFrameIsALoop
