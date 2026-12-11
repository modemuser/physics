import Mathlib
import Physics.Stack.FourRenderings
import Physics.Particles.TheStoreysClocksOnTheRing

/-!
# Turns About a χ (`TurnsAboutAChi`)

**Records:** CRY-1486
**Shows:**
- §1 `g7_props`: `g7 := W7_8 ^ 3` has exact order `4` (`g7^4 = 1`, `g7^2 ≠ 1`), stabilizes `theta` (`g7 *ᵥ theta = theta`), and preserves `E8` (`g7ᵀ * E8 * g7 = E8`).
- §2 `g7_dayVec_gram`: `(dayVec, g7 dayVec, g7^2 dayVec, g7^3 dayVec)` each have squared length `30` (`sum = 120`) and exact Gram matrix `[[30,27,26,27],[27,30,27,26],[26,27,30,27],[27,26,27,30]]`.
- §3 `g7_sq_not_neg_on_bperp`: `g7^2 ≠ -1` on `b_⊥` (`2 • dayVec - theta`), because `g7` has a `4`-dimensional `+1`-eigenspace (`(1^4, -1^2, ±i^1)`).
- §4 `g7 chain order 30`: all four storeys `g7^k * W * g7^(4 - k)` (`k = 0..3`) have exact order `30`.
- §5 `g7_four_daySums_rank4`: over `240` roots, the four day sums `⟨α, g7^k dayVec⟩` achieve `117` distinct quadruples and full rank `4` (`det = 36 ≠ 0` on `[node 0, node 1, node 4, node 7]`), breaking the square relation `q 0 + q 2 = q 1 + q 3` (witness `node 0`: `(-2, -2, 0, -2)`).
**Does not show:**
- `W7_8` (the `E7` order-12 turn from `TheStoreysClocksOnTheRing`), `W`, `theta`, `dayVec`.
- Exhaustive enumeration of all `2,903,040` elements of `W(E7)` (`9` order-4 conjugacy classes found in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TurnsAboutAChi

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W_pow_30 W_pow_ne_one theta)
open Physics.Particles.TheStoreysClocksOnTheRing (W7_8 embedded_turns_from_reflections)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour
open Physics.Stack.FourRenderings

set_option maxHeartbeats 4000000

def g7 : Mat8 := W7_8 ^ 3

theorem g7_props :
    g7 ^ 4 = 1 ∧ g7 ≠ 1 ∧ g7 ^ 2 ≠ 1 ∧
    g7 *ᵥ theta = theta ∧
    g7ᵀ * E8 * g7 = E8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

def g7FixedVecs : Fin 4 → Vec8 := fun k => (g7 ^ k.1) *ᵥ dayVec

def g7GramExpected : Matrix (Fin 4) (Fin 4) ℤ :=
  !![30, 27, 26, 27;
     27, 30, 27, 26;
     26, 27, 30, 27;
     27, 26, 27, 30]

theorem g7_dayVec_gram :
    (∀ i j : Fin 4, pair (g7FixedVecs i) (g7FixedVecs j) = g7GramExpected i j) ∧
    (∑ i : Fin 4, pair (g7FixedVecs i) (g7FixedVecs i)) = 120 := by
  refine ⟨fun i j => ?_, by decide +kernel⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem g7_sq_not_neg_on_bperp :
    let twoBPerp : Vec8 := (2 : ℤ) • dayVec - theta
    pair twoBPerp theta = 0 ∧
    (g7 ^ 2) *ᵥ twoBPerp ≠ -twoBPerp :=
  ⟨by decide +kernel, by decide +kernel⟩

def g7Tower (k : Fin 4) : Mat8 := (g7 ^ k.1) * W * (g7 ^ (4 - k.1))

theorem g7_towers_order_30 (k : Fin 4) :
    (g7Tower k) ^ 30 = 1 ∧ ∀ m : ℕ, 1 ≤ m → m < 30 → (g7Tower k) ^ m ≠ 1 := by
  have hk_inv : (g7 ^ k.1) * (g7 ^ (4 - k.1)) = 1 := by
    rw [← pow_add]
    have h4 : k.1 + (4 - k.1) = 4 := Nat.add_sub_cancel' (Nat.le_of_lt k.2)
    rw [h4, g7_props.1]
  have hk_inv2 : (g7 ^ (4 - k.1)) * (g7 ^ k.1) = 1 := by
    rw [← pow_add]
    have h4 : (4 - k.1) + k.1 = 4 := by omega
    rw [h4, g7_props.1]
  have hpow : ∀ m : ℕ, (g7Tower k) ^ m = (g7 ^ k.1) * W ^ m * (g7 ^ (4 - k.1)) := by
    intro m
    induction m with
    | zero => simpa [g7Tower] using hk_inv.symm
    | succ n ih =>
      rw [pow_succ, ih, g7Tower]
      calc (g7 ^ k.1) * W ^ n * (g7 ^ (4 - k.1)) * ((g7 ^ k.1) * W * (g7 ^ (4 - k.1)))
          = (g7 ^ k.1) * W ^ n * ((g7 ^ (4 - k.1)) * (g7 ^ k.1)) * W * (g7 ^ (4 - k.1)) := by
              simp only [Matrix.mul_assoc]
        _ = (g7 ^ k.1) * W ^ n * W * (g7 ^ (4 - k.1)) := by rw [hk_inv2, Matrix.mul_one]
        _ = (g7 ^ k.1) * (W ^ n * W) * (g7 ^ (4 - k.1)) := by simp only [Matrix.mul_assoc]
        _ = (g7 ^ k.1) * W ^ (n + 1) * (g7 ^ (4 - k.1)) := by rw [← pow_succ]
  refine ⟨?_, fun m hm1 hm30 h => ?_⟩
  · rw [hpow 30, W_pow_30, Matrix.mul_one]; exact hk_inv
  · rw [hpow m] at h
    have hW : W ^ m = 1 := by
      have h1 := congrArg (fun M => (g7 ^ (4 - k.1)) * M * (g7 ^ k.1)) h
      calc W ^ m = 1 * W ^ m * 1 := by simp
        _ = ((g7 ^ (4 - k.1)) * (g7 ^ k.1)) * W ^ m * ((g7 ^ (4 - k.1)) * (g7 ^ k.1)) := by
            rw [hk_inv2]
        _ = (g7 ^ (4 - k.1)) * ((g7 ^ k.1) * W ^ m * (g7 ^ (4 - k.1))) * (g7 ^ k.1) := by
            simp only [Matrix.mul_assoc]
        _ = (g7 ^ (4 - k.1)) * 1 * (g7 ^ k.1) := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one]; exact hk_inv2
    exact W_pow_ne_one m hm1 hm30 hW

def g7Frame (v : Vec8) (k : Fin 4) : ℤ := pair v (g7FixedVecs k)

theorem g7_breaks_square_and_rank4 :
    let q0 : Fin 4 → ℤ := g7Frame (node 0)
    q0 = ![-2, -2, 0, -2] ∧
    q0 0 + q0 2 ≠ q0 1 + q0 3 ∧
    (let nodes4 : Fin 4 → Vec8 := ![node 0, node 1, node 4, node 7]
     let M4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun r c => g7Frame (nodes4 r) c
     M4.det = 36 ∧ M4.det ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def g7FrameKey (v : Vec8) : List ℤ :=
  [pair8 v dayVec, pair8 v (g7 *ᵥ dayVec), pair8 v ((g7 ^ 2) *ᵥ dayVec),
   pair8 v ((g7 ^ 3) *ᵥ dayVec)]

theorem g7_distinct_4tuples_117 : (rl.map g7FrameKey).eraseDups.length = 117 := by
  decide +kernel

end Physics.Stack.TurnsAboutAChi
