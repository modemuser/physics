import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.HubLessTurn

/-!
# The bridge is the five's half twist

**Records:** CRY-1146
**Shows:**
- `delta5_bridge`: `Delta_5 * a_5 = b_5 * Delta_5`, `Delta_5 * b_5 = a_5 * Delta_5`, `Delta_5^3 * W = H * Delta_5^3`, `Delta_5^3 = gMat * W^24`, and `Delta_5^10 = -1`.
- `delta2_is_reflection`: `Delta_2` equals the `E8` reflection in `rD2 = ![-1, -1, -2, -3, -2, -2, -1, -1]` (`rD2 ∈ rl`).
- `delta3_sq_eigenvalues`: `(Delta_3^2)^2 = 1`, `trace (Delta_3^2) = 0`, `ebMat * ebAdj = (4 : ℤ) • 1` (so `ebMat.det ≠ 0`), and the `8` columns satisfy `Delta_3^2 *ᵥ v = v` on `0..3` and `-v` on `4..7` (hence `Delta_3^2` has eigenvalues `(+1)^4 (-1)^4` over `ℚ`).
- `six_ordered_products_not_bridge`: none of the `6` ordered products `Delta_i * Delta_j * Delta_k` (`{i, j, k} = {2, 3, 5}`) conjugates `W` to `H` (`P * W ≠ H * P`).
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`, `HubLessTurn` (`H`, `reflSimple`).
- Transcribed `40`-reflection word `wordG` (and its step table verified step-by-step), `rD2` (root of `Delta_2`), and integer eigenbasis `ebCols` for `Delta_3^2` (with scaled inverse `ebAdj`) from `DataDump/dump.py`.
- Outward reflection order only (`W`, `H`).
- Lift of the half twists to the `248`-state Lie algebra (`run 1861` part 2).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheBridgeIsTheFivesHalfTwist

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W6 W10 W15 W24)
open Physics.Tick.HubLessTurn (H H6 H10 H15 reflSimple)

set_option maxHeartbeats 4000000

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
abbrev Vec8 := Fin 8 → ℤ

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

def mul8 (A B : Mat8) : Mat8 := Matrix.of fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c +
  A r 4 * B 4 c + A r 5 * B 5 c + A r 6 * B 6 c + A r 7 * B 7 c

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

private lemma mul8_eq (A B : Mat8) : A * B = mul8 A B := by
  ext r c; simp [Matrix.mul_apply, Fin.sum_univ_succ, mul8]; ring

def wordMat (wd : List (Fin 8)) : Mat8 := wd.foldl (fun M k => M * reflSimple k) 1

def wordG : List (Fin 8) :=
  [3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6,
   7, 4, 3, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 3, 4, 3, 0, 2, 1, 0]

def gMat : Mat8 := wordMat wordG

def flatStep : ℕ → List ℤ
  | 0 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 1 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 2 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 3 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 4 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, 1, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 5 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, -1, 1, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 6 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, 1, 2, 0, -1, 1, 0, -1, 1, 0, 1, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 7 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, 2, 0, 0, -1, 1, -1, 1, 0, 1, 1, 0, -1, 1, -1, 1, 0, 0, 0, 1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 8 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, 1, 0, 1, 2, 0, 0, 0, -1, 0, 1, 0, 1, 1, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 9 => [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, -1, 1, 0, 1, -2, 0, 2, 0, -1, 0, 1, 0, -1, 1, 1, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 10 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 1, 0, 1, -1, 1, -1, 1, 0, 1, 0, 2, -2, 2, -1, 0, 1, 0, 0, 2, -1, 1, -1, 0, 1, 0, 1, 1, -1, 1, -1, 0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 11 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 2, 0, -2, 1, 0, 1, 0, 0, 2, 0, -1, 0, 0, 1, 0, 1, 1, 0, -1, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 12 => [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, -1, 1, 0, 0, 2, 0, -1, 1, -1, 0, 1, 0, 3, 0, -2, 2, -2, 1, 0, 1, 2, 0, -2, 2, -1, 0, 0, 1, 1, 1, -1, 1, -1, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 13 => [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 1, 0, 0, 2, 1, 0, -1, 0, 0, 1, 0, 3, 2, 0, -2, 0, 1, 0, 1, 2, 2, 0, -2, 1, 0, 0, 1, 1, 2, 0, -1, 0, 0, 0, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 14 => [-1, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 1, 0, 0, -2, 1, 2, -1, 0, 0, 1, 0, -3, 2, 3, -2, 0, 1, 0, 1, -2, 2, 2, -2, 1, 0, 0, 1, -1, 2, 1, -1, 0, 0, 0, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 15 => [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 1, -2, 1, 0, 0, 1, 0, 0, 2, -3, 1, 0, 1, 0, 1, 0, 2, -2, 0, 1, 0, 0, 1, 0, 2, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 16 => [0, 0, -1, 1, 0, 0, 0, 0, 0, -1, -1, 1, 0, 1, 0, 0, 0, -1, -2, 2, 0, 0, 1, 0, 0, -2, -3, 3, 0, 1, 0, 1, 0, -2, -2, 2, 1, 0, 0, 1, 0, -2, -1, 2, 0, 0, 0, 1, 1, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 17 => [0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0, 1, 0, -2, 2, 0, 1, 0, 0, 1, 0, -3, 3, 1, 0, 1, 0, 0, 0, -2, 3, 0, 0, 1, 0, 0, 1, -2, 2, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 18 => [0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 1, 0, 0, -2, 2, 1, 0, 0, 1, 0, 0, -3, 4, 0, 1, 0, 0, 0, 1, -3, 3, 0, 1, 0, 0, 1, 0, -2, 2, 0, 1, 1, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 19 => [0, 1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -2, 2, 0, 0, 1, 0, 0, 0, -2, 3, 0, 0, 1, 0, 0, 1, -4, 4, 1, 0, 0, 0, 1, 0, -3, 3, 1, 0, 0, 1, 0, 0, -2, 2, 1, 1, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 20 => [0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, -2, 2, 0, 1, 0, 0, 0, 1, -3, 3, 0, 1, 0, 0, 1, 0, -4, 5, 0, 0, 0, 1, 0, 0, -3, 4, 0, 0, 1, 0, 0, 0, -2, 3, 1, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 1]
  | 21 => [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -2, 0, 1, 0, 0, 0, 1, 0, -3, 0, 1, 0, 0, 1, 0, 1, -5, 0, 0, 0, 1, 0, 0, 1, -4, 0, 0, 1, 0, 0, 0, 1, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 22 => [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, -1, 1, 0, -2, 0, 1, 0, 0, 0, 1, 0, -3, 0, 1, 0, 1, -1, 1, 1, -5, 0, 0, 0, 1, 0, 0, 1, -4, 0, 0, 1, 0, 0, 0, 1, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 23 => [0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, 0, 1, 0, -2, 0, 1, 0, 0, 0, 1, 0, -3, 0, 2, 1, -1, 0, 1, 1, -5, 0, 1, 1, -1, 1, 0, 1, -4, 0, 0, 1, 0, 0, 0, 1, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 24 => [0, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 1, 0, -2, 0, 1, 0, 0, 0, 1, 0, -3, 1, 2, -1, 0, 0, 1, 1, -5, 1, 1, -1, 0, 1, 0, 1, -4, 1, 0, -1, 1, 0, 0, 1, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 25 => [0, -1, 0, 1, 0, 0, 0, -1, 1, -1, -1, 1, 0, 1, 0, -2, 0, -1, 0, 1, 0, 1, 0, -3, 1, -2, -1, 2, 0, 1, 1, -5, 1, -1, -1, 1, 1, 0, 1, -4, 1, 0, -1, 1, 0, 0, 1, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 26 => [0, 0, 1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 1, 0, -2, 0, 0, 1, -1, 1, 1, 0, -3, 1, 0, 1, -2, 2, 1, 1, -5, 1, 0, 0, -1, 2, 0, 1, -4, 1, 1, 0, -1, 1, 0, 1, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 27 => [0, 0, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, -1, 2, 0, -2, 0, 0, 1, 0, -1, 2, 0, -3, 1, 0, 1, 0, -2, 3, 1, -5, 1, 0, 0, 1, -2, 2, 1, -4, 1, 1, 0, 0, -1, 1, 1, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 28 => [0, 0, 1, 0, 0, -1, 1, -1, 1, 0, 0, 0, 1, -2, 2, -2, 0, 0, 1, 0, 1, -2, 2, -3, 1, 0, 1, 0, 1, -3, 4, -5, 1, 0, 0, 1, 0, -2, 3, -4, 1, 1, 0, 0, 0, -1, 2, -3, 1, 0, 0, 0, 0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, -1]
  | 29 => [0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -2, 0, 0, 0, 1, 0, 1, 0, -2, -1, 1, 0, 1, 0, 1, 1, -4, -1, 1, 0, 0, 1, 0, 1, -3, -1, 1, 1, 0, 0, 0, 1, -2, -1, 1, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 1, -1, 0]
  | 30 => [1, 0, -1, 1, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -2, 0, 1, 0, -1, 1, 1, 0, -2, -1, 2, 0, -1, 1, 1, 1, -4, -1, 1, 0, 0, 1, 0, 1, -3, -1, 1, 1, 0, 0, 0, 1, -2, -1, 1, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 1, -1, 0]
  | 31 => [1, 1, 0, -1, 1, 0, -1, 0, 1, 0, 0, 0, 1, 0, -2, 0, 1, 1, 0, -1, 2, 0, -2, -1, 2, 1, 0, -1, 2, 1, -4, -1, 1, 1, 1, -1, 1, 1, -3, -1, 1, 1, 0, 0, 0, 1, -2, -1, 1, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 1, -1, 0]
  | 32 => [1, 1, 0, 0, -1, 1, -1, 0, 1, 0, 0, 1, -1, 1, -2, 0, 1, 1, 0, 1, -2, 2, -2, -1, 2, 1, 0, 1, -2, 3, -4, -1, 1, 1, 1, 0, -1, 2, -3, -1, 1, 1, 0, 0, 0, 1, -2, -1, 1, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 1, -1, 0]
  | 33 => [1, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, -1, -1, 0, 1, 1, 0, 1, 0, -2, 0, -1, 2, 1, 0, 1, 1, -3, -1, -1, 1, 1, 1, 0, 1, -2, -1, -1, 1, 1, 0, 0, 1, -1, -1, -1, 1, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1, -1, 0, 0]
  | 34 => [1, 1, 0, 0, 0, -1, 0, 0, 1, 1, 1, -1, 1, -1, -1, 0, 1, 2, 1, -1, 1, -2, 0, -1, 2, 2, 1, -1, 2, -3, -1, -1, 1, 1, 1, 0, 1, -2, -1, -1, 1, 1, 0, 0, 1, -1, -1, -1, 1, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1, -1, 0, 0]
  | 35 => [1, 1, 0, 0, 0, -1, 0, 0, 1, 1, 1, 0, -1, 0, -1, 0, 1, 2, 1, 0, -1, -1, 0, -1, 2, 2, 1, 1, -2, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 0, 1, -1, 0, -1, -1, 1, 0, 0, 1, -1, 0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0]
  | 36 => [1, 1, 0, 0, 0, -1, 0, 0, 1, 1, 1, 0, -1, 0, -1, 0, 1, 2, 1, 0, -1, -1, 0, -1, 2, 3, 2, -1, -1, -1, -1, -1, 1, 2, 2, -1, 0, -1, -1, -1, 1, 2, 1, -1, 0, 0, -1, -1, 1, 1, 1, -1, 0, 0, 0, -1, 0, 1, 1, -1, 0, 0, 0, 0]
  | 37 => [-1, 1, 1, 0, 0, -1, 0, 0, -1, 1, 2, 0, -1, 0, -1, 0, -1, 2, 2, 0, -1, -1, 0, -1, -2, 3, 4, -1, -1, -1, -1, -1, -1, 2, 3, -1, 0, -1, -1, -1, -1, 2, 2, -1, 0, 0, -1, -1, -1, 1, 2, -1, 0, 0, 0, -1, 0, 1, 1, -1, 0, 0, 0, 0]
  | 38 => [0, 1, -1, 1, 0, -1, 0, 0, 1, 1, -2, 2, -1, 0, -1, 0, 1, 2, -2, 2, -1, -1, 0, -1, 2, 3, -4, 3, -1, -1, -1, -1, 2, 2, -3, 2, 0, -1, -1, -1, 1, 2, -2, 1, 0, 0, -1, -1, 1, 1, -2, 1, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0]
  | 39 => [0, -1, -1, 2, 0, -1, 0, 0, 1, -1, -2, 3, -1, 0, -1, 0, 1, -2, -2, 4, -1, -1, 0, -1, 2, -3, -4, 6, -1, -1, -1, -1, 2, -2, -3, 4, 0, -1, -1, -1, 1, -2, -2, 3, 0, 0, -1, -1, 1, -1, -2, 2, 0, 0, 0, -1, 1, -1, -1, 1, 0, 0, 0, 0]
  | 40 => [0, -1, -1, 2, 0, -1, 0, 0, -1, -1, -1, 3, -1, 0, -1, 0, -1, -2, -1, 4, -1, -1, 0, -1, -2, -3, -2, 6, -1, -1, -1, -1, -2, -2, -1, 4, 0, -1, -1, -1, -1, -2, -1, 3, 0, 0, -1, -1, -1, -1, -1, 2, 0, 0, 0, -1, -1, -1, 0, 1, 0, 0, 0, 0]
  | _ => []

def stepMat (k : ℕ) : Mat8 :=
  let v := flatStep k
  Matrix.of fun r c => v.getD (8 * r.1 + c.1) 0

def dot8List (a b : List ℤ) (r c : ℕ) : ℤ :=
  a.getD (8 * r) 0 * b.getD c 0 +
  a.getD (8 * r + 1) 0 * b.getD (8 + c) 0 +
  a.getD (8 * r + 2) 0 * b.getD (16 + c) 0 +
  a.getD (8 * r + 3) 0 * b.getD (24 + c) 0 +
  a.getD (8 * r + 4) 0 * b.getD (32 + c) 0 +
  a.getD (8 * r + 5) 0 * b.getD (40 + c) 0 +
  a.getD (8 * r + 6) 0 * b.getD (48 + c) 0 +
  a.getD (8 * r + 7) 0 * b.getD (56 + c) 0

def flatMul8 (a b : List ℤ) : List ℤ :=
  [ dot8List a b 0 0, dot8List a b 0 1, dot8List a b 0 2, dot8List a b 0 3, dot8List a b 0 4, dot8List a b 0 5, dot8List a b 0 6, dot8List a b 0 7, dot8List a b 1 0, dot8List a b 1 1, dot8List a b 1 2, dot8List a b 1 3, dot8List a b 1 4, dot8List a b 1 5, dot8List a b 1 6, dot8List a b 1 7, dot8List a b 2 0, dot8List a b 2 1, dot8List a b 2 2, dot8List a b 2 3, dot8List a b 2 4, dot8List a b 2 5, dot8List a b 2 6, dot8List a b 2 7, dot8List a b 3 0, dot8List a b 3 1, dot8List a b 3 2, dot8List a b 3 3, dot8List a b 3 4, dot8List a b 3 5, dot8List a b 3 6, dot8List a b 3 7, dot8List a b 4 0, dot8List a b 4 1, dot8List a b 4 2, dot8List a b 4 3, dot8List a b 4 4, dot8List a b 4 5, dot8List a b 4 6, dot8List a b 4 7, dot8List a b 5 0, dot8List a b 5 1, dot8List a b 5 2, dot8List a b 5 3, dot8List a b 5 4, dot8List a b 5 5, dot8List a b 5 6, dot8List a b 5 7, dot8List a b 6 0, dot8List a b 6 1, dot8List a b 6 2, dot8List a b 6 3, dot8List a b 6 4, dot8List a b 6 5, dot8List a b 6 6, dot8List a b 6 7, dot8List a b 7 0, dot8List a b 7 1, dot8List a b 7 2, dot8List a b 7 3, dot8List a b 7 4, dot8List a b 7 5, dot8List a b 7 6, dot8List a b 7 7 ]

def reflFlat (k : Fin 8) : List ℤ := match k.1 with
  | 0 => [-1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 1 => [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 2 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 3 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 4 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 5 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 6 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 7 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1]
  | _ => []

private lemma reflFlat_eq (k : Fin 8) :
    reflSimple k = Matrix.of fun r c => (reflFlat k).getD (8 * r.1 + c.1) 0 := by
  fin_cases k <;> decide +kernel

private lemma flatMul8_correct (a b c : List ℤ) (h : flatMul8 a b = c) :
    mul8 (Matrix.of fun r k => a.getD (8 * r.1 + k.1) 0)
         (Matrix.of fun k col => b.getD (8 * k.1 + col.1) 0) =
         Matrix.of fun r col => c.getD (8 * r.1 + col.1) 0 := by
  ext r col
  have hc : (flatMul8 a b).getD (8 * r.1 + col.1) 0 = c.getD (8 * r.1 + col.1) 0 := by rw [h]
  fin_cases r <;> fin_cases col <;> (dsimp [mul8, dot8List, flatMul8] at hc ⊢; exact hc)

private lemma wordG_steps :
    (∀ k : Fin 40, flatMul8 (flatStep k.1) (reflFlat (wordG.getD k.1 0)) = flatStep (k.1 + 1)) := by
  intro k; revert k; decide +kernel

private lemma gMat_eq_step40 : gMat = stepMat 40 := by
  have h0 : (1 : Mat8) = stepMat 0 := by decide +kernel
  have hfold : ∀ n : ℕ, n ≤ 40 →
      (wordG.take n).foldl (fun M k => M * reflSimple k) 1 = stepMat n := by
    intro n hn
    induction n with
    | zero => simpa using h0
    | succ m ih =>
      have hm40 : m < 40 := by omega
      have hlen : wordG.length = 40 := by decide
      have htake : wordG.take (m + 1) = wordG.take m ++ [wordG.getD m 0] := by
        have hlt : m < wordG.length := by omega
        rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rfl
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), mul8_eq]
      have hs := wordG_steps ⟨m, hm40⟩
      rw [reflFlat_eq]
      exact flatMul8_correct _ _ _ hs
  simpa [gMat, wordMat, (by decide : wordG.take 40 = wordG)] using hfold 40 (le_refl 40)

def a2 : Mat8 := W15
def b2 : Mat8 := H15
def a3 : Mat8 := W10
def b3 : Mat8 := H10
def a5 : Mat8 := W6
def b5 : Mat8 := H6

def Delta2 : Mat8 := a2 * b2 * a2
def Delta3 : Mat8 := a3 * b3 * a3
def Delta5 : Mat8 := a5 * b5 * a5

def d2Lit : Mat8 := ![![1, 1, 0, -1, 1, -1, 1, -1], ![0, 2, 0, -1, 1, -1, 1, -1], ![0, 2, 1, -2, 2, -2, 2, -2], ![0, 3, 0, -2, 3, -3, 3, -3], ![0, 2, 0, -2, 3, -2, 2, -2], ![0, 2, 0, -2, 2, -1, 2, -2], ![0, 1, 0, -1, 1, -1, 2, -1], ![0, 1, 0, -1, 1, -1, 1, 0]]
def d3Lit : Mat8 := ![![-1, 0, 2, -1, 0, 1, -1, 0], ![-1, 1, 2, -2, 1, 1, -2, 1], ![-2, 0, 3, -2, 1, 2, -3, 1], ![-2, 0, 4, -3, 2, 2, -4, 2], ![-1, 0, 3, -3, 2, 2, -3, 1], ![-1, 0, 2, -2, 1, 2, -2, 1], ![-1, 0, 2, -2, 1, 1, -1, 1], ![0, 0, 1, -1, 0, 1, -1, 1]]
def d3SqLit : Mat8 := ![![-1, 0, 0, 0, 0, 2, -2, 0], ![0, 1, 0, -1, 0, 3, -3, 0], ![0, 0, -1, 0, 0, 4, -4, 0], ![0, 0, 0, -1, 0, 6, -6, 0], ![0, 0, 0, -1, 0, 5, -4, -1], ![0, 0, 0, -1, 0, 4, -3, 0], ![0, 0, 0, -1, 0, 3, -2, 0], ![0, 0, 0, 0, -1, 2, -1, 0]]
def d5Lit : Mat8 := ![![1, 0, -1, 1, 0, -1, 0, 1], ![1, -1, -1, 2, 0, -2, 1, 0], ![2, -1, -2, 2, 1, -3, 1, 1], ![2, -2, -3, 4, 1, -4, 1, 1], ![1, -1, -2, 3, 1, -4, 1, 1], ![1, -1, -1, 2, 1, -3, 0, 1], ![1, 0, -1, 1, 1, -2, 0, 0], ![0, 0, 0, 0, 1, -1, 0, 0]]
def d5SqLit : Mat8 := ![![0, 0, -1, 1, 0, 0, 0, 0], ![1, 0, -3, 2, 0, 0, 0, 0], ![0, 1, -3, 2, 0, 0, 0, 0], ![0, 0, -5, 4, 0, 0, 0, 0], ![0, 0, -4, 3, 0, 0, 1, -1], ![0, 0, -3, 2, 0, 0, 1, 0], ![0, 0, -2, 2, -1, 0, 1, 0], ![0, 0, -1, 1, 0, -1, 1, 0]]
def d5CubeLit : Mat8 := ![![0, -1, -1, 2, 0, -1, 0, 0], ![-1, -1, -1, 3, -1, 0, -1, 0], ![-1, -2, -1, 4, -1, -1, 0, -1], ![-2, -3, -2, 6, -1, -1, -1, -1], ![-1, -2, -2, 5, -1, -1, -1, -1], ![-1, -1, -1, 3, 0, -1, -1, -1], ![0, -1, -1, 2, 0, 0, -1, -1], ![0, 0, -1, 1, 0, 0, 0, -1]]
def d5FifthLit : Mat8 := ![![-1, -1, -1, 2, 0, 0, -1, 0], ![-1, -1, -2, 2, 1, 0, -2, 1], ![-2, -1, -2, 3, 0, 1, -3, 1], ![-3, -2, -3, 4, 1, 1, -4, 1], ![-2, -2, -2, 3, 1, 1, -4, 1], ![-1, -1, -2, 2, 1, 1, -3, 0], ![-1, -1, -1, 1, 1, 1, -2, 0], ![0, -1, -1, 1, 0, 1, -1, 0]]
def gMatLit : Mat8 := ![![0, -1, -1, 2, 0, -1, 0, 0], ![-1, -1, -1, 3, -1, 0, -1, 0], ![-1, -2, -1, 4, -1, -1, 0, -1], ![-2, -3, -2, 6, -1, -1, -1, -1], ![-2, -2, -1, 4, 0, -1, -1, -1], ![-1, -2, -1, 3, 0, 0, -1, -1], ![-1, -1, -1, 2, 0, 0, 0, -1], ![-1, -1, 0, 1, 0, 0, 0, 0]]

private lemma d2_eq : Delta2 = d2Lit := by
  dsimp only [Delta2]; rw [mul8_eq a2 b2, mul8_eq _ a2]; decide +kernel
private lemma d3_eq : Delta3 = d3Lit := by
  dsimp only [Delta3]; rw [mul8_eq a3 b3, mul8_eq _ a3]; decide +kernel
private lemma d3_sq_eq : Delta3 ^ 2 = d3SqLit := by
  rw [sq, d3_eq, mul8_eq]; decide +kernel
private lemma d5_eq : Delta5 = d5Lit := by
  dsimp only [Delta5]; rw [mul8_eq a5 b5, mul8_eq _ a5]; decide +kernel
private lemma d5_cube_eq : Delta5 ^ 3 = d5CubeLit := by
  have h1 : Delta5 ^ 3 = Delta5 * (Delta5 * Delta5) := by noncomm_ring
  rw [h1, d5_eq, mul8_eq d5Lit d5Lit, mul8_eq d5Lit _]; decide +kernel
private lemma d5_ten_eq : Delta5 ^ 10 = -1 := by
  have h1 : Delta5 ^ 10 = (Delta5 * (Delta5 * (Delta5 * (Delta5 * Delta5)))) *
                          (Delta5 * (Delta5 * (Delta5 * (Delta5 * Delta5)))) := by noncomm_ring
  have h5 : Delta5 * (Delta5 * (Delta5 * (Delta5 * Delta5))) = d5FifthLit := by
    rw [d5_eq, mul8_eq d5Lit d5Lit, mul8_eq d5Lit _, mul8_eq d5Lit _, mul8_eq d5Lit _]; decide +kernel
  rw [h1, h5, mul8_eq]; decide +kernel
private lemma gMat_eq_lit : gMat = gMatLit := by
  rw [gMat_eq_step40]; decide +kernel

theorem delta5_bridge :
    Delta5 * a5 = b5 * Delta5 ∧
    Delta5 * b5 = a5 * Delta5 ∧
    Delta5 ^ 3 * W = H * Delta5 ^ 3 ∧
    Delta5 ^ 3 = gMat * W24 ∧
    Delta5 ^ 10 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, d5_ten_eq⟩
  · rw [d5_eq, mul8_eq, mul8_eq]; decide +kernel
  · rw [d5_eq, mul8_eq, mul8_eq]; decide +kernel
  · rw [d5_cube_eq, mul8_eq, mul8_eq]; decide +kernel
  · rw [d5_cube_eq, gMat_eq_lit, mul8_eq]; decide +kernel

def rD2 : Vec8 := ![-1, -1, -2, -3, -2, -2, -1, -1]

def reflVec (r : Vec8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - r i * (∑ k : Fin 8, E8 k j * r k)

theorem delta2_is_reflection :
    rl.contains rD2 = true ∧ Delta2 = reflVec rD2 := by
  rw [d2_eq]; refine ⟨by decide +kernel, by decide +kernel⟩

def ebCols : Fin 8 → Vec8
  | 0 => ![0, 1, 0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 2, 3, 2, 1, 0, 0]
  | 2 => ![-1, 0, -2, -3, -1, 0, 1, 0]
  | 3 => ![0, 0, 0, 0, -1, 0, 0, 1]
  | 4 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 5 => ![0, 0, 1, 0, 0, 0, 0, 0]
  | 6 => ![0, 1, 0, 2, 1, 1, 1, 0]
  | 7 => ![0, 0, 0, 0, 1, 0, 0, 1]

def ebMat : Mat8 := Matrix.of fun i j => ebCols j i

def ebAdj : Mat8 :=
  ![![0, 4, 0, -2, 0, 6, -6, 0],
    ![0, 0, 0, -2, 0, 10, -6, 0],
    ![0, 0, 0, -2, 0, 6, -2, 0],
    ![0, 0, 0, 0, -2, 4, -2, 2],
    ![4, 0, 0, 0, 0, -4, 4, 0],
    ![0, 0, 4, 0, 0, -8, 8, 0],
    ![0, 0, 0, 2, 0, -6, 6, 0],
    ![0, 0, 0, 0, 2, -4, 2, 2]]

theorem delta3_sq_eigenvalues :
    (Delta3 ^ 2) ^ 2 = 1 ∧
    Matrix.trace (Delta3 ^ 2) = 0 ∧
    ebMat * ebAdj = (4 : ℤ) • (1 : Mat8) ∧
    ebMat.det ≠ 0 ∧
    (∀ j : Fin 4, Delta3 ^ 2 *ᵥ ebCols ⟨j.1, by omega⟩ = ebCols ⟨j.1, by omega⟩) ∧
    (∀ j : Fin 4, Delta3 ^ 2 *ᵥ ebCols ⟨4 + j.1, by omega⟩ = -ebCols ⟨4 + j.1, by omega⟩) := by
  have h1 : mul8 d3SqLit d3SqLit = 1 := by decide +kernel
  have h2 : Matrix.trace d3SqLit = 0 := by decide +kernel
  have h3 : ebMat * ebAdj = (4 : ℤ) • (1 : Mat8) := by rw [mul8_eq]; decide +kernel
  have hdet : ebMat.det ≠ 0 := by
    have hm : (ebMat * ebAdj).det = ((4 : ℤ) • (1 : Mat8)).det := congrArg Matrix.det h3
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hm
    intro hz; rw [hz, zero_mul] at hm; norm_num at hm
  refine ⟨by rw [d3_sq_eq, sq, mul8_eq]; exact h1, by rw [d3_sq_eq]; exact h2, h3, hdet, ?_, ?_⟩
  · intro j; rw [d3_sq_eq, mulVec8_eq]; fin_cases j <;> decide +kernel
  · intro j; rw [d3_sq_eq, mulVec8_eq]; fin_cases j <;> decide +kernel

def orderedProds : List Mat8 :=
  [Delta2 * Delta3 * Delta5, Delta2 * Delta5 * Delta3,
   Delta3 * Delta2 * Delta5, Delta3 * Delta5 * Delta2,
   Delta5 * Delta2 * Delta3, Delta5 * Delta3 * Delta2]

theorem six_ordered_products_not_bridge :
    orderedProds.length = 6 ∧
    (orderedProds.all fun P => decide (P * W ≠ H * P)) = true := by
  have h : ([mul8 (mul8 d2Lit d3Lit) d5Lit, mul8 (mul8 d2Lit d5Lit) d3Lit,
             mul8 (mul8 d3Lit d2Lit) d5Lit, mul8 (mul8 d3Lit d5Lit) d2Lit,
             mul8 (mul8 d5Lit d2Lit) d3Lit, mul8 (mul8 d5Lit d3Lit) d2Lit].all fun P =>
            decide (mul8 P W ≠ mul8 H P)) = true := by decide +kernel
  refine ⟨by decide, ?_⟩
  simpa only [orderedProds, d2_eq, d3_eq, d5_eq, mul8_eq] using h

#print axioms delta5_bridge
#print axioms delta2_is_reflection
#print axioms delta3_sq_eigenvalues
#print axioms six_ordered_products_not_bridge

end Physics.Tick.TheBridgeIsTheFivesHalfTwist
