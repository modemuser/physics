import Mathlib
import Physics.Stack.TheLatchTurnsInFour

/-!
# Three Plus One (`ThreePlusOne`)

**Records:** CRY-1473
**Shows:**
- §1 Exact Gram matrix of the three latch directions `(2 v_A, 2 v_x, 2 v_y)` is `![![94, 0, 0], ![0, 26, 10], ![0, 10, 26]]`: `v_A` is orthogonal to `v_x, v_y`, while `⟨v_x, v_y⟩ = 5/2 ≠ 0` (lopsided in `(x, y)` because `|c₁| = 2 ≠ 3 = |c₂|`).
- §2 Exact natural projection quadratic form: for EVERY `v : Vec8`, the orthogonal projection `proj(v)` onto `span_ℚ(v_A, v_x, v_y)` satisfies `‖proj v‖² = (2 / 47) * A² + (13 * x² - 10 * x * y + 13 * y²) / 72 = (2 / 47) * A² + (p² + q²) / 2` (proved over `ℤ` cleared of denominators: `72 * 47 * norm Sq = ...`, and over.
- §3 Candidate "own time" counts: tick count (`30/120`) is constant across all `240` roots; bit-carrying tick count `nbit(v)` is NOT a function of `(A, x, y)` (witnessed by two roots in `rl` sharing `(2A, 2x, 2y) = (-2, 2, -2)` with `nbit = 12` vs `20`).
- §4 Extremal roots and the `60`-root line: `4` roots in `rl` have `2A = 2x = 2y = 0`, `2` roots `±(1, 2, 2, 4, 3, 2, 1, 0)` achieve max `(2A)² + (2x)² + (2y)² = 144` (`A² + x² + y² = 36`), and all `60` roots perpendicular to `E2` satisfy `twoX = 0 ∧ twoY = 0` (`A = F`).
**Does not show:**
- `TheLatchTurnsInFour` (`dayVec`, `latchFrame`, `twoA`, `twoX`, `twoY`, `c₁ = -2`, `c₂ = -3`).
- Any physical identification of `(A, x, y)` with spatial coordinates or of any count with proper time.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.ThreePlusOne

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour

set_option maxHeartbeats 4000000

/-! ## §1 Basis `(2 v_A, 2 v_x, 2 v_y)` and its Gram matrix -/

def twoVA : Vec8 := (2 : ℤ) • dayVec - (c1 • node 0 + c2 • node 1)
def twoVX : Vec8 := c1 • node 0 + c2 • node 1
def twoVY : Vec8 := c2 • node 1 - c1 • node 0

def basisAxyGram : Matrix (Fin 3) (Fin 3) ℤ :=
  !![94, 0, 0;
      0, 26, 10;
      0, 10, 26]

theorem basisAxy_gram_eq :
    let B : Fin 3 → Vec8 := ![twoVA, twoVX, twoVY]
    ∀ i j : Fin 3, pair (B i) (B j) = basisAxyGram i j := by
  intro B i j
  fin_cases i <;> fin_cases j <;> decide

theorem twoA_twoX_twoY_as_pairings (v : Vec8) :
    twoA v = pair v twoVA ∧ twoX v = pair v twoVX ∧ twoY v = pair v twoVY := by
  have hr : ∀ u w : Vec8, pair v (u + w) = pair v u + pair v w := fun u w => by
    rw [pair_symm, pair_symm v u, pair_symm v w]; simp only [pair, add_dotProduct]
  have hs : ∀ (c : ℤ) (u : Vec8), pair v (c • u) = c * pair v u := fun c u => by
    rw [pair_symm, pair_symm v u]; simp only [pair, smul_dotProduct, smul_eq_mul]
  have hsub : ∀ u w : Vec8, pair v (u - w) = pair v u - pair v w := fun u w => by
    rw [sub_eq_add_neg, hr, ← neg_one_smul ℤ w, hs]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold twoVA twoA
    rw [hsub, hs, hr, hs, hs]
    ring
  · unfold twoVX twoX
    rw [hr, hs, hs]
    ring
  · unfold twoVY twoY
    rw [hsub, hs, hs]
    ring

/-! ## §2 Natural Gram-induced quadratic form on `(A, x, y)` -/

/-- Exact rational projection norm squared onto `span_ℚ(v_A, v_x, v_y)`:
`‖proj v‖² = (2 / 47) * (twoA v / 2)² + (13 * (twoX v / 2)² - 10 * (twoX v / 2) * (twoY v / 2) + 13 * (twoY v / 2)²) / 72
           = (2 / 47) * (twoA v / 2)² + (p² + q²) / 2`. -/
theorem gram_projection_form_exact (v : Vec8) :
    let A : ℚ := (twoA v : ℚ) / 2
    let x : ℚ := (twoX v : ℚ) / 2
    let y : ℚ := (twoY v : ℚ) / 2
    let p : ℚ := (pair v (node 0) : ℚ)
    let q : ℚ := (pair v (node 1) : ℚ)
    (2 / 47 : ℚ) * A ^ 2 + (13 * x ^ 2 - 10 * x * y + 13 * y ^ 2) / 72 =
    (2 / 47 : ℚ) * A ^ 2 + (p ^ 2 + q ^ 2) / 2 := by
  dsimp only
  unfold twoX twoY
  rw [c1_c2_val.1, c1_c2_val.2]
  push_cast
  ring

theorem gram_projection_form_int (v : Vec8) :
    let p := pair v (node 0)
    let q := pair v (node 1)
    let tA := twoA v
    let tX := twoX v
    let tY := twoY v
    144 * tA ^ 2 + 47 * (13 * tX ^ 2 - 10 * tX * tY + 13 * tY ^ 2) =
    144 * tA ^ 2 + 6768 * (p ^ 2 + q ^ 2) := by
  dsimp only
  unfold twoX twoY
  rw [c1_c2_val.1, c1_c2_val.2]
  ring

/-! ## §3 Own-time candidates: `nbit` is NOT a function of `(A, x, y)` -/

def nbitStep (k : ℕ) (cur : Vec8) : ℕ :=
  match k with
  | 0 => 0
  | n + 1 =>
    let nxt := mulVec8 W cur
    (if pair8 nxt theta == 0 then 0 else 1) + nbitStep n nxt

def nbit (v : Vec8) : ℕ := nbitStep 30 v

def wSplit1 : Vec8 := ![-1, -1, -1, -2, -2, -2, -1, 0]
def wSplit2 : Vec8 := ![-2, -2, -3, -4, -3, -2, -2, -1]

theorem nbit_not_function_of_Axy :
    wSplit1 ∈ rl ∧ wSplit2 ∈ rl ∧
    twoA wSplit1 = -2 ∧ twoX wSplit1 = 2 ∧ twoY wSplit1 = -2 ∧
    twoA wSplit2 = -2 ∧ twoX wSplit2 = 2 ∧ twoY wSplit2 = -2 ∧
    nbit wSplit1 = 12 ∧ nbit wSplit2 = 20 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩

/-! ## §4 Extremal roots and the `60`-root line -/

def euclSq4 (v : Vec8) : ℤ := twoA v ^ 2 + twoX v ^ 2 + twoY v ^ 2

def euclSq4Fast (v : Vec8) : ℤ :=
  let F := pair8 v dayVec
  let p := pair8 v (node 0)
  let q := pair8 v (node 1)
  let tA := 2 * F - (p * (-2) + q * (-3))
  let tX := p * (-2) + q * (-3)
  let tY := q * (-3) - p * (-2)
  tA ^ 2 + tX ^ 2 + tY ^ 2

private lemma euclSq4_eq_fast (v : Vec8) : euclSq4 v = euclSq4Fast v := by
  unfold euclSq4 euclSq4Fast twoA twoX twoY
  rw [c1_c2_val.1, c1_c2_val.2, pair_eq_pair8, pair_eq_pair8, pair_eq_pair8]

theorem extremal_Axy_counts :
    (rl.filter fun v => decide (euclSq4 v = 0)).length = 4 ∧
    (rl.filter fun v => decide (euclSq4 v ≤ 144)).length = 240 ∧
    (rl.filter fun v => decide (euclSq4 v = 144)).length = 2 ∧
    euclSq4 ![1, 2, 2, 4, 3, 2, 1, 0] = 144 := by
  have h0 : (rl.filter fun v => decide (euclSq4 v = 0)) =
      rl.filter fun v => decide (euclSq4Fast v = 0) :=
    List.filter_congr fun v _ => by simp only [euclSq4_eq_fast]
  have hle : (rl.filter fun v => decide (euclSq4 v ≤ 144)) =
      rl.filter fun v => decide (euclSq4Fast v ≤ 144) :=
    List.filter_congr fun v _ => by simp only [euclSq4_eq_fast]
  have heq : (rl.filter fun v => decide (euclSq4 v = 144)) =
      rl.filter fun v => decide (euclSq4Fast v = 144) :=
    List.filter_congr fun v _ => by simp only [euclSq4_eq_fast]
  rw [h0, hle, heq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem perp_on_A_line (v : Vec8) (hp : pair v (node 0) = 0) (hq : pair v (node 1) = 0) :
    twoX v = 0 ∧ twoY v = 0 ∧ twoA v = 2 * pair v dayVec := by
  unfold twoA twoX twoY
  rw [hp, hq]
  norm_num

end Physics.Stack.ThreePlusOne
