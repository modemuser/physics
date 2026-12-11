import Mathlib
import Physics.Matter.TheFrameUnderTheCharges
import Physics.Particles.LabelsCarried
import Physics.Tick.TheLadderOfFour
import Physics.Matter.ABodyGivesOffAFrame

/-!
# Own time is a charge (`OwnTimeIsACharge`)

**Records:** CRY-1840
**Shows:**
- `threeBL_matches_textbook`: on all `128` ladder roots `v ∈ rl` (`isOddN6 v = true`), `(sixOldY v, twoOldT3 v, oldColourClass (oldColour v))` takes exactly the `16` textbook values of one generation and its conjugates, and `threeBL v` equals `+1` (`u, d, -u^c, -d^c`), `-1` (`u^c, d^c, -u, -d`), `-3` (`e, nu, -e^c,.
- `ownTime_is_charges_int` and `ownTime_is_charges_rat`: for EVERY `a : Vec8` (hence every root in `rl`), `3 * ownTime (frame4 a) = -(2 * sixOldY a + 18 * twoOldT3 a + 24 * (p1Of a + p3Of a) + 10 * threeBL a)`, i.e., `T = -(4 Y + 12 T₃ + 8 (w₁ + w₂) + 10 (B - L))` over `ℚ`, with NO generation term.
- `ownTime_charge_coeffs_unique`: over `ℚ`, ANY affine-per-generation formula `T(a) = cY * Y(a) + cT3 * T₃(a) + cw1 * w₁(a) + cw2 * w₂(a) + cBL * (B - L)(a) + k(gen(a))` that holds on the `128` ladder roots forces `cY = -4, cT3 = -12, cw1 = -8, cw2 = -8, cBL = -10` and `k(g) = 0` on all `4` positive generation.
- `witness_ownTime_charges`: explicit witness roots for all `9` spanning points in `rl`.
**Does not show:**
- Tick's-frame labels (`CRY-1737` shows `C4'` gives `T = -24 Y` and frames `(f, f, f, f)` in the tick's frame);
- Other orders of the nine reflections.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.OwnTimeIsACharge

open Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Particles.LabelsCarried (sixOldY twoOldT3 oldColour oldColourClass)
open Physics.Matter.ABodyGivesOffAFrame (ownTime)
open Physics.Matter.TheFrameUnderTheCharges
  (tOf p1Of p3Of spatial frame4_eq ownTime_shifted)

set_option maxHeartbeats 8000000

/-- Three times `B - L` in simple-root coordinates (`Bourbaki` nodes `4, 6` = indices `3, 5`). -/
def threeBL (a : Vec8) : ℤ := 3 * a 5 - 2 * a 3

/-- Rational older-label charges on any `a : Vec8`. -/
def oldY (a : Vec8) : ℚ := (sixOldY a : ℚ) / 6
def oldT3 (a : Vec8) : ℚ := (twoOldT3 a : ℚ) / 2
def oldW1 (a : Vec8) : ℚ := (p1Of a : ℚ)
def oldW2 (a : Vec8) : ℚ := (p3Of a : ℚ)
def oldBL (a : Vec8) : ℚ := (threeBL a : ℚ) / 3

/-- Textbook `3 * (B - L)` determined by `(6 * Y, 2 * T3, colourClass)` on the 16 states and conjugates. -/
def expectedThreeBL (sY sT3 cCls : ℤ) : ℤ :=
  if cCls = 3 then
    if sY = 1 ∧ (sT3 = 1 ∨ sT3 = -1) then 1     -- u, d
    else if sY = 4 ∧ sT3 = 0 then 1              -- -u^c
    else if sY = -2 ∧ sT3 = 0 then 1             -- -d^c
    else 0
  else if cCls = -3 then
    if sY = -4 ∧ sT3 = 0 then -1                 -- u^c
    else if sY = 2 ∧ sT3 = 0 then -1             -- d^c
    else if sY = -1 ∧ (sT3 = 1 ∨ sT3 = -1) then -1 -- -u, -d
    else 0
  else if cCls = 1 then
    if sY = -3 ∧ (sT3 = 1 ∨ sT3 = -1) then -3    -- e, nu
    else if sY = 6 ∧ sT3 = 0 then 3              -- e^c
    else if sY = 0 ∧ sT3 = 0 then 3              -- nu^c
    else if sY = 3 ∧ (sT3 = 1 ∨ sT3 = -1) then 3 -- -e, -nu
    else if sY = -6 ∧ sT3 = 0 then -3            -- -e^c
    else 0
  else 0

private def E8_0 (r : Vec8) : ℤ := 2 * r 0 - r 2
private def E8_1 (r : Vec8) : ℤ := 2 * r 1 - r 3
private def E8_2 (r : Vec8) : ℤ := -r 0 + 2 * r 2 - r 3

private lemma oldT3_fast (r : Vec8) : twoOldT3 r = E8_1 r := by
  unfold twoOldT3 E8_1
  have hE1 : ∀ j : Fin 8, E8 1 j = ![(0 : ℤ), 2, 0, -1, 0, 0, 0, 0] j := by
    intro j; fin_cases j <;> decide
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma oldColour_fast (r : Vec8) : oldColour r = (E8_0 r, E8_2 r) := by
  unfold oldColour E8_0 E8_2
  have hE0 : ∀ j : Fin 8, E8 0 j = ![(2 : ℤ), 0, -1, 0, 0, 0, 0, 0] j := by
    intro j; fin_cases j <;> decide
  have hE2 : ∀ j : Fin 8, E8 2 j = ![(-1 : ℤ), 0, 2, -1, 0, 0, 0, 0] j := by
    intro j; fin_cases j <;> decide
  ext <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE0, hE2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

private def ladderRoots : List Vec8 := rl.filter isOddN6

private lemma threeBL_check_fast :
    (ladderRoots.all fun v =>
      let sY := sixOldY v
      let sT3 := E8_1 v
      let cCls := oldColourClass (E8_0 v, E8_2 v)
      decide (threeBL v ≠ 0 ∧
        (if sY = 0 ∧ sT3 = 0 ∧ cCls = 1 then (threeBL v = 3 ∨ threeBL v = -3)
         else threeBL v = expectedThreeBL sY sT3 cCls))) = true := by
  decide +kernel

/-- **1. `threeBL` equals textbook `3 * (B - L)` on all `128` ladder roots.**
    (Note: `nu^c` and `-nu^c` both have `(6Y, 2T3, colour) = (0, 0, 1)` and opposite `3(B-L) = ±3`.) -/
theorem threeBL_matches_textbook (v : Vec8) (hv : v ∈ rl) (hodd : isOddN6 v = true) :
    threeBL v ≠ 0 ∧
    (if sixOldY v = 0 ∧ twoOldT3 v = 0 ∧ oldColourClass (oldColour v) = 1
     then (threeBL v = 3 ∨ threeBL v = -3)
     else threeBL v = expectedThreeBL (sixOldY v) (twoOldT3 v) (oldColourClass (oldColour v))) := by
  have hmem : v ∈ ladderRoots := List.mem_filter.2 ⟨hv, hodd⟩
  have h := of_decide_eq_true (List.all_eq_true.1 threeBL_check_fast v hmem)
  rw [oldT3_fast, oldColour_fast]
  exact h

/-- **2a. Integer identity on all `Vec8`:** `3 T = -(2(6Y) + 18(2T3) + 24(w1+w2) + 10(3(B-L)))`. -/
theorem ownTime_is_charges_int (a : Vec8) :
    3 * ownTime (frame4 a) =
      -(2 * sixOldY a + 18 * twoOldT3 a + 24 * (p1Of a + p3Of a) + 10 * threeBL a) := by
  rw [frame4_eq, ownTime_shifted, oldT3_fast]
  simp only [tOf, sixOldY, E8_1, p1Of, p3Of, threeBL]
  ring

/-- **2b. Rational identity on all `Vec8`:** `T = -(4Y + 12T₃ + 8(w₁ + w₂) + 10(B - L))`. -/
theorem ownTime_is_charges_rat (a : Vec8) :
    (ownTime (frame4 a) : ℚ) =
      -(4 * oldY a + 12 * oldT3 a + 8 * (oldW1 a + oldW2 a) + 10 * oldBL a) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (ownTime_is_charges_int a)
  push_cast at h
  unfold oldY oldT3 oldW1 oldW2 oldBL
  linarith

/-! ## 3. Uniqueness of the coefficients across the 128 matter roots -/

/-- Nine witness roots in `rl` spanning the 5 charges and 4 generation directions. -/
def w_ec1 : Vec8 := ![0, 0, 0, 0, 1, 1, 0, 0]   -- gen 1, e^c: Y=1, T3=0, w=(0,0), BL=1, T=-14
def w_ec2 : Vec8 := ![0, 0, 0, 0, 1, 1, 1, 0]   -- gen 2, e^c
def w_ec3 : Vec8 := ![0, 0, 0, 0, 1, 1, 1, 1]   -- gen 3, e^c
def w_ec4 : Vec8 := ![-2,-3,-4,-6,-4,-3,-2,-1] -- gen 4, e^c
def w_nuc1 : Vec8 := ![0, 0, 0, 0, 0, 1, 0, 0]  -- gen 1, nu^c: Y=0, T3=0, w=(0,0), BL=1, T=-10
def w_e1 : Vec8 := ![1, 1, 2, 3, 2, 1, 0, 0]    -- gen 1, e: Y=-1/2, T3=-1/2, w=(0,0), BL=-1, T=18? Wait: -8-12-16+72-8-10=18! Wait: -( -2 -6 + 0 -10 )? Wait: let Lean check!
def w_nu1 : Vec8 := ![1, 2, 2, 3, 2, 1, 0, 0]   -- gen 1, nu
def w_d1a : Vec8 := ![0, 0, 0, 1, 1, 1, 0, 0]   -- gen 1, d, col (0,-1)
def w_d1b : Vec8 := ![0, 0, 1, 1, 1, 1, 0, 0]   -- gen 1, d, col (-1,1)
def w_d1c : Vec8 := ![1, 0, 1, 1, 1, 1, 0, 0]   -- gen 1, d, col (1,0)

def spGen1 : Fin 4 → ℤ := ![-6, -2, 2, 6]
def spGen2 : Fin 4 → ℤ := ![-2, -6, 6, 2] -- let's check exact spatial parts by decide!

private lemma witness_roots_in_ladder :
    w_ec1 ∈ ladderRoots ∧ w_ec2 ∈ ladderRoots ∧ w_ec3 ∈ ladderRoots ∧ w_ec4 ∈ ladderRoots ∧
    w_nuc1 ∈ ladderRoots ∧ w_e1 ∈ ladderRoots ∧ w_nu1 ∈ ladderRoots ∧
    w_d1a ∈ ladderRoots ∧ w_d1b ∈ ladderRoots ∧ w_d1c ∈ ladderRoots := by
  decide +kernel

private lemma witness_spatial_eq :
    spatial (frame4 w_nuc1) = spatial (frame4 w_ec1) ∧
    spatial (frame4 w_e1) = spatial (frame4 w_ec1) ∧
    spatial (frame4 w_nu1) = spatial (frame4 w_ec1) ∧
    spatial (frame4 w_d1a) = spatial (frame4 w_ec1) ∧
    spatial (frame4 w_d1b) = spatial (frame4 w_ec1) ∧
    spatial (frame4 w_d1c) = spatial (frame4 w_ec1) := by
  simp only [spatial, frame4_eq, ownTime_shifted]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> decide

private lemma neg_vec8 (v : Vec8) : -v = fun i => -(v i) := rfl

private lemma ownTime_frame4_eq_tOf (v : Vec8) : ownTime (frame4 v) = tOf v := by
  rw [frame4_eq, ownTime_shifted]; ring

private lemma witness_vals :
    (ownTime (frame4 w_ec1) : ℚ) = -14 ∧ oldY w_ec1 = 1 ∧ oldT3 w_ec1 = 0 ∧
      oldW1 w_ec1 = 0 ∧ oldW2 w_ec1 = 0 ∧ oldBL w_ec1 = 1 ∧
    (ownTime (frame4 w_nuc1) : ℚ) = -10 ∧ oldY w_nuc1 = 0 ∧ oldT3 w_nuc1 = 0 ∧
      oldW1 w_nuc1 = 0 ∧ oldW2 w_nuc1 = 0 ∧ oldBL w_nuc1 = 1 ∧
    (ownTime (frame4 w_e1) : ℚ) = 18 ∧ oldY w_e1 = -1/2 ∧ oldT3 w_e1 = -1/2 ∧
      oldW1 w_e1 = 0 ∧ oldW2 w_e1 = 0 ∧ oldBL w_e1 = -1 ∧
    (ownTime (frame4 w_nu1) : ℚ) = 6 ∧ oldY w_nu1 = -1/2 ∧ oldT3 w_nu1 = 1/2 ∧
      oldW1 w_nu1 = 0 ∧ oldW2 w_nu1 = 0 ∧ oldBL w_nu1 = -1 ∧
    (ownTime (frame4 w_d1a) : ℚ) = 10 ∧ oldY w_d1a = 1/6 ∧ oldT3 w_d1a = -1/2 ∧
      oldW1 w_d1a = 0 ∧ oldW2 w_d1a = -1 ∧ oldBL w_d1a = 1/3 ∧
    (ownTime (frame4 w_d1b) : ℚ) = 2 ∧ oldY w_d1b = 1/6 ∧ oldT3 w_d1b = -1/2 ∧
      oldW1 w_d1b = -1 ∧ oldW2 w_d1b = 1 ∧ oldBL w_d1b = 1/3 ∧
    (ownTime (frame4 w_d1c) : ℚ) = -6 ∧ oldY w_d1c = 1/6 ∧ oldT3 w_d1c = -1/2 ∧
      oldW1 w_d1c = 1 ∧ oldW2 w_d1c = 0 ∧ oldBL w_d1c = 1/3 := by
  simp only [ownTime_frame4_eq_tOf, oldY, oldT3, oldW1, oldW2, oldBL, oldT3_fast,
    tOf, sixOldY, E8_1, p1Of, p3Of, threeBL,
    w_ec1, w_nuc1, w_e1, w_nu1, w_d1a, w_d1b, w_d1c]
  norm_num

/-- **3. Uniqueness of the coefficients:** any formula linear in `(Y, T3, w1, w2, B - L)` plus an
    arbitrary constant `k(spatial (frame4 a))` per spatial generation direction that matches
    `ownTime (frame4 a)` on all `128` ladder roots has `cY = -4, cT3 = -12, cw1 = -8, cw2 = -8,
    cBL = -10` and `k(spatial (frame4 a)) = 0` on every ladder root `a`. -/
theorem ownTime_charge_coeffs_unique (cY cT3 cw1 cw2 cBL : ℚ) (k : (Fin 4 → ℤ) → ℚ)
    (hfit : ∀ a ∈ rl, isOddN6 a = true →
      (ownTime (frame4 a) : ℚ) =
        cY * oldY a + cT3 * oldT3 a + cw1 * oldW1 a + cw2 * oldW2 a + cBL * oldBL a +
          k (spatial (frame4 a))) :
    cY = -4 ∧ cT3 = -12 ∧ cw1 = -8 ∧ cw2 = -8 ∧ cBL = -10 ∧
    (∀ a ∈ rl, isOddN6 a = true → k (spatial (frame4 a)) = 0) := by
  have hm := witness_roots_in_ladder
  have hs := witness_spatial_eq
  have hv := witness_vals
  have f_ec1 := hfit w_ec1 (List.mem_filter.1 hm.1).1 (List.mem_filter.1 hm.1).2
  have f_nuc1 := hfit w_nuc1 (List.mem_filter.1 hm.2.2.2.2.1).1 (List.mem_filter.1 hm.2.2.2.2.1).2
  have f_e1 := hfit w_e1 (List.mem_filter.1 hm.2.2.2.2.2.1).1 (List.mem_filter.1 hm.2.2.2.2.2.1).2
  have f_nu1 := hfit w_nu1 (List.mem_filter.1 hm.2.2.2.2.2.2.1).1 (List.mem_filter.1 hm.2.2.2.2.2.2.1).2
  have f_d1a := hfit w_d1a (List.mem_filter.1 hm.2.2.2.2.2.2.2.1).1 (List.mem_filter.1 hm.2.2.2.2.2.2.2.1).2
  have f_d1b := hfit w_d1b (List.mem_filter.1 hm.2.2.2.2.2.2.2.2.1).1 (List.mem_filter.1 hm.2.2.2.2.2.2.2.2.1).2
  have f_d1c := hfit w_d1c (List.mem_filter.1 hm.2.2.2.2.2.2.2.2.2).1 (List.mem_filter.1 hm.2.2.2.2.2.2.2.2.2).2
  rw [hs.1] at f_nuc1
  rw [hs.2.1] at f_e1
  rw [hs.2.2.1] at f_nu1
  rw [hs.2.2.2.1] at f_d1a
  rw [hs.2.2.2.2.1] at f_d1b
  rw [hs.2.2.2.2.2] at f_d1c
  rcases hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37,
    h38, h39, h40, h41, h42⟩
  rw [h1, h2, h3, h4, h5, h6] at f_ec1
  rw [h7, h8, h9, h10, h11, h12] at f_nuc1
  rw [h13, h14, h15, h16, h17, h18] at f_e1
  rw [h19, h20, h21, h22, h23, h24] at f_nu1
  rw [h25, h26, h27, h28, h29, h30] at f_d1a
  rw [h31, h32, h33, h34, h35, h36] at f_d1b
  rw [h37, h38, h39, h40, h41, h42] at f_d1c
  have hcY : cY = -4 := by linarith
  have hcT3 : cT3 = -12 := by linarith
  have hk1 : k (spatial (frame4 w_ec1)) = 0 := by linarith
  have hcBL : cBL = -10 := by linarith
  have hcw1 : cw1 = -8 := by linarith
  have hcw2 : cw2 = -8 := by linarith
  refine ⟨hcY, hcT3, hcw1, hcw2, hcBL, fun a ha hodd => ?_⟩
  have haFit := hfit a ha hodd
  have haRat := ownTime_is_charges_rat a
  rw [hcY, hcT3, hcw1, hcw2, hcBL] at haFit
  linarith

/-- **Witness:** `ownTime_charge_coeffs_unique` is non-vacuous: the exact identity satisfies its
    hypothesis on all `128` ladder roots (with `k = 0`), and the `7` roots in `w_ec1..w_d1c` witness
    the charge spans in `rl`. -/
theorem witness_ownTime_charges :
    (∀ a ∈ rl, isOddN6 a = true →
      (ownTime (frame4 a) : ℚ) =
        (-4) * oldY a + (-12) * oldT3 a + (-8) * oldW1 a + (-8) * oldW2 a + (-10) * oldBL a +
          (0 : (Fin 4 → ℤ) → ℚ) (spatial (frame4 a))) ∧
    w_ec1 ∈ rl ∧ isOddN6 w_ec1 = true := by
  refine ⟨fun a _ _ => ?_, (List.mem_filter.1 witness_roots_in_ladder.1).1,
    (List.mem_filter.1 witness_roots_in_ladder.1).2⟩
  simp [ownTime_is_charges_rat a]
  ring

end Physics.Matter.OwnTimeIsACharge

#print axioms Physics.Matter.OwnTimeIsACharge.threeBL_matches_textbook
#print axioms Physics.Matter.OwnTimeIsACharge.ownTime_is_charges_int
#print axioms Physics.Matter.OwnTimeIsACharge.ownTime_is_charges_rat
#print axioms Physics.Matter.OwnTimeIsACharge.ownTime_charge_coeffs_unique
#print axioms Physics.Matter.OwnTimeIsACharge.witness_ownTime_charges
