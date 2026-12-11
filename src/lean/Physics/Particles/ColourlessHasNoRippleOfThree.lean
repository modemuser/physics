import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Tick.ThreeRings
import Physics.Stack.ParsevalRootByRoot

/-!
# Colourless Has No Ripple of Three (`Colourless Has No Ripple Of Three`)

**Records:** CRY-1639
**Shows:**
- Proves the main results (y5Direct3_eq, tickKindDirect3_eq, q3_iff_fast, e8_pos_def_int, p3_quad_zero_iff, colourless_has_no_ripple_of_three) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ColourlessHasNoRippleOfThree

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks
open Physics.Tick.CountsOfARoot
open Physics.Tick.ClassesInTheTicksFrame
open Physics.Tick.ThreeRings
open Physics.Stack.ParsevalRootByRoot

/-- Colourless multiplets in the tick's frame (`colour = "1"`): `W, L, Lbar, eC, eBar, nuCSinglet`. -/
def isColourlessKind : TickKind → Bool
  | .W | .L | .Lbar | .eC | .eBar | .nuCSinglet => true
  | _ => false

private def y5Direct3 (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private lemma y5Direct3_eq (r : Vec8) (i : Fin 5) : y5Direct3 (toV8 r) i = y5 r i := by
  have hc : ∀ j : Fin 8, (E8 *ᵥ c5Tick i) j =
      match i with
      | 0 => (![-1, 1, 4, -2, -3, 2, 2, -3] : Vec8) j
      | 1 => (![-1, 1, -1, -2, 2, 2, -3, 2] : Vec8) j
      | 2 => (![4, 1, -1, -2, 2, -3, 2, 2] : Vec8) j
      | 3 => (![-1, 1, -1, 3, -3, 2, -3, 2] : Vec8) j
      | 4 => (![-1, -4, -1, 3, 2, -3, 2, -3] : Vec8) j := by
    intro j; fin_cases i <;> fin_cases j <;> decide
  rw [y5, Physics.E8.Roof.pair]
  simp only [dotProduct, Fin.sum_univ_eight, hc]
  fin_cases i <;> simp [y5Direct3, toV8] <;> ring

private def tickKindDirect3 (u : V8) : TickKind :=
  let y0 := y5Direct3 u 0; let y1 := y5Direct3 u 1; let y2 := y5Direct3 u 2
  let y3 := y5Direct3 u 3; let y4 := y5Direct3 u 4
  let f6 := -dotV8 u bDualV8
  let w0 := 3 * y0 - (y0 + y1 + y2)
  let w1 := 3 * y1 - (y0 + y1 + y2)
  let w2 := 3 * y2 - (y0 + y1 + y2)
  let wn := w0 * w0 + w1 * w1 + w2 * w2
  let at3 := (y3 - y4).natAbs
  if wn = 450 then .gluon
  else if at3 = 10 then .W
  else if (wn = 150) && (at3 = 5) && (f6.natAbs = 5) then .X
  else if (wn = 0) && (at3 = 0) && (f6 = 0) then .nuCSinglet
  else if wn = 150 then
    let is3b := (max w0 (max w1 w2) == 10)
    if !is3b && (at3 = 5) && (f6 = 1) then .Q
    else if is3b && (at3 = 5) && (f6 = -1) then .Qbar
    else if is3b && (at3 = 0) && (f6 = -4) then .uC
    else if !is3b && (at3 = 0) && (f6 = 4) then .uBar
    else if is3b && (at3 = 0) && (f6 = 2) then .dC
    else if !is3b && (at3 = 0) && (f6 = -2) then .dBar
    else .other
  else if wn = 0 then
    if (at3 = 5) && (f6 = -3) then .L
    else if (at3 = 5) && (f6 = 3) then .Lbar
    else if (at3 = 0) && (f6 = 6) then .eC
    else if (at3 = 0) && (f6 = -6) then .eBar
    else .other
  else .other

private lemma tickKindDirect3_eq (r : Vec8) : tickKindDirect3 (toV8 r) = tickKind r := by
  have hy : ∀ i : Fin 5, y5Direct3 (toV8 r) i = y5 r i := y5Direct3_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindDirect3 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def p3ZeroBoolV8 (u : V8) : Bool :=
  let r := ofV8 u
  decide (r ⬝ᵥ ((E8 * P3_30) *ᵥ r) = 0)

private lemma q3_iff_fast :
    (rl.all fun r => decide (isColourlessKind (tickKindDirect3 (toV8 r)) = p3ZeroBoolV8 (toV8 r))) = true ∧
    (rl.filter fun r => p3ZeroBoolV8 (toV8 r)).length = 72 ∧
    (rl.filter fun r => !p3ZeroBoolV8 (toV8 r)).length = 168 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private lemma e8_pos_def_int (v : Vec8) (hv : v ⬝ᵥ (E8 *ᵥ v) = 0) : v = 0 := by
  have hE8 : ∀ i j : Fin 8, E8 i j =
      (!![ 2,  0, -1,  0,  0,  0,  0,  0;
           0,  2,  0, -1,  0,  0,  0,  0;
          -1,  0,  2, -1,  0,  0,  0,  0;
           0, -1, -1,  2, -1,  0,  0,  0;
           0,  0,  0, -1,  2, -1,  0,  0;
           0,  0,  0,  0, -1,  2, -1,  0;
           0,  0,  0,  0,  0, -1,  2, -1;
           0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hquad : 60 * (v ⬝ᵥ (E8 *ᵥ v)) =
      30 * (2 * v 7 - v 6) ^ 2 + 10 * (3 * v 6 - 2 * v 5) ^ 2 +
      5 * (4 * v 5 - 3 * v 4) ^ 2 + 3 * (5 * v 4 - 4 * v 3) ^ 2 +
      30 * (2 * v 1 - v 3) ^ 2 + 30 * (2 * v 0 - v 2) ^ 2 +
      10 * (3 * v 2 - 2 * v 3) ^ 2 + 2 * (v 3) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, hE8]
    norm_num; ring
  have h0 : 30 * (2 * v 7 - v 6) ^ 2 + 10 * (3 * v 6 - 2 * v 5) ^ 2 +
      5 * (4 * v 5 - 3 * v 4) ^ 2 + 3 * (5 * v 4 - 4 * v 3) ^ 2 +
      30 * (2 * v 1 - v 3) ^ 2 + 30 * (2 * v 0 - v 2) ^ 2 +
      10 * (3 * v 2 - 2 * v 3) ^ 2 + 2 * (v 3) ^ 2 = 0 := by linarith
  have s0 : (2 * v 7 - v 6) ^ 2 = 0 := by
    have hle : 30 * (2 * v 7 - v 6) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (3 * v 6 - 2 * v 5), sq_nonneg (4 * v 5 - 3 * v 4),
        sq_nonneg (5 * v 4 - 4 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3), sq_nonneg (v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have s1 : (3 * v 6 - 2 * v 5) ^ 2 = 0 := by
    have hle : 10 * (3 * v 6 - 2 * v 5) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (2 * v 7 - v 6), sq_nonneg (4 * v 5 - 3 * v 4),
        sq_nonneg (5 * v 4 - 4 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3), sq_nonneg (v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have s2 : (4 * v 5 - 3 * v 4) ^ 2 = 0 := by
    have hle : 5 * (4 * v 5 - 3 * v 4) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (2 * v 7 - v 6), sq_nonneg (3 * v 6 - 2 * v 5),
        sq_nonneg (5 * v 4 - 4 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3), sq_nonneg (v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have s3 : (5 * v 4 - 4 * v 3) ^ 2 = 0 := by
    have hle : 3 * (5 * v 4 - 4 * v 3) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (2 * v 7 - v 6), sq_nonneg (3 * v 6 - 2 * v 5),
        sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3), sq_nonneg (v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have s4 : (2 * v 1 - v 3) ^ 2 = 0 := by
    have hle : 30 * (2 * v 1 - v 3) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (2 * v 7 - v 6), sq_nonneg (3 * v 6 - 2 * v 5),
        sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (5 * v 4 - 4 * v 3),
        sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3), sq_nonneg (v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have s5 : (2 * v 0 - v 2) ^ 2 = 0 := by
    have hle : 30 * (2 * v 0 - v 2) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (2 * v 7 - v 6), sq_nonneg (3 * v 6 - 2 * v 5),
        sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (5 * v 4 - 4 * v 3),
        sq_nonneg (2 * v 1 - v 3), sq_nonneg (3 * v 2 - 2 * v 3), sq_nonneg (v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have s6 : (3 * v 2 - 2 * v 3) ^ 2 = 0 := by
    have hle : 10 * (3 * v 2 - 2 * v 3) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (2 * v 7 - v 6), sq_nonneg (3 * v 6 - 2 * v 5),
        sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (5 * v 4 - 4 * v 3),
        sq_nonneg (2 * v 1 - v 3), sq_nonneg (2 * v 0 - v 2), sq_nonneg (v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have s7 : (v 3) ^ 2 = 0 := by
    have hle : 2 * (v 3) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (2 * v 7 - v 6), sq_nonneg (3 * v 6 - 2 * v 5),
        sq_nonneg (4 * v 5 - 3 * v 4), sq_nonneg (5 * v 4 - 4 * v 3),
        sq_nonneg (2 * v 1 - v 3), sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3)]
    exact le_antisymm (by linarith) (sq_nonneg _)
  have e0 := sq_eq_zero_iff.mp s0
  have e1 := sq_eq_zero_iff.mp s1
  have e2 := sq_eq_zero_iff.mp s2
  have e3 := sq_eq_zero_iff.mp s3
  have e4 := sq_eq_zero_iff.mp s4
  have e5 := sq_eq_zero_iff.mp s5
  have e6 := sq_eq_zero_iff.mp s6
  have e7 : v 3 = 0 := sq_eq_zero_iff.mp s7
  have hv2 : v 2 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv4 : v 4 = 0 := by linarith
  have hv5 : v 5 = 0 := by linarith
  have hv6 : v 6 = 0 := by linarith
  have hv7 : v 7 = 0 := by linarith
  ext i; fin_cases i <;> simp [hv0, hv1, hv2, e7, hv4, hv5, hv6, hv7]

private lemma p3_quad_zero_iff (r : Vec8) :
    r ⬝ᵥ ((E8 * P3_30) *ᵥ r) = 0 ↔ P3_30 *ᵥ r = 0 := by
  have hself := ring_proj_self_int.2.1
  have hcalc : (P3_30 *ᵥ r) ⬝ᵥ (E8 *ᵥ (P3_30 *ᵥ r)) = r ⬝ᵥ ((P3_30ᵀ * E8 * P3_30) *ᵥ r) := by
    calc (P3_30 *ᵥ r) ⬝ᵥ (E8 *ᵥ (P3_30 *ᵥ r))
        = (r ᵥ* P3_30ᵀ) ⬝ᵥ (E8 *ᵥ (P3_30 *ᵥ r)) := by rw [← Matrix.vecMul_transpose]
      _ = r ⬝ᵥ (P3_30ᵀ *ᵥ (E8 *ᵥ (P3_30 *ᵥ r))) := (Matrix.dotProduct_mulVec r P3_30ᵀ _).symm
      _ = r ⬝ᵥ ((P3_30ᵀ * E8 * P3_30) *ᵥ r) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hself, Matrix.smul_mulVec, dotProduct_smul, zsmul_eq_mul] at hcalc
  constructor
  · intro hz
    have h0 : (P3_30 *ᵥ r) ⬝ᵥ (E8 *ᵥ (P3_30 *ᵥ r)) = 0 := by rw [hcalc, hz, mul_zero]
    exact e8_pos_def_int (P3_30 *ᵥ r) h0
  · intro hz
    rw [hz, Matrix.mulVec_zero, dotProduct_zero] at hcalc
    norm_num at hcalc
    linarith

/-- **Main theorem (`Q3`, `CRY-1567`, `CRY-1568`):**
    Across all `240` E8 roots `r ∈ rl`:
    1. `isColourlessKind (tickKind r) = true ↔ P3_30 *ᵥ r = 0` (`↔ ringNormSq P3 r = 0`).
    2. `72` colourless roots have `P3_30 *ᵥ r = 0` and `168` coloured roots have `P3_30 *ᵥ r ≠ 0`. -/
theorem colourless_has_no_ripple_of_three :
    (∀ r ∈ rl,
      (isColourlessKind (tickKind r) = true ↔ P3_30 *ᵥ r = 0) ∧
      (P3_30 *ᵥ r = 0 ↔ ringNormSq P3 r = 0)) ∧
    (rl.filter fun r => isColourlessKind (tickKind r)).length = 72 ∧
    (rl.filter fun r => !isColourlessKind (tickKind r)).length = 168 := by
  obtain ⟨hiff, h72, h168⟩ := q3_iff_fast
  have hof : ∀ r : Vec8, ofV8 (toV8 r) = r := fun r => by funext i; fin_cases i <;> rfl
  have hp3_bool : ∀ r : Vec8, (p3ZeroBoolV8 (toV8 r) = true ↔ P3_30 *ᵥ r = 0) := fun r => by
    unfold p3ZeroBoolV8
    simp only [hof, decide_eq_true_eq, p3_quad_zero_iff]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · have hm := List.all_eq_true.mp hiff r hr
    simp only [decide_eq_true_eq, tickKindDirect3_eq] at hm
    have hnorm := ringNormSq_eq_int P3_30 ring_proj_self_int.2.1 r
    change 30 * ringNormSq P3 r = ((r ⬝ᵥ ((E8 * P3_30) *ᵥ r) : ℤ) : ℚ) at hnorm
    have hq_iff : ringNormSq P3 r = 0 ↔ r ⬝ᵥ ((E8 * P3_30) *ᵥ r) = 0 := by
      constructor <;> intro hz
      · rw [hz, mul_zero] at hnorm
        exact_mod_cast hnorm.symm
      · rw [hz, Int.cast_zero] at hnorm; linarith
    refine ⟨?_, ?_⟩
    · rw [← hp3_bool r, ← hm]
    · rw [← p3_quad_zero_iff r, hq_iff]
  · have hcongr : rl.filter (fun r => isColourlessKind (tickKind r)) =
        rl.filter (fun r => p3ZeroBoolV8 (toV8 r)) := by
      refine List.filter_congr fun r hr => ?_
      have hm := List.all_eq_true.mp hiff r hr
      simp only [decide_eq_true_eq, tickKindDirect3_eq] at hm
      exact hm
    rw [hcongr]; exact h72
  · have hcongr : rl.filter (fun r => !isColourlessKind (tickKind r)) =
        rl.filter (fun r => !p3ZeroBoolV8 (toV8 r)) := by
      refine List.filter_congr fun r hr => ?_
      have hm := List.all_eq_true.mp hiff r hr
      simp only [decide_eq_true_eq, tickKindDirect3_eq] at hm
      rw [hm]
    rw [hcongr]; exact h168

end Physics.Particles.ColourlessHasNoRippleOfThree