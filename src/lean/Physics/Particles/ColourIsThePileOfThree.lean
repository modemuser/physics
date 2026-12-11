import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame

/-!
# Colour Is the Pile of Three (`ColourIsThePileOfThree`)

**Records:** CRY-1638
**Shows:**
- Proves the main results (sDual_coord_eq, sMod3_eq_dotV8, y5Direct_eq, tickKindDirect_eq, all_240_mod3_fast, colour_is_the_pile_of_three) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ColourIsThePileOfThree

open Matrix Physics.E8.Storeys
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
open Physics.Tick.ClassesInTheTicksFrame

/-- Pile-of-three bit sum `S_m r = ∑_{j<10} bit r (3j + m)` (`m : Fin 3`). -/
def sMod3 (r : Vec8) (m : Fin 3) : ℤ :=
  ∑ j : Fin 10, bit r ⟨3 * j.1 + m.1, by omega⟩

private def s0DualV8 : V8 := ⟨6, -1, -4, 2, 3, -7, 3, 3⟩
private def s1DualV8 : V8 := ⟨-4, -1, -4, 2, 3, 3, -7, 3⟩
private def s2DualV8 : V8 := ⟨-4, -1, 6, 2, -7, 3, 3, -7⟩

private def sDualV8 : Fin 3 → V8
  | 0 => s0DualV8
  | 1 => s1DualV8
  | 2 => s2DualV8

private lemma sDual_coord_eq (m : Fin 3) :
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x0) = (sDualV8 m).x0 ∧
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x1) = (sDualV8 m).x1 ∧
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x2) = (sDualV8 m).x2 ∧
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x3) = (sDualV8 m).x3 ∧
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x4) = (sDualV8 m).x4 ∧
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x5) = (sDualV8 m).x5 ∧
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x6) = (sDualV8 m).x6 ∧
    (∑ j : Fin 10, (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩).x7) = (sDualV8 m).x7 := by
  fin_cases m <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma sMod3_eq_dotV8 (r : Vec8) (m : Fin 3) : sMod3 r m = dotV8 (toV8 r) (sDualV8 m) := by
  unfold sMod3
  have hbit : ∀ j : Fin 10, bit r ⟨3 * j.1 + m.1, by omega⟩ =
      dotV8 (toV8 r) (thetaDualV8 ⟨3 * j.1 + m.1, by omega⟩) :=
    fun j => bit_eq_dotV8 r ⟨3 * j.1 + m.1, by omega⟩
  simp only [hbit, dotV8, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := sDual_coord_eq m
  rw [c0, c1, c2, c3, c4, c5, c6, c7]

/-- Whether `(a, b, c)` is a cyclic shift of `(x, y, z)`. -/
def isCyc3 (x y z a b c : ℤ) : Bool :=
  (decide (a = x ∧ b = y ∧ c = z)) ||
  (decide (a = y ∧ b = z ∧ c = x)) ||
  (decide (a = z ∧ b = x ∧ c = y))

private def y5Direct (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private lemma y5Direct_eq (r : Vec8) (i : Fin 5) : y5Direct (toV8 r) i = y5 r i := by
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
  fin_cases i <;> simp [y5Direct, toV8] <;> ring

private def tickKindDirect (u : V8) : TickKind :=
  let y0 := y5Direct u 0; let y1 := y5Direct u 1; let y2 := y5Direct u 2
  let y3 := y5Direct u 3; let y4 := y5Direct u 4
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

private lemma tickKindDirect_eq (r : Vec8) : tickKindDirect (toV8 r) = tickKind r := by
  have hy : ∀ i : Fin 5, y5Direct (toV8 r) i = y5 r i := y5Direct_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindDirect tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def mod3MatchesKindV8 (u : V8) : Bool :=
  let a := dotV8 u s0DualV8
  let b := dotV8 u s1DualV8
  let c := dotV8 u s2DualV8
  match tickKindDirect u with
  | .W => decide (a = 0 ∧ b = 0 ∧ c = 0)
  | .nuCSinglet => decide (a = 0 ∧ b = 0 ∧ c = 0)
  | .L => decide (a = 1 ∧ b = 1 ∧ c = 1)
  | .Lbar => decide (a = -1 ∧ b = -1 ∧ c = -1)
  | .eC => decide (a = -2 ∧ b = -2 ∧ c = -2)
  | .eBar => decide (a = 2 ∧ b = 2 ∧ c = 2)
  | .Q => isCyc3 (-7) 3 3 a b c
  | .Qbar => isCyc3 (-3) (-3) 7 a b c
  | .dC => isCyc3 (-4) (-4) 6 a b c
  | .dBar => isCyc3 (-6) 4 4 a b c
  | .uC => isCyc3 (-2) (-2) 8 a b c
  | .uBar => isCyc3 (-8) 2 2 a b c
  | .X => isCyc3 (-5) 5 5 a b c || isCyc3 (-5) (-5) 5 a b c
  | .gluon => isCyc3 (-10) 0 10 a b c || isCyc3 (-10) 10 0 a b c
  | .other => false

private lemma all_240_mod3_fast :
    rl.all (fun r => mod3MatchesKindV8 (toV8 r)) = true := by
  decide +kernel

/-- **Main theorem (`Q2`, `CRY-1567`):**
    1. `sMod3 r 0 + sMod3 r 1 + sMod3 r 2 = daySum r` for every `r : Vec8`.
    2. Across all `240` E8 roots in `rl`, `sMod3 r` takes the exact constant/cyclic-triple
       colour signature of its `tickKind` multiplet. -/
theorem colour_is_the_pile_of_three :
    (∀ r : Vec8, sMod3 r 0 + sMod3 r 1 + sMod3 r 2 = daySum r) ∧
    (∀ r ∈ rl,
      let a := sMod3 r 0; let b := sMod3 r 1; let c := sMod3 r 2
      match tickKind r with
      | .W => a = 0 ∧ b = 0 ∧ c = 0
      | .nuCSinglet => a = 0 ∧ b = 0 ∧ c = 0
      | .L => a = 1 ∧ b = 1 ∧ c = 1
      | .Lbar => a = -1 ∧ b = -1 ∧ c = -1
      | .eC => a = -2 ∧ b = -2 ∧ c = -2
      | .eBar => a = 2 ∧ b = 2 ∧ c = 2
      | .Q => isCyc3 (-7) 3 3 a b c = true
      | .Qbar => isCyc3 (-3) (-3) 7 a b c = true
      | .dC => isCyc3 (-4) (-4) 6 a b c = true
      | .dBar => isCyc3 (-6) 4 4 a b c = true
      | .uC => isCyc3 (-2) (-2) 8 a b c = true
      | .uBar => isCyc3 (-8) 2 2 a b c = true
      | .X => (isCyc3 (-5) 5 5 a b c || isCyc3 (-5) (-5) 5 a b c) = true
      | .gluon => (isCyc3 (-10) 0 10 a b c || isCyc3 (-10) 10 0 a b c) = true
      | .other => False) := by
  refine ⟨fun r => ?_, fun r hr => ?_⟩
  · rw [sMod3_eq_dotV8 r 0, sMod3_eq_dotV8 r 1, sMod3_eq_dotV8 r 2, ← bDualV8_eq r]
    simp only [sDualV8, dotV8, s0DualV8, s1DualV8, s2DualV8, bDualV8]
    ring
  · have hfast := List.all_eq_true.mp all_240_mod3_fast r hr
    have hs0 : sMod3 r 0 = dotV8 (toV8 r) s0DualV8 := sMod3_eq_dotV8 r 0
    have hs1 : sMod3 r 1 = dotV8 (toV8 r) s1DualV8 := sMod3_eq_dotV8 r 1
    have hs2 : sMod3 r 2 = dotV8 (toV8 r) s2DualV8 := sMod3_eq_dotV8 r 2
    rw [hs0, hs1, hs2]
    unfold mod3MatchesKindV8 at hfast
    rw [tickKindDirect_eq] at hfast
    cases hk : tickKind r <;> simp only [hk] at hfast ⊢
    all_goals
      first
      | exact decide_eq_true_eq.mp hfast
      | exact hfast
      | exact Bool.false_ne_true hfast

end Physics.Particles.ColourIsThePileOfThree