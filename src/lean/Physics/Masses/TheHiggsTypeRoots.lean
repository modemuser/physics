import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Tick.ThreeRings

/-!
# The Higgs-Type Roots (`TheHiggsTypeRoots`)

**Records:** CRY-1664
**Shows:**
- Proves the main results (y5DirectH_eq, yp5_eq_dotV8, tickKindV8_eq, isHiggsV8_eq, isNeutralHiggsV8_eq, placesOf_mem_eq, isGenNeutralV8_eq, rl_nodup_h1) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheHiggsTypeRoots

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W P1_30 P2_30 P3_30 P5_30)
open Physics.Tick.CountsOfARoot
  (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum emptyCount carryCount emptyV8 carryV8 emptyCount_eq carryCount_eq bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5 c5Tick)
open Physics.Tick.ThreeRings (P1 P2 P3 P5)

/-- Turning-five vectors `c'_a` (`CSB5` from `core/labels.py`, scaled by `5`). -/
def cB5Tick : Fin 5 → Vec8
  | 0 => ![ 2, -1,  2,   0,   0, -1, -3, -1]
  | 1 => ![-3, -1, -3,  -5,  -5, -6, -3, -1]
  | 2 => ![-3, -6, -8, -10, -10, -6, -3, -1]
  | 3 => ![ 2,  4,  7,  10,  10,  9,  7,  4]
  | 4 => ![ 2,  4,  2,   5,   5,  4,  2, -1]

/-- Turning-five pairing `5 * y'_a = ⟨r, cB5Tick a⟩`. -/
def yp5 (r : Vec8) (a : Fin 5) : ℤ := pair r (cB5Tick a)

/-- Higgs-type root in the tick's frame: colourless weak doublet (`|T_3| = 1/2`), `|Y| = 1/2`. -/
def isHiggsType (r : Vec8) : Prop :=
  tickKind r = .L ∨ tickKind r = .Lbar

instance (r : Vec8) : Decidable (isHiggsType r) :=
  inferInstanceAs (Decidable (tickKind r = .L ∨ tickKind r = .Lbar))

/-- Neutral Higgs-type root (`Q = T_3 + Y = 0`, equivalent to `3*(y5 3 - y5 4) - 5*daySum = 0`). -/
def isNeutralHiggs (r : Vec8) : Prop :=
  isHiggsType r ∧ 3 * (y5 r 3 - y5 r 4) - 5 * daySum r = 0

instance (r : Vec8) : Decidable (isNeutralHiggs r) :=
  inferInstanceAs (Decidable (isHiggsType r ∧ 3 * (y5 r 3 - y5 r 4) - 5 * daySum r = 0))

/-- Pair of turning-five places carried by a Higgs-type root (`|yp5 r a| = 3`). -/
def placesOf (r : Vec8) : Finset (Fin 5) :=
  Finset.univ.filter fun a => (yp5 r a).natAbs = 3

/-- Generation-crossing neutral Higgs-type root: neutral and avoiding `4 = X`. -/
def isGenNeutralHiggs (r : Vec8) : Prop :=
  isNeutralHiggs r ∧ (4 : Fin 5) ∉ placesOf r

instance (r : Vec8) : Decidable (isGenNeutralHiggs r) :=
  inferInstanceAs (Decidable (isNeutralHiggs r ∧ (4 : Fin 5) ∉ placesOf r))

/-! ### Fast `V8` evaluators for `decide +kernel` -/

private def y5DirectH (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private def c5DualH : Fin 5 → V8
  | 0 => ⟨-1, 1, 4, -2, -3, 2, 2, -3⟩
  | 1 => ⟨-1, 1, -1, -2, 2, 2, -3, 2⟩
  | 2 => ⟨4, 1, -1, -2, 2, -3, 2, 2⟩
  | 3 => ⟨-1, 1, -1, 3, -3, 2, -3, 2⟩
  | 4 => ⟨-1, -4, -1, 3, 2, -3, 2, -3⟩

private lemma y5DirectH_eq (r : Vec8) (i : Fin 5) : y5DirectH (toV8 r) i = y5 r i := by
  have hc : ∀ k : Fin 5, E8 *ᵥ c5Tick k = ofV8 (c5DualH k) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  have hr : y5DirectH (toV8 r) i = dotV8 (toV8 r) (c5DualH i) := by
    fin_cases i <;> simp [y5DirectH, c5DualH, dotV8, toV8] <;> ring
  rw [hr]
  unfold y5 pair
  have ho : ∀ a b : Vec8, dotV8 (toV8 a) (toV8 b) = a ⬝ᵥ b := by
    intro a b; simp [dotV8, toV8, dotProduct, Fin.sum_univ_eight]
  rw [hc i]
  have hof : toV8 (ofV8 (c5DualH i)) = c5DualH i := by
    fin_cases i <;> rfl
  conv_lhs => rw [← hof, ho]

private def cB5DualH : Fin 5 → V8
  | 0 => ⟨2, -2, 2, -1, 1, 1, -4, 1⟩
  | 1 => ⟨-3, 3, 2, -1, 1, -4, 1, 1⟩
  | 2 => ⟨2, -2, -3, 4, -4, 1, 1, 1⟩
  | 3 => ⟨-3, -2, 2, -1, 1, 1, 1, 1⟩
  | 4 => ⟨2, 3, -3, -1, 1, 1, 1, -4⟩

private lemma yp5_eq_dotV8 (r : Vec8) (a : Fin 5) : yp5 r a = dotV8 (toV8 r) (cB5DualH a) := by
  have hc : ∀ k : Fin 5, E8 *ᵥ cB5Tick k = ofV8 (cB5DualH k) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  unfold yp5 pair
  rw [hc a]
  simp only [dotV8, toV8, ofV8, dotProduct, Fin.sum_univ_eight]

private def tickKindV8 (u : V8) : TickKind :=
  let y0 := y5DirectH u 0; let y1 := y5DirectH u 1; let y2 := y5DirectH u 2
  let y3 := y5DirectH u 3; let y4 := y5DirectH u 4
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

private lemma tickKindV8_eq (r : Vec8) : tickKindV8 (toV8 r) = tickKind r := by
  have hy : ∀ i : Fin 5, y5DirectH (toV8 r) i = y5 r i := y5DirectH_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindV8 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def isHiggsV8 (u : V8) : Bool :=
  decide (tickKindV8 u = .L ∨ tickKindV8 u = .Lbar)

private lemma isHiggsV8_eq (r : Vec8) : isHiggsV8 (toV8 r) = decide (isHiggsType r) := by
  unfold isHiggsV8 isHiggsType
  rw [tickKindV8_eq]
  apply decide_eq_decide.mpr Iff.rfl

private def isNeutralHiggsV8 (u : V8) : Bool :=
  isHiggsV8 u && decide (3 * (y5DirectH u 3 - y5DirectH u 4) - 5 * dotV8 u bDualV8 = 0)

private lemma isNeutralHiggsV8_eq (r : Vec8) :
    isNeutralHiggsV8 (toV8 r) = decide (isNeutralHiggs r) := by
  unfold isNeutralHiggsV8 isNeutralHiggs
  rw [isHiggsV8_eq, y5DirectH_eq, y5DirectH_eq, bDualV8_eq, ← Bool.decide_and]
  apply decide_eq_decide.mpr Iff.rfl

private def placesMaskV8 (u : V8) : Fin 5 → Bool :=
  fun a => decide ((dotV8 u (cB5DualH a)).natAbs = 3)

private lemma placesOf_mem_eq (r : Vec8) (a : Fin 5) :
    (a ∈ placesOf r) ↔ placesMaskV8 (toV8 r) a = true := by
  simp [placesOf, placesMaskV8, yp5_eq_dotV8]

private def isGenNeutralV8 (u : V8) : Bool :=
  isNeutralHiggsV8 u && !(placesMaskV8 u 4)

private lemma isGenNeutralV8_eq (r : Vec8) :
    isGenNeutralV8 (toV8 r) = decide (isGenNeutralHiggs r) := by
  have h4 : ((!placesMaskV8 (toV8 r) 4) = true) ↔ (4 : Fin 5) ∉ placesOf r := by
    have hm := placesOf_mem_eq r 4
    cases hb : placesMaskV8 (toV8 r) 4
    · constructor
      · intro _ hm4; exact Bool.false_ne_true (hb.symm.trans (hm.mp hm4))
      · intro _; rfl
    · constructor
      · intro h; simp at h
      · intro hm4; exact False.elim (hm4 (hm.mpr hb))
  rw [Bool.eq_iff_iff, isGenNeutralV8, Bool.and_eq_true, isNeutralHiggsV8_eq, decide_eq_true_eq,
    h4, decide_eq_true_eq]
  rfl

private def rlV8_h1 : List V8 := rl.map toV8

private lemma rl_nodup_h1 : rl.Nodup := List.Nodup.of_map toV8 (by decide +kernel : rlV8_h1.Nodup)

private lemma count_40_20_12 :
    (rlV8_h1.filter isHiggsV8).length = 40 ∧
    (rlV8_h1.filter isNeutralHiggsV8).length = 20 ∧
    (rlV8_h1.filter isGenNeutralV8).length = 12 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private def pairs5List : List (Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (fun j => i < j)).map (fun j => (i, j))

private def pairMask (p : Fin 5 × Fin 5) (a : Fin 5) : Bool :=
  decide (a = p.1 ∨ a = p.2)

private lemma pairs5_check :
    pairs5List.length = 10 ∧
    pairs5List.all (fun p =>
      decide ((rlV8_h1.filter (fun u => isHiggsV8 u && decide (placesMaskV8 u = pairMask p))).length = 4 ∧
              (rlV8_h1.filter (fun u => isNeutralHiggsV8 u && decide (placesMaskV8 u = pairMask p))).length = 2)) = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

private lemma class_and_daysum_40 :
    (rlV8_h1.filter isHiggsV8).all (fun u =>
      decide (emptyV8 u = 15 ∧ carryV8 u = 15 ∧ Int.natAbs (dotV8 u bDualV8) = 3)) = true := by
  decide +kernel

private def wStepV8_h1 (v : V8) : V8 :=
  ⟨-v.x1 - 2 * v.x2 + v.x3 + v.x4,
   -3 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x4,
   v.x0 - 3 * v.x1 - 4 * v.x2 + 3 * v.x3 + v.x4,
   -5 * v.x1 - 5 * v.x2 + 5 * v.x3 + v.x4,
   -4 * v.x1 - 4 * v.x2 + 4 * v.x3 + v.x5,
   -3 * v.x1 - 3 * v.x2 + 3 * v.x3 + v.x6,
   -2 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x7,
   -v.x1 - v.x2 + v.x3⟩

private def wPowV8_h1 : ℕ → V8 → V8
  | 0, u => u
  | n + 1, u => wStepV8_h1 (wPowV8_h1 n u)

private lemma wStepV8_h1_eq (v : Vec8) : wStepV8_h1 (toV8 v) = toV8 (W *ᵥ v) := by
  have hW : W = !![0, -1, -2, 1, 1, 0, 0, 0;
                   0, -3, -2, 2, 1, 0, 0, 0;
                   1, -3, -4, 3, 1, 0, 0, 0;
                   0, -5, -5, 5, 1, 0, 0, 0;
                   0, -4, -4, 4, 0, 1, 0, 0;
                   0, -3, -3, 3, 0, 0, 1, 0;
                   0, -2, -2, 2, 0, 0, 0, 1;
                   0, -1, -1, 1, 0, 0, 0, 0] := by decide
  rw [hW]
  simp [wStepV8_h1, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma wPowV8_h1_eq (n : ℕ) (v : Vec8) : wPowV8_h1 n (toV8 v) = toV8 ((W ^ n) *ᵥ v) := by
  induction n with
  | zero => simp [wPowV8_h1]
  | succ n ih => rw [wPowV8_h1, ih, wStepV8_h1_eq, pow_succ', Matrix.mulVec_mulVec]

private lemma period10_check :
    (rlV8_h1.filter isHiggsV8).all (fun u =>
      decide (wPowV8_h1 10 u = u) &&
      ((List.range 9).map (· + 1)).all (fun m => decide (wPowV8_h1 m u ≠ u))) = true := by
  decide +kernel

private def ringMulV8 (P : Mat8) (u : V8) : V8 :=
  ⟨P 0 0 * u.x0 + P 0 1 * u.x1 + P 0 2 * u.x2 + P 0 3 * u.x3 + P 0 4 * u.x4 + P 0 5 * u.x5 + P 0 6 * u.x6 + P 0 7 * u.x7,
   P 1 0 * u.x0 + P 1 1 * u.x1 + P 1 2 * u.x2 + P 1 3 * u.x3 + P 1 4 * u.x4 + P 1 5 * u.x5 + P 1 6 * u.x6 + P 1 7 * u.x7,
   P 2 0 * u.x0 + P 2 1 * u.x1 + P 2 2 * u.x2 + P 2 3 * u.x3 + P 2 4 * u.x4 + P 2 5 * u.x5 + P 2 6 * u.x6 + P 2 7 * u.x7,
   P 3 0 * u.x0 + P 3 1 * u.x1 + P 3 2 * u.x2 + P 3 3 * u.x3 + P 3 4 * u.x4 + P 3 5 * u.x5 + P 3 6 * u.x6 + P 3 7 * u.x7,
   P 4 0 * u.x0 + P 4 1 * u.x1 + P 4 2 * u.x2 + P 4 3 * u.x3 + P 4 4 * u.x4 + P 4 5 * u.x5 + P 4 6 * u.x6 + P 4 7 * u.x7,
   P 5 0 * u.x0 + P 5 1 * u.x1 + P 5 2 * u.x2 + P 5 3 * u.x3 + P 5 4 * u.x4 + P 5 5 * u.x5 + P 5 6 * u.x6 + P 5 7 * u.x7,
   P 6 0 * u.x0 + P 6 1 * u.x1 + P 6 2 * u.x2 + P 6 3 * u.x3 + P 6 4 * u.x4 + P 6 5 * u.x5 + P 6 6 * u.x6 + P 6 7 * u.x7,
   P 7 0 * u.x0 + P 7 1 * u.x1 + P 7 2 * u.x2 + P 7 3 * u.x3 + P 7 4 * u.x4 + P 7 5 * u.x5 + P 7 6 * u.x6 + P 7 7 * u.x7⟩

private lemma ringMulV8_eq (P : Mat8) (r : Vec8) :
    ringMulV8 P (toV8 r) = toV8 (P *ᵥ r) := by
  simp [ringMulV8, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

private def mulE8V8_h1 (u : V8) : V8 :=
  ⟨2 * u.x0 - u.x2, 2 * u.x1 - u.x3, -u.x0 + 2 * u.x2 - u.x3,
   -u.x1 - u.x2 + 2 * u.x3 - u.x4, -u.x3 + 2 * u.x4 - u.x5,
   -u.x4 + 2 * u.x5 - u.x6, -u.x5 + 2 * u.x6 - u.x7, -u.x6 + 2 * u.x7⟩

private lemma pairV8_eq (a b : Vec8) :
    dotV8 (toV8 a) (mulE8V8_h1 (toV8 b)) = pair a b := by
  have hE : E8 = !![2,0,-1,0,0,0,0,0; 0,2,0,-1,0,0,0,0; -1,0,2,-1,0,0,0,0;
                 0,-1,-1,2,-1,0,0,0; 0,0,0,-1,2,-1,0,0; 0,0,0,0,-1,2,-1,0;
                 0,0,0,0,0,-1,2,-1; 0,0,0,0,0,0,-1,2] := by decide
  unfold pair; rw [hE]
  simp [dotV8, mulE8V8_h1, toV8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  ring

private def pairV8_fast (u v : V8) : ℤ := dotV8 u (mulE8V8_h1 v)

private lemma neutral_rings_check :
    (rlV8_h1.filter isNeutralHiggsV8).all (fun u =>
      let p1 := ringMulV8 P1_30 u
      let p2 := ringMulV8 P2_30 u
      let p3 := ringMulV8 P3_30 u
      let p5 := ringMulV8 P5_30 u
      decide (pairV8_fast p1 p1 = 270 ∧ pairV8_fast p2 p2 = 450 ∧
              p3 = ⟨0,0,0,0,0,0,0,0⟩ ∧ pairV8_fast p5 p5 = 1080)) = true := by
  decide +kernel

/-- Rational `E_8` bilinear form `(q ⬝ᵥ (E8_ℚ *ᵥ q'))`. -/
def ratPair (u v : Fin 8 → ℚ) : ℚ :=
  u ⬝ᵥ ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ v)

private lemma ratPair_int_scale (v : Vec8) :
    ratPair ((1 / 30 : ℚ) • (fun i => (v i : ℚ))) ((1 / 30 : ℚ) • (fun i => (v i : ℚ))) =
      ((pair v v : ℤ) : ℚ) / 900 := by
  unfold ratPair pair
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Fin.sum_univ_eight]
  push_cast
  ring

/-- **Main theorem (`H1`, `CRY-1578`):**
    1. Exact counts in `rl`: `40` `isHiggsType`, `20` `isNeutralHiggs`, `12` `isGenNeutralHiggs`.
    2. For each of the `10` unordered pairs `{i, j} ⊆ Fin 5`, `4` Higgs-type roots and `2` neutral
       Higgs-type roots have `placesOf r = {i, j}`.
    3. Every Higgs-type root lies in count class `(15, 15)` (`|daySum r| = 3`) and has minimal
       `W`-orbit length `10`.
    4. Every neutral Higgs-type root has zero component on the ring of `3` (`P3 *ᵥ q = 0`) and
       rational ring-projection squared norms `3/10, 1/2, 0, 6/5` along `P1, P2, P3, P5`. -/
theorem the_higgs_type_roots :
    ((rl.filter (fun r => decide (isHiggsType r))).length = 40 ∧
     (rl.filter (fun r => decide (isNeutralHiggs r))).length = 20 ∧
     (rl.filter (fun r => decide (isGenNeutralHiggs r))).length = 12) ∧
    (∀ i j : Fin 5, i < j →
      (rl.filter (fun r => decide (isHiggsType r ∧ placesOf r = {i, j}))).length = 4 ∧
      (rl.filter (fun r => decide (isNeutralHiggs r ∧ placesOf r = {i, j}))).length = 2) ∧
    (∀ r ∈ rl, isHiggsType r →
      emptyCount r = 15 ∧ carryCount r = 15 ∧ Int.natAbs (daySum r) = 3 ∧
      (W ^ 10) *ᵥ r = r ∧ ∀ m, 1 ≤ m → m < 10 → (W ^ m) *ᵥ r ≠ r) ∧
    (∀ r ∈ rl, isNeutralHiggs r →
      let q : Fin 8 → ℚ := fun i => (r i : ℚ)
      ratPair (P1 *ᵥ q) (P1 *ᵥ q) = 3 / 10 ∧
      ratPair (P2 *ᵥ q) (P2 *ᵥ q) = 1 / 2 ∧
      P3 *ᵥ q = 0 ∧
      ratPair (P5 *ᵥ q) (P5 *ᵥ q) = 6 / 5) := by
  have ofV8_toV8 : ∀ v : Vec8, ofV8 (toV8 v) = v := fun v => by ext i; fin_cases i <;> rfl
  have toV8_inj : Function.Injective toV8 := fun a b h => by
    rw [← ofV8_toV8 a, ← ofV8_toV8 b, h]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := count_40_20_12.1
    rw [rlV8_h1, List.filter_map, List.length_map] at h
    simpa [Function.comp_def, isHiggsV8_eq] using h
  · have h := count_40_20_12.2.1
    rw [rlV8_h1, List.filter_map, List.length_map] at h
    simpa [Function.comp_def, isNeutralHiggsV8_eq] using h
  · have h := count_40_20_12.2.2
    rw [rlV8_h1, List.filter_map, List.length_map] at h
    simpa [Function.comp_def, isGenNeutralV8_eq] using h
  · intro i j hij
    have hp : (i, j) ∈ pairs5List := by
      unfold pairs5List
      rw [List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hij]⟩, rfl⟩⟩
    have hc := decide_eq_true_eq.mp (List.all_eq_true.mp pairs5_check.2 (i, j) hp)
    have heq_pl : ∀ r : Vec8, decide (placesOf r = {i, j}) = decide (placesMaskV8 (toV8 r) = pairMask (i, j)) := by
      intro r
      apply decide_eq_decide.mpr
      constructor
      · intro h; ext a
        rw [Bool.eq_iff_iff, ← placesOf_mem_eq, h]
        simp [pairMask]
      · intro h; ext a
        rw [placesOf_mem_eq, h]
        simp [pairMask]
    constructor
    · have h1 := hc.1
      rw [rlV8_h1, List.filter_map, List.length_map] at h1
      simpa [Function.comp_def, isHiggsV8_eq, heq_pl] using h1
    · have h2 := hc.2
      rw [rlV8_h1, List.filter_map, List.length_map] at h2
      simpa [Function.comp_def, isNeutralHiggsV8_eq, heq_pl] using h2
  · intro r hr hH
    have hm : toV8 r ∈ rlV8_h1.filter isHiggsV8 :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [isHiggsV8_eq]; exact decide_eq_true hH⟩
    have hcl := decide_eq_true_eq.mp (List.all_eq_true.mp class_and_daysum_40 (toV8 r) hm)
    have hper := List.all_eq_true.mp period10_check (toV8 r) hm
    rw [Bool.and_eq_true] at hper
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [emptyCount_eq]; exact hcl.1
    · rw [carryCount_eq]; exact hcl.2.1
    · rw [← bDualV8_eq]; exact hcl.2.2
    · apply toV8_inj; rw [← wPowV8_h1_eq 10 r]; exact decide_eq_true_eq.mp hper.1
    · intro m hm1 hm2 heq
      have hmin := List.all_eq_true.mp hper.2 m (by
        rw [List.mem_map]; exact ⟨m - 1, List.mem_range.mpr (by omega), by omega⟩)
      have hne := decide_eq_true_eq.mp hmin
      apply hne
      rw [wPowV8_h1_eq m r, heq]
  · intro r hr hN
    have hm : toV8 r ∈ rlV8_h1.filter isNeutralHiggsV8 :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [isNeutralHiggsV8_eq]; exact decide_eq_true hN⟩
    have hn := decide_eq_true_eq.mp (List.all_eq_true.mp neutral_rings_check (toV8 r) hm)
    have hp1 : pair (P1_30 *ᵥ r) (P1_30 *ᵥ r) = 270 := by
      rw [← pairV8_eq, ← ringMulV8_eq]; exact hn.1
    have hp2 : pair (P2_30 *ᵥ r) (P2_30 *ᵥ r) = 450 := by
      rw [← pairV8_eq, ← ringMulV8_eq]; exact hn.2.1
    have hp3 : P3_30 *ᵥ r = 0 := by
      apply toV8_inj
      rw [← ringMulV8_eq]
      exact hn.2.2.1
    have hp5 : pair (P5_30 *ᵥ r) (P5_30 *ᵥ r) = 1080 := by
      rw [← pairV8_eq, ← ringMulV8_eq]; exact hn.2.2.2
    have hmul : ∀ (P : Mat8), ((1 / 30 : ℚ) • P.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (r i : ℚ)) =
        (1 / 30 : ℚ) • (fun i => ((P *ᵥ r) i : ℚ)) := by
      intro P; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
    have hnorm : ∀ (P : Mat8) (n : ℤ), pair (P *ᵥ r) (P *ᵥ r) = n →
        ratPair (((1 / 30 : ℚ) • P.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (r i : ℚ)))
                (((1 / 30 : ℚ) • P.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (r i : ℚ))) = (n : ℚ) / 900 := by
      intro P n hpn
      rw [hmul P]
      have := ratPair_int_scale (P *ᵥ r)
      change ratPair ((1 / 30 : ℚ) • fun i => ((P *ᵥ r) i : ℚ)) _ = _ at this
      rw [this, hpn]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [P1, hnorm P1_30 270 hp1]; norm_num
    · rw [P2, hnorm P2_30 450 hp2]; norm_num
    · rw [P3, hmul P3_30, hp3]; ext i; simp
    · rw [P5, hnorm P5_30 1080 hp5]; norm_num

end Physics.Masses.TheHiggsTypeRoots
