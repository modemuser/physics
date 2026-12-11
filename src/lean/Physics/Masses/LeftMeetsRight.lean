import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Tick.MeetingsOfTwo

/-!
# Left Meets Right (`LeftMeetsRight`)

**Records:** CRY-1666
**Shows:**
- Proves the main results (y5DirectH3_eq, tickKindV8_eq, charge30V8_eq, wStepV8_h3_eq, orbit30Aux_eq, meetSeq_eq, e_counts_ok, d_counts_ok) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.LeftMeetsRight

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)
open Physics.Tick.CountsOfARoot (Vec8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5 c5Tick)
open Physics.Tick.MeetingsOfTwo (meetAt)

/-- `30 * Q(r) = 3 * (y5 r 3 - y5 r 4) - 5 * daySum r`. -/
def charge30 (r : Vec8) : ℤ :=
  3 * (y5 r 3 - y5 r 4) - 5 * daySum r

/-- Exact `30`-tick meeting value list `(t = 0..29)`. -/
def meetSeq (a b : Vec8) : List ℤ :=
  (List.finRange 30).map (meetAt a b)

/-- Count of ticks at `-1`, `0`, `+1` along one `30`-tick day. -/
def meetHist (a b : Vec8) : ℕ × ℕ × ℕ :=
  let s := meetSeq a b
  (s.count (-1), s.count 0, s.count 1)

private def y5DirectH3 (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private def c5DualH3 : Fin 5 → V8
  | 0 => ⟨-1, 1, 4, -2, -3, 2, 2, -3⟩
  | 1 => ⟨-1, 1, -1, -2, 2, 2, -3, 2⟩
  | 2 => ⟨4, 1, -1, -2, 2, -3, 2, 2⟩
  | 3 => ⟨-1, 1, -1, 3, -3, 2, -3, 2⟩
  | 4 => ⟨-1, -4, -1, 3, 2, -3, 2, -3⟩

private lemma y5DirectH3_eq (r : Vec8) (i : Fin 5) : y5DirectH3 (toV8 r) i = y5 r i := by
  have hc : ∀ k : Fin 5, E8 *ᵥ c5Tick k = ofV8 (c5DualH3 k) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  have hr : y5DirectH3 (toV8 r) i = dotV8 (toV8 r) (c5DualH3 i) := by
    fin_cases i <;> simp [y5DirectH3, c5DualH3, dotV8, toV8] <;> ring
  rw [hr]; unfold y5 pair
  have ho : ∀ a b : Vec8, dotV8 (toV8 a) (toV8 b) = a ⬝ᵥ b := by
    intro a b; simp [dotV8, toV8, dotProduct, Fin.sum_univ_eight]
  rw [hc i]
  have hof : toV8 (ofV8 (c5DualH3 i)) = c5DualH3 i := by fin_cases i <;> rfl
  conv_lhs => rw [← hof, ho]

private def tickKindV8 (u : V8) : TickKind :=
  let y0 := y5DirectH3 u 0; let y1 := y5DirectH3 u 1; let y2 := y5DirectH3 u 2
  let y3 := y5DirectH3 u 3; let y4 := y5DirectH3 u 4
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
  have hy : ∀ i : Fin 5, y5DirectH3 (toV8 r) i = y5 r i := y5DirectH3_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindV8 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def charge30V8 (u : V8) : ℤ :=
  3 * (y5DirectH3 u 3 - y5DirectH3 u 4) - 5 * dotV8 u bDualV8

private lemma charge30V8_eq (r : Vec8) : charge30V8 (toV8 r) = charge30 r := by
  simp [charge30V8, charge30, y5DirectH3_eq, bDualV8_eq]

private def wStepV8_h3 (v : V8) : V8 :=
  ⟨-v.x1 - 2 * v.x2 + v.x3 + v.x4,
   -3 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x4,
   v.x0 - 3 * v.x1 - 4 * v.x2 + 3 * v.x3 + v.x4,
   -5 * v.x1 - 5 * v.x2 + 5 * v.x3 + v.x4,
   -4 * v.x1 - 4 * v.x2 + 4 * v.x3 + v.x5,
   -3 * v.x1 - 3 * v.x2 + 3 * v.x3 + v.x6,
   -2 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x7,
   -v.x1 - v.x2 + v.x3⟩

private def mulE8V8_h3 (u : V8) : V8 :=
  ⟨2 * u.x0 - u.x2, 2 * u.x1 - u.x3, -u.x0 + 2 * u.x2 - u.x3,
   -u.x1 - u.x2 + 2 * u.x3 - u.x4, -u.x3 + 2 * u.x4 - u.x5,
   -u.x4 + 2 * u.x5 - u.x6, -u.x5 + 2 * u.x6 - u.x7, -u.x6 + 2 * u.x7⟩

private lemma wStepV8_h3_eq (v : Vec8) : wStepV8_h3 (toV8 v) = toV8 (W *ᵥ v) := by
  have hW : W = !![0, -1, -2, 1, 1, 0, 0, 0;
                   0, -3, -2, 2, 1, 0, 0, 0;
                   1, -3, -4, 3, 1, 0, 0, 0;
                   0, -5, -5, 5, 1, 0, 0, 0;
                   0, -4, -4, 4, 0, 1, 0, 0;
                   0, -3, -3, 3, 0, 0, 1, 0;
                   0, -2, -2, 2, 0, 0, 0, 1;
                   0, -1, -1, 1, 0, 0, 0, 0] := by decide
  rw [hW]
  simp [wStepV8_h3, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private def orbit30Aux : ℕ → V8 → List V8
  | 0, _ => []
  | n + 1, cur => cur :: orbit30Aux n (wStepV8_h3 cur)

private def orbit30V8 (u : V8) : List V8 := orbit30Aux 30 u

private lemma orbit30Aux_eq (k : ℕ) (r : Vec8) :
    orbit30Aux k (toV8 r) = (List.range k).map (fun t => toV8 ((W ^ t) *ᵥ r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    dsimp [orbit30Aux]
    have hmap : (List.range (k + 1)).map (fun t => toV8 ((W ^ t) *ᵥ r)) =
        toV8 r :: (List.range k).map (fun t => toV8 ((W ^ t) *ᵥ (W *ᵥ r))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, Matrix.one_mulVec, Function.comp_def, pow_succ, Matrix.mulVec_mulVec]
    rw [hmap, wStepV8_h3_eq, ih (W *ᵥ r)]

private def meetSeqV8 (u v : V8) : List ℤ :=
  let ev := mulE8V8_h3 v
  (orbit30V8 u).map (fun w => dotV8 w ev)

private lemma meetSeq_eq (a b : Vec8) : meetSeq a b = meetSeqV8 (toV8 a) (toV8 b) := by
  have hE : ∀ v : Vec8, mulE8V8_h3 (toV8 v) = toV8 (E8 *ᵥ v) := by
    intro v
    have hE8 : E8 = !![2,0,-1,0,0,0,0,0; 0,2,0,-1,0,0,0,0; -1,0,2,-1,0,0,0,0;
                   0,-1,-1,2,-1,0,0,0; 0,0,0,-1,2,-1,0,0; 0,0,0,0,-1,2,-1,0;
                   0,0,0,0,0,-1,2,-1; 0,0,0,0,0,0,-1,2] := by decide
    rw [hE8]
    simp [mulE8V8_h3, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hdot : ∀ x y : Vec8, dotV8 (toV8 x) (toV8 y) = x ⬝ᵥ y := by
    intro x y; simp [dotV8, toV8, dotProduct, Fin.sum_univ_eight]
  unfold meetSeq meetSeqV8 orbit30V8
  rw [orbit30Aux_eq 30 a, hE b, List.map_map]
  have hfr : (List.finRange 30).map (fun t : Fin 30 => t.1) = List.range 30 := by decide +kernel
  conv_rhs => rw [← hfr, List.map_map]
  congr 1
  ext t
  simp [Function.comp_def, meetAt, pair, hdot]

private def rlV8_h3 : List V8 := rl.map toV8

private def kindHistOkV8 (kL kR : TickKind) (qL qR : ℤ) (cM1 c0 cP1 : ℕ) : Bool :=
  let ls := rlV8_h3.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL)
  let rs := rlV8_h3.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR)
  ls.all fun u => rs.all fun v =>
    let s := meetSeqV8 u v
    (s.count (-1) == cM1) && (s.count 0 == c0) && (s.count 1 == cP1) &&
    s.all (fun x => decide (x = -1 ∨ x = 0 ∨ x = 1))

private lemma e_counts_ok :
    (rlV8_h3.filter (fun u => tickKindV8 u == .L && charge30V8 u == -30)).length = 10 ∧
    (rlV8_h3.filter (fun v => tickKindV8 v == .eC && charge30V8 v == 30)).length = 5 ∧
    kindHistOkV8 .L .eC (-30) 30 18 12 0 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma d_counts_ok :
    (rlV8_h3.filter (fun u => tickKindV8 u == .Q && charge30V8 u == -10)).length = 15 ∧
    (rlV8_h3.filter (fun v => tickKindV8 v == .dC && charge30V8 v == 10)).length = 30 ∧
    kindHistOkV8 .Q .dC (-10) 10 6 16 8 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma u_counts_ok :
    (rlV8_h3.filter (fun u => tickKindV8 u == .Q && charge30V8 u == 20)).length = 15 ∧
    (rlV8_h3.filter (fun v => tickKindV8 v == .uC && charge30V8 v == -20)).length = 15 ∧
    kindHistOkV8 .Q .uC 20 (-20) 8 18 4 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma extract_kind_hist (kL kR : TickKind) (qL qR : ℤ) (cM1 c0 cP1 : ℕ)
    (hok : kindHistOkV8 kL kR qL qR cM1 c0 cP1 = true)
    {a b : Vec8} (ha : a ∈ rl) (hb : b ∈ rl)
    (hLa : tickKind a = kL) (hqLa : charge30 a = qL)
    (hRb : tickKind b = kR) (hqRb : charge30 b = qR) :
    meetHist a b = (cM1, c0, cP1) ∧ ∀ t : Fin 30, meetAt a b t ∈ ({-1, 0, 1} : Finset ℤ) := by
  unfold kindHistOkV8 at hok
  have ha' : toV8 a ∈ rlV8_h3.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, by
      simp [tickKindV8_eq, charge30V8_eq, hLa, hqLa]⟩
  have hb' : toV8 b ∈ rlV8_h3.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b, hb, rfl⟩, by
      simp [tickKindV8_eq, charge30V8_eq, hRb, hqRb]⟩
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp hok _ ha') _ hb'
  simp only [Bool.and_eq_true, beq_iff_eq] at hpair
  refine ⟨?_, ?_⟩
  · unfold meetHist
    rw [meetSeq_eq a b]
    exact Prod.ext hpair.1.1.1 (Prod.ext hpair.1.1.2 hpair.1.2)
  · intro t
    have hm : meetAt a b t ∈ meetSeqV8 (toV8 a) (toV8 b) := by
      rw [← meetSeq_eq]
      exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
    have hv := decide_eq_true_eq.mp (List.all_eq_true.mp hpair.2 _ hm)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hv

/-- **Main theorem (`H3`, `CRY-1575`):**
    For every pair of places (no dependence on generation/place):
    1. `(L, Q = -1)` (`10` roots) × `(e^c, Q = +1)` (`5` roots): `meetHist = (18, 12, 0)`.
    2. `(Q, Q = -1/3)` (`15` roots) × `(d^c, Q = +1/3)` (`30` roots): `meetHist = (6, 16, 8)`.
    3. `(Q, Q = +2/3)` (`15` roots) × `(u^c, Q = -2/3)` (`15` roots): `meetHist = (8, 18, 4)`.
    4. Every tick's meeting value lies in `{-1, 0, 1}`, and whenever `pair a b = -1` (i.e.
       `meetAt a b 0 = -1`), `pair (a + b) (a + b) = 2` so `a + b ∈ rl`. -/
theorem left_meets_right :
    (∀ a ∈ rl, tickKind a = .L → charge30 a = -30 →
      ∀ b ∈ rl, tickKind b = .eC → charge30 b = 30 →
        meetHist a b = (18, 12, 0) ∧ ∀ t : Fin 30, meetAt a b t ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ a ∈ rl, tickKind a = .Q → charge30 a = -10 →
      ∀ b ∈ rl, tickKind b = .dC → charge30 b = 10 →
        meetHist a b = (6, 16, 8) ∧ ∀ t : Fin 30, meetAt a b t ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ a ∈ rl, tickKind a = .Q → charge30 a = 20 →
      ∀ b ∈ rl, tickKind b = .uC → charge30 b = -20 →
        meetHist a b = (8, 18, 4) ∧ ∀ t : Fin 30, meetAt a b t ∈ ({-1, 0, 1} : Finset ℤ)) ∧
    (∀ a b : Vec8, pair a a = 2 → pair b b = 2 → pair a b = -1 →
      pair (a + b) (a + b) = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha hLa hqa b hb hRb hqb
    exact extract_kind_hist .L .eC (-30) 30 18 12 0 e_counts_ok.2.2 ha hb hLa hqa hRb hqb
  · intro a ha hLa hqa b hb hRb hqb
    exact extract_kind_hist .Q .dC (-10) 10 6 16 8 d_counts_ok.2.2 ha hb hLa hqa hRb hqb
  · intro a ha hLa hqa b hb hRb hqb
    exact extract_kind_hist .Q .uC 20 (-20) 8 18 4 u_counts_ok.2.2 ha hb hLa hqa hRb hqb
  · intro a b ha hb hab
    have hsym : pair b a = pair a b := by
      have hE : E8ᵀ = E8 := by decide
      unfold pair
      calc b ⬝ᵥ (E8 *ᵥ a) = (b ᵥ* E8) ⬝ᵥ a := Matrix.dotProduct_mulVec _ _ _
        _ = (b ᵥ* E8ᵀ) ⬝ᵥ a := by rw [hE]
        _ = (E8 *ᵥ b) ⬝ᵥ a := by rw [Matrix.vecMul_transpose]
        _ = a ⬝ᵥ (E8 *ᵥ b) := dotProduct_comm _ _
    unfold pair at ha hb hab hsym ⊢
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    linarith

end Physics.Masses.LeftMeetsRight
