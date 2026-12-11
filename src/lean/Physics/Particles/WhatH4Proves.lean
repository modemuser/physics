import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Particles.LabelsCarried
import Physics.Tick.MeetingsOfTwo
import Physics.Masses.TheHiggsTypeRoots
import Physics.Masses.AMassCrossesGenerations

/-!
# What `H4` and `H5` Prove (`WhatH4Proves`)

**Records:** CRY-1667
**Shows:**
- Proves the main results (day_bits_sum, levelAt_add_30, levelAt_mul_30, levelAt_shift_30, levelAt_neg_add, two_mul_sumLevelN_eq, thetaV8_eq, pairV8_h6_eq) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.WhatH4Proves

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W W_pow_30)
open Physics.Tick.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8 daySum bDualV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind y5)
open Physics.Particles.LabelsCarried (gNMat)
open Physics.Tick.MeetingsOfTwo (meetAt meetings_of_two)
open Physics.Masses.TheHiggsTypeRoots (cB5Tick yp5 isNeutralHiggs isGenNeutralHiggs placesOf)
open Physics.Masses.AMassCrossesGenerations (charge30 oldGenTag genOf genJoins)

/-- Stack level after `t` ticks (`L_0 = 0`, `L_{k+1} = L_k - ⟨W^k r, θ⟩`). -/
def levelAt (r : Vec8) (t : ℕ) : ℤ :=
  -∑ k ∈ Finset.range t, pair ((W ^ k) *ᵥ r) θ

/-- Sum of `levelAt r t` over `t = 1..30` (one day). -/
def sumLevelDay (r : Vec8) : ℤ :=
  ∑ t ∈ Finset.Icc 1 30, levelAt r t

/-- Sum of `levelAt r t` over `t = 1..30*n` (`n` days). -/
def sumLevelN (r : Vec8) (n : ℕ) : ℤ :=
  ∑ t ∈ Finset.Icc 1 (30 * n), levelAt r t

private lemma day_bits_sum (r : Vec8) :
    ∑ k ∈ Finset.range 30, pair ((W ^ k) *ᵥ r) θ = daySum r := by
  have hθ : daySum θ = 1 := by decide
  have hm := meetings_of_two.2.1 r θ
  rw [hθ, mul_one] at hm
  rw [← hm]
  have hbi : ∑ t : Fin 30, meetAt r θ t = ∑ k ∈ Finset.range 30, pair ((W ^ k) *ᵥ r) θ := by
    refine (Finset.sum_bij (fun (t : Fin 30) _ => t.1) ?_ ?_ ?_ ?_)
    · intro t _; exact Finset.mem_range.mpr t.2
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    · intro t _; rfl
  exact hbi.symm

lemma levelAt_add_30 (r : Vec8) (t : ℕ) : levelAt r (t + 30) = levelAt r t - daySum r := by
  have hw30 : ∀ m : ℕ, (W ^ (m + 30)) *ᵥ r = (W ^ m) *ᵥ r := fun m => by
    rw [pow_add, W_pow_30, mul_one]
  unfold levelAt
  have hsplit : ∑ k ∈ Finset.range (t + 30), pair ((W ^ k) *ᵥ r) θ =
      ∑ k ∈ Finset.range t, pair ((W ^ k) *ᵥ r) θ +
      ∑ k ∈ Finset.range 30, pair ((W ^ (t + k)) *ᵥ r) θ := by
    rw [Finset.sum_range_add]
  have htail : ∑ k ∈ Finset.range 30, pair ((W ^ (t + k)) *ᵥ r) θ = daySum r := by
    rw [← day_bits_sum r]
    refine Finset.sum_bij (fun k hk => (t + k) % 30) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro a ha b hb heq
      rw [Finset.mem_range] at ha hb
      have hsub : (t + a) % 30 = (t + b) % 30 := heq
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨(m + 30 - t % 30) % 30, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      omega
    · intro k hk
      have hpow : W ^ (t + k) = W ^ ((t + k) % 30) := by
        conv_lhs => rw [← Nat.div_add_mod (t + k) 30, pow_add, pow_mul, W_pow_30, one_pow, one_mul]
      rw [hpow]
  rw [hsplit, htail]
  ring

lemma levelAt_mul_30 (r : Vec8) (n : ℕ) : levelAt r (30 * n) = -(n : ℤ) * daySum r := by
  induction n with
  | zero => simp [levelAt]
  | succ n ih =>
    rw [Nat.mul_succ, levelAt_add_30, ih]
    push_cast; ring

lemma levelAt_shift_30 (r : Vec8) (d rem : ℕ) :
    levelAt r (30 * d + rem) = -(d : ℤ) * daySum r + levelAt r rem := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 30 * (d + 1) + rem = (30 * d + rem) + 30 by ring, levelAt_add_30, ih]
    push_cast; ring

lemma levelAt_neg_add (a b : Vec8) (t : ℕ) :
    levelAt (-(a + b)) t = -(levelAt a t + levelAt b t) := by
  unfold levelAt
  have hlin : ∀ k : ℕ, pair ((W ^ k) *ᵥ (-(a + b))) θ =
      -(pair ((W ^ k) *ᵥ a) θ + pair ((W ^ k) *ᵥ b) θ) := fun k => by
    unfold pair
    rw [Matrix.mulVec_neg, Matrix.mulVec_add, neg_dotProduct, add_dotProduct]
  simp_rw [hlin, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

/-- Exact `n`-day level sum formula (`2 * sumLevelN r n = -(30*n*(n-1)) * daySum r + 2 * n * sumLevelDay r`). -/
lemma two_mul_sumLevelN_eq (r : Vec8) (n : ℕ) :
    2 * sumLevelN r n = -(30 * (n : ℤ) * ((n : ℤ) - 1)) * daySum r + 2 * (n : ℤ) * sumLevelDay r := by
  induction n with
  | zero => simp [sumLevelN]
  | succ n ih =>
    have hsplit : Finset.Icc 1 (30 * (n + 1)) =
        Finset.Icc 1 (30 * n) ∪ Finset.Icc (30 * n + 1) (30 * n + 30) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (30 * n)) (Finset.Icc (30 * n + 1) (30 * n + 30)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [Finset.mem_Icc] at ht1 ht2; omega
    have hday : ∑ t ∈ Finset.Icc (30 * n + 1) (30 * n + 30), levelAt r t =
        -(30 : ℤ) * (n : ℤ) * daySum r + sumLevelDay r := by
      have hbi : ∑ t ∈ Finset.Icc (30 * n + 1) (30 * n + 30), levelAt r t =
          ∑ k ∈ Finset.Icc 1 30, levelAt r (30 * n + k) := by
        refine Finset.sum_bij (fun t _ => t - 30 * n) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; exact ⟨30 * n + k, by omega, by omega⟩
        · intro t ht; simp only [Finset.mem_Icc] at ht; rw [Nat.add_sub_cancel' (by omega)]
      rw [hbi]
      simp_rw [levelAt_shift_30 r n]
      rw [Finset.sum_add_distrib, Finset.sum_const]
      simp only [Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      change (30 : ℤ) * (-(n : ℤ) * daySum r) + sumLevelDay r = _
      ring
    unfold sumLevelN at ih ⊢
    rw [hsplit, Finset.sum_union hdisj, hday]
    have hmul : 2 * (∑ x ∈ Finset.Icc 1 (30 * n), levelAt r x + (-(30 : ℤ) * ↑n * daySum r + sumLevelDay r)) =
        2 * ∑ x ∈ Finset.Icc 1 (30 * n), levelAt r x + 2 * (-(30 : ℤ) * ↑n * daySum r + sumLevelDay r) := by ring
    rw [hmul, ih]
    push_cast; ring

/-! ### Explicit `V8` checkers for `H4` and `H5` invariants -/

private def thetaV8 : V8 := ⟨2, 3, 4, 6, 5, 4, 3, 2⟩
private lemma thetaV8_eq : toV8 θ = thetaV8 := rfl

private def mulE8V8_h6 (u : V8) : V8 :=
  ⟨2 * u.x0 - u.x2, 2 * u.x1 - u.x3, -u.x0 + 2 * u.x2 - u.x3,
   -u.x1 - u.x2 + 2 * u.x3 - u.x4, -u.x3 + 2 * u.x4 - u.x5,
   -u.x4 + 2 * u.x5 - u.x6, -u.x5 + 2 * u.x6 - u.x7, -u.x6 + 2 * u.x7⟩

private lemma pairV8_h6_eq (a b : Vec8) : dotV8 (toV8 a) (mulE8V8_h6 (toV8 b)) = pair a b := by
  have hE : E8 = !![2,0,-1,0,0,0,0,0; 0,2,0,-1,0,0,0,0; -1,0,2,-1,0,0,0,0;
                 0,-1,-1,2,-1,0,0,0; 0,0,0,-1,2,-1,0,0; 0,0,0,0,-1,2,-1,0;
                 0,0,0,0,0,-1,2,-1; 0,0,0,0,0,0,-1,2] := by decide
  unfold pair; rw [hE]
  simp [dotV8, mulE8V8_h6, toV8, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  ring

private def thetaRowV8 : V8 := mulE8V8_h6 thetaV8

private def wStepV8_h6 (v : V8) : V8 :=
  ⟨-v.x1 - 2 * v.x2 + v.x3 + v.x4,
   -3 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x4,
   v.x0 - 3 * v.x1 - 4 * v.x2 + 3 * v.x3 + v.x4,
   -5 * v.x1 - 5 * v.x2 + 5 * v.x3 + v.x4,
   -4 * v.x1 - 4 * v.x2 + 4 * v.x3 + v.x5,
   -3 * v.x1 - 3 * v.x2 + 3 * v.x3 + v.x6,
   -2 * v.x1 - 2 * v.x2 + 2 * v.x3 + v.x7,
   -v.x1 - v.x2 + v.x3⟩

private lemma wStepV8_h6_eq (v : Vec8) : wStepV8_h6 (toV8 v) = toV8 (W *ᵥ v) := by
  have hW : W = !![0, -1, -2, 1, 1, 0, 0, 0;
                   0, -3, -2, 2, 1, 0, 0, 0;
                   1, -3, -4, 3, 1, 0, 0, 0;
                   0, -5, -5, 5, 1, 0, 0, 0;
                   0, -4, -4, 4, 0, 1, 0, 0;
                   0, -3, -3, 3, 0, 0, 1, 0;
                   0, -2, -2, 2, 0, 0, 0, 1;
                   0, -1, -1, 1, 0, 0, 0, 0] := by decide
  rw [hW]
  simp [wStepV8_h6, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private def wPowV8_h6 : ℕ → V8 → V8
  | 0, u => u
  | n + 1, u => wStepV8_h6 (wPowV8_h6 n u)

private lemma wPowV8_h6_eq (n : ℕ) (v : Vec8) : wPowV8_h6 n (toV8 v) = toV8 ((W ^ n) *ᵥ v) := by
  induction n with
  | zero => simp [wPowV8_h6]
  | succ n ih => rw [wPowV8_h6, ih, wStepV8_h6_eq, pow_succ', Matrix.mulVec_mulVec]

private def levelListAux : ℕ → ℤ → V8 → List ℤ
  | 0, _, _ => []
  | n + 1, acc, cur =>
    let nxt := acc - dotV8 cur thetaRowV8
    nxt :: levelListAux n nxt (wStepV8_h6 cur)

private lemma levelListAux_eq (k : ℕ) (acc : ℤ) (r : Vec8) :
    levelListAux k acc (toV8 r) =
      (List.range k).map (fun j => acc - ∑ m ∈ Finset.range (j + 1), pair ((W ^ m) *ᵥ r) θ) := by
  induction k generalizing acc r with
  | zero => rfl
  | succ k ih =>
    dsimp [levelListAux]
    have h0 : dotV8 (toV8 r) thetaRowV8 = pair r θ := by
      rw [thetaRowV8, ← thetaV8_eq, pairV8_h6_eq]
    have hstep : wStepV8_h6 (toV8 r) = toV8 (W *ᵥ r) := wStepV8_h6_eq r
    rw [h0, hstep, ih (acc - pair r θ) (W *ᵥ r), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_def, Nat.succ_eq_add_one]
      have hsum : ∑ m ∈ Finset.range (j + 1 + 1), pair ((W ^ m) *ᵥ r) θ =
          pair r θ + ∑ m ∈ Finset.range (j + 1), pair ((W ^ m) *ᵥ (W *ᵥ r)) θ := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Matrix.one_mulVec, pow_succ, Matrix.mulVec_mulVec]
        ring
      rw [hsum]; ring

private def levelDayV8 (u : V8) : List ℤ := levelListAux 30 0 u

private lemma sum_map_range_eq (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma sumLevelDay_eq_v8 (r : Vec8) : sumLevelDay r = (levelDayV8 (toV8 r)).sum := by
  unfold levelDayV8
  rw [levelListAux_eq 30 0 r, sum_map_range_eq]
  · simp_rw [zero_sub]
    unfold sumLevelDay levelAt
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; simp only [Finset.mem_Icc] at ht; rw [Nat.sub_add_cancel ht.1]

private def day1Min (u : V8) : ℤ := (levelDayV8 u).foldl min 0
private def day1Max (u : V8) : ℤ := (levelDayV8 u).foldl max 0

private lemma level_in_day1_bounds (r : Vec8) (t : Fin 30) :
    day1Min (toV8 r) ≤ levelAt r (t.1 + 1) ∧ levelAt r (t.1 + 1) ≤ day1Max (toV8 r) := by
  have hm : levelAt r (t.1 + 1) ∈ levelDayV8 (toV8 r) := by
    unfold levelDayV8
    rw [levelListAux_eq 30 0 r, List.mem_map]
    refine ⟨t.1, List.mem_range.mpr t.2, ?_⟩
    simp [levelAt]
  have hfold_min : ∀ (l : List ℤ) (acc : ℤ), ∀ x ∈ l, l.foldl min acc ≤ x := by
    intro l; induction l with
    | nil => intro acc x hx; cases hx
    | cons y ys ih =>
      intro acc x hx; dsimp [List.foldl]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (by
          have hle : ∀ (ls : List ℤ) (a : ℤ), ls.foldl min a ≤ a := by
            intro ls; induction ls with
            | nil => intro a; exact le_rfl
            | cons z zs ihz => intro a; exact le_trans (ihz _) (min_le_left _ _)
          exact hle ys _) (min_le_right acc x)
      · exact ih _ x hmem
  have hfold_max : ∀ (l : List ℤ) (acc : ℤ), ∀ x ∈ l, x ≤ l.foldl max acc := by
    intro l; induction l with
    | nil => intro acc x hx; cases hx
    | cons y ys ih =>
      intro acc x hx; dsimp [List.foldl]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right acc x) (by
          have hge : ∀ (ls : List ℤ) (a : ℤ), a ≤ ls.foldl max a := by
            intro ls; induction ls with
            | nil => intro a; exact le_rfl
            | cons z zs ihz => intro a; exact le_trans (le_max_left _ _) (ihz _)
          exact hge ys _)
      · exact ih _ x hmem
  exact ⟨hfold_min _ 0 _ hm, hfold_max _ 0 _ hm⟩

/-! ### `H4` and `H5` explicit `V8` matrix checks -/

private def y5DirectH6 (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private lemma y5DirectH6_eq (r : Vec8) (i : Fin 5) : y5DirectH6 (toV8 r) i = y5 r i := by
  have hc : ∀ k : Fin 5, E8 *ᵥ Physics.Tick.ClassesInTheTicksFrame.c5Tick k =
      ofV8 (match k with
        | 0 => ⟨-1, 1, 4, -2, -3, 2, 2, -3⟩
        | 1 => ⟨-1, 1, -1, -2, 2, 2, -3, 2⟩
        | 2 => ⟨4, 1, -1, -2, 2, -3, 2, 2⟩
        | 3 => ⟨-1, 1, -1, 3, -3, 2, -3, 2⟩
        | 4 => ⟨-1, -4, -1, 3, 2, -3, 2, -3⟩) := by
    intro k; fin_cases k <;> ext j <;> fin_cases j <;> decide
  unfold y5 pair
  rw [hc i]
  fin_cases i <;> simp [y5DirectH6, toV8, ofV8, dotProduct, Fin.sum_univ_eight] <;> ring

private def tickKindV8 (u : V8) : TickKind :=
  let y0 := y5DirectH6 u 0; let y1 := y5DirectH6 u 1; let y2 := y5DirectH6 u 2
  let y3 := y5DirectH6 u 3; let y4 := y5DirectH6 u 4
  let f6 := -dotV8 u bDualV8
  let w0 := 3 * y0 - (y0 + y1 + y2); let w1 := 3 * y1 - (y0 + y1 + y2); let w2 := 3 * y2 - (y0 + y1 + y2)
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
  have hy := y5DirectH6_eq r
  have hf : -dotV8 (toV8 r) bDualV8 = -daySum r := by rw [bDualV8_eq]
  unfold tickKindV8 tickKind
  rw [hy 0, hy 1, hy 2, hy 3, hy 4, hf]
  rfl

private def charge30V8 (u : V8) : ℤ :=
  3 * (y5DirectH6 u 3 - y5DirectH6 u 4) - 5 * dotV8 u bDualV8

private def gNTabH6 : Mat8 :=
  !![-1, -1,  1,  0,  0,  0,  1,  0;
     -2, -1,  1,  0,  0,  1,  0,  1;
     -2, -2,  1,  0,  1,  0,  1,  1;
     -4, -3,  2,  0,  1,  1,  1,  1;
     -3, -2,  2, -1,  1,  1,  1,  1;
     -2, -1,  1, -1,  1,  1,  1,  0;
     -1, -1,  1, -1,  1,  1,  0,  0;
     -1,  0,  1, -1,  1,  0,  0,  0]

private lemma gNMat_eq_tab_h6 : gNMat = gNTabH6 := by decide +kernel

private def matMulV8 (M : Mat8) (u : V8) : V8 :=
  ⟨M 0 0 * u.x0 + M 0 1 * u.x1 + M 0 2 * u.x2 + M 0 3 * u.x3 + M 0 4 * u.x4 + M 0 5 * u.x5 + M 0 6 * u.x6 + M 0 7 * u.x7,
   M 1 0 * u.x0 + M 1 1 * u.x1 + M 1 2 * u.x2 + M 1 3 * u.x3 + M 1 4 * u.x4 + M 1 5 * u.x5 + M 1 6 * u.x6 + M 1 7 * u.x7,
   M 2 0 * u.x0 + M 2 1 * u.x1 + M 2 2 * u.x2 + M 2 3 * u.x3 + M 2 4 * u.x4 + M 2 5 * u.x5 + M 2 6 * u.x6 + M 2 7 * u.x7,
   M 3 0 * u.x0 + M 3 1 * u.x1 + M 3 2 * u.x2 + M 3 3 * u.x3 + M 3 4 * u.x4 + M 3 5 * u.x5 + M 3 6 * u.x6 + M 3 7 * u.x7,
   M 4 0 * u.x0 + M 4 1 * u.x1 + M 4 2 * u.x2 + M 4 3 * u.x3 + M 4 4 * u.x4 + M 4 5 * u.x5 + M 4 6 * u.x6 + M 4 7 * u.x7,
   M 5 0 * u.x0 + M 5 1 * u.x1 + M 5 2 * u.x2 + M 5 3 * u.x3 + M 5 4 * u.x4 + M 5 5 * u.x5 + M 5 6 * u.x6 + M 5 7 * u.x7,
   M 6 0 * u.x0 + M 6 1 * u.x1 + M 6 2 * u.x2 + M 6 3 * u.x3 + M 6 4 * u.x4 + M 6 5 * u.x5 + M 6 6 * u.x6 + M 6 7 * u.x7,
   M 7 0 * u.x0 + M 7 1 * u.x1 + M 7 2 * u.x2 + M 7 3 * u.x3 + M 7 4 * u.x4 + M 7 5 * u.x5 + M 7 6 * u.x6 + M 7 7 * u.x7⟩

private lemma matMulV8_eq (M : Mat8) (r : Vec8) : matMulV8 M (toV8 r) = toV8 (M *ᵥ r) := by
  simp [matMulV8, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

private def oldGenTagV8 (u : V8) : Option (Fin 4) :=
  if u.x5 = 1 ∧ u.x6 = 0 ∧ u.x7 = 0 then some 0
  else if u.x5 = 1 ∧ u.x6 = 1 ∧ u.x7 = 0 then some 1
  else if u.x5 = 1 ∧ u.x6 = 1 ∧ u.x7 = 1 then some 2
  else if u.x5 = -3 ∧ u.x6 = -2 ∧ u.x7 = -1 then some 3
  else none

private def gNRow5 : V8 := ⟨-2, -1, 1, -1, 1, 1, 1, 0⟩
private def gNRow6 : V8 := ⟨-1, -1, 1, -1, 1, 1, 0, 0⟩
private def gNRow7 : V8 := ⟨-1,  0, 1, -1, 1, 0, 0, 0⟩

private def genOfV8 (u : V8) : Option (Fin 4) :=
  let c5 := dotV8 u gNRow5
  let c6 := dotV8 u gNRow6
  let c7 := dotV8 u gNRow7
  if c5 = 1 ∧ c6 = 0 ∧ c7 = 0 then some 0
  else if c5 = 1 ∧ c6 = 1 ∧ c7 = 0 then some 1
  else if c5 = 1 ∧ c6 = 1 ∧ c7 = 1 then some 2
  else if c5 = -3 ∧ c6 = -2 ∧ c7 = -1 then some 3
  else none

private lemma genOfV8_eq (r : Vec8) : genOfV8 (toV8 r) = genOf r := by
  have hc : ∀ i : Fin 8, (gNTabH6 *ᵥ r) i = (gNMat *ᵥ r) i := fun i => by rw [gNMat_eq_tab_h6]
  have hr5 : dotV8 (toV8 r) gNRow5 = (gNMat *ᵥ r) 5 := by
    rw [← hc 5]; simp [gNTabH6, dotV8, gNRow5, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  have hr6 : dotV8 (toV8 r) gNRow6 = (gNMat *ᵥ r) 6 := by
    rw [← hc 6]; simp [gNTabH6, dotV8, gNRow6, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  have hr7 : dotV8 (toV8 r) gNRow7 = (gNMat *ᵥ r) 7 := by
    rw [← hc 7]; simp [gNTabH6, dotV8, gNRow7, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  unfold genOfV8 genOf oldGenTag
  dsimp only
  rw [hr5, hr6, hr7]

private def isNeutHiggsV8 (u : V8) : Bool :=
  (tickKindV8 u == .L || tickKindV8 u == .Lbar) && (charge30V8 u == 0)

private lemma isNeutHiggsV8_eq (r : Vec8) : isNeutHiggsV8 (toV8 r) = decide (isNeutralHiggs r) := by
  rw [Bool.eq_iff_iff]
  simp only [isNeutHiggsV8, isNeutralHiggs, Physics.Masses.TheHiggsTypeRoots.isHiggsType,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, tickKindV8_eq, charge30V8, y5DirectH6_eq,
    bDualV8_eq]
  by_cases h1 : tickKind r = .L ∨ tickKind r = .Lbar <;>
    by_cases h2 : 3 * (y5 r 3 - y5 r 4) - 5 * daySum r = 0 <;>
    simp [h1, h2]

private def cB5Row4 : V8 := ⟨2, 3, -3, -1, 1, 1, 1, -4⟩

private def isGenNeutralHiggsV8 (u : V8) : Bool :=
  isNeutHiggsV8 u && ((dotV8 u cB5Row4).natAbs != 3)

private lemma isGenNeutralHiggsV8_eq (r : Vec8) :
    isGenNeutralHiggsV8 (toV8 r) = decide (isGenNeutralHiggs r) := by
  have hc4 : E8 *ᵥ cB5Tick 4 = ofV8 cB5Row4 := by ext j; fin_cases j <;> decide
  have hyp4 : yp5 r 4 = dotV8 (toV8 r) cB5Row4 := by
    unfold yp5 pair; rw [hc4]
    simp only [dotV8, toV8, ofV8, dotProduct, Fin.sum_univ_eight]
  have hmem4 : (4 : Fin 5) ∈ placesOf r ↔ (dotV8 (toV8 r) cB5Row4).natAbs = 3 := by
    simp [placesOf, hyp4]
  rw [Bool.eq_iff_iff]
  simp only [isGenNeutralHiggsV8, Bool.and_eq_true, bne_iff_ne, isNeutHiggsV8_eq,
    decide_eq_true_eq, isGenNeutralHiggs, hmem4]

private def rlV8_h6 : List V8 := rl.map toV8
private def neutHiggsV8 : List V8 := rlV8_h6.filter isNeutHiggsV8

private def negAddV8 (u v : V8) : V8 :=
  ⟨-(u.x0 + v.x0), -(u.x1 + v.x1), -(u.x2 + v.x2), -(u.x3 + v.x3),
   -(u.x4 + v.x4), -(u.x5 + v.x5), -(u.x6 + v.x6), -(u.x7 + v.x7)⟩

/-- Turn of three `P = s_7 * s_8` (0-indexed nodes `6, 7`), turn of four `C_4 = s_0 * s_8 * s_7`, and `s_8 * s_7`. -/
def turn3Mat : Mat8 :=
  !![1, 0, 0, 0, 0, 0, 0,  0;
     0, 1, 0, 0, 0, 0, 0,  0;
     0, 0, 1, 0, 0, 0, 0,  0;
     0, 0, 0, 1, 0, 0, 0,  0;
     0, 0, 0, 0, 1, 0, 0,  0;
     0, 0, 0, 0, 0, 1, 0,  0;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 1, -1]

def turn4Mat : Mat8 :=
  !![1, 0, 0, 0, 0, -2, 2, 0;
     0, 1, 0, 0, 0, -3, 3, 0;
     0, 0, 1, 0, 0, -4, 4, 0;
     0, 0, 0, 1, 0, -6, 6, 0;
     0, 0, 0, 0, 1, -5, 5, 0;
     0, 0, 0, 0, 0, -3, 4, 0;
     0, 0, 0, 0, 0, -2, 2, 1;
     0, 0, 0, 0, 0, -1, 1, 0]

def s87Mat : Mat8 :=
  !![1, 0, 0, 0, 0, 0,  0,  0;
     0, 1, 0, 0, 0, 0,  0,  0;
     0, 0, 1, 0, 0, 0,  0,  0;
     0, 0, 0, 1, 0, 0,  0,  0;
     0, 0, 0, 0, 1, 0,  0,  0;
     0, 0, 0, 0, 0, 1,  0,  0;
     0, 0, 0, 0, 0, 1, -1,  1;
     0, 0, 0, 0, 0, 1, -1,  0]

def turn4Tick : Mat8 :=
  !![1, 1,  0, 0,  0, -1,  0, 0;
     2, 1, -1, 1, -1,  0, -1, 0;
     2, 1,  0, 1, -1, -1, -1, 0;
     3, 1, -1, 2, -1, -1, -2, 0;
     3, 1, -1, 1,  0, -1, -2, 0;
     2, 1,  0, 0,  0,  0, -2, 0;
     2, 0,  0, 0,  0,  0, -1, 0;
     1, 0,  0, 0,  0,  0, -1, 1]

/-- `16 * z` where `z = t_3 - (3/8)*(t_3 + Y)` and `6 * q` (`q = t_3 + Y`). -/
def z16Vec : Vec8 := ![8, 16, 18, 30, 20, 16, 8, 6]
def q6Vec  : Vec8 := ![0, 0, -2, -6, -4, 0, 0, 2]

private def z16DualV8 : V8 := ⟨-2, 2, -2, 6, -6, 4, -6, 4⟩

private lemma pair_z16_eq (r : Vec8) : pair r z16Vec = dotV8 (toV8 r) z16DualV8 := by
  have hz : E8 *ᵥ z16Vec = ofV8 z16DualV8 := by ext j; fin_cases j <;> decide
  unfold pair; rw [hz]
  simp only [dotV8, toV8, ofV8, dotProduct, Fin.sum_univ_eight]

private lemma C_turn3_turn4_orders :
    turn3Mat ^ 3 = 1 ∧ turn4Mat ^ 4 = 1 ∧ turn4Tick ^ 4 = 1 ∧
    gNMat * turn4Tick = turn4Mat * gNMat := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [gNMat_eq_tab_h6]
  decide +kernel

private def checkH4H6V8 : Bool :=
  neutHiggsV8.all (fun u =>
    let d := dotV8 u bDualV8
    let mn := day1Min u
    let mx := day1Max u
    ((d == 3 && -4 ≤ mn && mx ≤ 1) || (d == -3 && -1 ≤ mn && mx ≤ 4))) &&
  ((List.finRange 4).all fun g1 =>
    (List.finRange 4).all fun g2 =>
      let checkK := fun (kL kR : TickKind) (qL qR : ℤ) (expDay : ℤ) (expSum : ℤ) =>
        let ls := rlV8_h6.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL && genOfV8 u == some g1)
        let rs := rlV8_h6.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR && genOfV8 v == some g2)
        ls.all fun u => rs.all fun v =>
          let h := negAddV8 u v
          if h ∈ neutHiggsV8 then (dotV8 h bDualV8 == expDay) && ((levelDayV8 h).sum == expSum) else true
      checkK .L .eC (-30) 30 3 (-(30 + 6 * ((g1.1 : ℤ) + (g2.1 : ℤ)))) &&
      checkK .Q .dC (-10) 10 3 (-(30 + 6 * ((g1.1 : ℤ) + (g2.1 : ℤ)))) &&
      checkK .Q .uC 20 (-20) (-3) (66 - 6 * ((g1.1 : ℤ) + (g2.1 : ℤ))) &&
      checkK .L .nuCSinglet 0 0 (-3) (66 - 6 * ((g1.1 : ℤ) + (g2.1 : ℤ)))) &&
  neutHiggsV8.all (fun u =>
    let o0 := u
    let o1 := matMulV8 turn4Tick o0
    let o2 := matMulV8 turn4Tick o1
    let o3 := matMulV8 turn4Tick o2
    let tot := (levelDayV8 o0).sum + (levelDayV8 o1).sum + (levelDayV8 o2).sum + (levelDayV8 o3).sum
    let d := dotV8 u bDualV8
    let expGen : ℤ := if d == 3 then -192 else 192
    let exp5 : ℤ := if d == 3 then -252 else 252
    if isGenNeutralHiggsV8 u then tot == expGen else tot == exp5)

private def checkH5V8 : Bool :=
  (pair z16Vec z16Vec == 80) && (pair z16Vec q6Vec == 0) &&
  ((List.finRange 4).all fun g =>
    let nus := rlV8_h6.filter (fun u => tickKindV8 u == .L && charge30V8 u == 0 && genOfV8 u == some g)
    let es  := rlV8_h6.filter (fun u => tickKindV8 u == .L && charge30V8 u == -30 && genOfV8 u == some g)
    (nus.length == 1) && (es.length == 1) &&
    nus.all (fun u => dotV8 u z16DualV8 == 8) &&
    es.all  (fun u => dotV8 u z16DualV8 == -2)) &&
  (neutHiggsV8.filter (fun u => dotV8 u z16DualV8 == 8)).length == 10 &&
  (neutHiggsV8.filter (fun u => dotV8 u z16DualV8 == -8)).length == 10 &&
  ((rlV8_h6.filter (fun u => oldGenTagV8 u == some 3 ||
      (u.x5 == 3 && u.x6 == 2 && u.x7 == 1))).length == 32) &&
  (rlV8_h6.filter (fun u => oldGenTagV8 u == some 3 ||
      (u.x5 == 3 && u.x6 == 2 && u.x7 == 1))).all (fun u => matMulV8 turn3Mat u == u) &&
  ((List.finRange 4).all fun g =>
    let gs := rlV8_h6.filter (fun u => oldGenTagV8 u == some g)
    let dst := (if g = 0 then 3 else if g = 1 then 0 else if g = 2 then 1 else 2 : Fin 4)
    let stp := (if g = 0 then (1 : ℤ) else if g = 3 then -1 else 0)
    (gs.length == 16) &&
    gs.all (fun u =>
      (oldGenTagV8 (matMulV8 turn4Mat u) == some dst) &&
      (dotV8 (matMulV8 s87Mat u) thetaRowV8 == stp)))

private lemma checks_ok : checkH4H6V8 = true ∧ checkH5V8 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

private lemma charge30V8_eq (r : Vec8) : charge30V8 (toV8 r) = charge30 r := by
  simp [charge30V8, charge30, y5DirectH6_eq, bDualV8_eq]

private lemma toV8_inj : Function.Injective toV8 := by
  have hof : ∀ v : Vec8, ofV8 (toV8 v) = v := fun v => by ext i; fin_cases i <;> rfl
  intro a b h; rw [← hof a, ← hof b, h]

private lemma neutHiggsV8_mem_iff (r : Vec8) :
    toV8 r ∈ neutHiggsV8 ↔ (r ∈ rl ∧ isNeutralHiggs r) := by
  simp only [neutHiggsV8, rlV8_h6, List.mem_filter, List.mem_map, isNeutHiggsV8_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r', hr', heq⟩, hn⟩
    have hrr := toV8_inj heq
    subst hrr; exact ⟨hr', hn⟩
  · rintro ⟨hr, hn⟩; exact ⟨⟨r, hr, rfl⟩, hn⟩

private lemma negAddV8_eq (a b : Vec8) : negAddV8 (toV8 a) (toV8 b) = toV8 (-(a + b)) := rfl

private lemma pair_theta_s87 (r : Vec8) :
    dotV8 (matMulV8 s87Mat (toV8 r)) thetaRowV8 = pair (s87Mat *ᵥ r) θ := by
  rw [matMulV8_eq, thetaRowV8, ← thetaV8_eq, pairV8_h6_eq]

/-- **Main theorem (`H6`, formalizing `H4` and `H5`):**
    1. All neutral Higgs-type roots in `rl` satisfy `(daySum h = 3 ∨ daySum h = -3)`, climb linearly
       `levelAt h (30 * n) = -(n : ℤ) * daySum h`, and never revisit `levelAt = 0` after day 1.
    2. On every `H2` join `-(a + b)`:
       - tick-by-tick additivity: `levelAt (-(a + b)) t = -(levelAt a t + levelAt b t)` for all `t`;
       - exact `1`-day level sums `-(30 + 6*(gL + gR))` (`e, d`) and `66 - 6*(gL + gR)` (`u, nu`),
         with exact `n`-day identity `two_mul_sumLevelN_eq`.
    3. Summing `sumLevelDay` over the `4`-frame `turn4Tick`-orbit of any neutral Higgs-type root
       is `-192` (`daySum = 3`) / `+192` (`daySum = -3`) on the `12` generation-neutral roots,
       and `-252` / `+252` on the `8` fifth-place roots.
    4. `Z`-direction `z16Vec` (`|z|^2 = 5/16`, `⟨z, q⟩ = 0`): all 4 generation neutrinos pair at `8` (`1/2`),
       all 4 electrons at `-2` (`-1/8`), and neutral weak doublets split `10` at `+8` and `10` at `-8`.
    5. `turn3Mat ^ 3 = 1` fixes all `32` generation `±4` roots root-by-root; `turn4Mat ^ 4 = 1` cycles
       positive generations `0 → 3 → 2 → 1 → 0` with stack steps `+1` into gen `4`, `-1` out, `0, 0`. -/
theorem what_h4_proves :
    (∀ h ∈ rl, isNeutralHiggs h →
      (daySum h = 3 ∨ daySum h = -3) ∧
      (∀ n : ℕ, levelAt h (30 * n) = -(n : ℤ) * daySum h) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ rem : Fin 30, levelAt h (30 * d + (rem.1 + 1)) ≠ 0)) ∧
    (∀ a b : Vec8, ∀ t : ℕ, levelAt (-(a + b)) t = -(levelAt a t + levelAt b t)) ∧
    (∀ r : Vec8, ∀ n : ℕ,
      2 * sumLevelN r n = -(30 * (n : ℤ) * ((n : ℤ) - 1)) * daySum r + 2 * (n : ℤ) * sumLevelDay r) ∧
    (∀ gL gR : Fin 4,
      (∀ t ∈ genJoins .L .eC (-30) 30 gL gR,
        daySum t.2.2 = 3 ∧ sumLevelDay t.2.2 = -(30 + 6 * ((gL.1 : ℤ) + (gR.1 : ℤ)))) ∧
      (∀ t ∈ genJoins .Q .dC (-10) 10 gL gR,
        daySum t.2.2 = 3 ∧ sumLevelDay t.2.2 = -(30 + 6 * ((gL.1 : ℤ) + (gR.1 : ℤ)))) ∧
      (∀ t ∈ genJoins .Q .uC 20 (-20) gL gR,
        daySum t.2.2 = -3 ∧ sumLevelDay t.2.2 = 66 - 6 * ((gL.1 : ℤ) + (gR.1 : ℤ))) ∧
      (∀ t ∈ genJoins .L .nuCSinglet 0 0 gL gR,
        daySum t.2.2 = -3 ∧ sumLevelDay t.2.2 = 66 - 6 * ((gL.1 : ℤ) + (gR.1 : ℤ)))) ∧
    (∀ h ∈ rl, isNeutralHiggs h →
      let s := sumLevelDay h + sumLevelDay (turn4Tick *ᵥ h) +
               sumLevelDay ((turn4Tick ^ 2) *ᵥ h) + sumLevelDay ((turn4Tick ^ 3) *ᵥ h)
      (isGenNeutralHiggs h → (daySum h = 3 → s = -192) ∧ (daySum h = -3 → s = 192)) ∧
      (¬ isGenNeutralHiggs h → (daySum h = 3 → s = -252) ∧ (daySum h = -3 → s = 252))) ∧
    (pair z16Vec z16Vec = 80 ∧ pair z16Vec q6Vec = 0 ∧
     (rl.filter (fun r => decide (isNeutralHiggs r ∧ pair r z16Vec = 8))).length = 10 ∧
     (rl.filter (fun r => decide (isNeutralHiggs r ∧ pair r z16Vec = -8))).length = 10 ∧
     (∀ g : Fin 4,
       (∀ r ∈ rl, tickKind r = .L → charge30 r = 0 → genOf r = some g → pair r z16Vec = 8) ∧
       (∀ r ∈ rl, tickKind r = .L → charge30 r = -30 → genOf r = some g → pair r z16Vec = -2))) ∧
    (turn3Mat ^ 3 = 1 ∧ turn4Mat ^ 4 = 1 ∧
     (rl.filter (fun r => decide (oldGenTag r = some 3 ∨ (r 5 = 3 ∧ r 6 = 2 ∧ r 7 = 1)))).length = 32 ∧
     (∀ r ∈ rl, oldGenTag r = some 3 ∨ (r 5 = 3 ∧ r 6 = 2 ∧ r 7 = 1) → turn3Mat *ᵥ r = r) ∧
     (∀ g : Fin 4, ∀ r ∈ rl, oldGenTag r = some g →
       oldGenTag (turn4Mat *ᵥ r) = some (if g = 0 then 3 else if g = 1 then 0 else if g = 2 then 1 else 2) ∧
       pair (s87Mat *ᵥ r) θ = (if g = 0 then 1 else if g = 3 then -1 else 0))) := by
  have hc4 := checks_ok.1
  have hc5 := checks_ok.2
  simp only [checkH4H6V8, Bool.and_eq_true, beq_iff_eq] at hc4
  simp only [checkH5V8, Bool.and_eq_true, beq_iff_eq] at hc5
  obtain ⟨⟨⟨⟨⟨⟨⟨hz1, hz2⟩, hgen5⟩, hpos10⟩, hneg10⟩, hlen32⟩, ht3⟩, ht4⟩ := hc5
  refine ⟨?_, levelAt_neg_add, two_mul_sumLevelN_eq, ?_, ?_, ?_, ?_⟩
  · intro h hh hN
    have hm : toV8 h ∈ neutHiggsV8 := (neutHiggsV8_mem_iff h).mpr ⟨hh, hN⟩
    have hp := List.all_eq_true.mp hc4.1.1 (toV8 h) hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bDualV8_eq] at hp
    refine ⟨?_, levelAt_mul_30 h, fun d hd rem => ?_⟩
    · rcases hp with ⟨⟨hd3, _⟩, _⟩ | ⟨⟨hd3, _⟩, _⟩ <;> [exact Or.inl hd3; exact Or.inr hd3]
    · have hb := level_in_day1_bounds h rem
      have h3d : (3 : ℤ) ≤ 3 * (d : ℤ) := by omega
      rw [levelAt_shift_30]
      rcases hp with ⟨⟨hd3, hmn⟩, hmx⟩ | ⟨⟨hd3, hmn⟩, hmx⟩
      · rw [hd3]; omega
      · rw [hd3]; omega
  · intro gL gR
    have hg := List.all_eq_true.mp (List.all_eq_true.mp hc4.1.2 gL (List.mem_finRange gL)) gR (List.mem_finRange gR)
    simp only [Bool.and_eq_true] at hg
    have extract : ∀ (kL kR : TickKind) (qL qR expDay expSum : ℤ),
        ((rlV8_h6.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL && genOfV8 u == some gL)).all fun u =>
          (rlV8_h6.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR && genOfV8 v == some gR)).all fun v =>
            (if negAddV8 u v ∈ neutHiggsV8 then
               (dotV8 (negAddV8 u v) bDualV8 == expDay) && ((levelDayV8 (negAddV8 u v)).sum == expSum)
             else true)) = true →
        ∀ t ∈ genJoins kL kR qL qR gL gR, daySum t.2.2 = expDay ∧ sumLevelDay t.2.2 = expSum := by
      intro kL kR qL qR expDay expSum hchk ⟨a, b, h⟩ ht
      unfold genJoins at ht
      rw [List.mem_flatMap] at ht
      obtain ⟨a', ha', ht'⟩ := ht
      rw [List.mem_filterMap] at ht'
      obtain ⟨b', hb', hopt⟩ := ht'
      simp only [List.mem_filter, decide_eq_true_eq] at ha' hb'
      dsimp only at hopt
      by_cases hneut : -(a' + b') ∈ rl ∧ isNeutralHiggs (-(a' + b'))
      · simp only [decide_eq_true hneut, ↓reduceIte] at hopt
        obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hopt
        have hau : toV8 a ∈ rlV8_h6.filter (fun u => tickKindV8 u == kL && charge30V8 u == qL && genOfV8 u == some gL) :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha'.1, rfl⟩, by
            simp only [Bool.and_eq_true, beq_iff_eq, tickKindV8_eq, charge30V8_eq, genOfV8_eq]
            exact ⟨⟨ha'.2.1, ha'.2.2.1⟩, ha'.2.2.2⟩⟩
        have hbv : toV8 b ∈ rlV8_h6.filter (fun v => tickKindV8 v == kR && charge30V8 v == qR && genOfV8 v == some gR) :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b, hb'.1, rfl⟩, by
            simp only [Bool.and_eq_true, beq_iff_eq, tickKindV8_eq, charge30V8_eq, genOfV8_eq]
            exact ⟨⟨hb'.2.1, hb'.2.2.1⟩, hb'.2.2.2⟩⟩
        have hp := List.all_eq_true.mp (List.all_eq_true.mp hchk (toV8 a) hau) (toV8 b) hbv
        have hm : negAddV8 (toV8 a) (toV8 b) ∈ neutHiggsV8 := by
          rw [negAddV8_eq]; exact (neutHiggsV8_mem_iff _).mpr hneut
        rw [if_pos hm, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, negAddV8_eq, bDualV8_eq, ← sumLevelDay_eq_v8] at hp
        exact hp
      · simp only [decide_eq_false hneut, Bool.false_eq_true, ↓reduceIte] at hopt
        simp at hopt
    exact ⟨extract .L .eC (-30) 30 3 _ hg.1.1.1, extract .Q .dC (-10) 10 3 _ hg.1.1.2,
      extract .Q .uC 20 (-20) (-3) _ hg.1.2, extract .L .nuCSinglet 0 0 (-3) _ hg.2⟩
  · intro h hh hN
    have hm : toV8 h ∈ neutHiggsV8 := (neutHiggsV8_mem_iff h).mpr ⟨hh, hN⟩
    have ho := List.all_eq_true.mp hc4.2 (toV8 h) hm
    have hpow2 : (turn4Tick ^ 2) *ᵥ h = turn4Tick *ᵥ (turn4Tick *ᵥ h) := by
      rw [pow_two, Matrix.mulVec_mulVec]
    have hpow3 : (turn4Tick ^ 3) *ᵥ h = turn4Tick *ᵥ (turn4Tick *ᵥ (turn4Tick *ᵥ h)) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hpow2]
    dsimp only at ho ⊢
    rw [hpow2, hpow3]
    simp only [matMulV8_eq, ← sumLevelDay_eq_v8, bDualV8_eq, isGenNeutralHiggsV8_eq] at ho
    have hd : daySum h = 3 ∨ daySum h = -3 := by
      have hp1 := List.all_eq_true.mp hc4.1.1 (toV8 h) hm
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bDualV8_eq] at hp1
      rcases hp1 with ⟨⟨hd3, _⟩, _⟩ | ⟨⟨hd3, _⟩, _⟩ <;> [exact Or.inl hd3; exact Or.inr hd3]
    by_cases hg : isGenNeutralHiggs h
    · simp only [decide_eq_true hg, ↓reduceIte, beq_iff_eq] at ho
      refine ⟨fun _ => ?_, fun hng => absurd hg hng⟩
      constructor <;> intro hds
      · rw [hds] at ho; simpa using ho
      · rw [hds] at ho; simpa using ho
    · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at ho
      refine ⟨fun hg' => absurd hg' hg, fun _ => ?_⟩
      constructor <;> intro hds
      · rw [hds] at ho; simpa using ho
      · rw [hds] at ho; simpa using ho
  · refine ⟨hz1, hz2, ?_, ?_, fun g => ⟨?_, ?_⟩⟩
    · have hf : (neutHiggsV8.filter (fun u => dotV8 u z16DualV8 == 8)).length =
          (rl.filter (fun r => decide (isNeutralHiggs r ∧ pair r z16Vec = 8))).length := by
        unfold neutHiggsV8 rlV8_h6
        rw [List.filter_filter, List.filter_map, List.length_map]
        refine congrArg List.length (List.filter_congr fun r _ => ?_)
        rw [Bool.eq_iff_iff, Function.comp_apply, Bool.and_eq_true, beq_iff_eq,
          isNeutHiggsV8_eq, pair_z16_eq, decide_eq_true_eq, decide_eq_true_eq, and_comm]
      rw [← hf, hpos10]
    · have hf : (neutHiggsV8.filter (fun u => dotV8 u z16DualV8 == -8)).length =
          (rl.filter (fun r => decide (isNeutralHiggs r ∧ pair r z16Vec = -8))).length := by
        unfold neutHiggsV8 rlV8_h6
        rw [List.filter_filter, List.filter_map, List.length_map]
        refine congrArg List.length (List.filter_congr fun r _ => ?_)
        rw [Bool.eq_iff_iff, Function.comp_apply, Bool.and_eq_true, beq_iff_eq,
          isNeutHiggsV8_eq, pair_z16_eq, decide_eq_true_eq, decide_eq_true_eq, and_comm]
      rw [← hf, hneg10]
    · intro r hr hL hq hg
      have row := List.all_eq_true.mp hgen5 g (List.mem_finRange g)
      simp only [Bool.and_eq_true, beq_iff_eq] at row
      have hrm : toV8 r ∈ rlV8_h6.filter (fun u => tickKindV8 u == .L && charge30V8 u == 0 && genOfV8 u == some g) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by
          simp [tickKindV8_eq, charge30V8_eq, genOfV8_eq, hL, hq, hg]⟩
      have hp := List.all_eq_true.mp row.1.2 (toV8 r) hrm
      rw [beq_iff_eq, ← pair_z16_eq] at hp; exact hp
    · intro r hr hL hq hg
      have row := List.all_eq_true.mp hgen5 g (List.mem_finRange g)
      simp only [Bool.and_eq_true, beq_iff_eq] at row
      have hrm : toV8 r ∈ rlV8_h6.filter (fun u => tickKindV8 u == .L && charge30V8 u == -30 && genOfV8 u == some g) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by
          simp [tickKindV8_eq, charge30V8_eq, genOfV8_eq, hL, hq, hg]⟩
      have hp := List.all_eq_true.mp row.2 (toV8 r) hrm
      rw [beq_iff_eq, ← pair_z16_eq] at hp; exact hp
  · refine ⟨C_turn3_turn4_orders.1, C_turn3_turn4_orders.2.1, ?_, ?_, fun g r hr hg => ?_⟩
    · rw [← hlen32]
      unfold rlV8_h6
      rw [List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun r _ => ?_)
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, and_assoc]
      exact Iff.rfl
    · intro r hr h4
      have hm : toV8 r ∈ rlV8_h6.filter (fun u => oldGenTagV8 u == some 3 ||
          (u.x5 == 3 && u.x6 == 2 && u.x7 == 1)) := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        rcases h4 with h4a | h4b
        · left; change oldGenTag r = some 3 at h4a; exact h4a
        · right; exact ⟨⟨h4b.1, h4b.2.1⟩, h4b.2.2⟩
      have hp := beq_iff_eq.mp (List.all_eq_true.mp ht3 (toV8 r) hm)
      rw [matMulV8_eq] at hp
      exact toV8_inj hp
    · have row := List.all_eq_true.mp ht4 g (List.mem_finRange g)
      simp only [Bool.and_eq_true, beq_iff_eq] at row
      have hm : toV8 r ∈ rlV8_h6.filter (fun u => oldGenTagV8 u == some g) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, beq_iff_eq.mpr hg⟩
      have hp := List.all_eq_true.mp row.2 (toV8 r) hm
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, pair_theta_s87, matMulV8_eq] at hp
      have htag : oldGenTagV8 (toV8 (turn4Mat *ᵥ r)) = oldGenTag (turn4Mat *ᵥ r) := rfl
      rw [htag] at hp
      exact hp

end Physics.Particles.WhatH4Proves
