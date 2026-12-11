import Mathlib
import Physics.Matter.TheFrameUnderTheCharges
import Physics.Tick.TheLadderOfFour
import Physics.Particles.LabelsCarried
import Physics.Matter.ABodyGivesOffAFrame

/-!
# Three quarks by content (`ThreeQuarksByContent`)

**Records:** CRY-1843
**Shows:**
- `quarks48_and_colour_split`: the quark roots (`u, d, -u^c, -d^c`, defined in `rl` by `isOddN6 r` and `oldColourClass (oldColour r) = 3`) number `48`, partitioned into three colour lists `qR, qG, qB` of `16` roots each (`p1, p3 = (1, 0), (-1, 1), (0, -1)`).
- `three_quarks_colourless_iff`: a triple `(a, b, c)` from `quarks48` is colourless (`pair (a + b + c) (node 0) = 0 ∧ pair (a + b + c) (node 2) = 0`) iff its three colour weights are a permutation of `{(1, 0), (-1, 1), (0, -1)}`.
- `colourless_triples_4096_counts`: over all `16 × 16 × 16 = 4,096` ordered colour-singlet triples `(a, b, c) ∈ qR × qG × qB` (one of each colour), `3,428` have `massSq (sumFrame3 a b c) > 0` (time-like), `668` have `< 0` (space-like), and `0` have `= 0`.
- `one_generation_by_content`: within any one of the `4` generations (`spatial (frame4 r) = posDir g`) of left-handed quarks (`sixOldY r = 1`, `twoOldT3 r = ±1`),
- `u u u` (`T3 = +1/2, +1/2, +1/2`): `massSq = 630` (time-like),
**Does not show:**
- Why frames of several roots add link by link (`B 26`);
- Quark-antiquark pairs (`456, 216, 48`) or tick's-frame labels.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.ThreeQuarksByContent

open Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Tick.TheSquareOfTheCopies (f08 f18 f28 f38)
open Physics.Tick.TheLadderOfFour (isOddN6)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Particles.LabelsCarried (sixOldY twoOldT3 oldColour oldColourClass)
open Physics.Matter.ABodyGivesOffAFrame (massSq)
open Physics.Matter.TheFrameUnderTheCharges (shifted frame4_eq p1Of p3Of p1Of_eq p3Of_eq tOf)

set_option maxHeartbeats 8000000

/-- Definition (`B 26`): frames of three roots add link by link under the same turn of four. -/
def sumFrame3 (a b c : Vec8) : Fin 4 → ℤ := fun i => frame4 a i + frame4 b i + frame4 c i

abbrev Fr4 := ℤ × ℤ × ℤ × ℤ
def vecToFr4 (v : Vec8) : Fr4 := (f08 v, f18 v, f28 v, f38 v)

def sumFr4 (a b c : Fr4) : Fr4 :=
  (a.1 + b.1 + c.1, a.2.1 + b.2.1 + c.2.1, a.2.2.1 + b.2.2.1 + c.2.2.1, a.2.2.2 + b.2.2.2 + c.2.2.2)

def fr4MassSq (f : Fr4) : ℤ :=
  let t := f.1 + f.2.1 + f.2.2.1 + f.2.2.2
  t * t - (f.1 * f.1 + f.2.1 * f.2.1 + f.2.2.1 * f.2.2.1 + f.2.2.2 * f.2.2.2)

lemma sumFr4_massSq_eq (a b c : Vec8) :
    fr4MassSq (sumFr4 (vecToFr4 a) (vecToFr4 b) (vecToFr4 c)) = massSq (sumFrame3 a b c) := by
  simp only [sumFrame3, frame4_eq, shifted, vecToFr4, sumFr4, fr4MassSq,
    massSq, Physics.Matter.ABodyGivesOffAFrame.pair, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def isQuark48 (r : Vec8) : Bool :=
  isOddN6 r && decide (oldColourClass (p1Of r, p3Of r) = 3)

private lemma oldColour_eq_p13 (r : Vec8) : oldColour r = (p1Of r, p3Of r) := by
  have hE0 : ∀ j : Fin 8, E8 0 j = ![(2 : ℤ), 0, -1, 0, 0, 0, 0, 0] j := by intro j; fin_cases j <;> decide
  have hE2 : ∀ j : Fin 8, E8 2 j = ![(-1 : ℤ), 0, 2, -1, 0, 0, 0, 0] j := by intro j; fin_cases j <;> decide
  unfold oldColour p1Of p3Of
  ext <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE0, hE2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

lemma isQuark48_eq (r : Vec8) :
    isQuark48 r = (isOddN6 r && decide (oldColourClass (oldColour r) = 3)) := by
  unfold isQuark48
  rw [oldColour_eq_p13]

def quarks48 : List Vec8 := rl.filter isQuark48
def qR : List Vec8 := quarks48.filter fun r => decide (p1Of r = 1 ∧ p3Of r = 0)
def qG : List Vec8 := quarks48.filter fun r => decide (p1Of r = -1 ∧ p3Of r = 1)
def qB : List Vec8 := quarks48.filter fun r => decide (p1Of r = 0 ∧ p3Of r = -1)

private lemma quarks48_sizes :
    quarks48.length = 48 ∧ qR.length = 16 ∧ qG.length = 16 ∧ qB.length = 16 ∧
    (quarks48.all fun r => decide (r ∈ qR ∨ r ∈ qG ∨ r ∈ qB)) = true := by
  decide +kernel

theorem quarks48_and_colour_split :
    quarks48.length = 48 ∧ qR.length = 16 ∧ qG.length = 16 ∧ qB.length = 16 ∧
    ∀ r ∈ quarks48, r ∈ qR ∨ r ∈ qG ∨ r ∈ qB := by
  exact ⟨quarks48_sizes.1, quarks48_sizes.2.1, quarks48_sizes.2.2.1, quarks48_sizes.2.2.2.1,
    fun r hr => of_decide_eq_true (List.all_eq_true.1 quarks48_sizes.2.2.2.2 r hr)⟩

private lemma pair_add3_node (a b c k : Vec8) :
    pair (a + b + c) k = pair a k + pair b k + pair c k := by
  unfold pair; simp [add_dotProduct]

/-- **2. A triple in `quarks48` is colourless iff its three roots take all three colours `(1,0), (-1,1), (0,-1)`.** -/
theorem three_quarks_colourless_iff (a b c : Vec8)
    (ha : a ∈ quarks48) (hb : b ∈ quarks48) (hc : c ∈ quarks48) :
    (pair (a + b + c) (node 0) = 0 ∧ pair (a + b + c) (node 2) = 0) ↔
      ((a ∈ qR ∧ b ∈ qG ∧ c ∈ qB) ∨ (a ∈ qR ∧ b ∈ qB ∧ c ∈ qG) ∨
       (a ∈ qG ∧ b ∈ qR ∧ c ∈ qB) ∨ (a ∈ qG ∧ b ∈ qB ∧ c ∈ qR) ∨
       (a ∈ qB ∧ b ∈ qR ∧ c ∈ qG) ∨ (a ∈ qB ∧ b ∈ qG ∧ c ∈ qR)) := by
  rw [pair_add3_node, pair_add3_node, p1Of_eq, p1Of_eq, p1Of_eq, p3Of_eq, p3Of_eq, p3Of_eq]
  have hcol : ∀ r ∈ quarks48, (p1Of r = 1 ∧ p3Of r = 0 ∧ r ∈ qR) ∨
      (p1Of r = -1 ∧ p3Of r = 1 ∧ r ∈ qG) ∨ (p1Of r = 0 ∧ p3Of r = -1 ∧ r ∈ qB) := by
    intro r hr
    rcases quarks48_and_colour_split.2.2.2.2 r hr with h | h | h
    · left; have hp := of_decide_eq_true (List.mem_filter.1 h).2; exact ⟨hp.1, hp.2, h⟩
    · right; left; have hp := of_decide_eq_true (List.mem_filter.1 h).2; exact ⟨hp.1, hp.2, h⟩
    · right; right; have hp := of_decide_eq_true (List.mem_filter.1 h).2; exact ⟨hp.1, hp.2, h⟩
  have hdisj : ∀ r : Vec8, (r ∈ qR → p1Of r = 1 ∧ p3Of r = 0) ∧
      (r ∈ qG → p1Of r = -1 ∧ p3Of r = 1) ∧ (r ∈ qB → p1Of r = 0 ∧ p3Of r = -1) := fun r =>
    ⟨fun h => of_decide_eq_true (List.mem_filter.1 h).2,
     fun h => of_decide_eq_true (List.mem_filter.1 h).2,
     fun h => of_decide_eq_true (List.mem_filter.1 h).2⟩
  constructor <;> intro H
  · rcases hcol a ha with ⟨ha1, ha3, haM⟩ | ⟨ha1, ha3, haM⟩ | ⟨ha1, ha3, haM⟩ <;>
    rcases hcol b hb with ⟨hb1, hb3, hbM⟩ | ⟨hb1, hb3, hbM⟩ | ⟨hb1, hb3, hbM⟩ <;>
    rcases hcol c hc with ⟨hc1, hc3, hcM⟩ | ⟨hc1, hc3, hcM⟩ | ⟨hc1, hc3, hcM⟩ <;>
    first
      | exact Or.inl ⟨haM, hbM, hcM⟩
      | exact Or.inr (Or.inl ⟨haM, hbM, hcM⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨haM, hbM, hcM⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨haM, hbM, hcM⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨haM, hbM, hcM⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨haM, hbM, hcM⟩))))
      | (rw [ha1, hb1, hc1, ha3, hb3, hc3] at H; omega)
  · have x1 := hdisj a; have x2 := hdisj b; have x3 := hdisj c
    rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := x1.1 h1; have := x2.2.1 h2; have := x3.2.2 h3; constructor <;> omega
    · have := x1.1 h1; have := x2.2.2 h2; have := x3.2.1 h3; constructor <;> omega
    · have := x1.2.1 h1; have := x2.1 h2; have := x3.2.2 h3; constructor <;> omega
    · have := x1.2.1 h1; have := x2.2.2 h2; have := x3.1 h3; constructor <;> omega
    · have := x1.2.2 h1; have := x2.1 h2; have := x3.2.1 h3; constructor <;> omega
    · have := x1.2.2 h1; have := x2.2.1 h2; have := x3.1 h3; constructor <;> omega

def qRFr : List Fr4 := qR.map vecToFr4
def qGFr : List Fr4 := qG.map vecToFr4
def qBFr : List Fr4 := qB.map vecToFr4

def all4096 : List Fr4 :=
  qRFr.flatMap fun a => qGFr.flatMap fun b => qBFr.map fun c => sumFr4 a b c

private lemma counts_4096_fast :
    all4096.length = 4096 ∧
    (all4096.countP fun f => decide (0 < fr4MassSq f)) = 3428 ∧
    (all4096.countP fun f => decide (fr4MassSq f < 0)) = 668 ∧
    (all4096.countP fun f => decide (fr4MassSq f = 0)) = 0 := by
  decide +kernel

private lemma countP_triples_eq (p : ℤ → Bool) :
    ((qR.flatMap fun a => qG.flatMap fun b => qB.map fun c => (a, b, c)).countP
      fun t => p (massSq (sumFrame3 t.1 t.2.1 t.2.2))) =
      all4096.countP (fun f => p (fr4MassSq f)) := by
  have hmap_gen : ((qR.flatMap fun a => qG.flatMap fun b => qB.map fun c => (a, b, c)).map
      fun t => fr4MassSq (sumFr4 (vecToFr4 t.1) (vecToFr4 t.2.1) (vecToFr4 t.2.2))) =
      all4096.map fr4MassSq := by
    simp only [all4096, qRFr, qGFr, qBFr, List.map_flatMap, List.flatMap_map, List.map_map,
      Function.comp_def]
  have hL : ∀ {α} (L : List α) (g : α → ℤ),
      L.countP (fun x => p (g x)) = (L.map g).countP p := by
    intro α L g; induction L with | nil => rfl | cons x L ih => simp [List.countP_cons, ih]
  have hpred : (fun t : Vec8 × Vec8 × Vec8 => p (massSq (sumFrame3 t.1 t.2.1 t.2.2))) =
      fun t => p (fr4MassSq (sumFr4 (vecToFr4 t.1) (vecToFr4 t.2.1) (vecToFr4 t.2.2))) := by
    funext t; rw [sumFr4_massSq_eq]
  rw [hpred,
    hL _ (fun t : Vec8 × Vec8 × Vec8 => fr4MassSq (sumFr4 (vecToFr4 t.1) (vecToFr4 t.2.1) (vecToFr4 t.2.2))),
    hmap_gen, ← hL all4096 fr4MassSq]

/-- **3. Exact counts over the 4,096 colour-singlet triples `(a, b, c) ∈ qR × qG × qB`.** -/
theorem colourless_triples_4096_counts :
    let triples := qR.flatMap fun a => qG.flatMap fun b => qB.map fun c => (a, b, c)
    triples.length = 4096 ∧
    (triples.countP fun t => decide (0 < massSq (sumFrame3 t.1 t.2.1 t.2.2))) = 3428 ∧
    (triples.countP fun t => decide (massSq (sumFrame3 t.1 t.2.1 t.2.2) < 0)) = 668 ∧
    (triples.countP fun t => decide (massSq (sumFrame3 t.1 t.2.1 t.2.2) = 0)) = 0 := by
  have hlen : (qR.flatMap fun a => qG.flatMap fun b => qB.map fun c => (a, b, c)).length = 4096 := by
    have h1 : (qR.flatMap fun a => qG.flatMap fun b => qB.map fun c => (a, b, c)).length =
        all4096.length := by
      simp only [all4096, qRFr, qGFr, qBFr, List.length_flatMap, List.length_map, List.map_const']
    rw [h1, counts_4096_fast.1]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · rw [countP_triples_eq (fun m => decide (0 < m))]; exact counts_4096_fast.2.1
  · rw [countP_triples_eq (fun m => decide (m < 0))]; exact counts_4096_fast.2.2.1
  · rw [countP_triples_eq (fun m => decide (m = 0))]; exact counts_4096_fast.2.2.2

private def spat4 (v : Vec8) : Fr4 :=
  let t := tOf v
  (4 * f08 v - t, 4 * f18 v - t, 4 * f28 v - t, 4 * f38 v - t)

private def isLHQuark (r : Vec8) : Bool :=
  isQuark48 r && decide (sixOldY r = 1)

private def E8_1 (r : Vec8) : ℤ := 2 * r 1 - r 3

private lemma twoOldT3_eq (r : Vec8) : twoOldT3 r = E8_1 r := by
  have hE1 : ∀ j : Fin 8, E8 1 j = ![(0 : ℤ), 2, 0, -1, 0, 0, 0, 0] j := by
    intro j; fin_cases j <;> decide
  unfold twoOldT3 E8_1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma one_gen_content_fast :
    let lhqR := qR.filter fun r => decide (sixOldY r = 1)
    let lhqG := qG.filter fun r => decide (sixOldY r = 1)
    let lhqB := qB.filter fun r => decide (sixOldY r = 1)
    (lhqR.all fun a => lhqG.all fun b => lhqB.all fun c =>
      !(decide (spat4 a = spat4 b ∧ spat4 b = spat4 c)) ||
      let cnt := [E8_1 a, E8_1 b, E8_1 c].countP (fun t => decide (t = 1))
      let m := fr4MassSq (sumFr4 (vecToFr4 a) (vecToFr4 b) (vecToFr4 c))
      decide ((cnt = 3 → m = 630) ∧ (cnt = 2 → m = 198) ∧
              (cnt = 1 → m = -18) ∧ (cnt = 0 → m = -18))) = true := by
  decide +kernel

/-- **4. Within one generation, `u u u` has `m² = 630`, `u u d` has `198`, `u d d` and `d d d` have `-18`.** -/
theorem one_generation_by_content (a b c : Vec8)
    (ha : a ∈ qR) (hb : b ∈ qG) (hc : c ∈ qB)
    (hYa : sixOldY a = 1) (hYb : sixOldY b = 1) (hYc : sixOldY c = 1)
    (hsp1 : Physics.Matter.TheFrameUnderTheCharges.spatial (frame4 a) =
            Physics.Matter.TheFrameUnderTheCharges.spatial (frame4 b))
    (hsp2 : Physics.Matter.TheFrameUnderTheCharges.spatial (frame4 b) =
            Physics.Matter.TheFrameUnderTheCharges.spatial (frame4 c)) :
    let uCount := ([twoOldT3 a, twoOldT3 b, twoOldT3 c].countP fun t => decide (t = 1))
    (uCount = 3 → massSq (sumFrame3 a b c) = 630) ∧
    (uCount = 2 → massSq (sumFrame3 a b c) = 198) ∧
    (uCount = 1 → massSq (sumFrame3 a b c) = -18) ∧
    (uCount = 0 → massSq (sumFrame3 a b c) = -18) := by
  have ha' : a ∈ qR.filter (fun r => decide (sixOldY r = 1)) := List.mem_filter.2 ⟨ha, by simp [hYa]⟩
  have hb' : b ∈ qG.filter (fun r => decide (sixOldY r = 1)) := List.mem_filter.2 ⟨hb, by simp [hYb]⟩
  have hc' : c ∈ qB.filter (fun r => decide (sixOldY r = 1)) := List.mem_filter.2 ⟨hc, by simp [hYc]⟩
  have hk := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 one_gen_content_fast a ha') b hb') c hc'
  have hspEq : spat4 a = spat4 b ∧ spat4 b = spat4 c := by
    have hfn : ∀ u v : Vec8, Physics.Matter.TheFrameUnderTheCharges.spatial (frame4 u) =
        Physics.Matter.TheFrameUnderTheCharges.spatial (frame4 v) → spat4 u = spat4 v := by
      intro u v h
      unfold Physics.Matter.TheFrameUnderTheCharges.spatial at h
      have hs : ∀ w : Vec8, (fun i => 4 * frame4 w i - ABodyGivesOffAFrame.ownTime (frame4 w)) =
          fun i => 4 * shifted w 0 i - (tOf w + 4 * 0) := by
        intro w; rw [frame4_eq, Physics.Matter.TheFrameUnderTheCharges.ownTime_shifted]
      rw [hs u, hs v] at h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
      simp only [Physics.Matter.TheFrameUnderTheCharges.shifted, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      simp only [spat4]; ext <;> linarith
    exact ⟨hfn a b hsp1, hfn b c hsp2⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk
  have hres := hk.resolve_left (by simp [hspEq])
  rw [← sumFr4_massSq_eq, twoOldT3_eq, twoOldT3_eq, twoOldT3_eq]
  exact hres

/-- **5. Witnesses in `rl` (generation 1) for `u u u`, `u u d`, `u d d`, `d d d`.** -/
theorem witness_one_gen_triples :
    let uR : Vec8 := ![1, 1, 1, 1, 1, 1, 0, 0]
    let uG : Vec8 := ![0, 1, 1, 1, 1, 1, 0, 0]
    let uB : Vec8 := ![0, 1, 0, 1, 1, 1, 0, 0]
    let dR : Vec8 := ![1, 0, 1, 1, 1, 1, 0, 0]
    let dG : Vec8 := ![0, 0, 1, 1, 1, 1, 0, 0]
    let dB : Vec8 := ![0, 0, 0, 1, 1, 1, 0, 0]
    uR ∈ qR ∧ uG ∈ qG ∧ uB ∈ qB ∧ dR ∈ qR ∧ dG ∈ qG ∧ dB ∈ qB ∧
    massSq (sumFrame3 uR uG uB) = 630 ∧
    massSq (sumFrame3 uR uG dB) = 198 ∧
    massSq (sumFrame3 uR dG dB) = -18 ∧
    massSq (sumFrame3 dR dG dB) = -18 := by
  dsimp only
  have hm : (![1,1,1,1,1,1,0,0] : Vec8) ∈ qR ∧ (![0,1,1,1,1,1,0,0] : Vec8) ∈ qG ∧
      (![0,1,0,1,1,1,0,0] : Vec8) ∈ qB ∧ (![1,0,1,1,1,1,0,0] : Vec8) ∈ qR ∧
      (![0,0,1,1,1,1,0,0] : Vec8) ∈ qG ∧ (![0,0,0,1,1,1,0,0] : Vec8) ∈ qB := by
    decide +kernel
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  all_goals (rw [← sumFr4_massSq_eq]; decide +kernel)

end Physics.Matter.ThreeQuarksByContent

#print axioms Physics.Matter.ThreeQuarksByContent.quarks48_and_colour_split
#print axioms Physics.Matter.ThreeQuarksByContent.three_quarks_colourless_iff
#print axioms Physics.Matter.ThreeQuarksByContent.colourless_triples_4096_counts
#print axioms Physics.Matter.ThreeQuarksByContent.one_generation_by_content
#print axioms Physics.Matter.ThreeQuarksByContent.witness_one_gen_triples
