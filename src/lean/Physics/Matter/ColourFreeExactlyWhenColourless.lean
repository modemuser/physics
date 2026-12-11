import Mathlib
import Physics.Matter.TheFrameUnderTheCharges

/-!
# A family's frame is colour-free iff the family is colourless (`ColourFreeExactlyWhenColourless`)

**Records:** CRY-1842
**Shows:**
- `frame4_add` / `sumFrame_eq_frame4_sum`: `frame4` is linear (`frame4 (∑ S) = ∑ frame4`).
- `frame_unchanged_by_perp_iff`: for ANY integer vector `g` perpendicular to `node 6, node 7, theta` with `daySum g ≠ 0` and ANY finite family `S : List Vec8`, `S.map (fun a => frame4 (mir g a)) = ...` summed over `S` equals `∑ a ∈ S, frame4 a` if and only if `pair S.sum g = 0`.
- `colour_free_iff_colourless`: specializing to `node 0` and `node 2` (`daySum = -2 ≠ 0`), the summed frame of any finite family `S : List Vec8` is unchanged by the colour reflections `mir (node 0)` and `mir (node 2)` (and hence by `colourTurn`) iff `pair S.sum (node 0) = 0 ∧ pair S.sum (node 2) = 0`.
- `forty_daySum_classification`: of the `40` roots in `forty`, `38` have `daySum g ≠ 0` (so the general theorem applies to all `38`), while `2` have `daySum g = 0` (`mir g` changes NO frame!).
- `witness_colourless_and_coloured`: explicit witnesses in `rl` for a colourless family, a coloured root moved by `mir (node 0)`, and a `daySum = 0` root in `forty` that moves no frame.
**Does not show:**
- Why frames of several roots add link by link (`B 26`, definition);
- Tick's-frame colour (`C4` does not fix the tick's-frame colour roots, `CRY-1737`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.ColourFreeExactlyWhenColourless

open Physics.E8.Roof (pair node)
open Physics.Stack.LineOfSix (mir)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (theta)
open Physics.Stack.TheStoreysWeylGroups (Vec8 pair8 pair_eq_pair8)
open Physics.Tick.TheSquareOfTheCopies (f08 f18 f28 f38)
open Physics.Tick.CountsOfARoot (daySum)
open Physics.SpaceTime.TurningGenerationsTurnsLinks (frame4)
open Physics.Matter.TheFrameUnderTheCharges
  (forty shifted frame4_eq daySum_eq_f08 charge_moves_the_frame_along_time colourTurn)

set_option maxHeartbeats 8000000

/-- Sum of frames of a finite list of `Vec8` vectors, link by link. -/
def sumFrame (S : List Vec8) : Fin 4 → ℤ := fun i => (S.map fun a => frame4 a i).sum

lemma frame4_zero : frame4 0 = 0 := by
  rw [frame4_eq]; ext i; fin_cases i <;> simp [shifted, f08, f18, f28, f38]

lemma frame4_add (a b : Vec8) : frame4 (a + b) = frame4 a + frame4 b := by
  rw [frame4_eq, frame4_eq, frame4_eq]
  ext i
  fin_cases i <;> simp [shifted, f08, f18, f28, f38] <;> ring

lemma sumFrame_eq_frame4_sum (S : List Vec8) : sumFrame S = frame4 S.sum := by
  induction S with
  | nil =>
    ext i; simp [sumFrame, frame4_zero]
  | cons a S ih =>
    ext i
    have ih' := congrFun ih i
    simp only [sumFrame, List.map_cons, List.sum_cons, List.sum_cons, frame4_add, Pi.add_apply] at ih' ⊢
    linarith

private lemma pair_add_left (a b g : Vec8) : pair (a + b) g = pair a g + pair b g := by
  unfold pair; rw [add_dotProduct]

private lemma pair_zero_left (g : Vec8) : pair 0 g = 0 := by
  unfold pair; simp

private lemma pair_sum_list (S : List Vec8) (g : Vec8) :
    pair S.sum g = (S.map fun a => pair a g).sum := by
  induction S with
  | nil => simp [pair_zero_left]
  | cons a S ih => simp [List.sum_cons, pair_add_left, ih]

/-- **1. General theorem for any `g` in the `D5` of one generation (`forty`) with `daySum g ≠ 0`:**
    a finite family `S` has its summed frame unchanged by `mir g` iff `pair S.sum g = 0`. -/
theorem frame_unchanged_by_perp_iff (g : Vec8)
    (h7 : pair g (node 6) = 0) (h8 : pair g (node 7) = 0) (hθ : pair g theta = 0)
    (hd : daySum g ≠ 0) (S : List Vec8) :
    sumFrame (S.map (mir g)) = sumFrame S ↔ pair S.sum g = 0 := by
  have hshift : ∀ i : Fin 4, sumFrame (S.map (mir g)) i = sumFrame S i - pair S.sum g * daySum g := by
    intro i
    rw [pair_sum_list]
    induction S with
    | nil => simp [sumFrame]
    | cons a S ih =>
      simp only [sumFrame, List.map_cons, List.sum_cons] at ih ⊢
      have h1 := charge_moves_the_frame_along_time g a h7 h8 hθ i
      linarith
  constructor
  · intro heq
    have h0 := congrFun heq 0
    rw [hshift 0] at h0
    have hmul : pair S.sum g * daySum g = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hd
  · intro hp
    ext i
    rw [hshift i, hp, zero_mul, sub_zero]

private lemma node0_perp :
    pair (node 0) (node 6) = 0 ∧ pair (node 0) (node 7) = 0 ∧
    pair (node 0) theta = 0 ∧ daySum (node 0) = -2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [daySum_eq_f08]; simp [f08, node]

private lemma node2_perp :
    pair (node 2) (node 6) = 0 ∧ pair (node 2) (node 7) = 0 ∧
    pair (node 2) theta = 0 ∧ daySum (node 2) = -2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [daySum_eq_f08]; simp [f08, node]

/-- **2. Colour-free frame iff colourless:** a finite family `S : List Vec8` has its summed frame
    unchanged by `mir (node 0)` and `mir (node 2)` iff `pair S.sum (node 0) = 0 ∧ pair S.sum (node 2) = 0`. -/
theorem colour_free_iff_colourless (S : List Vec8) :
    (sumFrame (S.map (mir (node 0))) = sumFrame S ∧
     sumFrame (S.map (mir (node 2))) = sumFrame S) ↔
      (pair S.sum (node 0) = 0 ∧ pair S.sum (node 2) = 0) := by
  have h0 := frame_unchanged_by_perp_iff (node 0) node0_perp.1 node0_perp.2.1 node0_perp.2.2.1
    (by rw [node0_perp.2.2.2]; decide) S
  have h2 := frame_unchanged_by_perp_iff (node 2) node2_perp.1 node2_perp.2.1 node2_perp.2.2.1
    (by rw [node2_perp.2.2.2]; decide) S
  exact ⟨fun ⟨a, b⟩ => ⟨h0.1 a, h2.1 b⟩, fun ⟨a, b⟩ => ⟨h0.2 a, h2.2 b⟩⟩

private lemma pair_mir_sum (S : List Vec8) (g : Vec8) :
    (S.map (mir g)).sum = S.sum - (S.map fun a => pair a g).sum • g := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.map_cons, List.sum_cons, mir] at ih ⊢
    rw [ih, ← Physics.Tick.TheSquareOfTheCopies.pairD_eq_pair]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- If `S` is colourless, `colourTurn` also leaves its summed frame unchanged. -/
theorem colourTurn_leaves_colourless_frame (S : List Vec8)
    (hc0 : pair S.sum (node 0) = 0) (hc2 : pair S.sum (node 2) = 0) :
    sumFrame (S.map colourTurn) = sumFrame S := by
  have hpair2 : pair (S.map (mir (node 2))).sum (node 0) = 0 := by
    rw [pair_mir_sum, ← pair_sum_list, hc2, zero_smul, sub_zero]
    exact hc0
  have h1 : sumFrame (S.map colourTurn) = sumFrame ((S.map (mir (node 2))).map (mir (node 0))) := by
    congr 1
    simp only [List.map_map]
    rfl
  rw [h1]
  rw [(frame_unchanged_by_perp_iff (node 0) node0_perp.1 node0_perp.2.1 node0_perp.2.2.1
      (by rw [node0_perp.2.2.2]; decide) (S.map (mir (node 2)))).2 hpair2]
  exact (colour_free_iff_colourless S).2 ⟨hc0, hc2⟩ |>.2

/-- **3. General form over `forty`:** `38` of the `40` roots in `forty` have `daySum g ≠ 0`
    (so `frame_unchanged_by_perp_iff` applies to all `38`), while `2` have `daySum g = 0`. -/
theorem forty_daySum_classification :
    forty.length = 40 ∧
    (forty.filter fun g => decide (daySum g ≠ 0)).length = 38 ∧
    (forty.filter fun g => decide (daySum g = 0)).length = 2 ∧
    (∀ g ∈ forty, daySum g = 0 → ∀ S : List Vec8, sumFrame (S.map (mir g)) = sumFrame S) := by
  have hc : (forty.filter fun g => decide (f08 g ≠ 0)).length = 38 ∧
      (forty.filter fun g => decide (f08 g = 0)).length = 2 := by
    refine ⟨by decide +kernel, by decide +kernel⟩
  have hf1 : (fun g : Vec8 => decide (daySum g ≠ 0)) = fun g : Vec8 => decide (f08 g ≠ 0) := by
    funext g; rw [daySum_eq_f08]
  have hf2 : (fun g : Vec8 => decide (daySum g = 0)) = fun g : Vec8 => decide (f08 g = 0) := by
    funext g; rw [daySum_eq_f08]
  refine ⟨by decide +kernel, ?_, ?_, fun g hg hd S => ?_⟩
  · rw [hf1]; exact hc.1
  · rw [hf2]; exact hc.2
  · have hmem := List.mem_filter.1 hg
    have hp := of_decide_eq_true hmem.2
    ext i
    induction S with
    | nil => simp [sumFrame]
    | cons a S ih =>
      simp only [sumFrame, List.map_cons, List.sum_cons] at ih ⊢
      have h1 := charge_moves_the_frame_along_time g a hp.1 hp.2.1 hp.2.2 i
      rw [hd, mul_zero, sub_zero] at h1
      linarith

/-- **4. Witnesses:** a colourless 3-quark list `[d1a, d1b, d1c]` (unchanged by colour reflections),
    a coloured root `[d1a]` (moved by `mir (node 2)`), and one of the `2` roots in `forty` with
    `daySum = 0`. -/
theorem witness_colourless_and_coloured :
    (let S : List Vec8 := [![0,0,0,1,1,1,0,0], ![0,0,1,1,1,1,0,0], ![1,0,1,1,1,1,0,0]]
     (∀ a ∈ S, a ∈ rl) ∧ pair S.sum (node 0) = 0 ∧ pair S.sum (node 2) = 0 ∧
     sumFrame (S.map (mir (node 0))) = sumFrame S ∧
     sumFrame (S.map (mir (node 2))) = sumFrame S) ∧
    (let S1 : List Vec8 := [![0,0,0,1,1,1,0,0]]
     S1.head! ∈ rl ∧ pair S1.sum (node 2) ≠ 0 ∧ sumFrame (S1.map (mir (node 2))) ≠ sumFrame S1) ∧
    (∃ g ∈ forty, daySum g = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hrl : (([![0,0,0,1,1,1,0,0], ![0,0,1,1,1,1,0,0], ![1,0,1,1,1,1,0,0]] : List Vec8).all
        fun a => decide (a ∈ rl)) = true := by decide +kernel
    have hp0 : pair ([![0,0,0,1,1,1,0,0], ![0,0,1,1,1,1,0,0], ![1,0,1,1,1,1,0,0]] : List Vec8).sum
        (node 0) = 0 := by decide
    have hp2 : pair ([![0,0,0,1,1,1,0,0], ![0,0,1,1,1,1,0,0], ![1,0,1,1,1,1,0,0]] : List Vec8).sum
        (node 2) = 0 := by decide
    refine ⟨fun a ha => of_decide_eq_true (List.all_eq_true.1 hrl a ha), hp0, hp2, ?_⟩
    exact (colour_free_iff_colourless _).2 ⟨hp0, hp2⟩
  · dsimp only
    have hm : (![0,0,0,1,1,1,0,0] : Vec8) ∈ rl := by decide +kernel
    have hp2 : pair ([![0,0,0,1,1,1,0,0]] : List Vec8).sum (node 2) ≠ 0 := by decide
    refine ⟨hm, hp2, fun h => hp2 ((frame_unchanged_by_perp_iff (node 2) node2_perp.1 node2_perp.2.1
      node2_perp.2.2.1 (by rw [node2_perp.2.2.2]; decide) _).1 h)⟩
  · have hex : (forty.any fun g => decide (f08 g = 0)) = true := by decide +kernel
    rw [List.any_eq_true] at hex
    obtain ⟨g, hg, h0⟩ := hex
    rw [decide_eq_true_eq, ← daySum_eq_f08] at h0
    exact ⟨g, hg, h0⟩

end Physics.Matter.ColourFreeExactlyWhenColourless

#print axioms Physics.Matter.ColourFreeExactlyWhenColourless.frame_unchanged_by_perp_iff
#print axioms Physics.Matter.ColourFreeExactlyWhenColourless.colour_free_iff_colourless
#print axioms Physics.Matter.ColourFreeExactlyWhenColourless.colourTurn_leaves_colourless_frame
#print axioms Physics.Matter.ColourFreeExactlyWhenColourless.forty_daySum_classification
#print axioms Physics.Matter.ColourFreeExactlyWhenColourless.witness_colourless_and_coloured
