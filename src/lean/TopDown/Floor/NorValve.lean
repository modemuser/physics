import TopDown.Floor.NandLoop

/-!
# Run 921, goals 2–3: the boolean map valve (run 679), every start (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-066
**Shows:**
- Formalises top-down statements including classify step oneway, classify step full, step full dies, step never pinned.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NorValve
open TopDown.Floor.NandLoop TopDown.Floor.RegionBehindHorizon

-- one kernel check at a time (about 9 GB each)
set_option Elab.async false

/-- **Goal 2, run 679 one-way (NOR valve).** The colour clock runs in 728 + 40 = 768 starts (the one-way
triangle is not touched), but no attractor has the latch pinned at `l0 = 1, l1 = 0`.
728 + 40 + 232 + 24 = 1024. -/
theorem classify_nor_oneway :
    onCycle (loopStep norV false) 1024 = true ∧
    counts (loopStep norV false) 1024
      [(6, 6, 1, false), (6, 6, 2, false), (2, 2, 1, false), (2, 2, 2, false)] =
      [728, 40, 232, 24] ∧
    (classes (loopStep norV false) 1024).all (fun c => !c.2.2.2) = true := by
  unfold onCycle counts
  rw [classes_agree (agree_spec fastStep_agrees.2.2.2)]
  decide +kernel

/-- **Goal 2, run 679 full loop (NOR valve).** The triangle freezes (colour period 1) in 928 + 17 = 945 starts
and falls to its 000/111 orbit in 79; no start keeps period 6, and no attractor has the latch pinned.
928 + 17 + 79 = 1024. -/
theorem classify_nor_full :
    onCycle (loopStep norV true) 1024 = true ∧
    counts (loopStep norV true) 1024 [(10, 1, 1, false), (2, 1, 1, false), (2, 2, 2, false)] =
      [928, 17, 79] ∧
    (classes (loopStep norV true) 1024).all (fun c => c.2.1 == 1 || c.2.1 == 2) = true ∧
    (classes (loopStep norV true) 1024).all (fun c => !c.2.2.2) = true := by
  unfold onCycle counts
  rw [classes_agree (agree_spec fastStep_agrees.2.2.1)]
  decide +kernel

/-- **Goal 3b (new to us).** With the NOR valve the colour clock dies in the full loop: no start keeps colour
period 6 (every start ends with colour period 1, frozen, or 2). -/
theorem nor_full_dies :
    (classes (loopStep norV true) 1024).all (fun c => c.2.1 == 1 || c.2.1 == 2) = true :=
  classify_nor_full.2.2.1

/-- No attractor of the NOR network (one-way or full) has the latch pinned at `l0 = 1, l1 = 0`. -/
theorem nor_never_pinned :
    (classes (loopStep norV true) 1024).all (fun c => !c.2.2.2) = true ∧
    (classes (loopStep norV false) 1024).all (fun c => !c.2.2.2) = true :=
  ⟨classify_nor_full.2.2.2, classify_nor_oneway.2.2⟩

end TopDown.Floor.NorValve
