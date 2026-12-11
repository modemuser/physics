import TopDown.Floor.NandLoop

/-!
# Run 921, goals 2–3: the complement boolean map valve (run 680), every start (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-066
**Shows:**
- Formalises top-down statements including classify step full, classify step oneway, step full survives.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NandValve
open TopDown.Floor.NandLoop TopDown.Floor.RegionBehindHorizon

-- one kernel check at a time (about 9 GB each)
set_option Elab.async false

/-- **Goal 2, run 680 full loop (NAND valve).** After 32 ticks every start is on a cycle (period ≤ 12), and the
1024 starts fall into three attractors: period 6 with colour period 6 and the latch pinned (600 starts);
period 2 with the triangle on its 000/111 orbit and the latch pinned (412); period 2 with the latch
oscillating (12). 600 + 412 + 12 = 1024, so the list is complete. Every start has colour period 6 or 2: the
triangle never freezes. *New to us.* -/
theorem classify_nand_full :
    onCycle (loopStep nandV true) 1024 = true ∧
    counts (loopStep nandV true) 1024 [(6, 6, 1, true), (2, 2, 1, true), (2, 2, 2, false)] =
      [600, 412, 12] ∧
    (classes (loopStep nandV true) 1024).all (fun c => c.2.1 == 6 || c.2.1 == 2) = true := by
  unfold onCycle counts
  rw [classes_agree (agree_spec fastStep_agrees.1)]
  decide +kernel

/-- **Goal 2, run 680 one-way.** 768 starts keep the colour clock (period 6, latch pinned); 252 sit on the
000/111 orbit (latch pinned); 4 have the latch oscillating. 768 + 252 + 4 = 1024. -/
theorem classify_nand_oneway :
    onCycle (loopStep nandV false) 1024 = true ∧
    counts (loopStep nandV false) 1024 [(6, 6, 1, true), (2, 2, 1, true), (2, 2, 2, false)] =
      [768, 252, 4] := by
  unfold onCycle counts
  rw [classes_agree (agree_spec fastStep_agrees.2.1)]
  decide +kernel

/-- **Goal 3a (new to us).** With the NAND valve the colour clock survives the full loop: 600 starts end on
the period-6 attractor with colour period 6 and the latch pinned, and the triangle never freezes (every start
has colour period 6 or 2 (`c.2.1` is the colour period), where 2 is the triangle's own 000/111 orbit). -/
theorem nand_full_survives :
    (classes (loopStep nandV true) 1024).count (6, 6, 1, true) = 600 ∧
    (classes (loopStep nandV true) 1024).all (fun c => c.2.1 == 6 || c.2.1 == 2) = true := by
  obtain ⟨-, h, h3⟩ := classify_nand_full
  simp only [counts, List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.1, h3⟩

end TopDown.Floor.NandValve
