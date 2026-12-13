# Run 2405: is a hydrogen atom a body? (13 Dec 2026)

**Searched first.** The screen (run 2399, CRY-NEW-188; CRY-NEW-114, 115): a vector of E8 laid on E12's four links in one
frame is linear in its charges, so every neutral thing, a hydrogen atom among them, arrives as nothing. One frame is
null, four frames are a body (the four links, CRY-1550, CRY-1602: the frame on the links is the day sums of the four
images under the turn of four C4).

**Tested.** The question was whether a hydrogen atom, which fits in one E8, should be a body. Read it over four
frames: v = f(C4^i x) n_i, i = 0..3, through the links' form (`modem.screen.over_four_frames`), for a proton and an
electron on the seesaw slots (`matter.seesaws`).

**Predicted (before the numbers).** H1: hydrogen as one root is a body over four frames. H2: the deuteron stays a body.

**Results** (test `test_seesaws.test_hydrogen_is_a_body_over_four_frames`).
- The electron on a proton's own slot is its opposite root: p(k) + e(k) = 0, a pair that cancels, not an atom.
- A proton and an electron on slots sharing one index sum to a root (norm 2), 60 placements: body 36, space-like 18,
  nothing 6. H1 holds for most placements, not all.
- On disjoint slots (norm 4, two roots): body 18, space-like 12.
- Bare proton, neutron, electron, neutrino over four frames: bodies (the neutron and the neutrino space-like on one
  slot each).
- The deuteron: a body in all 30 placements, at rest, (-6, -6, -6, -6), in 12 (H2 holds).

**Slips.** My first pass used the Euclidean product on simple-root coordinates for norms; redone with E8's form.

**Limits.** Which 36 placements are the atom (the right electron, as for the deuteron) is not decided; the 18 space-like
and 6 nothing are not explained. No energy here.

## Second round (same day): the screen reads four frames by default; which of the 36

**Asked.** The screen should by default read four frames in a sliding window, as run 1941 did (CRY-1564: a body's four
days in parallel, one per link). Which of the 36 is the atom: the obvious one, or all.

**Done.** `modem.screen.arrives_as(v, frames=4)` now reads the day sums of the four images under C4 by default; one
frame (the charge image) is `frames=1`, used where the charge image is the point (test_nucleon_force, run 2332). A
window sliding along the turn of four reads the same, since the links' form is symmetric under a cyclic turn of links.

**Found.**
- Swapping which slot holds the proton reverses the reading exactly (e = -p): the 36 bodies are 18 pairs of slots,
  each read forward and backward, and all 36 summed cancel to zero. "All" without a direction is nothing.
- The forward 18 (the deuteron's sign) are three shapes, six each: (0,-2,-4,-2), (0,-1,-2,-3), (0,-3,-2,-1); none
  touches the first link; none at rest; summed, (0,-36,-48,-36), a body. "All", forward: the atom is all 18 together.
- The deuteron's 30, summed: (-180,-144,-132,-144), a body; it uses all four links, hydrogen three.
- No single obvious placement stands out (no hydrogen placement at rest).

**Limits.** Why hydrogen leaves the first link empty is not read. The 18 space-like and 6 nothing come in the same
forward and backward pairs (not checked one by one).

## Third round: E12's two views, light and body (13 Dec)

**Asked.** At E12 there are two views, the 3+1 light view and the C4 body view: the same thing, mirrors, or
complementary? **Searched:** CRY-1550, CRY-1564, CRY-1602 (the four frames on the links); no record compares the two
maps on E8. **Predicted:** none written (the question came mid-run); the test is exact.

**Found** (`modem.screen.two_views`, test `test_seesaws.test_the_light_view_and_the_body_view`). Both views are linear
maps from E8 to the four links, rank 4 each; together rank 7. They are not one map apart: they share exactly one
direction of E8, which is hypercharge, and one direction is seen by neither: 0 on every force carrier (W, X,
gluons), -1, 0, +1 inside each matter multiplet, -2..2 on the twenty neutral roots. A family-like direction, not yet
named. Over four frames no root is light (100 in one frame), as CRY-1550 had.

**Limits.** Day sums, not the tick-level sliding window (run 1941's); that is a batch run next.

## Fourth round: the modem's link is a step of space, in the package (13 Dec)

**Searched.** CRY-022, CRY-252, CRY-254 (Lean: the frame step, the closing mirror, the four seats and the seam of 114),
CRY-830 (four stacks along four links), CRY-948 (run 1804: the dictionary g), CRY-969 (a hop is a bracket with
charge-dependent amplitude). The question: what we look for is already found in the modem; take the link between E8s there and
read it in spacetime from the observer's side.

**Done.** run 1804's g moved into the package as `physics.spacetime.dictionary` (g, carriers, steps, links,
carriers_are_steps); tests `physics/tests/test_dictionary.py` (3), registered. **Predicted:** all twelve hold, as
run 1804 found. **Found:** all twelve hold; carriers are E8 roots, links null, steps norm 2; g keeps E12's form.

**Next (in this session).** The field step Phi(x, t+1) = W Phi(x, t) + sum_c ad(E_c) Phi(x - e_c, t) with each
carrier on its step: a lonely root and a deuteron, one step, read through the four-frame window.

## Fifth round, a first look before the field step (13 Dec)

Which roots can a carrier move? With the bracket's condition <a, c> = -1, every one of the twelve carriers moves some
roots, and the result is always a root. In the package's particle labels (`physics.particles`), no hop keeps a root's
name: a hop along a step of space changes what the root is called. In the copies' own frame (CRY-254, Lean) a carrier
takes a member to its namesake in another copy, all five labels kept. So which labels a hop keeps depends on the frame
of the labels (the two readings, 3 to 4 Dec): in the copies' frame a step in space is a change of copy only. Not yet
decided which frame the field step must use; signed structure constants are not in the package yet.

## Sixth round: two frames, each holding one motion still (13 Dec)

**Asked.** Which frame is the observer's, which the machine's; a collision as a window cut inside the day.
**Found** (computed now): in the package's particle labels (the tick's own frame, reading A) a proton root of the
seesaw slots keeps its name for all 30 ticks of a day (the tick keeps every name), while a carrier hop changes it
(fifth round). In the old labels (the copies' frame, reading B) the tick changes the name tick by tick (CRY-961) and a
carrier keeps all five labels (Lean, CRY-254). The two frames are mirrors: each holds one motion still (time in A,
space in B) and lets the other change what a thing is called.
**Slip.** In chat I first said "in the tick's frame nothing keeps its name"; that is the old labels' frame (CRY-961),
corrected here.
**Reading (not shown).** An observer moving through space and keeping the same particle sits in the copies' frame;
there the day's ticks change names underneath, and a window cut inside the day (a collision, window ~ hbar/E) shows
what the tick passes through; partons as the tick's frame caught mid-day.
