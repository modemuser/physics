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
