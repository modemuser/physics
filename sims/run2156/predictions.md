# run2156: predictions, written BEFORE run.py was run (9 Dec)

Task: recompute with exact integers, from physics/ and src/python/physics/engine.py (not the scratch probes), every statement of
section 3 of notes/NUCLEUS.md, and find what depends on a choice. Searched first (see lab_notes.md). Already on file:
CRY-1834 (run 2153) has the five places, the 20 nucleon roots in rings of ten, the 30 closed fours and their half-sums
= the five, the 20 movers, the sorting on eight; so those parts are re-derived here, not new.

## Expected to reproduce (counts on E8 with the tick; I expect all of them exactly)
P1. Closed threes: deuteron / triton / helium-4 reach 1 / 4 / 16 as the RICHEST choice of slots (I expect a spread of
    values over the choices, so "make" in the write-up means "at most"); k places give C(k,2)+C(k,3) = 1, 4, 10, 20 for
    EVERY subset of k of the five places; two places: one closed three, three places: 4.
P2. Five places: W h_i = h_(i+1); 20 movers; 20 nucleon roots, ten per kind, 10 slots with two roots each; the changer
    c = p - n of one slot is one root for all ten slots with c.p = -1, c.n = +1; 30 closed fours, six a place, each with
    summed root 2 h.
P3. Clocks: nucleon orbit 10 alternating; day frames -6 (places) and -3 (nucleon roots); frames 0, -1, -2 at ticks 0, 10,
    20; the 30 fours are three rounds of ten (30 = 5 x 2 x 3).
P4. Electron = opposite of proton, neutrino = opposite of neutron, p - n = c = nu - e (an identity once the opposites are
    named; the content is that the opposites carry the electron and neutrino bit sums (9,-6) and (-6,9)).
P5. Summed root: s_p + s_n = 2 sum h, s_p - s_n = 10 c, |sum|^2 = (3/10) A^2 + (1/2)(N - Z)^2 (needs c.sum h = 0).
P6. Pair products: two of a kind +1 for 30 of 45, 0 for 15; proton-neutron -1 30, +1 10, 0 60.
P7. Alpha in the frames: 162 / 378 / 360 of 900; the two neutrons step on the tick the place steps; back to itself after
    10 ticks, one frame down.

## Expected NOT to reproduce as written, or to depend on a choice (what a second read adds)
Q1. "Two rings of ten. The ten slots of a kind are a ring under the tick": I expect this is loosely worded: the 20
    roots are two rings of ten under W, but the ten slots are two rings of FIVE (pentagon and pentagram edges of the five
    places), each slot twice in a ring of ten, the twin five ticks on. Not sure which reading was meant.
Q2. Capacity: "an exact search on the raster finds fourteen fit and the fifteenth does not". I expect the integer
    programme part to reproduce (counting bound 5 x cap; cap 3 = 15), but suspect the "15th does not fit" is a statement
    about the beam's compact piles with a heuristic colouring, not about all piles; I think an exact colouring of a
    15-pile with an inside four may reach three a place. I do not know. This is the likeliest failure.
Q3. Choice of five places: W keeps exactly two fives (a set and its opposite); I expect all 483,840 fives to be one
    orbit of E8's Weyl group; the statements hold for both (mirrored), so the choice is a symmetry, not a free choice.
Q4. Kind labels: kind = parity along a ring of ten. Of the four alternating labellings I expect exactly two (a global
    swap of each other) to give 30 closed fours and one changer; the other two to fail. The kind is then not free: it is
    the even/odd split of the bit sum over the day (EO = (9,-6) for electrons), a count on the tick.
Q5. Several statements are by construction (p - n = nu - e; the sum formula) and give nothing new beyond c.sum h = 0.
Q6. READINGS (calling a root a proton, a place a deuteron, a closed four helium-4, a slot a nucleon's seat, the changer a
    beta-decay step, 60 states = nickel-56) are not tested here; only the counts are.
