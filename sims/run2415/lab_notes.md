# Run 2415: hydrogen as its seesaw pair, on even and odd ticks, and on the plate with the meeting on

**Searched first.** CRY-1873 (run 2156): a slot's proton and neutron roots are five ticks apart on one ring of ten;
now a test (`tests/nuclei/test_seesaws.test_the_tick_swings_the_neutron_seesaw_onto_the_proton_seesaw`).
CRY-NEW-188: a nucleon with its seesaw partner arrives as nothing. Run 2405: hydrogen as one root read over four frames
is a body in 36 of 60 placements. CRY-1812, CRY-973: the plate and its 'fuse' meeting (two on a pixel whose sum is a
root of one wave only become one; the other goes to the empty pixel; reversible). Run 2414 (this session): no reading
of four chronons on four frames is a body at rest, because a link's day sum reads hypercharge.

**Tested.** Hydrogen as the seesaw pair: the proton root p(k) and the electron root e(l), k != l (sum a root when the
slots share one index: 60 placements; disjoint slots: 30).
A. In the world (machine.world, the modem's screen): the names tick by tick; the pair's point on even and on odd ticks,
   each pair of ticks (even + odd) and the day, read by the form.
B. On the plate: the two on one pixel, without meetings and with 'fuse': how often they share a pixel again, whether
   they fuse, how far apart they get, and whether a step back undoes it.

**Predicted (before running).**
1. Every tick the pair alternates: (p, e) on even ticks, (n, nu) on other slots on odd ticks, in all 90 placements.
2. Even and odd ticks read differently on the screen; a pair of ticks (even + odd) reads as a body more often than a
   single tick. No strong guess for how often; the day step mostly space (it reads charge).
3. Plate without meetings: the two share a pixel again only rarely and drift apart.
4. Plate with 'fuse': the pair fuses only where the sum is a root of one wave (pure); once fused it moves as one root
   and never parts going forward; a step back splits it exactly.

**Results (out.txt; tests `test_hydrogen_as_its_seesaw_pair_is_hydrogen_on_even_ticks_and_neutron_neutrino_on_odd`,
`test_hydrogen_on_the_plate_fuses_at_the_first_tick_or_leaves`).**
1. Confirmed: the pair is (p, e) on even ticks and (n, nu) of other slots on odd ticks, in all 90 placements. Its sum is
   a root exactly for the 60 placements whose slots share one index, and then always a ring root of one wave of
   period five (pure); for the 30 disjoint placements it is no root.
2. Failed: even and odd ticks read alike on the screen (one index: body 468 / 492 of 900, light 156 / 180, nothing
   150 / 138, space 126 / 90); a pair of ticks (even + odd) is a body exactly as often as one tick (468 of 900).
3. Over a day: one index body 36, space 18, nothing 6; disjoint body 18, space 12. The 36 / 18 / 6 are run 2405's
   counts for the summed root over four frames: by linearity, a day of the pair is its sum.
4. Confirmed: on the plate without meetings every pair parts (at most 2 ticks on one pixel in 600).
5. With 'fuse': 12 of 60 fuse at tick 1 and stay one ring root: exactly the pairs on the four slots through place 4,
   {0,4}, {1,4}, {2,4}, {3,4}, where both chronons have an empty first tick (bit 0), stay on their pixel and meet.
   40 never meet again; 8 meet only at ticks 511 to 515, after going round the periodic plate of 256 (an artefact of
   its size; the test stops at 400 ticks). A step back restores all 90. Disjoint pairs never fuse (their sum is no
   root).

**Slips.** The first pass measured the distance after the step back; corrected and rerun.

**Limits.** Hydrogen is held only by the put-in meeting, and only in 12 of 60 placements; the fused pair is one ring
root with no inside, so no levels. The plate hops one link a tick (link t mod 4), the world reads four frames each
tick: the two engines are not yet one. What holds the other 48 is open.
