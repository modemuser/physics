# Run 2446: light reflected off a body (a meeting in the machine)

Searched first: "reflection photon mirror", "light reflected body recoil", "reflection" (366 records, none on light
reflected off a body; BOT-333 and the like are mirrors of the place rule). Nearest: run 2437 (kicks at hand-overs),
run 2438 (carriers), the fuse meeting (machine.world, <a, b> = -1 -> a + b).

The idea: light (a lone chronon, root a) meets a body chronon (root b). The reflection of a in a root c is
s_c(a) = a - <a, c> c, always a root. Conservation of the summed root needs b' = b + <a, c> c. With k = <a, c> = +-1
this is a hand-over of h = k c: a' = a - h, b' = b + h, both roots iff <a, h> = 1 and <b, h> = -1. The fuse is the case
h = -b (a' = a + b, b' = 0). A reflection is elastic when a' has a's name and b' has b's name.

Predictions:
- P1 every hand-over keeps a + b; a' and b' are roots (by construction; the test checks it on all pairs).
- P2 the number of hand-overs depends only on <a, b>.
- P3 an elastic reflection keeps both day sums (the light's yearly move along time is unchanged); what turns is the
  light's phase on its ring or its member of the multiplet.
- P4 some pairs have exactly one elastic reflection, so a meeting can reflect without a choice.

## Results (exact; tests in tests/machine/test_reflect.py)

- P1 held: every hand-over keeps a + b; a' and b' are roots (all 57,120 ordered pairs checked in the probe).
- P2 held: 27 hand-overs at <a, b> = -1, 12 at 0, 1 at +1 (the one at +1 is h = a - b: the two swap).
- P3 held: elastic reflections keep both day sums; the light turns along its ring (phases 5/15, 10/15, 6/30, 10/30,
  12/30, 15/30, 18/30, 20/30, 24/30) or to another member (about two thirds).
- P4 held: 14,888 ordered pairs have exactly one elastic reflection (1392 at <a, b> = -1, 11,928 at 0, 1568 at +1).
- Who is the light does not matter: a giving b the root h is b giving a the root -h.
- Every Q light off a Qbar body with one elastic reflection comes back half a turn on its ring (15/30). Reading: like
  the half-wave phase of a reflection; not shown to be that.

Built: machine.reflect; the world's meeting 'reflect' (config world_meeting): annihilate as always; when exactly one
elastic hand-over exists, the two exchange it; otherwise nothing (a choice among several is not made: open).
Slip: my first counts were doubled ((c, k) and (-c, -k) hand over the same root).

## Let the light bounce (bounce.py, held.py)

modem.places: a meeting that is a reflection does not merge; the two stay two places at the point where they met and
each goes on by its own bits (test_a_reflection_parts_two_places). Two lone chronons added at one point, 30 lights x
every body (7140 pairs), a year: under 'annihilate' 3707 meet and merge for ever; under 'reflect' 802 reflect at least
once and none of them merges afterwards. Followed for five years:
- 200 held: back at one point at every year's end, never more than 2 steps apart, bouncing at a steady rate (3, 5, 9,
  10, 12 or 15 reflections a year).
- 549 drift apart at a constant rate (2 to 6 steps a year, e.g. 5, 10, 15, 20, 25).
- 53 stay within 8 steps.
The pairs that bounce often are mostly the same particle twice (d d, Q Q, Lbar Lbar).
Not looked at: why a pair is held or drifts (the day sums? the rings?); a light between two bodies (three chronons);
loss (the meeting does nothing when several hand-overs exist: perfect mirrors for now).
