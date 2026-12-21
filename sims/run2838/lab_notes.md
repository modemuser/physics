# Run 2838: two halves apart on the stack, tick by tick; a single neutrino frame

**Searched first.** `registry.py find halves apart level` (92 records) and `find neutrino stack range` (54). What
bears on this: ONE-569 (run 2836: a root's level moves by minus its time part a day; a root and its opposite at
any distance are a day of thirty zeros), CRY-1930 (the two halves of a chronon k levels apart add to k steps of
the null root, which every tick leaves alone), CRY-056 and CRY-034 (the tick on the stack), ONE-566 (a neutral
ring root is two half-lights, a lepton and the opposite of another), ONE-568 (a ring root passed between bodies),
ONE-488 (on the stack's line no root moves more than k in k >= 2 ticks). New relative to ONE-569 and CRY-1930:
those speak of whole days and of the pair's sum; here each half is followed tick by tick: the gap between the
halves, when they sit at one level, how long, the levels between, and the same for a neutrino with the opposite
of another.

**Tested, and why.** The owner's picture: light's two halves can sit far apart on the stack and meet where the
light is taken up; what lies between is what it flies through; a neutrino is a single bracket and seems short
range. Code: `physics.modem.stack.halves_apart` (frame_after, level, gaps, gap_change_a_day, meetings, between,
stays); tests `tests/modem/stack/test_halves_apart.py`, written first and seen red (no module), ten tests and one
expected failure.

**Predicted before running.** (a) The halves part or close by twice the time part a day. Held: 6 levels a day
for the lepton doublets, 12 for the right-handed charged leptons, 2, 4, 8 for quarks, 10 for the X-like twelve.
(b) Halves without a time part keep their distance, swinging inside the day. Held: the swing is exactly two
levels. (c) Not predicted: the opposite's path is the root's path with the sign turned, so the halves meet only
from an even gap and only at the level half way; and a neutrino with the opposite of another meets from gaps of
either parity. (d) Guess that the stack would show the neutrino as short range. FAILED: it travels three levels
a day without end, and with another's opposite it has the same reach as light's halves.

**Results.**
1. The gap (the opposite's level less the root's) is gap(0) - 2 level(root, t); a day adds twice the time part.
2. Without a time part (W, gluons, neutral ring roots, 28 roots): the gap is the same every day. Started at one
   level they meet again every day, 15 ticks a day (W), 10 or 20 (gluons), 6, 12, 18 or 24 (ring roots); two
   levels apart on one side the other ticks of the day, on the other side never; further apart never.
3. With a time part: never from an odd gap; from every even gap on the closing side (tried to 40 levels) once,
   at the level half way, for 30 / |time part| ticks in one stretch (10 for lepton doublets, 5 right-handed
   charged leptons, 6 the twelve, 30, 15, 7 or 8 quarks), then they pass and part for good. From a gap of 12 the
   neutrinos first meet at ticks 48 to 60, the left-handed charged leptons 43 to 55, the right-handed 26 to 30;
   from 24 it is 60 ticks (30 for the right-handed) later.
4. A single neutrino frame: three levels a day (ten roots up, ten down), six steps back a day, ten ticks on
   every level far from the start. A neutrino and the opposite of another (120 ordered pairs adding to a ring
   root): the gap changes by six a day; they meet from gaps 5, 6 and 7 alike; their two frames together are the
   ring root's frame at every tick, which stays within one level.
5. Between: |gap| - 1 levels; grows by 2 |time part| a day for parting halves. The tick carries each frame
   alone, so a frame put between changes nothing of the two.
6. Target reached: the pair's sum is no root at level m + m' at every tick whatever the gap.
7. What stays and what travels: only the 28 roots without a time part stay within two levels; all else travels
   without bound.
8. Expected failure: light long range and a neutrino's action short range. On the line both pairs have the same
   reach. Missing: a measure of how strongly a pair acts across the levels between.

**Slips.** The paths were probed in a scratch script before the test file was written, so the numbers in the
tests were known when they were typed; the tests were then written before the module and seen red. The first
module walked the levels tick by tick in plain loops and did not finish in two minutes; the path is now one
array a root (five seconds for the module). No test was changed after the first green run.

**Limits.** "Meeting" means only the same level; nothing says a meeting at one level is where light is taken up.
The stack's line is one direction: the map says how many levels lie between the halves, not what is on them
(other frames or nothing), and nothing between acts on the pair. The gaps tried go to 40 levels and 45 days; the
formula gap(t) = gap(0) - 2 level(t) says the rest. The halves' common sum depends on m + m', not on the gap.
The test that a third frame changes nothing follows from the tick acting on each frame alone; it states that,
it does not probe an interaction. The default order of the nine reflections only.
