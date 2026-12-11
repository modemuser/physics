# Run 1046: a ring whose step count does not close (2026-11-18, probe; box W45)

Build it. And: can I picture the octonions sitting in a grid that gives each of them a step count; is
that one more dimension?
Answer to the picture, worked out before the run. A count on each site is not enough. The offsets between
neighbours would then be differences of one number, and differences of one number add up to zero round every
loop (the same reason the shares carry no rotation, paper I `no_circulation`). Dragging is an offset that does
NOT add up to zero round a loop. So the offset has to sit on the links.
link by link. It is not a new dimension; it is the way the steps of neighbouring sites are matched.

What is built here, and what is not. The smallest thing with an offset that does not close: a ring of N sites,
with one link where going round one way you arrive one step later and going the other way one step earlier.
The rule at every site is the plain walk (two movers and a mass flip, one dimension). Everything is whole
steps. Not built: a turning mass in three dimensions that writes such offsets, with their number falling off
with distance; that needs something that carries the offsets outward, which is still the open part of W42.

Set-up (`ring1046.py`). N = 400. Movers R (to +) and L (to -), mass flip mu at every site, then the move.
On the link from site N-1 to site 0: an R that crosses arrives one step later (it waits one step in the link);
an L that crosses the other way arrives one step earlier (site N-1 takes at step k+1 what site 0 sends at
step k+1). Packets 12 sites wide.

Predictions.
H1. Sizes: sum of squares at the sites, plus what waits in the link, minus the L just arrived at site N-1
    (it is counted at site 0 as well), is kept to 1e-12.
H2. Light (mu = 0): a packet of R comes back to where it started after exactly N + 1 steps, one of L after
    exactly N - 1, the same shape to 1e-12. Without the special link both take N.
H3. Matter (mu = 0.1 and 0.3, momentum 0.6 one way or the other): the time for the centre of the packet to
    go once round is longer by 1.00 step going with +, shorter by 1.00 going with -, than on the plain ring,
    to 0.05 of a step, whatever the mass. (From the law: E = E0(p - E a) with a = 1/N gives one step per turn
    for every speed.)

Results (`ring1046.py`, `res_ring.json`). All three held.
H1: the kept sum swings by 1.8e-13 of its size over 2000 steps (random start, mass 0.3).
H2: light. Plain ring: R and L back after 400 steps. With the special link: R after 401, L after 399, the
    same shape exactly (0 and 2e-31).
H3: matter, momentum 0.6, time for the centre to go once round:
      mass 0.1   plain 407.35   with the link, going +: 408.35 (+1.000), going -: 406.35 (-1.000)
      mass 0.3   plain 457.64   going +: 458.64 (+1.000), going -: 456.64 (-1.000)

Summary. A ring on which the step count does not close exists with whole steps and the plain rule at every
site: one link where one way round you arrive a step later and the other way a step earlier. Sizes are kept
(with what waits in the link counted). Light and matter of any mass and speed take one step more to go round
one way and one step less the other way: two steps between the two senses, for everything alike. That is the
mark of dragging (in general relativity: the difference in travel time for the two senses round a turning mass).
Not built, and not claimed: what writes such offsets (a turning mass), how their number falls off with
distance, and what carries them outward. In three dimensions the offsets of a turning mass would have to end
on lines in space, more of them nearer the mass; one link on a ring is the smallest piece of that. Nothing in
Lean.

Added after the hostile read. Not said above: in one step an L can go two links (from site 0 to site N-2),
and site N-1 has to be updated after site 0. "Light and matter of any mass and speed" rests on light, two
masses and one momentum each way; the general statement is from the law, not from the run.
