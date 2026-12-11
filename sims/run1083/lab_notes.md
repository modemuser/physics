# Run 1083: one chronon per site and several sources; directions that change in time (2026-11-20)



## By hand and in Lean, before any run

The plainest thing that could lay the direction down needs nothing new: the field t and the flow x that a
source writes are four numbers at a site, a chronon, and the rule (t - x_n)^2/t is that chronon read twice.
For ONE source the tensor count is then not a field of its own: it is the flow twice over the field
(`Reading.one_source_three_counts`).
For several sources the chronons add at the site, and the sum read twice is not the sum of each read twice:
   x1^2/t1 + x2^2/t2 - (x1 + x2)^2/(t1 + t2) = t1 t2/(t1 + t2) (x1/t1 - x2/t2)^2
(`two_sources_spread`, `two_sources_rule`; for any number the sum read twice is never more, `sum_twice_le`).
What is missed is the spread of the sources' speeds. Two cases in which the spread is everything:
- a pair seen from far away in the frame where its momenta add to nothing: equal fields, opposite flows; the
  sum read twice has no tensor count, each read twice has 2 x^2/t (`pair_at_rest_no_count`). So the wave of
  an orbiting pair is all spread. (By hand: far away the two fields are equal up to the size of the orbit
  over the distance.)
- two bodies at rest: no flow at all; what repairs the ruler there is the field's own stress, grad U twice,
  and the field at a site is its eight links, each a chronon at the speed of light along its link: again a
  sum of chronons each read twice, not their sum read twice.
So: the ten counts are a sum over chronons, each taken twice. A site holds four numbers and reads their sum
twice. The difference, the spread, is what two bodies need, and it is exactly what one site cannot read
(run 1080) and many sites can.

## The run: can the spread be read in TIME at one site?

In the papers' own terms a count is made of ticks and bits that arrive one at a time. If at each tick a site
held one arriving chronon and read it twice, the mean over ticks would be each read twice: the spread
included. Run 1077 found that directions taken in turn from one pair of steps to the next do NOT give the
mean. Run 1080 found the same in space for sharp changes, and that smooth changes over 8 sites or more do.
Test (`time1083.py`): the direction the same at every site, changing from one pair of steps to the next;
the loop over one period solved as a 4 x 4 matrix per momentum; b1 = 0.2 x, b2 = 0.15 y.
(a) sharp: b1 for m pairs of steps, then b2 for m, m = 1, 2, 4, 8, 16, 32;
(b) smooth: b = sqrt2 (b1 cos + b2 sin) of 2 pi t/P, P = 4 to 64 pairs of steps;
(c) by chance: at each pair of steps b1 or b2, each scaled by sqrt 2, drawn at random, 4000 pairs.
Predictions:
D1. (a) at m = 1 is off the mean at leading order (run 1077). It gets better with m, like 1/m.
D2. (b) tends to the mean like 1/P^2, as in space; spin states alike.
D3. (c) the mean phase per step is near the mean's (within 20% of the reading), but the state does not stay
    a state of one energy: weight leaks out of it, of the order of the reading per pair of steps.

## Results (`time1083.py`, `res_time.json`)

(a) sharp, b1 for m pairs of steps then b2 for m (the mean of the two readings: xx -0.0196, yy -0.0111):
    m = 1: (-0.031, -0.018, -0.001), xy +0.007;  m = 2: (-0.042, -0.025, -0.004), xy +0.013;
    m = 4: (-0.016, -0.009, -0.001);  m = 8: (-0.135, -0.118, -0.096) (a resonance);
    m = 16: (-0.0199, -0.0115, -0.0005), off the mean by 5e-4;  m = 32: the same.
    D1 held in part: m = 1 is off at leading order; it does not improve like 1/m but jumps about, with a
    resonance at m = 8, and is good from m = 16 on. Rest energy and spin states then to 2e-6.
(b) smooth (the two alone add to -0.0392, -0.0222): off the sum by 8e-2, 2e-2, 5e-3, 1.4e-3, 6.5e-4 at
    P = 4 to 64. D2 held for the reading (about 1/P^2 from 16 on). Not for the spin states: they differ by
    4e-4 to 1e-4; a direction that turns tells them apart, as the helix in space did (run 1080).
(c) by chance, b1 or b2 drawn at every pair of steps: the state does not stay a body. Its share at positive
    energy falls to 0.47 after 2000 pairs of steps and 0.29 after 4000; the mean phase per step is 0.08 where
    the laws say 0.295. D3: the leak is there and far worse than "of the order of the reading".
So in time as in space: one direction per site at a time gives the sum of each read twice only if the direction
stays for many steps (16 pairs or more, away from resonances) or changes smoothly. One arriving chronon per
tick, drawn by chance, does not: it throws the body into its negative energies.

## Where this leaves "what lays the directions down"

Forced, nothing new needed: for one source the site's chronon is the field and the flow, and the tensor count
is the flow twice over the field.
Proven: for several sources that misses the spread of their speeds, and the wave of a pair and the repair of
the ruler for two bodies at rest are all spread.
Computed: the spread is readable at one direction per site if the direction changes slowly or smoothly, in
space (run 1080) or in time (here), not sharply and not by chance from tick to tick.
Not built, and not forced by anything found so far: which direction a site holds when, i.e. what gives each
source's chronon its own slow turn at a far site. To discuss with us before anything is put in.
Not done either: the flow at a site is still read only on the links; what is written back.
