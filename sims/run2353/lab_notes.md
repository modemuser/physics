# run2353: does the bracket's swap give a nucleon less binding next to its would-be deuteron partner?

## Searched first
CRY-NEW-136 (run 2352: the rule that gives all eight closures is 'a root sits one higher when it would close a
deuteron on the new place with a root already filled'), CRY-NEW-134 (run 2347: the swap's gain depends only on the
number of holons; a deuteron holon acts as one nucleon), CRY-240 (pair cost 1 + pairing), CRY-1935 (along a tick
orbit only the deuteron step binds). Nothing computes the swap gain of a new root against the filled shells.

## The two sentences to test (13 Dec)
(1) A nucleon sits one step higher if it would close a deuteron on the new place with a nucleon already filled.
(2) A deuteron in one holon acts as one nucleon, so the nucleus loses a holon's worth of binding gain.
A trap: if folding were optional, a nucleon that could fold would simply not fold and lose nothing. So (2) can raise a
nucleon only if the bracket itself gives it less next to its partner. That is what is computed, with no sign put in
(gain is binding, as in run 2347).

## Computed
Contents: roots named within the first n of the eight places. Two holons at neighbouring lattice points x, x + r
(r any of the 240 roots) holding a and b; the swap |a, b> -> |a - v, b + v>, v = +-r, both results contents. Its
orbit is a path of L states; its gain is 2 cos(pi/(L+1)) (signs do not change a path's spectrum). g(a, b) = sum over
the 240 r of that gain. Binding of a new root a of shell n: E(a) = sum over filled b of g(a, b); larger is lower.
Cost: at most 72 x 168 pairs x 240 r, short paths; seconds.

## Predictions (before computing)
H1. Locally: g(a, partner) < g(a, b) for the other filled b of the same pairing class... simply: a next to its would-be
    deuteron partner gains less than next to an unrelated filled root. 50 per cent.
H2. E(a) puts the partnered roots (three-fillers, movers through the new place) above the unpartnered (the new place,
    six-fillers through it) in every shell from three places on. 30 per cent.
H3. The closures from E(a) hit all eight measured numbers. 20 per cent.

## Results (out.txt; exact; one set of eight, 20 s)
Gain of a new root next to a filled one depends on their pairing: +1 gives 2, 0 gives 8 to 24, -1 gives the most
(10, 16-18, 22-28, 28-40, 54 at n = 4..8). A would-be deuteron partner always has pairing -1, and it gains exactly
what every other pairing -1 neighbour gains (the top value), in every shell from three places on (at two places 0).
H1 FAILED: next to its partner a nucleon is not given less; the swap does not see the fold.
H2 FAILED: the binding does not separate partnered from unpartnered roots; three- and six-fillers tie, places and
  movers tie. It separates the new place with its movers (2n) from the fillers, as the links did (run 2350):
     n:            2    3    4     5     6      7      8
     place, mover  2   26  144   428   950   1782   4256
     fillers       0   26  144   404   856   1550   4336
H3 FAILED: closures, most bound first: 2, 6, 8, 20, 40, 50, 70, 82, 112, 126, 168, 224, 240: 6 of 8 (28 and 184
  missed; 6 is a subshell; 40, 70, 112, 168 are the built-in shell ends).

## Reading
- Sentence (2) is not true in this operator: a deuteron partner is bound to a nucleon as strongly as any other
  neighbour it meets. So the swap between neighbouring holons cannot be why sentence (1) holds. Sentence (1) stays an
  exact rule that gives all eight closures (CRY-NEW-135/136), not derived.
- What the swap does give, with no sign put in: from five places on the new place with its movers is bound more than
  the fillers, so 50, 82, 126 come out by binding alone; at four places the shell ties (no 28), and at eight places the
  order reverses (no 184; at eight places filled carriers appear, run 2352).
- The same 2n piece is picked out by the links (run 2350), by the deuteron bond (run 2352) and by the swap's binding
  (here). Each misses a different part: links miss 28, 50; swap misses 28, 184; only the deuteron bond gets all eight.
Ported 13 Dec: the logic now lives in physics.matter.slots.swap_gain, binding_closures (tests in tests/test_slots.py).
