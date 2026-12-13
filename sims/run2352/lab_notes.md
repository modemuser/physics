# run2352: why only links carried by a place count: Pauli blocking of the deuteron bond?

## Searched first
Multi-word searches ("Pauli blocked", "blocked channel filled", "second order exchange filled") 0 records; single
words: 'intruder' 4 (CRY-2016: spin-orbit closures as symmetric states of N - 1 holons plus the stretched top
j = N + 1/2 of N holons, by hand; CRY-NEW-133), 'exclusion' 37 (CRY-240: the cost of a pair of roots is 1 + their
pairing, a meeting 0; CRY-238 the Pauli hunch), CRY-1935 (along a tick orbit only the deuteron step binds). None splits
a link by whether its carrier is filled. Slip noted: my filter on the search output was broken (it matched nothing);
the multi-word searches of runs 2348 and 2351 were rerun properly and do return 0.

## The idea
A link a + b = c is a bracket [E_a, E_b] = eps E_c: a channel into the root c. If c is already filled the channel is
closed (Pauli). In shell n the places of shells 1..n-1 are filled, the new place is not. Run 2351's rule 'count only
links carried by a place' would follow from Pauli if those links all go into filled places, and from Pauli alone if
'count only links into a filled root' gives the same closures.

## Predictions (before computing)
Q1. Links carried by a place go partly into the new place (movers and three-fillers reach it), partly into filled
    places: the place rule is NOT the same as 'into a filled place'. 60 per cent.
Q2. Plain Pauli (count every link into a filled root, fewer lower) gives all eight closures: 30 per cent.
Q3. 'Into a filled place' (the deuteron bond whose place is taken) gives all eight: 40 per cent.

## Results (out.txt; exact; both sets of eight alike)
Carriers are almost never filled: a link of a new root to the filled goes into an open root in every shell up to
seven places; only at eight places do filled carriers appear.
  into a filled root (Pauli):   2, 8, 20, 40, 70, 112, 168, 184, 240     hit 4/8
  into a filled place:          2, 8, 20, 40, 70, 112, 168, 240          hit 3/8
  into the new (open) place:    = carried by a place, all eight hit
Q1 FAILED: every link carried by a place goes into the new place, none into a filled one.
Q2 FAILED: Pauli blocking gives the oscillator numbers (4/8), not the switch.
Q3 FAILED: 'into a filled place' gives 3/8.
Who completes a new root a to the new place h_n (a + b = +-h_n, b filled; exactly one partner when there is one):
  three-filler {n, i, j}  + filled six-filler {i, j}  = h_n   (the two kinds of nucleon: a deuteron on the new place)
  mover h_n - h_i         + filled place h_i          = h_n
  the new place, and the six-fillers {n, j}: no filled partner.
So run 2351's rule is exactly: in the shell of the n-th place, a root sits one higher when it would form a deuteron (or
its mover analogue) on the new place with a root already filled; the 2n that sit lower are the new place itself and
the six-fillers through it, which have no filled partner.

## Reading
Not derived. The rule is now one exact statement about the deuteron bond, not a choice among 30: being able to close a
deuteron on the new place with a filled nucleon raises a root. Why it raises rather than lowers is open. Candidate,
from run 2347 (CRY-NEW-134): a deuteron in one holon acts as one nucleon, so folding a new nucleon with a filled one
loses one holon's worth of the swap's gain. To test: the swap gain with and without the fold, shell by shell.
Note the kinds are not symmetric here: three-fillers through the new place can pair with filled six-fillers, six-fillers
through it cannot pair with filled three-fillers. Which kind is the proton is label-dependent (tick's frame).
Ported 13 Dec: the logic now lives in physics.matter.slots.link_profile, RULES, rule_closures (tests in tests/test_slots.py).
