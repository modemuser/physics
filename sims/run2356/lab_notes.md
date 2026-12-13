# run2356: what one holon holds, asked of the bracket (step 2 of notes/NUCLEUS-BOTTOM.md)

## Searched first
8 Dec scratch bracket.py and fuse.py (not records): two roots add to one root iff a . b = -1; smallest squared length
of a bare nucleus by (Z, N), only p, n and the deuteron are one E8; ways to nest u d, u u d, hydrogen. Records:
CRY-062 (Lean: a meeting of two chi gives one chi), CRY-1888 (the bracket and Jacobi on the raster), CRY-NEW-134
(a deuteron holon acts as one nucleon in the swap).

## Asked
A holon holds one root: what goes in is a set whose members can be bracketed one after another into one root, each
step a . b = -1 (two E8 in, one out), or a set that closes to nothing. For nucleon roots, by (Z, N) up to 4 + 4: is any
choice of roots one root? And: is each proton and neutron root a nested u, u, d (u, d, d), in how many ways?

## Predictions
S1. One holon: p, n, the deuteron (30 slot pairs); nothing with three or more nucleons (8 Dec, reproduced).
S2. Every proton root is a nested bracket of three quark roots, colour summing to zero, in several ways.

## Results (out.txt; exact)
S1 HELD: by (Z, N) up to 3 + 3, the only nucleon sets whose total is a root are p (10), n (10) and the linked deuteron
(30 of 100 slot pairs); each of them brackets into one root. Smallest |total|^2 otherwise: 4 (nn, pp, pnn, ppn),
6 (helium-4), 8, 12. Nothing with three or more nucleons fits one holon.
S2 FAILED as first asked (the package's names u and d are one handedness: no u, u, d of those names sums to a nucleon
root). Widened to every root of charges 2/3, 2/3, -1/3: each proton root is the sum of 90 such triples, every one
nestable one bracket at a time: (Q, Q, Q) 18 (all left-handed), (u, Q, d) 49 + (Q, u, d) 17, and 6 with a leptoquark X
(u, u, X). Each neutron root: 84, all nestable (u, Q, d) 40, (u, d, Q) 26, (Q, Q, Q) 18.

## Reading
What one holon holds is one root. A nucleon is that root, and the three quarks are a nesting of brackets that ends in
it (84 or 90 ways): the quark picture and the one-root picture are the same holon read before and after the nesting.
The deuteron is also one root (a place). So 'one nucleon a holon' and 'one deuteron a holon' are both what the
bracket allows; which a nucleus uses is a question of balance (step 3), not of what fits.
Ported 13 Dec: the logic now lives in physics.matter.bracket.nests, nucleon_sets, named_quark_triples, quark_triples (tests in tests/test_nucleon_force.py).
