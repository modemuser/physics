# Predicted before the first run (28 Nov 2026), run 1348: are the put-in choices one choice?

Searched first: registry find / seen.py on "orbit stabiliser Weyl", "alike choices frame": the map holds CRY-016, -022,
-024, -028, -031, -036, -012 (the choices), CRY-036 (all 240 roots one family: (g) is a label), CRY-024 (135 frames, 3 aligned).
No record counts orbits of the choices under the mirrors together. The tower's calculator (tower/) is used.

Group: W = all products of the eight node mirrors, order 696,729,600 (to be confirmed with an exact Schreier-Sims count, not enumerated).
Objects: (a) colour A2 of nodes 1,3 with weak A1 of node 2; (b) the five wires of storey 5 cut into colour three, one, one;
(c) the 8-wire frame; (d) the sixteen = upper half of slab 6; (e) hypercharge as vector, reading A and reading B;
(f) the day shift (the top root); (g) the root alpha_1 (and its line).
The chain = the flag S1 < ... < S8 of storeys as sets of roots (a chain of subsystems, so sign-blind: minus one keeps it).

Predictions (ours, adopted as mine, plus mine):
1. Orbit sizes under W: (c) 135 frames (one orbit); (g) 240 roots; (f) 240; (d) a few tens of thousands; (a) tens of thousands; (b) hundreds of thousands.
2. After the chain: (a), (b), (e) fixed outright up to the overall sign; (c) 3 frames; (d) 2 (the sixteen and its mirror);
   (f) 240 open; (g) 2 (a root and its opposite).
3. Mine: the chain's stabiliser is small (order a power of two times a small number, under 10^4), and (e) reading B
   (the coefficient on node 4) will NOT be fixed by the flag alone, because a flag of subsystems does not name the simple root of node 4
   inside slab 4 (12 roots); reading A (a direction inside storey 4) will be fixed. If so, the "(e) fixed outright" is wrong in part.
4. No single further choice fixes all of (c), (d), (f). Fixing (g) alone leaves most of them open.
5. Verdict: "in part": the chain carries (a), (b), (e-A); frame, sixteen's side, day, and the sign of the chi stay.
Method: orbit by breadth first search where the orbit is under about 1.5 million; elsewhere orbit = |W| / |stabiliser| with the stabiliser
by Schreier generators checked against the order by an exact permutation-group count (sympy) on the 240 roots. One round; no remainder chased.
