# Run 1356: a day of 30 ticks on a frame's 240 numbers (28 Nov)

## Searched first
registry find / seen.py on "day of 30 ticks", "turn of 30", "240 amounts", "coil harmonics": the box 3 of what-a-frame-holds (unchecked), HubArms (turn = hub mirror after three commuting arm turns, orders 2, 3, 5), Time (a tick as day and tick within the day), run 1351 (five kinds 1, 8, 35, 84, 112, computed). Nothing already answers what the turn does to the amounts.

## Tested
E8's turn (hub mirror after turn2, turn3, turn5, node order as tower/e8.py) as a permutation of the 240 roots acting on amounts; the arm turns, hub mirror and place rule (minus the mirror in (1,3,3,5,4,3,2,1)) likewise. Five kinds: eigenspaces of the pairing scheme (exact integer projectors, P squared = P and traces = sizes checked in integers). Character values exact rationals; eigen multiplicities by Fourier sum (floats only for the final rounding, each checked integral to 1e-9; sums equal kind sizes). Vector of eight: characteristic polynomial by sympy, exact. No random numbers.

## Predicted before
See predicted.md (saved before the first run).

## Results (computed, run 1356)
1. The turn has 8 cycles of 30 on the 240 roots; exact order 30. Amounts kept by d ticks: 8d (8, 16, 24, 40, 48, 80, 120, 240 for d = 1, 2, 3, 5, 6, 10, 15, 30). Every harmonic e = 0..29 holds exactly 8 amounts of the 240 (240 = 30 x 8).
2. Sum of roots in each of the 8 cycles: nought, all 8 checked. The 8 numbers kept by a tick are therefore NOT the wire amounts. Kinds of the kept 8: 1 (kind 1) + 3 (kind 35) + 4 (kind 84) = 8; none from the kind of size 8, none from 112.
3. Kind of size 8 (odd, the moment's kind): eigenvalues of the turn are the eight primitive 30th roots, exponents 1, 7, 11, 13, 17, 19, 23, 29, each once; characteristic polynomial on the vector of eight is exactly the 30th cyclotomic polynomial x^8+x^7-x^5-x^4-x^3+x+1. So wire amounts never stay and fall into four planes turned by 1, 7, 11, 13 thirtieths of a turn (and 29, 23, 19, 17 their opposites). T^15 = minus the identity on them.
4. Other kinds: 112 (odd): odd exponents only, 7 or 8 times each (7 at 1,7,11,13,17,19,23,29; 8 at 3,5,9,15,21,25,27); 84, 35 (even): even exponents only, with exponent 0 4 and 3 times; 1: exponent 0 once. (Per kind table in results.json.)
5. Arm turns: arm2 (order 2): 126 roots fixed, 57 two-cycles (183 amounts kept); arm3: 72 fixed, 56 three-cycles (128 kept); arm5: 20 fixed, 44 five-cycles (64 kept); hub mirror: 126 fixed, 57 pairs (183). Fixed amounts by kind (8, 112, 84, 35, 1): arm2 7, 84, 63, 28, 1; arm3 6, 58, 42, 21, 1; arm5 4, 28, 20, 11, 1; hub 7, 84, 63, 28, 1. The three arms together (no hub) keep, by kind (8, 112, 84, 35, 1): 1, 10, 7, 4, 1; cycle lengths 2:1, 3:2, 5:6, 6:2, 10:4, 15:6, 30:2 (total 24 cycles kept); with the hub on, all 8 cycles become length 30.
6. Place rule: 2 roots fixed, 119 two-cycles, so 121 amounts kept; by kind (8, 112, 84, 35, 1): 1, 28, 63, 28, 1. It does NOT commute with the turn (fails on 180 of the 240 roots), does not invert it (R T R is not T^-1), and R times T has order 20 on the roots. The hub mirror does not commute with the turn either.
7. Day candidates, see the hand-back.

## Slips
My prediction items 6 and 7 were loosely worded (item 7 wrote "2 fixed, 119 pairs?"): the result is exactly that; item 6 predicted nothing. The brief's prediction of the first harmonic as "four complex numbers" was the wrong target: the first harmonic of the 240 holds 8 complex amounts, only 1 of them from the wire kind (the other 7 from the 112); the wire amounts need all four harmonics 1, 7, 11, 13.

## Limits
Amounts on roots moved by the turn is the reading of what-a-frame-holds (unchecked); that the machine applies E8's turn to a frame's amounts once a tick is not shown. One choice of Coxeter element (all are conjugate; the kinds' eigen tables do not depend on which). The Fourier multiplicities used floats for final rounding (checked integral; sums = sizes; agree with the exact fixed-space dimensions at the divisors). Not Lean.

## What it is and is not
Computed on the 240 roots of E8 with the tower's node order; not a derivation from bits and ticks. It ties the old map's wire amounts to the 30-fold turn as the primitive part (four planes), and shows what a day can keep is a different 8 numbers.
