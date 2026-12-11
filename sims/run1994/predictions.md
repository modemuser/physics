# Run 1994: predictions (closed before any computation of this run)

Question: the modem sits at n - 9 = 0. Is there an instance of it at each return (E13, E18, E25, E38)? Do generations
looked for at E14 (which keeps the ring of five) have to pass through E13's instance?

Searched first: `registry.py find` and `seen.py` with 'modem E13', 'Coxeter cyclotomic carrier', 'second modem',
'ring of eight', 'Phi_8 pocket generations', 'period 8 E13': no record on a modem above E9 or on what E13's part of period 8
reads of an E8 root. On file and built on: CRY-534 (E13's Phi_8 pocket: positive 4-space, Gram det 196, rank one over
Z[zeta_8], meets E8 in 0, node-6 coordinate 0), CRY-328 (the ladder 9, 13, 18, 25, 38 in Lean), CRY-1649, CRY-1652 (thirty bits
= steady + carriers 2, 3, 5; mean square = v^2 + r), CRY-1745, CRY-1747 (ring of five separates places), CRY-1752 (rule
d | n - 9), CRY-1753 (returns), CRY-1754 (frames above twelve). ('ring of eight' finds only old-map records on an eight-slot
box: BOT-231, BOT-239, WAL-153; not the same thing.)

Element: c_n = the tick (standard order 4,2,3,5,1,6,7,8,0) then s_10 .. s_n, on E_n = E8 + links (run 1989's set-up).

## 1. An instance at E_n
P1.1 The whole sequence <c_n^t a, x> for a lattice reader x (theta, node 9, a link) is whole numbers but NOT periodic (the
     other factor has a root outside the circle); its periodic part is a rational projection and I expect it is NOT whole
     numbers in general (denominators dividing something like 14 at E13, since the pocket's determinant is 196). Not sure of
     the denominator.
P1.2 Readers taken in the pocket lattice V8 = E13 cut ker(c^4 + 1) give exactly periodic whole bits, period 8, with
     g_(t+4) = -g_t: so only four independent whole numbers per root.
P1.3 There is NO steady part at E13, E14, E12, E15: the polynomial has no factor x - 1 (Phi_1 only at E9), so the sum over a
     period is zero for every root and every reader; the vector analogous to b is 0, norm 0. This is the main difference from E9.
     So the counts analogous to (E, Q) are symmetric: as many +bits as -bits; E = number of zero bits.
P1.4 An energy rule holds as plain Parseval: mean square over 8 ticks = (1/2) sum over the two planes of |a_i|^2 |x_i|^2;
     it is rational of the form |P8 a|^2 |P8 x|^2 / 4 only if the reader has equal parts in the two planes (as theta has in
     the ring of five at E9). I guess the natural readers do NOT all have equal parts (so sqrt 2 can enter). Do not know.
P1.5 Every E8 root has a nonzero part in the Phi_8 space at E13 (guess; V meets E8 in 0 but E8 projects onto it). The Phi_2
     line at E13 has E8 part in the tick's ring of two (CRY-1752); the Phi_8 space has E8 part of rank 4, a mixture of rings
     (not one ring).
P1.6 Verdict I expect: 'a modem at E13' is half a fact: carriers of period 8 (and 2), whole only for readers in the pocket,
     an energy rule; no steady part, no day sum, no translation (no stack). So a demodulator without a count.

## 2. What E13's instance sees
P2.1 Older labels: CRY-534 says the pocket lives on nodes 1..5 (D5) and 7.. (A7); the D5 of nodes 1..5 is the older labels'
     one-generation SO(10) and nodes 7, 8 are generation nodes. So I expect the reading is a sum of a charge part (a form on D5:
     Y, T3, colour, B-L) and a generation part (through nodes 7, 8 and node 9), i.e. it DOES tell older-label generations apart,
     additively (charge + generation), not blind.
P2.2 Tick's places: the E8 part is a mixture of rings, so it will depend on the place, but not be a clean function of place.
P2.3 Lepton against down quark: I expect it tells them apart only through the charge part (Y, colour), the same shift in every
     generation; i.e. no generation-dependent lepton/down difference (the forms are linear). Linear forms cannot do otherwise;
     the squares (energies) can.

## 3. E14 through E13
P3.1 Reproduce: E14's Phi_5 space has E8 part purely in the tick's ring of five (CRY-1752).
P3.2 The Phi_5 space of E14 and the Phi_8 + Phi_2 space of E13 are NOT orthogonal and NOT nested: cross Gram of full rank
     (4) with cosines of principal angles strictly between 0 and 1. Do not know the numbers.
P3.3 Reading through E13 then E14's ring of five: values on the places differ from E14's alone but are spread of order one
     (ratios below about 20), no hierarchy. A guess from CRY-1745, CRY-1754.

## Opinion before running
'A modem at every return' will turn out a naming for the full device (steady part + three carriers + projection is E9's only,
again at E39), with one true common part: each return has its own carrier of its own period.
