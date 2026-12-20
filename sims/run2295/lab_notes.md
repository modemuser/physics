# Run 2295: the families on a ring: the ring of nine, and the generations' turn of three
Searched: CRY-1171 (Koide's form for three generations on every third of nine objects at E12, phase 2/9 if a step
between generations is one tick), run 1922 (2/9 is a squared length, never a phase of a rational vector), the code:
physics.tick ring_of_nine (R9 = the nine reflections but s_2, order 9, rings {9: 26, 3: 2}; tick = R9 s_2),
turn_of_three (P = s_7 s_8, order 3, "the turn of three on the generations", CRY-809), turn_of_four (C4, the four
copies), physics.hinge.koide_sqrt_masses.
Looked before predicting (no run): R9 and R9^3 do not carry an electron's root to an electron's in either reading
(the ring of nine scrambles labels, as the tick does, CRY-961). The turn of three P does: in the old labels it cycles
the copies 1 -> 2 -> 3 -> 1 for e and for -e^c alike, fixes copy 4, and maps the twelve neutral Higgs roots to
themselves. So the families' ring is P's ring of three, plus a fourth copy that P fixes.
Tested: the old-label day mass matrix D(delta) = sum_t e^(i delta t) W^(30 - t) M W^t, block e -> -e^c (4 x 4), M the
corners with all twelve neutral Higgs roots (signed), plain and with the lens's wave (run 2291); delta the observer's
turn per tick (run 2293). (1) Does D commute with P? (2) On copies 1-3: the circulant's c0, c1, c2 and the masses
|c0 + c1 w^k + c2 w^(2k)|; Koide's ratio Q = sum m / (sum sqrt m)^2 (2/3 for the leptons). (3) The coupling to copy 4.
Predictions: (1) yes, P maps vacuum to vacuum and e to e (if the tick spoils it, say how much). (2) delta = 0: real
circulant, k = +-1 degenerate: the persistent heavy pair of runs 2288-2294 is P's pair +-1. delta != 0 splits them
into Koide's form; Q not 2/3 in general. (3) copy 4 couples only to the k = 0 mode.

## Results (`out.txt`, ~4 min)
- The ring of nine: R9 and R9^3 do not carry an electron's root to an electron's in either reading (found while
  looking, before the predictions). The families are not on the ring of nine as it acts on roots.
- Prediction (1) FAILED, in two places:
  - the tick does not commute with the turn of three: P W != W P on 168 of the 240 roots (the commutator has order 3);
  - the corners: P commutes with the unsigned corners (the vacuum maps to itself), but flips the sign of 256 of the 672
    signed corner entries: the sign cocycle eps is not invariant under P (the lift of a Weyl element to signs, the same
    put-in that run 2282 left out for the tick).
- So the day's mass matrix is far from a circulant on copies 1-3 (deviation as large as the entries, 0.2-3 against
  entries of order 1); the circulant numbers and Q printed in out.txt are not meaningful and are not read. Koide's form
  does not arise from the day in the old labels.
- The masses themselves (copies 1-3 only, heaviest/each) with the observer's turn: plain delta = 2/9: 1 : 1.16 : 15.6;
  lens 1 : 1.11 : 130; scanning delta (guide only), the closest to the leptons: lens delta = 5.24: 1 : 16.7 : 841,
  plain delta = 4.82: 1 : 2.8 : 611. Not used: delta is scanned, and the two heaviest of the lens version stay within
  1.0-1.4 of each other at the marked angles.
## Verdict
The generations' turn of three is not a symmetry of the day: time (the tick) and the signs of the corners both break
it. That is why every version since run 2288 gave the families no ring structure to work with, and why Koide's
circulant cannot come out of one E8's day. Where a circulant could come from: a turn of three that commutes with the
tick (it would have to lie in the tick's centralizer, W's own powers W^10, order 3), or the lift of P to signs.
Lead: W^10 is the tick's own turn of three (order 3, commutes with W by construction): test whether it maps a family
to a family.
- Lead checked at once and FAILED: W^10 does not map a family to a family either (e_4 -> e_4, e_1 -> e_1, but e_2 ->
  -u, e_3 -> a leptoquark root).
- What time does tell apart: the four copies of the electron lie on tick rings of different lengths: e_1: 5, e_2: 6,
  e_4: 10, e_3: 15 (partners -e^c_2: 10, -e^c_4: 6, -e^c_1 and -e^c_3: 15). A copy's period is a property of its whole
  ring, kept by time, and it is not symmetric between copies. Lead: a family read from its ring (period, day sum), not
  from a root's label, which the tick does not keep (CRY-961).
