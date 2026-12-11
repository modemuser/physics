# Run 1992: the E14 frame read on four of its six links (7 Dec 2026)

**Question.** A body we know has four links (E12). Take run 1990's E14 frame (six links, chain 5,6,7,8,0, day sums -1,
b = m + y) and read it on four of the six links; what is the four-link part, and what is left on the other two?
Control: E13, four of five links.

**Searched first.** `registry.py find` ("four of six links", "remainder on two links", "E14 frame on four links", "frame
restricted to four links": 0 records each) and `seen.py` ("E14 six links four", "remainder links generations lepton down":
0 lines). Built on CRY-1734, 1741 (E12 frame), 1745, 1747 (ring of five), 1752, 1754 (run 1990). Nothing on file reads a
frame on fewer links than the storey has. Run 1990's setup code is copied (chain turns, the eight charge forms, labels).

**Tested** (`run.py`, exact integers/Fractions/sympy; `out.txt`; `src/python/physics/` read-only). Link forms f_i(a) = <a, d_i>, d_i =
C_k^-i b (k = 6: chain 5,6,7,8,0; k = 5: chain 6,7,8,0; k = 4: chain 7,8,0 for E12). Subset S of four links, remainder R
the other links. Four-link part: T4 = sum_S f_i, s4_i = f_i - T4/4, m4^2 = T4^2 - sum_S f_i^2 = (3/4) T4^2 - |s4|^2 (all 240
roots). Remainder: T_R = sum_R f_j, m_R^2 = T_R^2 - sum_R f_j^2 (= 2 f_j f_l on two links). Exact identity (asserted,
240 roots, all subsets): m6^2 = m4^2 + m_R^2 + 2 T4 T_R. Charge forms decomposed on (Y, T3, p1, p3, B-L, c6, c7, c8)
(unique; verified on all 240 roots). Rotation: f_i(Ca) = f_(i+1)(a), so S and S+1 are the same set of statistics on
C-moved roots (checked: one set of label-free statistics per class). The 15 subsets fall in three classes by the distance
of the omitted pair (1: six subsets, 2: six, 3: three); E13's five subsets are one class. Labels: older (colour on nodes
1, 3) unless 'tick' is said; the frames are the same vectors in both labellings.

## Results (STRUCTURE unless marked READING)

**(1) The four-link part is not the E12 frame, for any of the 15 choices.**
- Gram of the six vectors d_i by lag: (30, 15, 6, 3, 6, 15) at E14 (= 25/2 + (35/2, 5/2, -13/2, -19/2, -13/2, 5/2));
  E12: (30, 24, 22, 24); E13: (30, 20, 15, 15, 20). No four of the six reproduce E12's Gram (checked over all orderings,
  15 of 15 False; same for E13). Only <b,b> = 30 is shared.
- Lengths: own-time vector |m4|^2 (E12: 25) and spatial parts |y_i|^2 (E12: 5, each of the four): E14 four consecutive
  links (omitted pair adjacent, six subsets): 15 and (18, 12, 12, 18) or a rotation of it; omitted pair at distance 2
  (six subsets): 111/8 and (123/8, 99/8, 123/8, 171/8) up to rotation; distance 3 (three subsets): 27/2 and 33/2 each.
  E13: 165/8 and (85/8, 65/8, 65/8, 85/8). So the four-link spatial parts at E14 have unequal lengths for 12 of 15 subsets.
- Ladders (F, F+1, F+2, F+3 on the four links): E12 128 roots; E14: 36 roots for the six consecutive choices (24, 36, 12
  of them matter roots by subset) and none for the other nine; E13: 60 (matter roots 30 to 60). Kinds of the 240 roots
  on four links: E14 consecutive: 134 time-like, 102 space-like, 4 null; others 140/96/4 or 152/88/0; E13 150/86/4.
  m4^2 = (3/4) T4^2 - |s4|^2 holds, but |s4|^2 takes 12 to 13 values on the 240 roots; (3/4) T^2 - 5 does not hold.
- Number of roots where the four-link frame equals E12's as a set: 8 to 42 of 240 (coincidences; no pattern).
- Own time of the four-link part (older labels): for the
  consecutive choice S = (0,1,2,3): T4 = 2Y - 12 T3 - 8(p1+p3) + (1/2)(B-L) + (3/2) c6 + 2 c7 - 4 c8 (E12: -(4Y + 12 T3 +
  8(p1+p3) + 10(B-L))). The common part is -12 T3 - 8 (p1 + p3); Y has coefficient +2 or -4; the B-L and generation terms
  vary with S (all 15 formulas in out.txt). **Unlike E12 and unlike the six-link T6 = -(18 T3 + 12 (p1+p3)), T4 has
  generation terms for every choice.** READING: the four-link part is a different thing than the E12 body; what is
  generation-free is only the sum over all six links.

**(2) The remainder, as a function of the charges.**
- T_R = T6 - T4, so its generation term is minus that of T4. Its charge part: T_R = -2Y - 6 T3 - 4(p1+p3) + (B-L and
  generation terms) when link 1 is in S, +4Y - 6 T3 - 4 (p1+p3) + ... when link 1 is in R (link 1 is the one with Y
  coefficient +5; the other five have -1). So the remainder contains weak isospin and colour exactly as a half of T6 and
  hypercharge, B-L and the generation forms in an S-dependent way; each link form f_j = -Y - 3 T3 - 2 (p1+p3) + [(+5
  Y for j = 1)] + c_j (B-L) + g_j . (c6, c7, c8), with c_j in {-5/2, -1, 1/2, 2, 7/2} and g_j from the chain.
- **Generations.** Every one of the 16 states of each generation has remainder (f_j, f_l) with FOUR distinct values over
  the four generations, for all 15 subsets (min = max = 4 for 'pair'). The single number T_R tells all four apart for
  6 of 15 subsets (S = 0123, 0124, 0125, 0345, 1345, 2345) and three values for the other nine; m_R^2 separates 2 to 4. Offsets of T4 over generations 1..4 relative to generation 1 (state e), and
  T_R minus them: (0, 2, -2, -6), (0, -4, -2, -6), (0, -4, -8, -6), (0, 2, 4, 6), (0, 2, 4, 0), (0, -4, -2, 0), (0, 2, -2, 0)
  by subset (sizes 2 to 8; table in out.txt). E13 control: the remainder is ONE link f_j and takes four distinct values
  over the four generations for every state and every choice (e: 4, 3, 2, 6 for omit link 4; offsets 1, 2, -2).
  The reason is the one line of run 1990 turned round: the day sum of ONE link has the generation forms in it (b has day
  sum -1 on alpha_6, 7, 8; copies 1 to 4 give -1, -2, -3, +6); only the sum over all links is blind.
- **Lepton against down quark.** In the remainder (and in the four-link part) the sets of values for lepton (e, nu) and for
  down (d) are disjoint at every generation for every choice at E14 (also e^c, nu^c against d^c), and e against d is
  disjoint at E13; only nu against d overlaps at E13 (one value per generation). The difference is carried by the
  charges: lepton minus down is a fixed linear form (Y, B-L, colour). **The remainder does NOT tell lepton from down in
  the one place where it matters:** the joining root of a lepton triple (e_i, e^c_j, h) is the same root as that of the
  down triple (asserted, 96 triples, 6 roots per kind), so remainder(h) and the four-link part of h are equal for both
  kinds; lepton and down differ only on the sides. Joining root by unordered pair of generations, (T4, m4^2 | T_R, m_R^2),
  E14 S = (0,1,2,3): (1,2) (-12, 90 | 3, 0); (1,3) (-8, 30 | -1, -4); (1,4) (-4, -6 | -5, 8); (2,3) (-10, 66 | 1, -4);
  (2,4) (-6, 18 | -3, 0); (3,4) (-2, -6 | -7, 20): six different values for six pairs (so the remainder reads the
  generation PAIR of a joining root); for 4 of the 15 subsets all six differ, for the others 3 to 5 (table in out.txt);
  E13: six for omit link 4 and for omit link 2. Ratios of |m^2| among them are of order 1 to 20 (90 / -6); no hierarchy.
- **The tick's labels** (reading A; places 1,2,3,4,X): the remainder is not a function of (kind, charge, class of colour,
  places) (50 groups; the six states of Q at one place give 6 values, three colours times two); L and d^c at the same
  pair of places have disjoint remainder sets for every pair of places and every choice; e^c (one state per place) has
  five different remainders on the five places (E13: -4, -5, -6, -2, -3 for places 1, 2, 3, 4, X: a descent of 1
  mod 5 as an observation, not a rule: E14 gives (0,-3), (-2,-4), (-4,-5), (-2,-1), (2,-2)), so a remainder tells the
  place of a lepton right-hander; it is not a clock (3).

**(3) The ring of five (CRY-1745, CRY-1747).** The tick's forces c_i (rank 4) and the ring c'_a (rank 4) are
perpendicular and span E8; each link form d_i has |d|^2 = 30 and splits into force and ring parts: E14, omit (4,5): link 4:
46/5 + 104/5, link 5: 20 + 10; omit (3,5): link 3: 24/5 + 126/5, link 5: 20 + 10; omit (2,5): link 2: 46/5 + 104/5, link 5:
20 + 10; E13 omit 4: 20 + 10. The ring part is in the span of the five B5_j (CRY-1745) (checked). The sum of the two
remainder links: |.|^2 = 90, 72, 66 with ring parts 234/5, 176/5, 74/5. The day vector b itself has ring part 0 (all in the
forces: b is a force vector, the ring sees the day only through the turn). Not a clock: f_j(W a) - f_j(a) over the 50
single-place states takes 5 to 9 different values (-6 .. 11) and all residues mod 5; so the remainder does not advance by
one step of the ring with the tick. No Z_m phase relation found (not tested beyond this).

**(4) E13 control.** As above: the four-link part differs from E12 (Gram (30, 20, 15, 15), |m4|^2 = 165/8, ladders 60), and
the single-link remainder has the generation in it (4 values for every state), T_R offsets (-1, -2, +2) for omit link 4.

## Predictions: held and failed
Held: (1) no four-link choice reproduces E12 (Gram, lengths, own-time formula); the 128 ladders are lost (36 for six
choices, none for nine); m4^2 is not (3/4) T^2 - 5. (2) own time of the four-link part and of the remainder carries the
generation (the day sum of one link does); lepton and down differ in the remainder only through charges and are the same in
the joining root. (3) the tick's remainder differs for L and d^c at the same places. (5) E13 the same.
FAILED / not foreseen: (a) 'collisions between generations possible': none in the PAIR (f_j, f_l): four values for every
state at every subset; collisions appear only in single numbers (T_R separates 4 for 6 of 15 subsets). (b) ring of five:
I expected a small overlap with the ring forms; the ring part of a link form is 10 to 126/5 of 30 (a third to over two
thirds). The 'no clock' held. (c) not foreseen: the joining root's remainder separates the six generation pairs in 4 of
15 subsets; spatial parts of the four-link part have equal lengths 33/2 for omitted pair at distance 3; the class
counts 6, 6, 3; e^c separates the five places.
**Slips.** None crashing. An early class check compared label-dependent counts and printed False; replaced by label-free
statistics (part 4: one set per class). 'span of all rings' has rank 8 (the whole space) and so says nothing; not used.
**Limits.** One labelling of frames (the older day vector and the older chain); the order of the factors of the turn (first
node first) and which link carries which power fixed; only the older generations (raw copies); no mass is claimed; the
'tick's' reading is reading A only. Rotation classes are classes of statistics: reflections of the chain (i -> -i) not
tested as symmetries of the roots. No Lean. Measured values: none used.
**New relative to:** CRY-1754 (run 1990 read all k links; here four of six and four of five, never on file), CRY-1734 /
CRY-1741 (the E12 frame: here shown not reproduced as a part of E13 or E14 by any choice), CRY-1752 (rings and links: the
ring/force split of the remainder), CRY-1745 / 1747 (ring of five: the remainder is not a clock).
