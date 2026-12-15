# Run 2600: trinification in the fused hour: E9's node breaks it, three families as E8 > E6 x SU(3), equal couplings

The owner, 15 Dec: "put this into code". Run 2599 (CRY-NEW-417) left two leads: (1) a Coxeter element c* whose hour
c*^10 = w is four turns of three at once on four orthogonal A2s (colour, family, SU(3)_L, SU(3)_R): trinification with a
family SU(3); (2) the tick's hour W^10 turns colour only (Phi_1^6 Phi_3). Here both become tests, and a failure is a result.

Code: `physics/machine/trinification.py`, tests `physics/tests/machine/test_trinification.py` (both new; names checked
free with ls). Imports `physics.machine.two_ticks` (run 2599), `physics.particles`, `physics.e8`,
`physics.modem.unification`. No existing module edited.

## Searched first

- `registry.py find trinification`: CRY-1098 (batch 12: 11200 sets of four orthogonal A2 in E8, each gives
  248 = 32 + 8 x 27, the 216 roots in four conjugate pairs 27 + 27bar; in the OLD labels exactly one set holds the old
  colour and the old family A2; neither turn keeps any set), CRY-1123 (Lean, one quad: 24 + 8 x 27 by residues mod 3),
  CRY-NEW-417 (run 2599).
- `find E6 family SU(3)`: 0 records. `find E6 27 family`: MAT-145 (proven, tower node order: 240 = 72 + 6 + 81 + 81,
  the turn s_8 after s_theta carries three blocks of 27), MAT-149 (lead: four commuting A2s of E8, the 62208 symmetries
  keeping them permute them in all 24 ways; colour and family told apart only by the node order), CRY-558 (A2 = E6-perp
  is the family SU(3) in the repo's old reading; 27 = 16 + 10 + 1), CRY-2091 (Bars and Guenaydin: E8 > E6 x SU(3)_F
  by the turn of three s_7 s_8; the fourth sixteen inside E6's adjoint; index 3 for every SM kind on (27,3)).
- `find three generations`: 80 records; the relevant ones MAT-053 (three put in), MAT-086 (why three, open), CRY-122,
  CRY-232, CRY-295, CRY-852 (the copies of the old labels).
- `seen.py trinification family SU3` and `seen.py four A2 colour family conjugate`: the same records, plus CRY-1054
  (colour and family not exchanged between the two OLD readings) and HL-09.

New relative to these: everything here is in the ONE label set of 12 Dec (particles: forces CS5, ring CSB5; family = ring
place j, k0 = 0 set aside), where 2599 found colour (the gluons) and family (ring roots on places 1, 2, 3) orthogonal.
CRY-1098 and MAT-145/149 used the retired labels (or the tower's node order). New: the one-reflection step from the
trinification hour to the tick's hour (probe A), the 27 of one family in the current labels with its trinification
content, the symmetries of the quad that also commute with the hour w, whether c* itself moves the quad, and the
fused-point weak angle as a law of g_L/g_R (probe C).

## Predictions (written before computing)

A. E9's node breaks the trinification hour.
  A1. Of the 120 s_r c*, exactly 15 lie in the tick's class (Phi_1 Phi_2 Phi_3 Phi_5), as for c' (2599); they are one
      ring of c* (30 roots, r and -r), because s_{c^k r} c = c^k (s_r c) c^-k. So "r = E9's node up to the stabiliser"
      holds in the form: r = g theta up to <c*> (g the isometry with c* = g c' g^-1). Exact.
  A2. The fifteen hours (s_r c*)^10 are FIVE distinct elements (r and c*^5 r give the same hour), each Phi_1^6 Phi_3,
      each turning one A2; the five A2s are an orbit of c*.
  A3. The claim (one reflection takes the four turns to colour alone): I expect it to hold for 3 of the 15 (one hour of
      the five), and that hour to equal the colour turn t_c of w exactly, w = t_c t_f t_R t_L; the other twelve turn A2s
      outside the quad. Uncertain: it depends on whether c* (as 2599 built it) carries W's gluons onto the frame's
      colour. If none of the five hours turns a quad A2, the claim FAILS for c*.
  A4. The root r is not +-theta itself in the package's labels (c* is not c').
  A5. h_Y lies in span(L, R) (exact: Y vanishes on gluons and on ring roots). With |h_T3|^2 as unit, h_Y = y_L + y_R
      with |y_L|^2 = 1/3, |y_R|^2 = 4/3 (trinification's Y = T8_L/sqrt3 + 2 T8_R'/sqrt3), so 1/k = 5/3.
  A6. The steady direction of s_r c* (its fixed vector) is orthogonal to the turned A2; it is NOT h_Y (no reason for c*).

B. Three families from E8 > E6 x SU(3).
  B1. The roots orthogonal to the family A2 are 72 and form E6 (rank 6, one component, Cartan determinant 3).
  B2. 240 = 72 + 6 + 81 + 81, by the projection onto the family plane: 0 (E6), a root (the family A2), a weight of the
      3 (81 = 27 x 3) or of the 3bar.
  B3. Each family j = 1, 2, 3 (k0 = 0): its fifteen left roots (Q, u^c, e^c at place j; d^c, L on {0, j}) all lie in
      one weight lambda_j of the 3, the three families on the three weights; the 27 of lambda_j holds the fifteen, two
      ring roots (places j-0 and j-4) and ten more (a d-like triplet pair and L-like doublet pair on pairs with place 4).
      Under colour, L, R it splits 9 + 9 + 9, each nine nonzero on exactly two of the three: (3,3b,1) + (1,3,3b) +
      (3b,1,3).
  B4. The quad's symmetries in W(E8) (whole-number isometries) realise all 24 permutations of the four A2s, 2592 each
      (62208 in all, MAT-149); those commuting with w are 1/16 of them (3888), again all 24 permutations (the A2
      reflections fix each orientation independently). So colour and family are swapped by an element commuting with
      the hour, and the three families are the same three as the three colours.
  B5. c* does NOT keep the quad (the quad's stabiliser has order 2^6 3^5, no factor five; c* has order 30). No power of
      c* permutes the four A2s other than c*^10 = w, c*^15 = -1, c*^5 = -w^-1, which keep each one.
  B6. "Why three" reduces to: three is the dimension of A2's smallest representation, the number of weights lambda_j;
      whichever of the four A2s is the family, E6 is its centraliser and the 162 are (27,3) + (27b,3b). What stays put
      in: which of the four A2s the labels call family (the tick's labels; the quad is symmetric).

C. Equal couplings at the fused point.
  C1. No power of c* cycles colour -> L -> R (B5). An element of the centraliser of w fixing the family A2 and cycling
      colour -> L -> R exists (B4). With it the three couplings are equal at the fused point.
  C2. sin^2 theta_W = 1/(1 + (|y_L|^2 + |y_R|^2 g_L^2/g_R^2)/|h_T3|^2), which at g_L = g_R is k/(1 + k) with
      k = |h_T3|^2/|h_Y|^2 = modem.unification.hypercharge_normalisation() = 3/5, so 3/8: the published value (Georgi and
      Glashow 1974; for trinification de Rujula, Georgi, Glashow 1984). Exact.

## Results (tests/machine/test_trinification.py, 15 tests, all pass, about 8 s)

Test first: the test file was written and run before the module existed (ImportError, red); the module followed.

### A. One reflection from the fused clock

- NEW, exact: the tick's hour is the fused hour's colour turn, W^10 = t_colour, so
      w = c*^10 = W^10 t_family t_right t_weak.
  The tick's hour and the fused hour differ by the three other turns of three.
- A1 HELD: 15 of the 120 s_r c* lie in the tick's class; with their opposites the 30 roots are one ring of c*.
- A4 FAILED: theta itself is one of the fifteen (s_theta c* is in the tick's class), but its hour turns the A2
  {Q, Q, Qbar, Qbar, d, d^c}, not colour.
- A2 FAILED: the fifteen hours (s_r c*)^10 are fifteen different elements (Phi_1^6 Phi_3 each, one A2 each), not five:
  conjugating by c*^5 = -w^-1 moves an A2 that w does not keep.
- A3 FAILED, and this is the probe's result: none of the fifteen turned A2 is one of the quad's four; none is even among
  the 40 A2 that w keeps. So one reflection never takes the four turns to colour alone. It holds for every Coxeter
  element: every c with c^10 = w is h c* h^-1 with h in C(w) (both counts are |C(w)|/|C(c*)|), and the property is
  kept by that conjugation (checked for h = t_family and for a C(w) element cycling colour -> weak -> right); every
  pair (c, c^10) is conjugate to (c*, w), and the 128 Coxeter elements of node orders were checked directly: no
  tick-class neighbour's hour turns an A2 kept by c^10. The tick's own pair shows it: W = s_theta c', W^10 turns the
  gluons, and the gluons' A2 is not among the 40 A2 kept by c'^10.
  In words: the tick and the fused clock are one reflection apart (W = s_theta c'), and the tick's hour is one of the
  four turns of SOME fused hour (w above), but never of the hour of the Coxeter element it is one reflection from.
- A5 HELD: h_Y has no colour or family part; in units of |h_T3|^2, |Y_weak|^2 = 1/3, |Y_right|^2 = 4/3, sum 5/3 = 1/k;
  T3 lies in the weak A2 alone.
- A6 HELD: none of the fifteen steady directions is h_Y.

### B. Three families

- B1 HELD: the 72 roots orthogonal to the family A2 are one component of rank 6: E6.
- B2 HELD: projections onto the family plane give 72 + 6 x 1 + 6 x 27 (240 = 72 + 6 + 81 + 81).
- B3 HELD: family j's fifteen left roots share one weight lambda_j of the 3, its right roots -lambda_j; three different
  weights. 27_j (family 1 shown): Q(1) 6, u^c(1) 3, e^c(1) 1, d^c{0,1} 3, L{0,1} 2 (the fifteen), ring {0,1} and
  {1,4} (two), d^c{1,4} 3, L{1,4} 2, d{2,3} 3, Lbar{2,3} 2. Under (colour, weak, right):
      (3, 3bar, 1) = Q + d (9),   (3bar, 1, 3) = d^c 6 + u^c 3 (9),   (1, 3, 3bar) = L 4, Lbar 2, ring 2, e^c 1 (9).
  The ten beyond the sixteen sit on the place pairs {1,4} and {2,3}: the other two families' pair and the Higgs place.
- B4 HELD exactly: 2592 whole-number isometries for each of the 24 permutations of the quad (62208), of which 162 each
  commute with w (3888). Colour and family are swapped by elements commuting with the hour (6 of the 162 are
  involutions).
- B5 HELD: c*^k keeps the quad only for k = 5, 10, 15, 20, 25, each A2 to itself; c*^5 = -w^-1.
- B6, what "why three" reduces to (as the tests hold it): the families are the three weights of the 3 of the family
  A2 in E8 > E6 x SU(3), and that A2 is interchangeable with colour (and with weak and right) by elements of W(E8)
  commuting with the fused hour: three families and three colours are the same three. What stays: which of the four
  A2 is the family. In the labels it is the ring roots on places 1, 2, 3, the ring of five less the pair {0, 4} that
  goes into weak and right; the quad does not single it out.

### C. Equal couplings

- C1 HELD: no power of c* cycles colour -> weak -> right; 162 elements commuting with w do (keeping the family A2),
  27 of them of order three.
- C2 HELD, exact: sin^2 theta_W = |T3|^2/(|T3|^2 + |Y_weak|^2 + |Y_right|^2 g_L^2/g_R^2) = 1/(1 + 1/3 + (4/3) g_L^2/g_R^2),
  at g_L = g_R k/(1 + k) = 3/8 with k = modem.unification.hypercharge_normalisation() = 3/5: the published value
  (Georgi and Glashow 1974; de Rujula, Georgi, Glashow 1984). The equality of the couplings is E8's one form; the Z3
  adds that the fused hour does not tell colour, weak and right apart either.

## What is explained, what is not

Explained (exact): the fused hour is the tick's hour times three more turns of three; one family is one 27 of E6 with
trinification's content; three families = the 3 of the family A2, and the family A2 is exchangeable with colour by
elements of the hour's own centraliser; sin^2 theta_W = 3/8 where g_L = g_R, with hypercharge split 1/3 : 4/3 over
SU(3)_L and SU(3)_R.
Not explained: the step from the fused clock to the tick. The reflection that parts the clocks (E9's node among them)
does not keep any of the four turns, so "trinification breaks to colour alone by E9's node" fails as a single-reflection
statement. Which A2 is the family stays a choice of the labels.

## Slips and limits

- Prediction A2 assumed w keeps every A2 an hour turns; it keeps only 40 of the 1120.
- The 27 content is counted by which A2 projections are non-zero; 3 against 3bar is not told apart in the test.
- "Every c with c^10 = w is a C(w)-conjugate of c*" is a counting argument (docstring of the module), checked on two
  conjugates, not enumerated (|C(w)| is not computed here).
- No Setting needed; no existing module edited.
