# run2172: predictions (closed before run.py was written; 9 Dec 2026)

Tested: our by-hand reading 'a gamma is a mover let go' (DECK-PLAN 'Gamma as a mover', `holodeck/nucleus_probes/gamma.py`),
made exact: what can leave with (A, N - Z) unchanged; excited states as the graph of clusters joined by movers; whether
anything behaves as spin and parity; what the tick's clocks say of a mover. Labels: the tick's frame (CRY-1885), standard order.
A = <S, s5>/3 (s5 = sum of the five places), N - Z = -<S, c> (c the changer), Q = <x, s5>/6 + <x, c>/2.

Searched first (registry.py find, seen.py): 'gamma' (267 records, all the Lorentz factor, the post-Newtonian gamma or
Gamma matrices: none a gamma ray), 'photon nucleus' (0), 'excited' (5, none nuclear), 'spin parity' (0), 'angular momentum'
(9: gravity, CRY-1569 the atom on the net), 'selection rule' (5: CRY-1746 lifted mirror; CRY-1631 dipole rule of the atom),
'multipole' (6, old map), 'nuclear spin' (1), 'shell model' (CRY-1868, CRY-1870), 'isomer' (0), 'spin statistics' (0;
CRY-1809: Pauli does not come from signed sums over meetings). On file for this run: the by-hand note only; CRY-1885
(mover = neutral singlet), CRY-1910 (mover's day: sum 0, sum g^2 = 12, period 5), CRY-1903 (a mover is never time-like),
CRY-1613/1705 (light = one link's frame, sheddings c = 4), CRY-1631 (no neutral root is null), CRY-1868/1883 (the series).

## P1 what can leave with nothing changed
- The six unnamed roots with product 0 with s5 and c are the six gluons: Q = 0 but coloured; so not a gamma. Expect.
- All 20 movers: Y = T3 = Q = 0, colourless. Expect (CRY-1885).
- On eight places: grade 0 is exactly the 56 movers; of them only 20 + 6 also have product 0 with c; the 30 between
  five and added places are quark doublets (Q = 2/3, -1/3, coloured). Expect 26, 20 neutral and colourless.
- The photon's own direction: a Cartan direction (weight 0), Q-dual = s5/6 + c/2, which lies IN the plane of s5 and c,
  the plane every mover is perpendicular to. For a cluster Q(S) = Z. Expect.
- Frame of a mover at E12 (four day sums under the turn of four): I expect the zero vector (the turn of four permutes
  places, so movers go to movers, f = 0). Then a mover let go is NOT light in the papers' sense (light = c n_j, c != 0).
- The sheddings of CRY-1705 (frame(a) - frame(b) = c n_j) in nucleus names: I do not know. Guess: none joins two nucleon
  roots of one kind; they change Y (hence A).

## P2 excited states as structure
- d: |S|^2 in {2, 4, 6} (30, 60, 10): three levels, so 'no second state' is NOT what the counting gives. t: three or four values.
- (2,2): the closed four (|S|^2 = 8) is neither lowest nor highest nor alone at its value (run 2169: 105 fours with S = 2h;
  least |S|^2 = 6). So no unique ground state with a gap. Expect this failure of the hoped picture.
- One mover changes |S|^2 by an even number, 2<S - a, m>, values 0, +-2, +-4, .. up to +-2(A-1); guess up to +-6 for A <= 8.
- The graph of each (Z, N) is connected. Guess.

## P3 spin and parity
- States of Z protons and N neutrons as sets span Lambda^Z(10) x Lambda^N(10) of the movers' sl(5); a singlet needs
  5 | A, so the closed four is not a singlet of the place algebra: no J = 0 from it. Expect.
- By hand BEFORE the run (so a prediction, to be checked on the actual roots): layer n of the series n(n^2+5)/3 is
  2 [1 + (n-1) + C(n-1,2)]; under the principal so(3) of the older places' sl(n-1) the triple part is twice
  Lambda^2(spin (n-2)/2) = J = n-3, n-5, ..; tensored with ONE spin 1/2 this is j = n-5/2, .., 1/2 once each, which is the
  textbook list (from memory) of the normal-parity levels of each shell; and 2 + 2(n-1) = 2n = 2j+1 of the intruder
  j = n - 1/2. But: J is integer in the structure, the doublet is not there, and the 2n is not one multiplet. So NO
  definite J: I expect to report what is missing, not a hit rate.
- Even-even 0+: all with a firm assignment, I expect (textbook), 100 per cent or nearly.
- Parity: I do not know of an exact sign that alternates by layer; guess: grade mod 2 and the day sum mod 2 do NOT.

## P4 selection
- A mover i -> j has its bits only on the ticks of places i and j (g(m) = g(h_i) - g(h_j)); four tick orbits of five
  (ring steps 1, 2, 3, 4); adjoint of sl(5) under the principal so(3): J = 1, 2, 3, 4.
- Frames moved in a day: 0.

## P5
No computation; the answer will be a table of excited levels (ENSDF/NNDC adopted levels: first 2+ of even-even nuclei,
first excited state of light nuclei), not in the repo. Nothing fetched.
