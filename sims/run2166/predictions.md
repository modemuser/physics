# run2166: predictions (closed before run.py was written or run; 9 Dec 2026)

Question (9 Dec): can the 7 + 1 space of E16 (eight null links, 70 four-link stages that overlap in a point,
a line or a sheet) connect E8s, i.e. say how the pixels of the raster are joined?

Searched first: `registry.py find` and `seen.py` for 'eight links', 'seventy', 'overlap', 'cross', 'second E8',
'E8 + E8', 'ten objects', 'two holons', 'complement root system'. On file: CRY-901, CRY-1609 (70 stages, overlaps
1, 16, 36, 16, 1), CRY-899 (30 Fano planes of quaternion stages), CRY-918, CRY-1518 (what another stage is to us),
CRY-1029, CRY-1047, CRY-1089, CRY-1094 (the map phi of the two E7s: objects e_i of an A7 orthogonal to a root
against the links), CRY-1049, CRY-1077 (240 roots on eight objects), CRY-1064 (E16 = E8 + L_8 unimodular),
CRY-1834, CRY-1867, CRY-1887 (eight places, nine pixels), CRY-1893, CRY-1894 (classes mod 2, sqrt2 copies),
CRY-1895 to CRY-1897 (no net of twelve from the projection; 70 A3 in the A7 of the places). NOT on file (0 hits):
a second E8 orthogonal to the first in some E_n; the complement's roots by storey; places against links; places
against CRY-1077's objects.

By hand before the run (each to be checked; where I do not know, I say so):

P1. The two eights are NOT the same eight. The movers of the eight places span an A7 whose orthogonal line holds
    w of norm 8 and no root (it lies in an A8); CRY-1077's objects are the weights of an A7 orthogonal to the root
    gamma (in A7 + A1). E8 has two Weyl classes of A7; no Weyl element carries one eight to the other. They share
    the A4 of the five and the A2 of the three (26 roots). Guess: e_i = h_i + (a vector in the span of b and
    gamma), one constant on the five and one on the three; values not known.
P2. A place h_k of the five is a four of CRY-1077: h_k = e_(five without k) (5 of the 70 fours). The three added
    places are odd roots (pairs within the three). The 70 four-subsets of places are not roots (classes of the
    135), so 'the 70 fours' of CRY-1077 and the 70 four-subsets are different seventies. A closed four sums to
    2 e_S with S = four of the five. Cross table 56 + 70 + 112 + 2 against 72 + 84 + 84: not known; guess: the 26
    common movers, and the 30 other movers of each side are odd on the other.
P3. Links against places: Gram(places) = 1 + J, Gram(links) = 1 - J. n_i -> h_i is a group isomorphism of L_8
    onto the A8 lattice (index 3 in E8), an isometry on the sum-zero part (56 steps -> 56 movers), with
    <x,x>_links = |x|^2 - 2 g^2/9 (g the grade). Both lattices are A7 with the same glue Z/8 along a line: N of
    norm -56 against w of norm 8. Not a lattice isometry (signatures).
P4. Overlaps: H_S = sum of the places in S. |H_S - H_S'|^2 = 2 (4 - k) = 2, 4, 6, 8 for k = 3, 2, 1, 0 shared:
    stages sharing a sheet are adjacent pixels. Mod 2: <S, S'> = k mod 2; sheet and point: the classes add to a
    chronon; line and complement: to another class of the 135. So 'sheet' = bracket relation (a mover), 'line' =
    a line of the quadric; 'point' also adds to a chronon (a six-subset), so the bracket rule mod 2 does not tell
    sheet from point. The graph on the 70 is the Johnson graph J(8,4) (valencies 16, 36, 16, 1).
P5. The seven quaternion stages of one octonion table (CRY-899) with complements, zero and the full set are 16
    classes, a maximal totally singular subspace; its preimage in E8 is a copy of E8 scaled by sqrt2 (index 16,
    240 vectors of norm 4). 30 such from the 70 fours. Guess: they are not CRY-1893's Q, Q' (those are kept by c).
P6. Crossing by the map of P3: every root is null or space-like for the links' form (0 for +-places, 2 movers,
    16/9 for grade +-1, 10/9 for grade +-2): nothing time-like in 7 + 1. Projected on a stage S: a place is null
    in the 35 stages holding its link and AT REST with m^2 = 4/3 in the other 35; a three-filler is at rest in
    exactly 5 stages (four of the five links it does not fill) with m^2 = 16/27; a six-filler: not known (guess:
    at rest in 15 = C(6,4) stages); a mover is never time-like (space-like 2 or 2/3, or nothing). A closed four
    (sum 2h) is null in 35 stages and at rest in 35 (m^2 = 16/3). Its four members separately: not known.
    CRY-1518's numbers will be reproduced: M/m = sqrt10/3, sqrt(23/18), sqrt(3/2), 4/3; v = 3/13, sqrt3/7, 1/5, 0.
P7. Complement M_n of E8 in E_n = Z-span of the n - 8 links (Gram 1 - J), no glue with E8 for any n (E8 is
    unimodular): E_n = E8 + M_n. Roots (norm 2) of M_n: 0 at n = 9, 2 at n = 10, infinitely many for n >= 11.
    Orthogonal to the observer's time N: exactly A_(n-9) (the steps). Orthogonal to t = 3N - (k-1)(n_1 + n_2),
    <t,t> = (k-1)(k-10), k = n - 8: a lattice of type E_(n-9): A2+A1 (8 roots) at 12, A4 (20) at 13, D5 (40) at
    14, E6 (72) at 15, E7 (126) at 16, E8 (240) at 17; at n = 18 t is null (an affine E8, a second stack), at
    n = 19 a hyperbolic E10 and <10>. So the first second E8 is at E17: E17 = E8 + E8' + Z t, <t,t> = -8, with no
    glue at all. Nine mutually adjacent points first at n = 17 (the nine links themselves, an A8; rank 8 positive
    needs n >= 17). At E16 the complement holds A7 (56 steps, the image of the 56 movers) and an E7 in the
    lattice (t of norm -14), which is not CRY-1089's half-integral E7. Indices: [M_16 : A7 + ZN] = 8,
    [M_16 : E7 + Zt] = 2, [M_17 : E8 + Zt] = 1. Not known: whether other time axes give larger systems.
P8. Twelve: each stage S has its own twelve steps n_i - n_j (an A3) = the twelve movers among its four places;
    the 70 A3 of CRY-1896 are the 70 stages. A sheet lies in 5 stages, a line in 15, a link in 35.
I expect to fail somewhere in P1's constants, P2's table, P5 (whether the preimage has 240 minimal vectors) and
P6's six-fillers.
