# run2166: can the 7 + 1 space of E16 say how the pixels of the raster are joined? (9 Dec 2026)

One exploratory run to a brief (a subagent's run; our question of 9 Dec). `predictions.md` (closed before `run.py`
was written), `run.py` (about a minute; `PYTHONPATH=. .venv/bin/python sims/run2166/run.py > sims/run2166/out.txt`),
`out.txt`, `results.json`, `err.txt` (empty, exit 0), `draft_record.json` (a list of three drafts). Nothing outside
`sims/run2166/` touched; nothing filed; no git. 38 checks in the final script, none failing (three failed on the first
pass and one construction failed before that: see FAILED). Raster: E8's root lattice, pixels adjacent when they
differ by a root (CRY-1835). Standard order of the nine reflections only. Labels: none, except the names proton /
neutron root of runs 2156 to 2160 (tick's frame) in parts 1i and 3c. Observer's side for everything about links: no
tick is applied above the stack.

## Searched first
`registry.py find` and `seen.py`: 'eight links', 'seventy', 'overlap', 'cross', 'second E8', 'E8 + E8', 'ten objects',
'two holons', 'complement root system', 'overlap sheet'. On file: CRY-901, CRY-1609 (70 stages; 1, 16, 36, 16, 1),
CRY-899 (30 Fano planes of seven quaternion stages), CRY-918, CRY-920, CRY-1518 (what another stage is to us),
CRY-951, CRY-955 (seats are links plus three), CRY-1025, CRY-1029, CRY-1047, CRY-1089, CRY-1094 (the map phi between
the E7 orthogonal to a root and the 'space E7' of steps and half-integral h_S), CRY-1049, CRY-1077 (240 roots on
eight objects), CRY-1064 (E16 = E8 + L_8 as a unimodular isomorphism), CRY-1834, CRY-1867, CRY-1887 to CRY-1900.
`src/python/physics/spacetime.py` already says the complement is U + A_(n-10). NOT on file (0 hits): a second E8 orthogonal to the
first ('second E8', 'E8 + E8': no record; DECK-PLAN has our line of 8 Dec on a second E8 and fission); the roots of
the complement by storey; places against links; places against CRY-1077's objects; the 70 stages as pixels.

## Results. STRUCTURE (exact; every line asserted in run.py unless marked 'by hand')

**1. The two eights are different eights.**
Places (run 2161): h_i.h_j = 1 + delta_ij, Gram 1 + J. Their 56 movers are an A7 with NO root orthogonal to it (its
orthogonal line holds w = s/3, |w|^2 = 8): the A7 inside an A8. CRY-1077's objects e_i (rebuilt here from physics:
weights of the tick-stable A7 orthogonal to gamma, W gamma = -gamma) are the A7 inside A7 + A1. E8 has these two
classes of A7 (4320 and 8640 = 960 x 9; counts by hand from CRY-1049, CRY-1887), so no Weyl element carries one eight
to the other. Exactly three A7 hold the A4 of the five and the A2 of the three: the two sets of places (exchanged by
the tick) and CRY-1077's (kept by the tick). They share those 26 roots and nothing else. The exact map:

    e_i = h_i + b/4                      (i in the five;  b the day vector, |b|^2 = 30, b = -(sum of the five))
    e_a = -h_a - b/4 + gamma/2           (a in the three, set E; the sign of gamma goes with the set)
    so the objects are (five, three) and the places (five, three-bar): the three enter with the opposite sign.
    h_k = e_S with S = {k} + the three   (the five places ARE five of CRY-1077's 70 fours, '1 of five';
                                          their opposites the fours '4 of five')
    the three added places are odd roots (<h_a, gamma> = +1).

Cross table (CRY-1077's kind x kind on the nine pixels of set E):

    steps 56  = 26 movers + 15 + 15 triples with the origin (six-fillers and their opposites)
    fours 70  = 5 places + 5 opposite places + 30 three-fillers + 30 against three
    odd  112  = 30 movers + 3 + 3 places + 25 + 25 triples without o + 13 + 13 triples with o
    +-gamma 2 = one three-filler and its opposite (gamma fills exactly the three added places)

So '70 fours' (CRY-1077: 70 ROOTS, sums of four objects) and '70 four-subsets of places' (classes of the 135, not
roots) are different seventies. Mod 2 (places a basis, class = subset): the 70 fours e_S are 35 chronon classes:
subsets of 1 place (10 roots) and of 5 places (60 roots); CRY-1077's steps are subsets of 2 (26) and 6 (30).
Closed four p + p' + n + n' = 2 h_k (30 of 30): h_k is the four e_({k} + three); the members are odd roots; on the
nine pixels two three-fillers (protons) and two six-fillers (neutrons), subsets of 5, 5, 6, 6 places; its three frame
classes are {the other four of the five places} (p + p' = n + n') and two subsets of three places holding k.
The first is a four-subset: a stage.

Links against places. E16 = E8 + (Z-span of the eight links), Gram 1 - J, det -7 (re-checked from physics; Lean:
CRY-1064). The pairing n_i <-> h_i is a group isomorphism of the links' lattice onto the span of the places (the A8
lattice, index 3 in E8) which is an isometry on the sum-zero part (56 steps n_i - n_j <-> 56 movers h_i - h_j) and
turns J into -J:

    x = sum a_i h_i:   |x|^2 = sum a_i^2 + A^2,   <sum a_i n_i, same> = sum a_i^2 - A^2 = |x|^2 - 2 g^2/9
    (A = sum a_i, g = 3A the grade).   On roots: 0 (+-places), 2 (movers), 16/9 (grade +-1), 10/9 (grade +-2).
    E8 = A7 glued along w (norm +8) with index 8;   M_16 = A7 glued along N (norm -56) with index 8.

So a place is a link with its time-like part N/8 (norm -7/8) replaced by 3w/8 (norm +9/8). It is not an isometry
(signatures), and it is not CRY-1047's map phi (which uses the other class of A7 and lands on half-integral h_S).
With it a stage (four links) is a four-subset of places, i.e. one of 70 classes of the 135 = a pixel class of 2 E8's
quotient. What the pairing does NOT do: nothing in E16 realises it (the two summands are orthogonal, no glue).

**2. Overlaps are adjacency.** H_S = sum of the four places of S (70 pixels), N_S the same for links:

    |H_S - H_S'|^2 = <N_S - N_S', same> = 2 (4 - k)  =  2, 4, 6, 8   for k = 3, 2, 1, 0 links shared.

Two stages share a sheet exactly when their pixels are ADJACENT (differ by a mover, one step of the raster); a line:
norm 4 (one minimal vector of a class of the 135); a point: norm 6; nothing: norm 8. The graph on the 70 is the
Johnson graph J(8,4), valencies 16, 36, 16, 1; it is the same graph for links and for places because all differences
lie in the common A7. Mod 2, with q(T) = |T|(|T|+1)/2 and <T,U> = |T & U| + |T||U| (checked to be the lattice's
product mod 2 on all pairs of roots):

    <S, S'> = k mod 2.   sheet (3) and point (1): odd, S + S' is a chronon class (a mover {i,j}; a six-subset);
    line (2) and complement (0): even, S + S' is again of the 135 (a four-subset; the full set).

So run 2163's rule 'classes add to a chronon iff the product is odd' holds between stages: sheet and point are the
bracket relation, line and complement are lines of the quadric. The rule mod 2 does not tell a sheet from a point;
the lattice does (2 against 6). In the whole 135 a class has 70 orthogonal and 64 non-orthogonal others; a four-subset
has 37 and 32 of them among the 70. Lines of three stages (S, S', S + S'; two links shared two by two): 420, and 35
more with the full set. The sets of 16 classes {0, all eight, 14 fours} closed under addition are 30: CRY-899's 30
Fano planes of seven quaternion stages with their complements. Each is totally singular, and its preimage in E8 is a
sublattice of index 16 with exactly 240 vectors of norm 4 whose products are E8's doubled: a copy of the raster
scaled by sqrt2 (30 of 30; 'even unimodular after halving' by hand). None is CRY-1893's Q or Q' (those hold subsets
of 3, 4, 7 places: seven fours each).

**3. Crossing.** CRY-1518 reproduced exactly (a body at rest in a stage sharing k links, projected on ours):

    k = 3 (sheet): (M/m)^2 = 10/9,  v = 3/13,   E/m = 13/12
    k = 2 (line):  (M/m)^2 = 23/18, v = sqrt3/7, E/m = 7/6
    k = 1 (point): (M/m)^2 = 3/2,   v = 1/5,    E/m = 5/4
    k = 0:         (M/m)^2 = 16/9,  v = 0,      E/m = 4/3

Roots, by the pairing of part 1 (x = sum a_i h_i read as sum a_i n_i, projected orthogonally on the four links of S;
m^2 = T^2 - sum f_i^2 on its coefficients f; per root, over the 70 stages):

    +-place (16):          null in the 35 stages that hold its link; AT REST, m^2 = 4/3, in the other 35
    mover (56):            space-like 2 in 15 stages, 2/3 in 40, nothing at all in 15 (both links outside)
    three-filler (56+56):  at rest, m^2 = 16/27, in 5 stages (four of the five links it does not fill);
                           space-like in 65
    six-filler (28+28):    at rest, m^2 = 4/27, in 15 stages (four of the six it fills); space-like in 55
    closed four, sum 2h_k: null in 35, at rest with m^2 = 16/3 in 35

No root is a MOVING body in any stage: every time-like projection of a root is at rest (240 x 70, asserted). The five
stages in which a three-filler rests share sheets two by two; in the other 12 neighbours of each it is space-like.
For the proton roots (three-fillers) that is 5 stages, for the neutron roots (six-fillers) 15; on the other set of
eight places (one tick on) the two swap: protons six-fillers, neutrons three-fillers (appended check 6), so 5 against
15 is a property of the chosen set, not of the kind. A closed four at place
k rests in every stage without link k, among them the stage 'the other four of the five places', which is its own
frame class p + p'. For comparison, CRY-1047's map phi (isometry on gamma's E7): a four e_S rests in 2 stages (S and
its complement, m^2 = 1/3) and is space-like in 68; a step as a mover above.

**4. Where a second E8 lives.** For n = 9..20 (checked from physics): the k = n - 8 links have Gram 1 - J, are
orthogonal to E8, and det(1 - J_k) = 9 - n = det E_n, so E_n = E8 + M_n with NO glue at any storey (E8 is unimodular).
Roots of M_n (norm 2): none at n = 9, two at n = 10, infinitely many from n = 11 on ((1, -1, c) has norm 2 for every
c); by level A = sum of coefficients the counts at E16 are 56, 168, 756, 3472 (A = 0..3). Finite systems at rest:

    orthogonal to N (observer's time):  exactly A_(n-9), the k(k-1) steps (A7, 56, at E16; A8, 72, at E17)
    orthogonal to t = 3N - (k-1)(n_1 + n_2),  <t,t> = (k-1)(k-10):
        n = 12: A2 + A1 (8);  13: A4 (20);  14: D5 (40);  15: E6 (72);  16: E7 (126);  17: E8 (240)
        index of (roots' lattice + Zt) in M_n: 2, 5, 4, 1, 2, 1
        n = 18: t is null and the roots orthogonal to it are 240 modulo t (an affine E8: a second stack)
        n = 19: <t,t> = +10, t.M = 10 Z: M_19 = (even unimodular (9,1)) + <10> (by hand: E10's lattice)

    E17 = E8 + E8' + Z t,   t = 3N - 8(n_1 + n_2) = (-5,-5,3,3,3,3,3,3,3),   <t,t> = -8,   t.M_17 = 8 Z.

The first storey with a second E8 orthogonal to the first is E17 (rank 8 positive needs n >= 17; it exists there).
Nothing joins the two in the lattice: the sum is direct; they share one time-like line of norm -8. The nine links are
(vector of E8') + c t with c = 2, 2, 1, .., 1. Nine mutually adjacent points first exist at n = 17: the nine links
themselves. At E16 the complement holds the A7 of the 56 steps, which is the image of the places' 56 movers, glued
along time with the same index 8 as in E8; and an E7 of 126 lattice roots (t = (-4,-4,3,..,3), norm -14, index 2),
sharing A5 + A1 (32 roots) with the steps; this E7 is not CRY-1089's (whose h_S are half-integral). No E8 and no
A8 simplex at E16.

Added after the first pass (NOT in predictions.md): at E17 the nine links seen off their sum have the Gram of the
nine pixels seen from their centre, and the rule of run 2161 holds isometrically:

    <n_i - N/9, n_j - N/9> = <p_i - s/9, p_j - s/9> = delta_ij - 1/9;
    72 steps n_i - n_j  and  168 vectors +-(n_i + n_j + n_k - N/3):  240 vectors of norm 2 orthogonal to N with the
    products of E8's roots.   |n_i + n_j + n_k - (3/k) N|^2 = (3k - 9)/k = 2 only at k = 9.

The triples have thirds, so this E8 is not in the lattice (the lattice part is A8); it is a different E8 from E8'
(orthogonal to N, not to t; N.N = 9 t.t, N.t = -88). How the two sit to each other was not worked out.

**5. Twelve.** Each stage S has its twelve steps n_i - n_j = the twelve movers among its four places, a closed A3:
70 of 70; these are CRY-1896's 70 A3 inside the A7 of the places. A mover lies in 15 of the 70 nets, a sheet in 5
stages (not six), a line in 15, a link in 35. The pixel H_S has 16 adjacent pixels among the 70.

## READING (not forced)
E16 does not join two E8s: its complement has room for A7 and E7 only, and the lattice has no glue. What E16 gives is
a second copy of the SAME joining: the eight links and the eight places carry one A7 with one glue Z/8, and the 70
stages sit among the pixels as the 70 sums of four places, sheet-sharing = adjacent, the octonion tables = rasters
scaled by sqrt2. Layers seen: (1) roots between pixels; (2) the 70 stage pixels round one pixel, 16 neighbours each;
(3) 30 rasters of ratio sqrt2 made of stages; (4) a second E8 only with a ninth link (E17), where the nine links are
the nine pixels isometrically. For the nuclei: 7 + 1 gives every stage a net of twelve (its A3), which one 3 + 1 read
through the tick did not (CRY-1895), but the tick keeps none of the 70 (CRY-1896); a nucleon root rests in 5 or 15
stages and is never a moving body in any: 'crossing with enough speed' is a statement about bodies (CRY-1518), not
about single roots.

## Predictions: held / FAILED
Held: P1 (two classes of A7; 26 common roots), P3, P4, P5 (30 rasters of ratio sqrt2; not Q, Q'), P6 for places,
three-fillers, movers, closed fours and CRY-1518's numbers, six-fillers at rest in 15, P7 whole (A2+A1, A4, D5, E6,
E7, E8; E17), P8.
FAILED or wrong as written: (a) P1's guess e_a = h_a + const on the three: it is e_a = -h_a + const; my first
construction of the objects used the wrong sign there and found only 26 steps. (b) P2: 'h_k = e_(five without k)':
it is e_({k} + three) (the opposite four); 'the 30 other steps are odd on the other side' is false for the steps
(they are triples with the origin). (c) First-pass check 1d found no A7 with gamma (the search used one orientation
of the three); corrected, three A7. (d) First-pass check 1i assumed the four members sit on two slots; they sit on
four (two disjoint for the protons, two disjoint for the neutrons). (e) The brief's 'at rest in one space-time and
moving in the neighbours' does not happen for a root: at rest or space-like.

## Slips, limits
- 'Infinitely many roots' is by hand (one family) plus the counts by level; no classification of the hyperbolic
  reflection groups. Only two time axes per storey were tried (N and t); other axes may hold other systems.
- 'Two Weyl classes of A7' uses the textbook fact; computed here: one A7 has an orthogonal root, the other none.
- The pairing n_i <-> h_i is put in (it is the natural one, by the common A7), it changes the form on what is not
  sum-zero, and nothing in E16 realises it. Part 3's masses rest on it and on orthogonal projection as the reading.
- The unimodularity of the sqrt2 copies is by hand (index 16) with the 240 vectors and their products computed.
- n = 19, 20: only t's norm and index; n = 18: 240 classes modulo t from levels |A| <= 4.
- Not read by a hostile referee. Nothing in Lean.

## New relative to which record
CRY-1077, CRY-1049: the places expressed in the objects, the cross table, 'two classes of A7'. CRY-1047, CRY-1094: a
second, different pairing of the links with E8 (places, lattice to lattice on A8, form changed) beside phi.
CRY-901, CRY-1609, CRY-899: the 70 stages as 70 pixels with |H_S - H_S'|^2 = 2(4 - k); the 30 Fano planes as 30
rasters of ratio sqrt2. CRY-1894: its rule mod 2 applied to stages. CRY-1518: reproduced; new: single roots in the
70 stages. CRY-1896: its 70 A3 are the 70 stages' twelves. src/python/physics/spacetime (U + A_(n-10)): the systems E_(n-9) at t,
E17 = E8 + E8' + <-8>, E18's second stack, the nine links as the nine pixels.

## The one count to do next
At E17 with nine links (126 stages of four, the nine pixels isometric to the nine links): what each of the 240
vectors (steps and triples) is in each stage, and how the lattice E8' (orthogonal to t) sits against the rational E8
orthogonal to N; i.e. whether the second holon's roots are the first holon's edges and triangles seen from the
other time axis.
