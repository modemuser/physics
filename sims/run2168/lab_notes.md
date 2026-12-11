# run2168: E17's three E8s, its turn, its 126 stages, and the ladder of orthogonal E8s (9 Dec 2026)

One exploratory run to a brief (a subagent's run; and run 2166's last line).
`predictions.md` (closed before `run.py` was written), `run.py` (11 s;
`PYTHONPATH=. .venv/bin/python sims/run2168/run.py > sims/run2168/out.txt`), `out.txt`, `results.json`, `err.txt`
(empty, exit 0), `draft_record.json` (a list of three drafts). Nothing outside `sims/run2168/` touched; nothing filed;
no git. 30 checks in the final script, none failing (two failed on the first pass, one search failed: see FAILED).
Observer's side for parts 1, 3, 4 (lattices above the stack, no tick applied); part 2 iterates a Coxeter element above
the stack, which is a probe (as CRY-1757). Standard order of the nine reflections, then s_10..s_17. Labels: none,
except the names proton / neutron root and closed four of runs 2156 to 2163 (tick's frame) in part 3e.

## Searched first
`registry.py find` and `seen.py`: 'E17', 'nine links', 'two E8', '126', 'orthogonal E8', 'three E8'. On file: CRY-1902
(E17 = E8 + E8' + Z t; nine links = nine pixels; 'how the two sit was not worked out'), CRY-1901, CRY-1903, CRY-1609,
CRY-1518, CRY-1757 (c_n; value at 1 is 9 - n), CRY-1759, CRY-291 (returns 9, 13, 18, 25, 38), CRY-284 (the x + 1
pockets of E13, E15: norm 12, 14), CRY-1760 (c(a) = W a + g_1(a) n_k), BOT-247 (our image of 26 Nov: two E8s with
parallel lines between them), CRY-1776. NOT on file: E8' against E8''; the turn of E17; the 126 stages; which roots of
the complement are roots of the diagram; three or four orthogonal E8s; E25, E33 as sums.

Notation: M_17 = Z^9 on the links n_1..n_9, <a, b> = sum a_i b_i - A B, A = sum of coefficients ('level');
N = n_1 + .. + n_9 (observer's time, <N,N> = -72); t = (-5,-5,3^7) (<t,t> = -8, <t,N> = -88).

## Results. STRUCTURE (exact; every line asserted in run.py unless marked 'by hand')

**1. Three E8s, two of them one E8 seen from two time axes.**

    first E8:  nodes 1..8, orthogonal to all links.
    E8'  = t-perp in M_17 = {a in Z^9 : 2(a_1 + a_2) + a_3 + .. + a_9 = 0};  roots by level A = 0, +-1, +-2, +-3, +-4:
           44, 42+42, 35+35, 14+14, 7+7   (e.g. n_1 - n_2;  n_8 + n_9 - n_1;  (-1,-1,0,0,0,1,1,1,1);  (-2,-1,0,1^6);  (-2,-2,1^6,2))
    E8'' = N-perp, rational: 72 steps n_i - n_j (edges) and 168 vectors +-(n_i + n_j + n_k - N/3) (triangles);
           = {x in (Z/3)^9 : sum 0, coordinates congruent mod 1}: denominators 3 only; E8'' cut M_17 = A8 (index 3).

    E8' cut E8'' = A6 + A1 (44 roots: steps among links 3..9, and +-(n_1 - n_2)); no triangle is orthogonal to t.
    N = 8 nu_0 + 11 t,       nu_0 = (7,7,-4^7) in E8',            <nu_0, nu_0> = 14
    t = (8/3) tau_0 + (11/9) N,  tau_0 = (-7/3,-7/3,(2/3)^7) in E8'',  <tau_0, tau_0> = 14
    each of E8', E8'' = (A6 + A1 + <14>) glued; the common part is the complement of nu_0 in one, of tau_0 in the other.
    time axes:  cosh(eta) = |<t,N>| / sqrt(<t,t><N,N>) = 88/24 = 11/3,  sech = 3/11,  tanh = 4 sqrt7/11,  tanh^2(eta/2) = 4/7.

No clean u = tanh for the modem: the rapidity is irrational in tanh (sqrt7). The one clean number is cosh = 11/3.

    the mirror:  d = N/3 - t = -(8/3) d_0,  d_0 = (-2,-2,1^7), <d_0,d_0> = 6;   r(x) = x - (<x,d_0>/3) d_0
    r(N/3) = t,  r(tau_0) = nu_0,  r(E8'') = E8'  (240 onto 240),  r = identity on the common A6 + A1.
    edges:      44 fixed (level 0);  28 (those joining link 1 or 2 to links 3..9) -> the 28 roots of level +-3
    triangles:  168 -> levels +-1 (84), +-2 (70), +-4 (14)

So yes: E8' 's roots are the nine links' edges and triangles seen in the mirror that exchanges the two time axes
(N/3 <-> t). The other isometry of the (t, N) plane sending N/3 to t (the boost of rapidity eta, tau_0 -> -nu_0) does
NOT carry E8'' to E8' (only the 44 common roots land). r is rational: <n_i, d_0> = -5, -2, not multiples of 3, so r is
not an isometry of M_17. E8'' is therefore not a third orthogonal E8: it is the second one, mirrored.
Lattice generated: L = E8' + E8'' = M_17 + Z (n_1 + n_2 + n_3 - N/3), index 3 over M_17 (det -8/9), holds t and N/3,
not t/3 or N/9; it is not integral (<n_i, triangle> in Z/3). M_17 = E8' + Z t sits inside.
Choice: t singles out links 1, 2; the permutations of the links give 36 such E8'_(ij) (S_2 x S_7 keeps one: the Weyl
group of the common A6 + A1); E8'' is the same for all.

**2. The turn c_17** (tick in the standard order, then s_10..s_17; split basis).

    polynomial:  (x + 1) x (one factor of degree 16, 14 roots on the circle, lambda_17 = 1.312773239526);  value at 1: 9 - 17
    c(n_1) = n_9;      c(n_j) = n_(j-1) + n_9 + theta   (j = 2..9)        [links -> first E8: one theta per link, eight a turn]
    c(a) = W a + <a, phi> n_9,   phi = -(2,3,4,5,4,3,2,1) a root         [first E8 -> links: copies of ONE link; CRY-1760]
    c(N) = N + 8 (n_9 + theta),     c(t) = (cycled t) + 16 (n_9 + theta);   <cN,N> = -136, <ct,t> = -200

What two connected E8s exchange in a turn, exactly: the first holon receives multiples of its highest root theta
(one from each link but one), and gives multiples of one link (-2..2 per root). Nothing else crosses.
The turn keeps none of the pieces: the largest c-invariant subspace inside E8' (x) Q, inside M_17 (x) Q and inside the
first E8 (x) Q is 0 in each case; {x in E8' : c x in E8'} has dimension 6 but nothing survives a second turn; no power
c^k, k <= 60, returns E8' to itself; the turn pushed back onto E8' (compression) is integral but not an isometry
(determinant -7). So E8' does NOT tick under the turn: no element of W(E8') is induced, neither the tick nor E8's
Coxeter element. The one periodic vector (c v = -v): v = (2,4,4,6,4,4,2,2) + (n_1 - n_2 + n_3 - .. + n_9),
<v,v> = 16 (12 at E13, 14 at E15: CRY-284), <v,t> = <v,N> = -8.
s_10..s_17 alone is the 9-cycle of the links: it fixes N and the first E8, and turns E8'' by A8's Coxeter element,
order 9, polynomial Phi_3 Phi_9 = (x^2 + x + 1)(x^6 + x^3 + 1): not the tick (Phi_1 Phi_2 Phi_3 Phi_5), not Phi_30.
It does not keep E8'.
Roots of the diagram: of E8' 's 240 roots only the 44 common ones are real roots of E17 (descent to a simple root);
in M_17 the norm-2 vectors by level A = 0..4 number 72, 252, 1764, 9828, 43092, and only the 72 steps are real roots.
So the diagram's own reflections see the edges only; the triangles' images (E8') are lattice vectors of norm 2 whose
reflections are isometries of the lattice E17 but not in its Weyl group: W(E8') is not inside W(E17).

**3. The 126 stages** (four of nine links; projection f_j = a_j + B/3, B = sum outside the stage; m^2 = T^2 - sum f^2).
Against one stage: 1, 20, 60, 40, 5 share 4, 3, 2, 1, 0 links; <N_S - N_S', same> = 2(4 - k); each stage's twelve
steps are an A3; a step is in 21 nets, a sheet in 6 stages, a link in 56.
Unit: a link is null in the 56 stages that hold it and AT REST with m^2 = 4/3 in the other 70.

    E8'' edge (72):       never time-like: m^2 = -2 (21 stages), -2/3 (70), nothing (35)
    E8'' triangle (168):  at rest in the 15 stages disjoint from it, m^2 = 4/27 = (1/9)(4/3): a third of a link's mass;
                          space-like in the other 111.  No vector of E8'' moves in any stage.
    E8' level 0 (44):     as edges.
    E8' level +-1 (84):   at rest in 15 stages, m^2 = 4/3 (a link's mass); MOVING in 20 (m^2 = 4/3, v^2 = 9/25);
                          null in 40; space-like in 51
    E8' level +-2 (70):   at rest in 1 (4/3); moving in 117 (m^2 = 4/3, 2, 10/3, 4, 6, 22/3); null in 8
    E8' level +-3 (28):   at rest in 15 (m^2 = 16/3: twice a link's mass); moving in the other 111: time-like in ALL 126
    E8' level +-4 (14):   at rest in 15 (m^2 = 12: three times); moving in the other 111 (m^2 up to 18)
    totals over 240 x 126:  1960 appearances at rest, 14,532 moving.
    per stage:  holding neither link 1 nor 2 (35 stages): 32 roots of E8' at rest;  one of them (70): 12;  both (21): 0.

So a root of the second holon does appear in a stage as a body, at rest with mass 1, 1, 2, 3 in units of a link's
(m = sqrt(4/3)), i.e. 3, 3, 6, 9 times its mirror image the triangle (edges: 6); and, unlike every root at E16
(CRY-1903's 'no root is a moving body'), as a MOVING body in most stages.
The first holon carried to the links by the isometry of CRY-1902, made explicit:
phi(x) = sum_j (<x, p_j> - <x, s>/9) n_j (origin -> link 9, places -> links 1..8; 240 onto 240, products kept).
The 20 nucleon roots are triangles (each at rest in 15 stages, m^2 = 4/27, protons and neutrons alike); a closed four
p + p' + n + n' = 2 h_k goes to 2(n_k - n_9), a doubled edge: at rest in NO stage (0 of 126; space-like -8 in 21,
-8/3 in 70, nothing in 35), against 35 of 70 under run 2166's pairing at E16, which was not an isometry. Its two
protons rest together in exactly 1 stage, its two neutrons in 1, a proton and a neutron in 1, all four in 0.

**4. The ladder.** E_n = E8 + M_n, and by explicit vectors:

    n = 17:  t = (-5,-5,3^7);  rest of M_n = Z t + sum Z (n_j - nu_0)       (a, b, c) = (-8, -11, -14)
    n = 25:  s = 3 t + 9 (l_1 + l_2 + l_3) - 7 (l_4 + .. + l_8),  <s,s> = -16,  s.R in 16 Z;   then (-16, -7, -2)
    n = 33:  s' = 13 s - 5 (l'_1 + .. + l'_8),                    <s',s'> = -24, s'.R in 24 Z;  then (-24, -5, 0)
    (a = <tau,tau>, b = <tau, lambda>, c = <lambda, lambda>, <lambda, lambda'> = c - 1 for the free links lambda)
    each new complement: even, determinant 1, positive, 240 norm-2 vectors with E8's products, orthogonal to the earlier ones.

    E17 = E8^2 + <-8>,   E25 = E8^3 + <-16>,   E33 = E8^4 + <-24>;   E_n = E8^m + rest, m = floor((n-1)/8),
    rest of rank n - 8m and determinant 9 - n (checked for every n = 9..40); m is the largest possible (n - 1 positive
    directions). A new orthogonal E8 at n = 17, 25, 33 (next 41). Rank-2 rests: null vector at n = 18 and 34, none at 26.
    Also at E25: for t' = (9^6, -7^10, -23) (norm -16) the complement in M_25 is the other even unimodular lattice of
    rank 16, with root system D16 (480 roots): E25 = E8 + D16+ + <-16> as well. By hand (genus; class number one
    assumed, not computed): at E33 every Niemeier lattice should occur beside E8^3, the Leech lattice included.

Comparison (not a result): returns of the turn are at n = 9, 13, 18, 25, 38 (CRY-1759, CRY-291); new orthogonal E8s
at 17, 25, 33. Only 25 is on both lists (and 9 as the stack); 13, 18 and 38 are not; at 38 there are four E8s and a
rest of rank 6, determinant -29. At 18 the rest holds a null vector (CRY-1902's second stack).

## READING (not forced)
E17 is the exact form of 'two E8s connected by an E8' in this sense and no further: two orthogonal holons, the first
and E8', bonded in the lattice by one time-like line only; and on the nine links between them a third E8 of edges and
triangles, E8'', which is not a third independent thing but E8' itself seen from the observer's time axis instead of
the holon's own (the mirror d, cosh eta = 11/3). The raster's adjacency is played by the 72 edges: the nine links are
nine mutually adjacent pixels, and the edges are the only vectors the diagram's own reflections reach; the triangles
(the nucleon roots under phi) and the whole of E8' beyond the common A6 + A1 are lattice vectors the Weyl group does
not see. The turn does not make E8' a second ticking holon: it trades theta for a link and keeps nothing. A count
that would test this against the nuclei: bodies of the second holon at rest per stage (32, 12, 0 by how many of the two
marked links the stage holds) and their masses 1, 1, 2, 3 against the triangle's 1/3; and whether the one stage in
which two protons of a closed four rest together is the stage of run 2166's frame class. None of it is compared with
a measured value here.

## Predictions: held / FAILED
Held: P1 (levels, thirds, A6 + A1, nu_0, cosh = 11/3, the mirror d, boost fails, edges -> level 3, index 3), P2
(9-cycle, s_9 the only mixer, x + 1, no return, theta one way and one link the other, Phi_3 Phi_9), P3 whole
(including the moving bodies and 0 stages for the closed four), P4 (17, 25, 33; D16 for the other axis).
FAILED: (a) P2's guess that E8' 's roots are real roots of E17: only 44 of 240 are. (b) First pass of check 1h
claimed L = E8'' + Z N/9 = E8' + Z t/3: false, L is not integral and N/9, t/3 are not in it (the index 3 was right).
(c) P2 wrote 'N goes to N + multiple of (n_1 + theta)': it is n_9 + theta in this order. (d) The first search for
the fourth E8 (n = 33) found nothing: the free links had not been reduced by the time-like vector ((a,b,c) =
(-16, 87, -472)); after reducing, found at once. (e) Not predicted at all: levels +-3, +-4 are time-like in every
stage; the 32 / 12 / 0 per stage.

## Slips, limits
- One family of E8' only (t and its 36 images); other time axes of norm -8 were not searched.
- Part 3 is orthogonal projection with the papers' m^2 = T^2 - sum f^2; 'body', 'at rest', 'moving' are that reading.
- phi sends the origin pixel to link 9 by choice; the stage counts for E8'' do not depend on it, the relation of
  nucleon roots to E8' 's levels does and was not tabulated.
- 'Real root' is the descent test (max product first), sanity-checked on six images of a simple root; not a proof text.
- Levels beyond A = 4 in M_17 not tested for real roots.
- 'Even unimodular positive of rank 8 is E8' is the textbook theorem; here also the 240 vectors and products computed.
  Short vectors by floating Fincke-Pohst after exact LLL, each vector re-checked in integers.
- Niemeier lattices at E33 and 'both lattices at E25 by the genus': by hand; D16 at E25 computed for one t'.
- c_17 in the standard order only. Not read by a hostile referee. Nothing in Lean.

## New relative to which record
CRY-1902: how E8' sits against the rational E8 (left open there): A6 + A1 common, the mirror d, cosh = 11/3, L.
CRY-1757, CRY-1759, CRY-1760, CRY-284: the turn at E17 written out (what crosses; x + 1 vector of norm 16; nothing
kept); new: only the 72 steps of M_17 are real roots (levels <= 4). CRY-1609, CRY-1518, CRY-1903: the 126 stages;
roots as moving bodies (none at E16). CRY-291, CRY-1759: the ladder of orthogonal E8s (17, 25, 33) beside the
returns; E25 = E8^3 + <-16> = E8 + D16+ + <-16>, E33 = E8^4 + <-24>. BOT-247 (our two E8s with lines between):
a candidate exact form, as a reading.

## The one computation to do next
Other time axes of norm -8 in M_17 (all t with t.M = 8 Z up to the permutations): how many classes of E8', whether one
of them shares more than A6 + A1 with the edges and triangles, and whether any is kept by a power of the turn.
