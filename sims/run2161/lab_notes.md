# run2161: the raster of E8 pixels and the nine-pixel simplex; the bracket as the connection (9 Dec 2026)

One exploratory run to a brief (a subagent's run; our lead of 9 Dec: the pixels are connected by the algebra of E8
itself). `predictions.md` (closed before `run.py` was written), `run.py` (19 s;
`PYTHONPATH=. .venv/bin/python sims/run2161/run.py > sims/run2161/out.txt`), `out.txt`, `results.json`, `err.txt` (exit 0),
`draft_record.json` (a list of three drafts). Nothing outside `sims/run2161/` touched; nothing filed; no git.
70 checks in the final script, none failed (three failed on the first pass: see FAILED).
Raster: E8's root lattice, a pixel at each lattice point, two pixels adjacent when they differ by a root (CRY-1835's
raster). Labels: none in parts 1 to 4 except the names proton/neutron root of runs 2156 to 2160 (the tick's frame);
part 5 uses the tick's-frame labels (A). Standard order of the nine reflections only.

## Searched first
`registry.py find` and `seen.py`: 'simplex', 'A8', 'sl(9)', 'glue', 'adjacent pixels', 'kissing', 'triangle'.
On file: CRY-1834, CRY-1867 (eight places, 17,280 eights, no nine, the grade), CRY-1868, CRY-1883 (the two series as
counts on places; CRY-1883 already says 'in the A8 picture: the roots on n + 1 of the nine indices'), CRY-1835 (the
lattice as raster, affine tick), CRY-1872 (one orbit of fives), CRY-1885, CRY-1886 (dictionary; closed four = two mass
triangles re-paired, sign left open), CRY-1809 (meeting and the cocycle sign), BOT-275 (A8's Coxeter element, order
nine), CRY-898 (the links of E_(9+d) are a simplex: another simplex), run 2157's notes (A8 picture by hand).
Not on file (0 hits for 'adjacent pixels', 'kissing'): the nine pixels as a simplex with the origin as its ninth
corner, roots as edges and signed triples of pixels, how many pixels are mutually adjacent and how often, the sign
round a tetrahedron, the tick on simplices, charges of pixels.

## Results. STRUCTURE (exact integers; every line asserted in run.py unless marked 'by hand')

**1. The simplex.** With p_0 = 0, p_i = h_i (i = 1..8) and s = sum of the nine pixels (= h_1 + .. + h_8):

    |p_i - p_j|^2 = 2 for all 36 pairs;  no root has product +1 with all eight (no tenth pixel);
    s/3 is a lattice vector, |s|^2 = 72; the centre s/9 is at squared distance 8/9 from each pixel, not a pixel.
    RULE: the 240 roots = 72 directed edges  p_j - p_i   and   84 triples with a sign  +-(p_i + p_j + p_k - s/3),
          -(triple) = (sum of the six other pixels) - 2s/3:  a triple fills three pixels, its opposite fills six.
    With v_i = p_i - s/9:  <edge i->j, v> = -1 at i, +1 at j;  <+triple, v> = 2/3 on its three, -1/3 on the six.

The rule is symmetric in the nine. x -> s_h(x) + h (Weyl reflection in the place h, then a lattice translation)
swaps the origin pixel with the pixel h and fixes the other seven; reflections in movers swap two places. So the nine
are alike: S9 = W(A8), acting about the centre; the linear Weyl group keeps the origin and leaves S8. The grade is the
choice of one pixel o as origin:

    g(a) = (1/3) sum_k <a, h_k> = +-3: edge out of / into o;  0: edge not at o (mover);
           +-1: +- triple without o (three-filler / against three);  -+2: +- triple with o (against six / six-filler).
    'named by one place' = edge at o; 'by two places {i,j}' = triple {o,i,j}; 'by three' = triple without o.

The 72 edges are an A8 (closed under the bracket); the eight places have determinant 3 in simple-root coordinates
(index 3). E8 has 960 such A8; each gives 18 simplices at a pixel (9 origins, 2 signs): 17,280 = 960 x 18.
PUBLISHED: E8's lattice containing A8 with index 3 and e8 = sl(9) + three-forms + dual three-forms (80 + 84 + 84) is
textbook; the sources opened are run 2157's (Riccioni and West 0705.0752; Godazgar, Godazgar and Perry 1303.2035, who
write E8 over SL(9); Vinberg and Elashvili's Z/3 grading known only through a later abstract). No new page opened here.
From memory, NOT opened: Conway and Sloane give the lattice's holes (simplex and cross-polytope cells, 1920 and 135 a
point); the run's 17,280/9 = 1920 agrees.

**2. The two series.** For ANY n + 1 of the nine pixels (41 subsets for each n):

    osc(n) = (n+1) n directed edges + 2 C(n+1,3) signed triangles = 2 C(n+2,3) = 2, 8, 20, 40, 70, 112, 168, 240;
    series(n) = the 2n edges at ONE chosen pixel of them + all 2 C(n+1,3) signed triangles = n(n^2+5)/3
              = 2, 6, 14, 28, 50, 82, 126, 184   (for every choice of the pixel).

So the oscillator numbers are the roots carried by 2, 3, .., 9 mutually adjacent pixels, with no pixel singled out;
the spin-orbit series is the same with one pixel singled out (edges kept only at it). 240 = sum_{n=1..8} n(n+1): the
pixel added to n pixels brings 2n edges and 2 C(n,2) triangles.
240 = 2 C(10,3), looked at once. Found: the 120 chronons (root with opposite) are 36 undirected edges + 84 triangles
= C(9,2) + C(9,3) = C(10,3), the triples of ten points, edge {i,j} read as {i,j,X}; this is S9-equivariant. It does
not lift to roots: the reflection swapping pixels i, j reverses the edge i -> j but keeps the triple {i,j,k}, so an
edge's direction and a triple's sign are two kinds of sign. No S10 or A10 lies in E8's Weyl group (by hand: an
element of order 21 would have its seventh power of order 3 fixing six dimensions, centraliser Z3 x W(E6), and 7 does
not divide 51,840; a random walk of 5000 elements met orders 2 to 30 and no 21, a look and not a proof). Tried and
gave nothing: the centre s/9 as the tenth point (it enters only as -s/3 in the triples); NOT tried: the affine
direction delta of E9 as the tenth index, Pascal's rule in sl(10) language. Kept as an open lead, not excluded.

**3. The tick.** W fixes the origin pixel. S_a = {0, the five, three added} goes to S_b; the two share six pixels (a
5-simplex: the origin and the five). Two ticks keep S_a: a 5-cycle, a 3-cycle and the fixed origin. The three new
pixels of S_b are, on S_a, the six-fillers of S_a named by two of its added three, s/3 - h_i - h_j. The triple of the
three added pixels is the changer (the W root), which the tick reverses.

    a place pixel hops by a mover, W h - h = h_(k+1) - h_k: to an ADJACENT pixel;
    an added pixel hops by a vector of norm 4: to a pixel two apart;
    of the 240 neighbours of a pixel: <W a, a> = +1 for 10 (the five and their opposites), 0 for 102, -1 for 126,
    -2 for 2 (the changer and its opposite).

Of the 17,280 simplices at a pixel the tick fixes none; orbits {length: number} = {2: 2, 3: 4, 5: 48, 6: 4, 10: 62,
15: 252, 30: 420}; exactly S_a, S_b and their opposites are in orbits of length 2.
Affine tick A x = W x + theta (CRY-1835): the origin pixel hops by ONE ROOT a tick, A^(t+1) 0 - A^t 0 = W^t theta
(thirty different roots, theta's ring); A^30 S = S + b, b = -(sum of the five), |b|^2 = 30. theta on S_a is the
opposite of the triple (one of the five, two added). A day of A on S_a: 30 simplices, 246 distinct pixels of 270;
consecutive simplices share NO pixel; any two of the day share at most one (24 pairs of 435). The nine pixels of S_a
move by vectors of norm 2, 2, 4, 4, 4, 6, 6, 8, 10 in one affine tick: not a hop of one root for each.
So 'what neighbours exchange in a tick' is a hop of one root only for the origin (theta) and, in the frame of the
origin, for the five places (movers). It is not one for the simplex as a whole.

**4. The algebra as the connection.** x~y by a and y~z by b: x~z iff <a,b> = -1 (all pairs). m mutually adjacent pixels:

    m | containing a pixel | containing an edge | per pixel of the raster | a further pixel can join in
    2 |     240 |     1 |   120 | 56 ways
    3 |    6720 |    56 |  2240 | 27
    4 |   60480 |   756 | 15120 | 16
    5 |  241920 |  4032 | 48384 | 10
    6 |  483840 | 10080 | 80640 | 6
    7 |  483840 | 12096 | 69120 | 3
    8 |  207360 |  6048 | 25920 | 1 (138,240) or 0 (69,120)
    9 |   17280 |   576 |  1920 | 0

One Weyl orbit for m = 2, 3, 4, 5 and 9 (and 6 by CRY-1872); two for m = 8. The 2240 closed threes are the 2240
triangles per pixel. The raster is NOT only simplices: a third of the eights of pixels lie in no nine (by hand: faces
of the cross-polytope cells, 16 pixels in pairs two apart).
The sign. For an oriented triangle of pixels with edges a, b in turn take N(a,b), [e_a, e_b] = N(a,b) e_(a+b).
Eight conventions: Frenkel-Kac in four orders of the nodes, Chevalley's normalisation, three arbitrary rephasings.

    corners in a fixed order, f(x<y<z) = N(y-x, z-y): product of the four face signs of a tetrahedron = +1,
        all 60,480 tetrahedra at a pixel, all eight conventions. This IS Jacobi's identity for four roots round a
        tetrahedron (a + c no root):  N_ab N_(a+b,c) = N_bc N_(a,b+c).
    with [e_a, e_-a] normalised alike (Frenkel-Kac, Chevalley): N(a,b) is the same from each corner of the triangle;
        round every tetrahedron N_ab N_cd + N_bc N_ad = 0 (181,440 closed paths).
        Frenkel-Kac: the reversed triangle has the opposite sign (an oriented sign).
        Chevalley: the same sign: a sign of the bare triangle, and a Z/2 cocycle on the tetrahedra.
    octahedra (six pixels, three pairs two apart, no tetrahedron inside; 6000 sampled): product of the eight face
        signs = +1 in all eight conventions.

So the bracket does define a consistent (closed) sign on the triangles of the raster; consistency is Jacobi.
The closed four (30 on the five places). In pixels: p, p', n, n' are four pixels each adjacent to both ends 0 and h
of one edge and two apart from each other: a regular tetrahedron of side 2 about the edge's midpoint, at right angles
to it. About any edge there are 630 such fours among its 56 common neighbours, all with sum 2h (6 on the five places
of the two kinds). The neutral legs n, -n~, n', -n~' (n + n' = n~ + n~') are a closed path round a tetrahedron of
adjacent pixels, and

    [[e_n, e_-n~], e_n'] = [e_n, [e_-n~, e_n']]            (30 of 30, all eight conventions; n + n' is no root)
    N_ab N_cd N_bc N_ad = -1                                (30 of 30, normalised conventions)
    Omega = sum_x e_x (x) e_-x / K(e_x, e_-x):  e_n (x) e_n'  ->  A e_n~ (x) e_n~' + B e_n~' (x) e_n~,  A = B
                                                            (30 of 30, all eight conventions).

Answer to run 2160's question: the two re-pairings ADD on the symmetric pair and cancel on the antisymmetric pair.
The product of the two mass-triangle signs alone, N(p,n~) N(p',n~'), depends on the convention (18:12, 6:24, ..): it
is not a quantity.

**5. Pixels and charges (labels A).** Y(x) = <x, sum of the five>/6 and T3(x) = <x, c>/2 are linear on the lattice
(240 of 240). A charge of a root is therefore a DIFFERENCE between two pixels; a pixel has one only against a
reference. From the origin pixel: (Y, T3, Q) = (0,0,0); (1,0,1) five times; (5/6, -1/2, 1/3) three times on S_a
(Q = 4/3 on S_b). From the centre s/9 (sums are zero):

    S_a:  Q = -2/3 (origin),  +1/3 (the five),  -1/3 (the added three);   S_b:  Q = -1,  0,  +1/3.

Parity of <p, c>: 6 even + 3 odd on the tick's simplex. Every one of the 256 parity patterns on the eight places is
<., v> mod 2 for some lattice vector v (index 3 is odd), so any split of the nine can be had; with v a root the odd
pixels number 2, 3, 6 or 7 (56, 112, 56, 16 roots); 4 + 5 needs a vector of norm 4.

## READING (kept apart)
- 'The pixels are connected by the algebra': exact as far as this: adjacency closes into triangles exactly where the
  bracket is not zero, and the bracket's sign is closed on tetrahedra by Jacobi. The part is the whole in this sense:
  nine mutually adjacent pixels carry all 240 roots, as their edges and triples. That the bracket is what neighbours
  DO to each other in a tick is not shown: the tick's hop is one root only for the origin and the five.
- Oscillator closure n = n + 1 adjacent pixels; spin-orbit closure = the same seen from one of them: exact as counts,
  a reading as closures (as CRY-1868, CRY-1883).
- 'A nucleon is a pixel, a nucleus of A nucleons = A mutually adjacent pixels': then A <= 9 fits one simplex, and all
  sub-simplices of a size are alike (one orbit; S9), so nothing here tells A = 5 or 8 (which have no bound nucleus:
  textbook, from memory, no file of the repo used) from A = 4 or 9. Proton against neutron pixel: not available.
  T3 = <x,c>/2 needs a reference pixel; from the origin the tick's simplex is 6 + 3 (not 4 + 5), from the centre the
  charges are thirds summing to zero, the charges of the nine of sl(9), not of nucleons. In the picture of runs 2156
  to 2160 a nucleon is a ROOT (a neighbour as seen from one pixel), and the proton and neutron roots of one slot are
  adjacent pixels joined by c. The two pictures are not the same and this run does not join them.
- The centre charges -2/3, +1/3, -1/3 look like quark charges: a count match, kept as a lead, nothing claimed.

## Predictions: held and FAILED
Held: 1 (all); 2 (both series; chronons = triples of ten; no root-level form; no order 21); 3 (six shared pixels,
5-cycle and 3-cycle, 4 simplices in orbits of length 2, hops by a mover and by norm 4); 4 (240, 6720, 60,480,
483,840, 207,360 = 138,240 + 69,120, 17,280; orbits; 56 and 576 on an edge; Jacobi on tetrahedra); 5 (any split;
6 + 3; thirds).
**FAILED**: 'the tetrahedron product +1 and N_ab N_cd N_bc N_ad = -1 in EVERY sign convention': false as written.
Under an arbitrary rephasing of the e_a the corner-to-corner equality N(a,b) = N(b,c) and the boundary form fail
(about half the tetrahedra give -1); they hold when [e_a, e_-a] is normalised alike. The convention-free statements
are the fixed-order form and the two-bracket form above. Also failed: I asserted the reversed triangle has the
opposite sign in Chevalley's normalisation; it has the same sign there.
Did not know, now known: fours 241,920, sixes 483,840; orbit lengths of the tick on simplices (3, 5, 6, 10, 15, 30
all occur); consecutive simplices of the affine tick share no pixel (guess 'few' held); octahedra +1; 630 fours an edge.
Slips: the first script's three checks were worded for the failed prediction and were rewritten (results unchanged);
a dead placeholder line (`Yl`) and a vacuous clause in the '17,280' check are left in run.py, harmless.

## Limits
Computed, not proven (the by-hand lines are short arguments, not Lean). One order of the reflections. Octahedra
sampled (6000), not all. The cross-polytope and the 1920/135 are from memory of the textbook, not opened. The sign is
the bracket's; no amounts, no energies. The affine tick is CRY-1835's (theta added each tick); other couplings of
pixels (the plate's hop, CRY-1812) were not run. Not read by a hostile referee. No measurement used.

## New relative to which record
CRY-1834, CRY-1867 (eight places, the grade, 17,280, no nine): new: the origin is the ninth corner, the nine are alike
(S9 with translations), the rule root = edge or signed triple of pixels, 960 x 18, the grade as a choice of pixel.
CRY-1868, CRY-1883: the series restated on n + 1 pixels (CRY-1883 had 'n + 1 of nine indices' in a clause); new: the
spin-orbit series = one pixel singled out; chronons = triples of ten points and why roots are not.
CRY-1835: new: the tick on simplices (orbits, shared pixels, which hops are roots). CRY-1872: clique counts for all m,
two classes of eight. CRY-1809, CRY-1626: new: the sign as a closed sign on the raster's triangles.
CRY-1886 (re-pairing sign left open): answered. CRY-1885: charges as differences of pixels; centre charges.

Next computation: the tick's 12 pixels (S_a and S_b together) as one object: its roots, and whether the affine day's
246 pixels with their adjacencies close into a tube whose cross-section is that object.
