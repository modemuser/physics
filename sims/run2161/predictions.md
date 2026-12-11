# run2161: predictions, closed before run.py was written (9 Dec 2026)

Searched first (registry.py find / seen.py: 'simplex', 'A8', 'sl(9)', 'glue', 'adjacent pixels', 'kissing', 'triangle'):
on file CRY-1834, 1835, 1867, 1868, 1883 to 1886 (places, eights, grade, both series, dictionary), BOT-275 (Coxeter
element of A8 in E8, order nine), CRY-898 (links of E_(9+d) form a simplex; a different simplex), CRY-1809 (meeting and
the cocycle sign). 'adjacent pixels', 'kissing': 0 records. 'sl(9)': one (CRY-1867's sources). Not on file: the nine
pixels as a simplex, roots as edges and signed triples of it, clique counts of the raster, the sign round a
tetrahedron, the tick on simplices.

By hand before computing (A8 picture: v_1..v_9 with <v_i,v_j> = delta_ij - 1/9, pixels p_i = v_i - v_9, p_9 = 0):
1. HOLD expected: nine mutually adjacent pixels; roots = 72 directed edges p_j - p_i and 84 triples with a sign,
   +-(p_i + p_j + p_k - s/3), s = sum of the nine pixels; grade g = 3 for edges out of the origin, +1 triples without
   the origin, -2 triples with it, 0 edges not at the origin. The nine are alike: x -> s_h(x) + h swaps the origin
   with h; the group is S9 = W(A8), affine, about the centre s/9 (a hole, not a pixel). 960 A8's, 17,280 = 960 x 18.
2. osc(n) = 2[C(n+1,2) + C(n+1,3)] = edges (directed) + triangles (signed) of ANY n+1 of the nine pixels;
   series(n) = the 2n edges at the origin + all signed triangles of n+1 pixels containing the origin (needs the origin).
   240 = 2 C(10,3): expect only this: 120 chronons = 36 edges + 84 triangles = triples of ten points, S9-equivariant
   for chronons, not for roots; no S10 in the Weyl group (by hand: an element of order 21 would cube to order 7 inside
   Z3 x W(E6), and 7 does not divide 51,840). No geometric tenth point expected. Guess, may fail.
3. W fixes the origin pixel, carries simplex S_a onto S_b; they share six pixels (origin and the five); W^2 on the nine
   is a 5-cycle, a 3-cycle and a fixed pixel. Of 17,280 simplices at the origin I expect exactly 4 in orbits of
   length 2 (the two and their opposites), none fixed; other lengths: do not know. A place pixel hops by a mover
   (a root); an added pixel hops by a vector of norm 4 (not a root). Affine tick A x = W x + theta: do not know
   whether consecutive images of the simplex share pixels; guess: few (0 to 2).
4. Sets of k roots with product +1 (k+1 mutually adjacent pixels at a pixel): 240, 6720, 60,480, ?, 483,840, ?,
   207,360 (guess: 138,240 extend to an eight in one way, 69,120 in none: faces of cross-polytopes), 17,280.
   One Weyl orbit for k = 1, 2, 5, 8; sevens two orbits. Per edge: 56 triangles, 576 nine-simplices.
   Sign: f(x,y,z) = N(y-x, z-y) on oriented triangles is cyclic, odd under reversal, and its product round the
   boundary of every tetrahedron is +1: this is Jacobi's identity for four roots with one diagonal not a root
   (N_ab N_cd + N_bc N_ad = 0). Expect +1 in every sign convention. Octahedra (not filled by tetrahedra): do not know.
   Closed four: n, -n~, n', -n~' is such a tetrahedron; N_ab N_cd N_bc N_ad = -1 always; under the invariant exchange
   sum e_a (x) e_-a the two re-pairings ADD on the symmetric pair and cancel on the antisymmetric one. The product
   of two mass-triangle signs alone is convention-dependent (expect: varies with the convention).
5. By hand: h_1..h_8 span A8, index 3 (odd) in E8's lattice, so every assignment of parities to the eight is <., c>
   mod 2 for some c: any split Z + N = 9 can be had; nothing forced. With the tick's changer c: 6 + 3. Charges
   relative to the centre sum to zero and are thirds. Expect: 'a nucleon is a pixel' not forced by anything here.
