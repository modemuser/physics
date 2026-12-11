# run2170: the tower inside itself, shifted by nine: E_n > E8 + E_(n-9) + line, the chain to E40, the islands (9 Dec 2026)

One exploratory run to a brief (a subagent's run; our guess of 9 Dec: the missing structures are further up, 'our
islands'). `predictions.md` (closed before `run.py` was written), `run.py` (48 s;
`PYTHONPATH=. .venv/bin/python sims/run2170/run.py > sims/run2170/out.txt`), `out.txt`, `out_first_pass.txt`,
`results.json`, `err.txt` (empty, exit 0), `draft_record.json` (a list of three drafts). Nothing outside
`sims/run2170/` touched; nothing filed; no git. 25 checks in the final script, none failing (three failed on the first
pass: see FAILED). Observer's side for parts 1, 2, 4, 5 (lattices above the stack, no tick applied); part 3 iterates a
Coxeter element above the stack, a probe (as CRY-1757). Labels: none.

## Searched first
`registry.py find` and `seen.py`: 'shift by nine', 'E_(n-9)', 'tower inside', 'second modem', 'E21', 'E29', 'islands',
'E8 + E8', 'Niemeier'. On file: CRY-1902 (t-perp = A2+A1, A4, D5, E6, E7, E8 at n = 12..17; E18 and E19 by hand),
CRY-1907 (three E8s of E17; floor((n-1)/8) orthogonal E8s; E25, E33), CRY-1909, CRY-1753, CRY-1759, CRY-1769,
CRY-1775, CRY-1776 (returns n = k mod h_k; E21, E29 as overlaps of clocks), CRY-1757, CRY-1760, CRY-774, CRY-1170
(the polynomial). NOT on file (0 hits): the shift by nine for all n; other pairs (a, b); the chain; the turn against
the splitting; the rest lattices at E18 to E21; a second (3,1) lattice.

Notation: M_n = Z^k on the k = n - 8 null links, <a,b> = a.b - AB (A = sum of coefficients); N = sum of the links;
t = 3N - (k-1)(n_1+n_2) = (4-k, 4-k, 3^(k-2)), t_0 = t / gcd(n-9, 3). E_m = the lattice of the diagram T(2,3,m-3).

## Results. STRUCTURE (exact; asserted in run.py unless marked 'by hand')

**1. The statement holds for every storey (checked n = 12..60).**

    <t, a> = -(k-1) (2(a_1+a_2) + a_3 + .. + a_k)
    simple system of t-perp:  n_1-n_2 (node 1),  n_(k-1)+n_k-n_1 (3),  n_(k-1)-n_k (2),  n_(k-2)-n_(k-1) (4),  ..,  n_3-n_4 (last)
    Gram = Cartan matrix of E_(n-9);  it spans ALL of t-perp;  det = 18 - n
    <t_0,t_0> = (n-9)(n-18)/g^2,  g = gcd(n-9,3);     index [E_n : E8 + E_(n-9) + Z t_0] = |n-18|/g
    bookkeeping:  (9 - n) index^2 = 1 x (18 - n) x <t_0,t_0>

t is time-like for n < 18 (E_(n-9) positive), null at 18 (t-perp is the affine E8 with radical t_0), space-like for
n >= 19 (E_(n-9) Lorentzian, signature (n-10, 1): explicit simple system, signature in digits). Index 1 (the sum is
all of E_n) at n = 15, 17, 19, 21 only. Small storeys: n = 10: A1 (index 2); n = 11: Gram [[2,1],[1,4]], det 7, one
pair of roots: this 'E2' is not the latch A1 x A1 (det 4). By hand (why nine): E_n is K-perp in Z^(n,1), K = (3;1^n);
a vector f of norm 1 with <f,K> = 3 cuts K into a characteristic vector of norm (n-9) - 9; nine is three squared.
Textbook, from memory, not opened.

Other pairs, E_a on the first a nodes (C(a,n) = {(c;y): sum y = (9-a)c}, form y.y' - (9-a)cc'): three stable
families found by explicit simple systems, valid for every n to 40:

    (8, n-9):  index   |n-18| / gcd(n-9, 3)
    (7, n-8):  index 2 |n-17| / gcd(n-9, 4)
    (4, n-5):  index 5 |n-14| / gcd(n-9, 5)
    in one line: s |n-10-a| / gcd(n-9, beta s),  s = 9 - a,  (s, beta) = (1,3), (2,2), (5,1): s (beta^2 + 1) = 10 (by hand)

No family for a = 6, 5, 3 (six core nodes on seven coordinates, |c| <= 2, exhausted). Per storey: 12: {8,3}, {7,4};
13: {8,4}, {7,5}; 14: {8,5}, {7,6}, (4, E9); 15: {8,6}, {7,7}, (4,10); 16: {8,7}, (4,11); 17: (8,8), (7, E9), (4,12);
n >= 18: (8, n-9), (7, n-8), (4, n-5). So E12 sits beside the hub A4 in E17 (index 15), beside E7 in E20 (index 6),
beside E8 in E21 (index 1). (6,8) with E6 on the first six nodes: none in the box; the E6 of {8,6} at E15 is another E6.

**2. The chain** (every step by explicit vectors: new links n'_1 = -(node 9 + theta'), n'_j = n'_(j-1) - node_(8+j)).
E_n > E8^j + E_r + j lines, j = floor((n-1)/9), r = n - 9j in 1..9. Table in out.txt (section 2); short form:

    r:   1 = A1   2 = det-7 lattice   3 = A2+A1   4 = A4   5 = D5   6 = E6   7 = E7   8 = E8 (one more holon)   9 = E9 (a stack)
    n:   10,19,28,37 | 11,20,29,38 | 12,21,30,39 | 13,22,31,40 | 14,23,32 | 15,24,33 | 16,25,34 | 17,26,35 | 9,18,27,36
    E8s by the chain: 1 (9..16), 2 (17..25), 3 (26..34), 4 (35..40);  most possible (CRY-1907): 1, 2 (17..24), 3 (25..32), 4 (33..40)
    index of the whole sum = product over the steps (m > m-9) of |m-18|/gcd(m-9,3) (2 for the step 10 > 1); none when the
    chain passes E18 (n = 0 mod 9: t_0 is null and lies in the E9)
    lines: one time-like (the last, if r <= 8), the others space-like

E38 = 38 > 29 > 20 > 11 > 2: four E8s, the det-7 lattice, lines of norm 580, 220, 22, -14, index 3080: not special;
same class as 11, 20, 29. No one rule: returns of the turn n = k + h_k = 9, 13, 18, 25, 38 have remainders by nine
9, 4, 9, 7, 2, equal to k only at 25 (h(E7) = 18 = 2 x 9); most E8s jumps at n = 1 mod 8; the chain's at n = 8 mod 9.
At 25 the chain gives two E8s and an E7 (index 14); CRY-1907's third E8 there is on another axis.

**3. The turn does not follow the nesting.**

    chi_n = [x^(n-2)(x^3-x-1) + x^3+x^2-1]/(x-1)          (matrix checked at n = 9, 10, 12, 13, 17, 18, 21, 25, 26)
    chi_n = x^h chi_(n-h) - (x^3+x^2-1) (x^h - 1)/(x - 1)   for EVERY shift h  ((x^h-1)/(x-1) = the turn of the chain A_(h-1))
    chi_n = chi_8 chi(A_(n-8)) - x chi_7 chi(A_(n-9))        (the diagram's own identity: cut the edge 8-9)

So for d | h, d > 1: Phi_d divides chi_n exactly when it divides chi_(n-h): CRY-1753's rule of returns in one line (new:
the identity; the rule was computed). With h = 9 the shift carries Phi_3 only (Phi_9 never divides): chi_n and
chi_(n-9) share Phi_3 when 3 | n and nothing else; Phi_30 divides chi_n only at 38. Nine is not special in the
polynomial. The turn pushed back onto the E_(n-9) part (n = 12..17, 19..22, 25, 26): not chi_(n-9), not an isometry,
|det| = |2n-27| / |n-18|, and no non-zero subspace of the part is kept. lambda_n against lambda_(n-9) (digits):
ln-ratio 1.70, 1.34, 1.20, 1.04, 1.03, 1.009, 1.0009 at n = 19, 20, 21, 25, 26, 30, 38: no relation, both tend to the
plastic number. The returns are sub-diagrams E_k + A_(h-1) (CRY-1759); the shift by nine is not a sub-diagram.

**4. The islands.**

    E17 = E8 + E8' + <-8>                                   (CRY-1902)
    E18 = E8 + E8' + H,   H = [[0,3],[3,4]] up to basis (det -9, not U(3)); two null lines, each of divisor 3,
          t_0 = (-2,-2,1^8) and (-7,-7,-4,5^7), product -9;  <n_1, t_0> = -6;  t_0 = +-(node 9 + theta')
    E19 = E8 + E8' + U + <10>,   t_0 = (-7,-7,3^9)           (t-perp = E10's lattice, even unimodular (9,1))
    E20 = E8 + E8' + U + [[2,1],[1,6]]                       (rest (3,1), det -11: not ours)
    E21 = E8 + E12' + <4> = E8 + E8' + (U + A2)' + <4>,      t_0 = (-3,-3,1^11), index 1
    E26 > E8^3 + lines 136, -8 (index 8); rest of the three E8s [[256,-23],[-23,2]], det -17, no null vector
    E27 > E8 + E8' + E9'' (a stack at the end);  E29 > E8^3 + det-7 + lines 220, 22, -14 (index 154)
    E30 > E8 + E21' > E8 + E8' + E8'' + (U + A2)'' + <4> + <28>, index 4 (and 2 more for E12'' > E8'' + E3 + <-2>)

The second space-time at E21: its four null links are n'_i = 2(n_1+n_2) - n_(7-i) - (n_7+..+n_13), products -1. Its
twelve steps are OUR steps among links 3, 4, 5, 6 with the sign reversed (n'_i - n'_j = -(n_(7-i) - n_(7-j))): it has
the same three directions of space as the stage {3,4,5,6} and another time axis, N' = (8,8,-1^4,-4^7), <N',N'> = -12:

    cosh(N', n_3+..+n_6) = 5,     cosh(N', n_1+..+n_4) = 13/2,     cosh^2(N', N_13) = 256/13

It meets the span of our first four links in a line. Two orthogonal space-times never occur: the form has one
negative direction (E30 has three holons, ONE (3,1) lattice, two space-like lines).

**5. Holons and what is between them.** The rest of A orthogonal E8s (the chain's) at n = 8A + 4:

    n = 12, 20, 28, 36:   rest = U + [[2,1],[1,4A-2]],   det -(8A - 5) = -3, -11, -19, -27

A = 1 is U + A2 (six roots in the binary part); A = 2, 3, 4 have one pair of roots and a vector of norm 6, 10, 14.
Rests by rank: a time-like line at 17 (-8), 26 > rank 2 (-17), 35 > rank 3 (-26) on the chain; a (1,1) plane at 18, 26;
(2,1) at 19, 27, 35; (3,1) at 20, 28, 36. By hand: the rest of any unimodular sum of E8s has the discriminant group of
E_n, cyclic of order n - 9, whatever E8s are chosen. Rapidity between N and t (n = 10..17):
cosh^2 = (k+2)^2/(k(10-k)) = 1, 25/21, 3/2, 49/25, 8/3, 27/7, 25/4, 121/9.

## READING (not forced)
E_n holds the tower again nine storeys down, beside a holon: 'shift by nine' is a fact of the lattice at every storey,
and nine is three squared (the 3 of K), not the nine reflections of a tick: the turn does not follow it. Islands as
the lattice gives them: E17 two holons on one time-like line; E18 two holons and a plane with two null lines (two
light directions, each a stack for the second holon, both of divisor 3: a second modem in that sense; two null lines
are exchanged by a reflection of their plane, not by a boost, which keeps each); E19 two holons with a (2,1) piece;
E20 two holons with a (3,1) piece that is not ours; E21 two holons with a copy of OUR U + A2 and one more space-like
line: the first storey where two holons are joined by our space-time lattice. That copy has the space of one of our
stages and another clock (cosh 5). E38 is nothing on this ladder. For nuclei: nothing computed singles out four
holons; the rest lattice between A holons is U + [[2,1],[1,4A-2]], and it is A = 1 (ours) that is singular, having the
A2. Counts that do not depend on a frame and could carry sizes: the indices, the norms <t_0,t_0>, the binary forms'
4A - 2, and the cosh above; none is compared with anything here.

## Predictions: held / FAILED
Held: P1 (statement, index, det-7 at 11, families 8, 7, 4 and none for 6, 5, 3), P2, P3, P4 for E19, E20, E21, E26,
E38 and 'H is not U(3)', P5.
FAILED: (a) P1's 'six, five, three occur only as the partner of 8': they are also partners of 7 at n = 12, 13, 14
({7,4}, {7,5}, {7,6}). (b) P4's guess H = [[0,3],[3,2]]: it is [[0,3],[3,4]] (c = 4 mod 6). (c) First pass, check 2a:
the index formula gives 8 for the step 10 > 1; it is 2. (d) First pass, check 4f: I wrote index 4 for the whole
chain of E30; the last step adds 2. (e) First pass: the links of the second space-time against ours with the wrong
sign. Not predicted: (4,12) at E17; the shared space at E21; the shift identity for every h; |det| = |2n-27|/|n-18|.

## Slips, limits
- 'All pairs' is NOT settled: E_a only on the first a nodes (or as partner), a = 3..8, one layout, |c| <= 2 (families)
  and |c| <= 1 or 2 (partners b <= 8). Other positions of E_a and larger vectors were not searched; 'none' means that.
- The model C(a,n) and the reason s(beta^2+1) = 10 are by hand (Cartan matrix of the model checked at four n).
- Signatures by floating eigenvalues. The split U + binary at E36 needed a reduced basis (float LLL choosing an
  integer change of basis; the result exact). Uniqueness of the rest in its genus: textbook, from memory, not opened.
- One choice of t (links 1, 2) and of E8' inside each E_(n-9) (its first eight nodes); the second space-time's
  position at E21 depends on them. Turn in the standard order only; compression for 12 storeys.
- Polynomial formula for chi_n: matrix check at nine storeys, otherwise CRY-774, CRY-1170.
- Not read by a hostile referee. Nothing in Lean.

## New relative to which record
CRY-1902 (n = 12..17; 18, 19 by hand): every n to 60 with the index and the bookkeeping; E18's H, E19, E20, E21 exact.
CRY-1907 (most E8s; E25, E33): the nine-chain beside it, its indices, the rests U + [[2,1],[1,4A-2]].
CRY-1753, CRY-1759: the shift identity behind the rule of returns; the nesting is not their mechanism.
src/python/physics/spacetime (U + A_(n-10)): the families (7, n-8), (4, n-5). New altogether: a second copy of U + A2 at E21.

## The one computation to do next
E21 on its thirteen links: the 715 four-link stages against the second space-time (which stages share its space, the
bodies of E8' and of the first holon in it), i.e. run 2168's part 3 one island up.
