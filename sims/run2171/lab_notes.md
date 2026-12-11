# run2171: both sides extended: finite crystals inside the Lorentzian storeys, Lorentzian complements below E12, and one equation for angle and rapidity (9 Dec 2026)

One exploratory run to a brief (a subagent's run; 9 Dec: 'we can extend E8's discreteness further up, and we
can extend the observer space continuousness down, and the math will kind of check out').
`predictions.md` (closed before `run.py` was written), `run.py` (27 s;
`PYTHONPATH=. .venv/bin/python sims/run2171/run.py > sims/run2171/out.txt`), `out.txt`, `results.json`, `err.txt`
(empty), `draft_record.json` (a list of three drafts). Nothing outside `sims/run2171/` touched; nothing filed; no git.
30 checks in the final script, none failing (four failed on the way: see FAILED and slips).
Sides: parts A (crystals, clocks), B1 to B3 and C are the observer's side (lattices above the stack); applying the
tick or the turn c_n above the stack is a probe (as CRY-1757). Standard order of the nine reflections, then
s_10..s_n. Labels: none, except the proton / neutron roots and closed fours of runs 2156 to 2168 (tick's frame) in C2.
The sibling run 2170 (E_n > E8 + E_(n-9) + line) had only its predictions on disk; not read further, not repeated.

## Searched first
`registry.py find` and `seen.py`: 'complement of E7', 'complement of E6', 'Lorentzian below', 'positive definite
above', 'compact', 'imaginary rapidity', 'Gudermannian'. On file: CRY-1902 (E_n = E8 + M_n; orthogonal to N exactly
the steps; the series A2 + A1 .. E8 for t), CRY-1907 (E17; cosh 11/3; ladder of E8s), CRY-1753, CRY-1757, CRY-1759
(the turn above E8; value at 1 is 9 - n), CRY-1896 (no A3 of E8 kept by the tick), CRY-951, CRY-955, CRY-1518,
CRY-1281, CRY-1312, CRY-1314, BOT-245 (sin theta = tanh phi, Lean), CRY-407 and CRY-410 (old trials, one line each:
'E11 -> E7 x A3', 'E8-perp (3+1) Gram == E6-perp'), run 1846 (complement of E7 + tail), HorizonEntropy.lean (textbook:
a boost at imaginary rapidity is a turn). NOT found: a list of the maximal finite crystals of E_n; a table of
E_k-perp in E_n; Coxeter angles read as rapidities; one function joining the angle below nine to the rapidity above.

## Results. STRUCTURE (exact; asserted in run.py unless marked 'by hand' or 'digits')

**A. Discreteness up.** Real roots of E_n (n >= 10). The chamber is a cone on n rays, the weights w_j;
<w_j, w_j> = det(diagram without node j)/(9 - n): time-like exactly for j = 1..9 (the nine nodes of E9), null for
j = 10, space-like beyond. So for EVERY n >= 10 there are nine finite crystals of rank n - 1, one per node of E9:

    j:        1        2        3            4                 5              6              7              8              9
    R_j:      D_(n-1)  A_(n-1)  A_(n-2)+A1   A_(n-4)+A2+A1     A_(n-5)+A4     D5+A_(n-6)     E6+A_(n-7)     E7+A_(n-8)     E8+A_(n-9)
    (9-n)<w,w>: 4      n        2(n-1)       6(n-3)            5(n-4)         4(n-5)         3(n-6)         2(n-7)         n-8

(computed for n = 9..24, each crystal built by closure, type and rank checked; that these are ALL the maximal finite
systems of real roots is the textbook theorem that a finite subgroup of a Coxeter group is conjugate into a finite
parabolic: from memory, not opened.) Node 9: w_9 = N/(n-9), R_9 = N-perp = E8 + the steps A_(n-9) (CRY-1902).
At n = 9 the same nine systems (E8, D8, A8, E7 + A1, ..) exist but there is no time-like line: all are orthogonal
to the null delta. E12: clocks <w,w> = -4/3, -4, -22/3, -18, -40/3, -28/3, -6, -10/3, -4/3; D11's clock and
E8 + A3's have the same length at E12 only (4 = n - 8). Primitive clock vectors and indices: out.txt, TABLE A.

    the tick W = nine reflections, in E_n:   fixed space = delta and alpha_11..alpha_n, signature (n-10, 0) + one null line
    W n_1 = n_1,    W n_j = n_j + n_1 + theta  (j >= 2)        [theta the highest root of E8]
    the turn c_n fixes no vector (value at 1 is 9 - n);  c_n n_j = n_(j-1) + (n_k + theta)-type shift (run 2168 at 17)

So NO time-like vector is fixed by the tick or the turn: neither keeps any maximal definite crystal, real or not
(a crystal of rank n - 1 is the complement of its clock). What the tick does keep of the node-9 crystal: it fixes
pointwise the steps among links 2..k, an A_(n-10): (n-9)(n-10) roots; it maps 126 roots of E8 to roots of E8 (the
E7 orthogonal to the root phi of CRY-1760) and adds delta-multiples to the rest. E12: of the twelve steps of space
the tick fixes the six among links 2, 3, 4 and moves the six through link 1 out of the crystal (n_1 - n_j ->
-n_j - theta); the turn c_12 keeps six as steps.
Canonical one: (a) N-perp (node 9) is the only one of the nine that holds E8 whole and the only one holding all the
steps; (b) the Weyl vector rho (<rho, alpha_i> = 1) is time-like for n = 10..24 and orthogonal to no real root: the
canonical axis has the EMPTY crystal; the clock nearest rho is node 5 (n = 10..13), node 6 (14..19), node 7 (20..24),
never node 9 (cosh^2 from N to rho: 3721/2480, 1323/698, 4489/2172, 153/73 at n = 10, 12, 16, 17).
Space as a crystal: at E12 the node-9 crystal E8 + A3 has exactly the twelve steps n_i - n_j as its A3. With run
2165 (CRY-1896: the tick keeps no A3 inside E8): this A3 lies outside E8, on the links, and the tick does not keep
it either, but it keeps half of it pointwise (the A2 on links 2, 3, 4): six of the twelve steps never tick.

Lattice roots that are not real (norm-2 vectors; reflections are isometries of the lattice but not in the Weyl
group; none at E10, from memory). Time axes v inside M_n by weights w_i = -<n_i, v> > 0 (all multisets of weights
1..6 for n <= 18, 1..5 above; 5,300 axes): crystals E8 + R with R of rank n - 9:

    weights            R                       n          <v,v> (primitive)
    1^k                A_(n-9)  (steps, real)  all        -(n-8)(n-9)
    1^(k-1), 2         D_(n-9)                 13..24     -4, -20, -6, -28, -8, -36, -10, -44, -12, -52, -14, -60
    1^(k-2), 2^2       A2+A1, A4, D5, E6, E7, E8   12..17  (CRY-1902 reproduced; E6 at 15 with <v,v> = -2)
    1^2, 2^(k-2)       A_(n-10) + A1           11..24     -2 at every n
    2^7, 3^(n-17), 4^2 E8 + D_(n-17)           19..24     E8+A1+A1 (19), E8+A3 (20), E8+D4, E8+D5, E8+D6, E8+D7
    others at 23, 24   A9+A5, D10+A3+A1, D12+A1+A1 (23); D10+A5, D12+A3, an A15 (24)

New here: the D series; A_(n-10) + A1 with a clock of norm -2 at every storey; and three holons' worth at E19 to
E24: E_n > E8 + E8 + D_(n-17) of rank n - 1, in particular E20 > E8 + E8 + A3 (two holons and a twelve, <v,v> = -44).
By hand: none of these is conjugate to one of the nine (a full-rank subsystem of E8 + A_(n-9) holding E8 is the
whole), so each holds non-real roots.

**B. Continuity down.** Q_k = E_k-perp in E8 = E7, D6, A5, A4, A3, A2, A1, 0 (k = 1..8), det 2, 4, 6, 5, 4, 3, 2, 1.

    E_k-perp in E_n = Q_k + M_n  (n >= 9; the same lattice, checked),   det = det(Q_k)(9 - n),
    signature (n-k-1, 1) for n >= 10;   (8-k, 0) + one null line at n = 9;   (n-k, 0) for n <= 8.

So the complement of EVERY storey is Lorentzian from E10 on; the table by (k, n) is in out.txt (TABLE B).
(3,1): (k, n) = (6, 10), (7, 11), (8, 12) only. (5, 9) = A3 + Z delta: twelve roots and a null line. (4, 8) = A4.

    E6-perp in E10 = A2 + U, det -3:  four null links  n_1, n_2, n_1 + n_2 + x, n_1 + n_2 + y  (x, y roots of the A2 = {alpha_8, theta, ..}, <x,y> = 1)
                                      Gram 1 - J, a basis, twelve steps of norm 2, <N,N> = -12:  ISOMETRIC to M_12 = E8-perp in E12
    E7-perp in E11 = A1 + M_11, det -4: NO four null links with Gram 1 - J (index^2 = 3/4 impossible; none in the box); threes exist
    in E10:  E_k-perp = A_(8-k) + U = M_(18-k)  for k = 3..8  (det -(9-k));   not for k = 1, 2 (det -2, -4 against -8, -7)

So E10 already holds, as complements of E7, E6, E5, E4, E3, the space-times of E11, E12, E13, E14, E15 (isometric
lattices; k = 3..7 by Q_k = A_(8-k), by hand from M_n = U + A_(n-10); (6,10) explicit). The tick on the space-time
inside E10: it fixes one link (n_1 = -delta) and no step, and does not keep the lattice (3 of 4 link images and
6 of 12 step images stay in E6-perp). The twelve roots of (5, 9): the tick keeps 6 modulo delta, two ticks 2.

Angles as rapidities under the modem's map u = sin theta = tanh phi, N = (1-u)/(1+u):
    E6 (h = 12): u = 1/2 (m = 1, 5), phi = (1/2) ln 3, N = 1/3, omega = 3/4;  u = sqrt3/2 (m = 4)
    E7 (h = 18): u = sin 20, 40, 80 degrees: roots of 64 u^6 - 96 u^4 + 36 u^2 - 3;  phi = 0.3564, 0.7629, 2.4362
    E8 (h = 30): u = sin 12, 24, 48, 84 degrees: roots of 256 u^8 - 448 u^6 + 224 u^4 - 32 u^2 + 1;  phi = 0.2110, 0.4317, 0.9575, 2.9487
None of the boosts on file equals one of them: stage velocities 3/13, sqrt3/7, 1/5 (CRY-1518), E17's 4 sqrt7/11
(CRY-1907), tanh(ln lambda_n) and tanh(ln lambda_n / 2), n = 10..17 (digits; nearest miss 0.008: 1/5 against sin 12
= 0.2079). By hand: a rational sine of a rational angle is 0, 1/2 or 1 (Niven, from memory), and tanh(ln lambda_n)
has purely imaginary conjugates (i tan theta_j) while sines are real.

The one equation (exact: it is the Coxeter polynomial [x^(n-2)(x^3 - x - 1) + x^3 + x^2 - 1]/(x - 1), checked
against the product of reflections for n = 4..16, divided by x^((n+1)/2)):

    S((n+1) z/2) = S((n-3) z/2) + S((n-5) z/2)
    n <= 8:  S = sin,  z = 2 pi m/h for every exponent m (h = 5, 8, 12, 18, 30 at n = 4..8);  e.g. E8: sin 54 = sin 30 + sin 18 (degrees)
    n >= 10: S = sinh, z = eta_n = ln lambda_n (the boost of the turn);                       E12: sinh(13 eta/2) = sinh(9 eta/2) + sinh(7 eta/2)

    n(z) = 5 + (1/z) ln[(e^(-3z) - e^(-z) - 1)/(e^(3z) - e^z - 1)] = 9 + 30 z^2 + (455/2) z^4 + (24661/12) z^6 + ..   (even in z)
    30 = Phi_2(1) Phi_3(1) Phi_5(1) = 2 x 3 x 5   (the Coxeter polynomial of E9 is (x-1)^2 Phi_2 Phi_3 Phi_5)
    9 - n = 4 sin^2(theta/2) R_n  (n < 9),   n - 9 = 4 sinh^2(eta/2) R_n  (n > 9),   R_n = product of (1 - x) over the other roots, R_9 = 30

One analytic function of z^2: z^2 = -theta^2 < 0 below nine (-0.0439 at E8), 0 at E9, +eta^2 above (+0.0264 at
E10, 0.0539 at E12, 0.0741 at E17, to ln^2 of the plastic constant 0.0791). The continuation is theta -> i eta,
a quarter turn of the angle (the textbook 'boost at imaginary rapidity'); it is NOT the modem's map: artanh sin(2
pi/30) = 0.2110 against eta_10 = 0.1624. (Textbook: the two are tied by gd(i x) = i gd^(-1)(x).) R_n (digits):
22.88 (E8), 30 (E9), 37.85 (E10), 55.45 (E12), 107.35 (E17).

**C. The join.** Dictionary (node-9 crystal as the discrete reading; the turn's boost as the continuous one):

    n    discrete                                     clock <N,N>   continuous                           z^2
    8    W(E8), 696729600                             none          angles only, 2 pi m/30                -0.04386
    9    nine crystals modulo delta (E8, D8, A8, ..)   null delta    the shear (the stack): the modem      0
    10   E8 + A1,  W(E8) x S_2                         -2            (1,1), 2 links, eta = 0.16236         +0.02636
    12   E8 + A3,  W(E8) x S_4                         -12           (3,1), 4 links, eta = 0.23209         +0.05386
    16   E8 + A7,  W(E8) x S_8                         -56           (7,1), 8 links, eta = 0.26881         +0.07226
    17   E8 + A8,  W(E8) x S_9;  also E8 + E8', -8     -72           (8,1), 9 links, eta = 0.27214; N to t: cosh 11/3 (CRY-1907)   +0.07406

Worth of a cluster kept apart (member i a nucleon root a_i on its own link j(i); the vector a_i + n_j has norm 2):

    Wth = -|sum_i (a_i + n_j(i))|^2 = [A^2 - sum_j m_j^2] - |sum a_i|^2,     A^2 - sum m_j^2 = 2 x (pairs on different links)
    deuteron (<p,n> = -1, A2):               2 - 2  = 0     (the sum is NULL)
    triton (p linked to n, n'; A3):          6 - 4  = 2
    closed four (four commuting A1):         12 - 8 = 4     (its links part is exactly N: at rest in space)
    definite side (projection on E8 + A3):   |.|^2 = 3, 19/4, 8;   links part alone m^2 = A(A-1) = 2, 6, 12

The quantity is canonical for A <= 4 (all on different links is symmetric under S_4) and is computable only with
the links; before, the same roots gave |sum a|^2 = 2, 4, 8 alone. GUIDE: measured 1 : 3.813 : 12.720 (values as
quoted in CRY-1898; not opened again). 0 : 2 : 4, 3 : 19/4 : 8 and 2 : 6 : 12 (pairs 1 : 3 : 6) do not match; the
deuteron comes out null. The occupation term for A = 1..8 on four links: 0, 2, 6, 12, 18, 26, 36, 48: it grows by
2(A-1) up to four and by less after (a fifth member shares a link): saturation at four from the four links, the
same count as CRY-1897 / CRY-1899 found in the bracket.

## READING (not forced)
Our two extensions hold in this exact sense. Up: every Lorentzian storey is nine finite crystals with nine
clocks, one per node of E9; the observer's (N) is the one that keeps the holon whole and has space as a crystal
(the steps). Neither the tick nor the turn keeps any of them: discreteness above nine is a choice of clock, and the
machine's own motion changes the clock. What the tick leaves untouched at E12 is the A2 of steps among three of the
four links. Down: the complement of a lower storey is Lorentzian as soon as the whole is; E10 holds E12's
space-time as the complement of E6 (the storey of the sixteen), E11 does not hold it as the complement of E7. Inside
E8 the continuous side is the turn's angle, and angle and rapidity are one function of the storey through nine with
slope 2 x 3 x 5, the product of the three carriers' periods: the modem is the zero of that function. The quarter
turn theta -> i eta is not the modem's Mercator map; whether the two are meant to be one statement is open.

## Predictions: held / FAILED
Held: A1 (nine, types, clock norms), A2 (nothing kept; the six steps), A5, B1, B2 (four links in E6-perp of E10;
none in E7-perp of E11; M_(18-k)), B3, B4, B5 (the equation, 30, theta -> i eta), C1, C2's formula and 'no match'.
FAILED or wrong: (a) A3 guess 'node 4 or 5 nearest the Weyl vector': node 5 only to n = 13, then 6, then 7.
(b) C2: I expected the triton 4 (a chain); the triton class of CRY-1898 is p linked to both neutrons with
<n,n'> = +1, worth 2. (c) Written into the first check and wrong: 'the turn c_12 keeps none of the twelve steps':
it keeps six. (d) First pass: the tick's fixed space at n = 9 has dimension 1 (delta), not n - 9 = 0.
Not predicted: the D series, A_(n-10) + A1 at norm -2, E8 + E8 + D_(n-17) at 19..24; 30 = 2 x 3 x 5 as the value
of Phi_2 Phi_3 Phi_5 at 1; the 126 = E7 kept by one tick.

## Slips, limits
- A: completeness of the nine rests on a textbook theorem (not opened). 'Kept' is one application of W or c_n.
- A4: time axes inside M_n only, weights <= 6 (<= 5 above n = 18); axes with a part in E8 not searched; that the
  extra crystals hold non-real roots is by hand (not the descent test of run 2168). Rank of root sets modulo a
  prime (2^31 - 1), types by rank and count. Short vectors by float LLL + Fincke-Pohst, each re-checked in integers.
- B2: 'no four null links in E7-perp of E11' is a box search plus the determinant argument by hand; M_(18-k) for
  k = 3, 4, 5, 7 by determinant and by hand, explicit only for k = 6.
- B5: the identities at 40 digits plus the exact polynomial identity for n = 4..16; the series by sympy; Niven and
  the Galois argument by hand. lambda_n in digits.
- C2: 'worth' and 'kept apart' are a reading of a + n_j; measured ratios not opened again; nothing fitted.
- Not read by a hostile referee. Nothing in Lean.

## New relative to which record
CRY-1902 (N-perp = steps; the t series): now the full list of nine real crystals per storey with clocks, and the
D, A + A1 and E8 + D_(n-17) series of lattice-root crystals. CRY-1907 (ladder of E8s): E8 + E8 + D_(n-17) between
17 and 25. CRY-1757, CRY-1760, run 2168: what the tick does to links in general (W n_j = n_j + n_1 + theta), its
fixed space, nothing kept. CRY-1896: the twelve steps as the crystal A3 outside E8, half of it never ticking.
CRY-410, CRY-407 (one-line trials): E6-perp in E10 = M_12 made exact with links; E7-perp in E11 is not; the table.
CRY-1753, CRY-1757 (polynomial, value 9 - n), CRY-1281, CRY-1312, BOT-245 (the modem's map): the sine / sinh
equation, n(z) with slope 30, R_n, and that the continuation is not the modem's map. CRY-1518: no match of stage
velocities with Coxeter angles. CRY-1898, CRY-1899: a worth with members apart; no match again.

## The one computation to do next
E20 > E8 + E8 + A3: place the second holon and the twelve steps explicitly (which links carry the A3, how its clock
of norm -44 sits against N and against E17's t), and ask whether a nucleus as roots of the SECOND E8 with steps of
that A3 as separations gives a worth that is not a count of pairs.
