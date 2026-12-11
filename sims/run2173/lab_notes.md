# run2173: is the map between the discrete and the continuous reading the modem's projection? (9 Dec 2026)

One exploratory run to a brief (a subagent's run; our lead of 9 Dec: three views of the tower, all discrete, all
continuous, split at E9; 'E21 discrete is kind of equivalent to E12 continuous ... could that mapping be the modem?
... every observer has the modem goggles on'). `predictions.md` (closed before `run.py` was written), `run.py`
(`PYTHONPATH=. .venv/bin/python sims/run2173/run.py > sims/run2173/out.txt`), `out.txt`, `results.json`, `err.txt`
(empty), `draft_record.json` (a list of three drafts). Nothing outside `sims/run2173/` touched; nothing filed; no git.
31 checks, one failing (a failed prediction, kept in the script). After the first pass one block was added to part 2
(the images of the steps printed in full, a control on our own stage, the places' frames): same objects, no new test.
Sides: parts 1, 2, 4 observer's side (lattices above the stack) except the days of the 240 roots (machine side, core's
standard order); part 3 is identities of functions and of the Coxeter polynomial. Labels: none.
The modem's map M: sin theta = tanh M(theta), i.e. cos theta cosh phi = 1. The quarter turn: theta -> i eta.
Textbook, from memory, not opened: the Gudermannian and gd(ix) = i gd^(-1)(x); Niven's theorem.

## Searched first
`registry.py find` and `seen.py`: 'Gudermannian', 'Mercator', 'quarter turn', 'shift by nine', 'discrete view',
'goggles'. On file: BOT-245, CRY-1281, CRY-1312 (the map, Lean, any u; no lattice object), run 2171's draft (the sine
/ sinh equation, n(z) with 30 and 455/2, 'the continuation is not the modem's map', no boost on file a Coxeter angle),
CRY-1518 (stages: E/m = (16-k)/12, speeds 3/13, sqrt3/7, 1/5), CRY-1907, CRY-1909, run 2170's draft (E21 = E8 + E12'
+ <4>, the links n'_i), CRY-1910 (days). NOT found: the stage clocks read inside the crystal; a chord relation;
n(z) written in the carriers; what 455/2 is; a frame's speed against its day's u; the crystal's steps projected on
the second space-time.

## Results. STRUCTURE (exact; asserted in run.py unless marked 'by hand' or 'digits')

**4. One object both ways (the decisive check): M fails; the two readings share a chord.**
Two four-link stages S, S' sharing k links, on K links in all (E_(K+8)); N_S the sum of a stage's links.

    continuous:  cosh eta = -<N_S, N_S'>/12 = (16-k)/12 = 13/12, 7/6, 5/4, 4/3     (= CRY-1518's E/m)
    discrete:    P_S = N_S - (4/K) N  (the stage's clock projected into the crystal N-perp = E8 + A_(K-1)),  |P_S|^2 = 4(K-4)/K
                 cos theta = <P_S, P_S'>/|P|^2;   at E16 (K = 8): |P|^2 = 2 and cos theta = (k-2)/2: 60, 90, 120, 180 degrees
    the same vector in both:  N_S - N_S' = P_S - P_S',   |N_S - N_S'|^2 = 2(4-k) = 2, 4, 6, 8
    24 (cosh eta - 1) = 2 (4-k) = 2 |P|^2 (1 - cos theta)        i.e.   12 sinh^2(eta/2) = |P|^2 sin^2(theta/2)
    at E16:   E/m = cosh eta = 1 + (1 - cos theta)/6 = 1 + (1/3) sin^2(theta/2)

At E16 the 70 projected clocks N_S - N/2 with the 56 steps are the 126 roots of an E7 (closed under their own
reflections, rank 7): a stage, read in the crystal, is a root, and the angle between two stages is a root angle.
Mercator would need cos theta = 1/cosh eta = 12/13, 6/7, 4/5, 3/4; the crystal has 1/2, 0, -1/2, -1 (E16), 11/20,
1/10, -7/20, -4/5 (E17), 23/36, 5/18, -1/12, -4/9 (E21). By hand: cos theta cosh eta = 1 needs |P|^2 = 12 + (4-k),
and |P|^2 < 4: never, for any K and k. What holds is the chord law of a sphere of radius^2 |P|^2 and of the
hyperboloid of radius^2 -12 with the same chord: the quarter turn (R^2 -> -R^2, theta -> i eta) with a change of
radius, not its real shadow.
(i) A place: its day has omega = 1/5, u = omega - alpha = -3/5; M gives phi = -ln 2, cosh phi = 5/4, N = 4. As a link
it is null in 35 stages and at rest (m^2 = 4/3) in 35 at E16: speeds 1 and 0. In core's frames at E12 the ten roots
with u = -3/5 have frames (6,6,6,6), (3,4,5,6), (2,4,4,6) and opposites: speed^2 0, 1/24 and one between. No 3/5.
Over the 240 roots: u in {-3/5 (10), -1/5 (50), -1/15 (60), 0 (52), 1/15 (60), 1/3 (6), 1 (2)}; the frame's speed
against N, beta^2 = (4 sum f^2/T^2 - 1)/3, equals u^2 for 8 roots only, all at u = 0 = beta (182 time-like frames).
Coincidence, kept as a lead: |u| = 3/5 and cosh = 5/4 of a place's day are exactly tanh and cosh between two stages
that share ONE link (k = 1). Nothing computed ties them (3-4-5 is the smallest such triple).

**1. Angles against boosts through M.** eta_n = ln lambda_n, n = 10..40 to 12 digits in out.txt (0.162357612008,
0.207332358112, 0.232088197339 at 10, 11, 12; limit ln of the plastic number 0.281199574323). theta_n = gd(eta_n) =
9.26, 11.80, 13.18 .. 15.90 degrees; nu(n) = n(i theta_n) = 8.342, 8.026, 7.848, 7.738, .. 7.4986 (limit): never
within 0.01 of a whole number, never 18 - n (difference +0.34, +1.03, +1.85 ..), and the pure quarter turn n(i eta_n)
= 8.337, 8.015, 7.833 .. 7.472 is no better: n(z) is even, so a storey above nine is carried to a non-storey between
7.47 and 8.34. The other way: of all Coxeter angles of E4..E8 only E8's 12 degrees has M(theta) = 0.210987692552
below the plastic limit: nu = 11.1180427398 (not 12; the half turn theta = 180 gives eta = 0, nu = 9 trivially).
Boosts on file (cosh 11/3; 5, 13/2, cosh^2 256/13; speeds 3/13, sqrt3/7, 1/5; stages 13/12, 7/6, 5/4, 4/3; N against
t at E11..E17; a place's 3/5; the turns at E10..E17), at eta and eta/2, against the 13 angles 2 pi m/h in (0, 90]:
0 exact hits (control cosh 2 -> 60 degrees found). Near misses within 1 degree: 17 of 56 trials; chance expects 16.
The closest: N against t at E11, half rapidity: 12.047 (0.047 from 12); E13 half: 24.095; E11's turn 11.795.
By hand: 4/(lambda_n + 1/lambda_n) has conjugates 2/cos theta_j outside [-2, 2], so no turn above nine is the
Mercator partner of a rational angle. Null for exact hits: 3 of 12,151 rationals cosh^2 = p/q (p, q < 200).

**3. The block, and the carriers in n(z).** With u = sin theta = tanh phi:

    R(theta) = sqrt(1-u^2) 1 + u J,      B(phi) = (1 + u sigma_x)/sqrt(1-u^2),      tr R tr B = 4 = (trace of the shear)^2
    (2 - tr R)/(2 + tr R) = (tr B - 2)/(tr B + 2)      [tan^2(theta/2) = tanh^2(phi/2)]

The modem's map keeps the off-diagonal entry u and inverts the diagonal; the quarter turn keeps the trace
(2 cos(i eta) = 2 cosh eta). The tick's block is [[0,1],[-1, 2 cosh z]] with trace 2 + (n-9)/R_n: the storeys move
along the TRACE (the quarter turn), and the shear at nine is the fixed point of both maps (trace 2, u = 0).
The storey function in the three carriers (exact, sympy; x^7 F + G = (x-1)^3 Phi_2 Phi_3 Phi_5):

    e^((n-9) z) = 1 + 8 sinh(z) sinh(3z/2) sinh(5z/2) / (e^(2z) + e^(3z) - e^(5z))
    n(z) = 9 + 30 z^2 + (455/2) z^4 + (24661/12) z^6 + ..
    30 = 2 x 3 x 5;    455/2 = 30 [ (2^2 + 3^2 + 5^2)/24 + (5^2 - 3^2 - 2^2)/2 ] = 30 (19/12 + 6)

8 sinh sinh sinh = 30 z^3 (1 + (4 + 9 + 25) z^2/24 + ..); the denominator is 1 + (2 + 3 - 5) z + (4 + 9 - 25) z^2/2
+ ..: its first-order term is absent because 2 + 3 = 5, and (25 - 9 - 4)/2 = 2 x 3. So the second-order number is
the sum of the squares of the three periods (38) and the product 2 x 3; nothing else enters. Below nine the same line
with z = i theta has sin(theta) sin(3 theta/2) sin(5 theta/2).

**2. The lattice form.** Roots of the nine crystals against the observer's clock N: <x, N> = (K-1) c, c the
coefficient on node 9, c in {0, 1} for nodes 2..8, {0, 1, 2} for node 1 (D_(n-1)), 0 for node 9. As a tanh
(u^2 = s^2/(1+s^2), s^2 = (K-1) c^2/(2K)): E12: u^2 = 3/11 and 3/5 (twelve roots of D11); E21: 6/19, 24/37. The
modem's set is u in {-3/5, -1/5, -1/15, 0, 1/15, 1/3, 1}: not the image; the one overlap is 3/5 as u^2 against 3/5
as |u|. (Reading a space-like root's height as a tanh is a choice.)
E21, the crystal E8 + A12 against the second space-time M'_12 (links n'_i of run 2170; A = links 1, 2; B = 3..6;
C = 7..13): the orthogonal projection of the 156 steps onto M'_12 lands on WHOLE vectors of M'_12:

    BB (12 steps) -> the twelve steps of M'_12 (one each)             AB (16) -> +-(sum of three links'), norm -6, speed 1/3
    BC (56)       -> +- a null link n'_i (7 steps on each)            AC (28) -> +- N' (14 on each): its clock
    AA, CC (44)   -> 0                                                never a sum of two links'

So the discrete crystal at E21 casts on the second space-time exactly its frame: steps, the four null links, the
clock. Control: the same steps projected on our own stage (links 1..4) are not whole (thirds). The crystal's own
clock N_13 projects onto -16 N'. This map is an orthogonal projection, linear; it is not Mercator's.

## READING (not forced)
The three views are joined by the quarter turn, not by the modem's projection. Where one object has both a discrete
and a continuous reading (two stages: a root angle of 60, 90, 120, 180 degrees in the crystal, and a boost of cosh
13/12, 7/6, 5/4, 4/3 between clocks), the two readings share one difference vector, and the relation is the chord
law continued from a sphere to a hyperboloid: 12 sinh^2(eta/2) = |P|^2 sin^2(theta/2). The modem's projection is a
different pairing of the same circle and hyperbola: it keeps u and inverts the trace, where the tower keeps the
trace. As an identity of functions the two are tied (M(theta) = -i M^(-1)(i theta)), and both fix the shear at E9;
no lattice object tested is carried by M. For the paper's 'three views': the all-discrete and all-continuous views
exist (run 2171), the crystal at E21 does cast our second space-time's whole frame by a plain projection, and the
modem at E9 is where trace-keeping (the tower's own continuation) and u-keeping (what an observer reads as a share
of bits) agree; 'goggles' in the sense of M acting between E21's crystal and E12's space-time is not found.

## Predictions: held / FAILED
Held: P1 (no whole nu, not 18 - n, 11.12 for E8's angle where I said 'about 11.2', no exact hit, near misses at
chance); P2 (the crystal holds the second space-time's space, not its time; 3/5 turns up as a square); P3 (the
block; the carriers' form; 455/2); P4 (ii) as predicted with the E7; the 3/5 coincidence; no beta = |u|; P5.
FAILED: P1's range: I wrote 'nu between about 7.5 and 9 (limit near 7.6)'; the limit is 7.498563, below 7.5 from
n = 31 on (and 0.0014 from 15/2: a near miss, not exact; noted, not chased).
Not predicted: that the steps of E8 + A12 land on whole vectors of M'_12 and that 14 of them land on its clock;
the 8 roots with u = 0 = beta.

## Slips, limits
- The brief's '1/5' for a day: the days' set has -1/5 and 1/15, 1/3, 1; I tested 1/5 as a magnitude.
- 'Discrete angle between two stages' is one definition (clocks projected into the total clock's crystal); the plain
  a.b angle (cos = k/4) also fails. Other candidates (pixels of the first E8 under CRY-1909's phi) not tried.
- Part 2: one choice of E8', t and the links n'_i (run 2170's). Why the images are whole is not shown (index 1 at
  E21 is the likely reason; not checked at E20, E30). Heights as tanh are a choice of reading.
- Part 1: digits (30) for lambda_n and nu; near-miss null is a coverage estimate. The Galois argument is by hand.
- Days in core's standard order only. Not read by a hostile referee. Nothing in Lean.

## New relative to which record
CRY-1518, CRY-918 (E/m and speeds between stages): the same stages as roots of an E7 at E16, the common chord and
the law E/m = 1 + sin^2(theta/2)/3; Mercator excluded for every K, k. Run 2171's draft (n(z), 30, 'not the modem's
map'): the carriers' closed form, 455/2 derived, the trace statement of what M does and what the quarter turn does,
nu(n) and the Galois exclusion. Run 2170's draft (E21, n'_i): the crystal's steps cast the second space-time's frame.
CRY-1281, CRY-1312: first test of the map on lattice objects (all negative). CRY-1910: the days' u set (7 values).

## The one computation to do next
The chord law one storey class up: at E17 the stage clocks project to norm 20/9 and the triangles are an E8
(CRY-1907); find the storey and the family of time axes for which the projected clocks are again roots, and test
whether sinh^2(eta/2) / sin^2(theta/2) = |P|^2/12 there is 30 z^2's coefficient in disguise (|P|^2/12 against 1/R_n).
