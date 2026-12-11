# run2171: predictions (closed before run.py was written or run; 9 Dec 2026)

Our idea (9 Dec): E1..E8 discrete, E9 the modem, E10 and up Lorentzian; 'both sides can be extended':
the discreteness up, the observer's continuity down. One run, three parts. Some of what follows was worked out by
hand before writing this file (marked BY HAND); the run checks it. Where I do not know I say so.

Searched first: `registry.py find` / `seen.py` on 'complement of E7', 'complement of E6', 'Lorentzian below',
'positive definite above', 'compact', 'imaginary rapidity', 'Gudermannian'. On file: CRY-1902 (E_n = E8 + M_n; orthogonal
to N exactly the steps A_(n-9); the t-series A2+A1 .. E8), CRY-1907 (E17, cosh 11/3; the ladder of E8s), CRY-1757,
CRY-1753, CRY-1759 (the turn above E8, value at 1 is 9 - n), CRY-1896 (no A3 of E8 kept by the tick), CRY-951, CRY-955
(seats), CRY-1518 (stage velocities), CRY-1281, CRY-1312, CRY-1314, BOT-245 (sin theta = tanh phi in Lean), CRY-410 and
CRY-407 (old trials: 'E8-perp (3+1) Gram == E6-perp', 'E11 -> E7 x A3': one line each, not worked out), run 1846
(complement of E7 + tail, a line), HorizonEntropy.lean (textbook: a boost at imaginary rapidity is a turn).
NOT found: maximal definite root sublattices of E_n as a list; the complement of E_k in E_n as a table; Coxeter angles
read as rapidities; one function joining the angle below 9 and the rapidity above.

## A. Discreteness up
A1 (BY HAND; textbook from memory, not opened: a finite subgroup of a Coxeter group is conjugate into a finite
   parabolic). For every n >= 10 the maximal finite systems of REAL roots are nine, one per node j = 1..9 left out:
   D_(n-1), A_(n-1), A1 + A_(n-2), A1 + A2 + A_(n-4), A4 + A_(n-5), D5 + A_(n-6), E6 + A_(n-7), E7 + A_(n-8),
   E8 + A_(n-9); all of rank n - 1; the clock is the line of the j-th weight, <w_j, w_j> = det(R_j)/(9 - n) < 0
   (node 9: N/(n-9), norm -(n-8)/(n-9)). Leaving out a node >= 10 gives a null or space-like line. At n = 9 no
   time-like line at all (the form is semidefinite).
A2 (BY HAND). Neither the tick W (nine reflections) nor the turn c_n keeps ANY maximal definite crystal, real or not:
   W's fixed space is the complement of nodes 1..9, semidefinite (one null line n_1 and positive directions); c_n has
   no fixed vector (value at 1 is 9 - n). The tick fixes pointwise the steps among links 2..k (an A_(n-10)) of the
   node-9 crystal and nothing of E8; at E12: 6 of the 12 steps fixed, the 6 through link 1 moved.
A3. The Weyl vector's complement holds no real root (it is inside the chamber). Which of the nine clocks is nearest
   the Weyl vector: I do NOT know; guess node 4 or 5 (the hub side), not node 9.
A4. Norm-2 lattice vectors that are not real roots give more crystals from n = 11 (E10 has none: its Weyl group is the
   whole reflection group; from memory). Expect E8 + (A2+A1, A4, D5, E6, E7, E8) at 12..17 (CRY-1902) and others
   E8 + R' for other time axes; which: I do not know. Only axes inside M_n in a small family will be searched.
A5. E12: the node-9 crystal E8 + A3 holds the twelve steps exactly as its A3 (already CRY-1902 in other words): 'space
   as a crystal' is N-perp. With run 2165 (CRY-1896): that A3 is outside E8, and the tick does not keep it either.

## B. Continuity down
B1 (BY HAND). E_n = E8 + M_n, so the complement of E_k in E_n (n >= 9) is Q_k + M_n with Q_k = E_k-perp in E8 =
   E7, D6, A5, A4, A3, A2, A1, 0 for k = 1..8; rank n - k, determinant det(Q_k)(9 - n), signature (n - k - 1, 1) for
   n >= 10, (8 - k, 0) + one null at n = 9, definite (n - k, 0) for n <= 8. So Lorentzian for EVERY k once n >= 10.
   (3,1): (k, n) = (8, 12), (7, 11), (6, 10); (5, 9) is A3 + null (twelve steps and a null line); (4, 8) is A4.
B2 (BY HAND). E6-perp in E10 = A2 + U is isometric to M_12 = E8-perp in E12: four null links with Gram 1 - J exist
   (n_1, n_2, n_1 + n_2 + x, n_1 + n_2 + y, x, y roots of the A2 with <x,y> = 1), twelve steps of norm 2.
   E7-perp in E11 has determinant -4: no four null links with Gram 1 - J (index^2 would be 3/4 or 3). In E10 the
   complement of E_k is M_(18-k) for k = 3..8 and not for k = 1, 2.
B3. The tick on E6-perp in E10: not kept as a lattice; fixes only multiples of delta: one link (n_1), no step.
B4 (BY HAND). No Lorentzian boost equals a Coxeter angle under sin theta = tanh phi: sin of a rational angle is
   rational only for 0, 1/2, 1 (Niven; from memory), and tanh(ln lambda_n) has imaginary conjugates. So 3/13, 1/5,
   sqrt3/7, 4 sqrt7/11 (E17) and tanh ln lambda_n: no match. E6's first angle: u = 1/2, N = 1/3.
B5 (BY HAND). One equation for every storey: with z the Coxeter angle (n <= 8) or the rapidity ln lambda_n (n >= 10),
       S((n+1) z/2) = S((n-3) z/2) + S((n-5) z/2),   S = sin below 9, sinh above 9,
   i.e. theta -> i eta (a quarter turn of the angle), NOT the modem's map; n - 9 = 30 z^2 + O(z^4) with z^2 = eta^2 =
   -theta^2: one analytic function through n = 9. The 30 I expect from a series by hand; not sure of the next term.
   Also (9 - n) = 4 sin^2(theta/2) x (product over the other roots), -4 sinh^2(eta/2) x (...) above.

## C. The join
C1. Dictionary: n = 8: W(E8), angle 2 pi/30; 9: W(E8) on roots modulo delta, a shear; n >= 10: nine finite groups
    (node 9: W(E8) x S_(n-8), clock N) against one boost ln lambda_n.
C2. Worth of a cluster with members kept apart (member i on its own link: a_i + n_j(i)):
    Wth = -|sum (a_i + n_j(i))|^2 = A(A - 1) - |sum a_i|^2 (A <= 4 members, all on different links). I expect
    deuteron 0, triton 4 (if its three roots are a chain), closed four 4: NOT 1 : 3.813 : 12.720. I expect no
    canonical quantity that gives the measured ratios.
