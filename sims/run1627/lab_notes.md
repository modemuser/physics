# run1627: the day as a null rotation: D^k = exp(kX), the quadratic term, four days

## Searched first
registry find "Eichler day null rotation", "parabolic null rotation Galilean boost"; seen.py "hyperbolic day E12", "light-front Bargmann mass". Nothing on D^k as exp(kX), on the Galilean/light-front reading, or on the product of the four days. Builds on run 1622 (D_j, b, delta_j = -n_j; reused through its module), 1619, 1620.

## What is tested, and why
Whether the n_1-shift k (e.b) + 15 k^2 (m.delta) of the day is an acceleration with physical content or only the frame kinematics of a null rotation in the Lorentzian space E8 + M; what the day does to mass; what the four non-commuting days generate.

## Predictions (before running)
1. D = exp(X), X x = -(x.b) delta + (x.delta) b, X^3 = 0; D^k = 1 + kX + k^2/2 X^2 with X^2 x = -30 (x.delta) delta. Block: a := m.delta is conserved; m_k = m + (k e.b + 15 a k^2) n_1 (delta=-n_1), e_k = e + k a b.
2. mass^2(k) := e_k.e_k - x.x = mass^2_0 + 2 k a (e.b) + 30 a^2 k^2 (quadratic, from the E8 side). In the 3-space (n_1, n_2, b) D is a null rotation.
3. Verdict guess: kinematic. It is the light-front Galilean boost: a = x.delta is the Bargmann mass (p_+), e is a transverse momentum, the day boosts by velocity b: e -> e + a b, energy shift k e.b + (1/2) a (k b)^2 (the 15 = b.b/2). "Universality in e" is automatic (delta is orthogonal to E8), not an equivalence principle; the coupling a is NOT the Q_M-mass: two states of equal Q_M can have different a (e.g. (1,1,1,0) against (0,1,1,1)), so no mass-independence.
4. D_i, D_j (i != j) are, in the 3-space (n_i, n_j, b), Ad of unipotents [[1,x],[0,1]], [[1,0],[y,1]] with xy = 15 (from trace 17^2 = 289 = 287+2 and 167 for D1 D2^-1: 168 = 13^2-1). xy = 15 >= 4: the pair generates a FREE group of rank 2 (Brenner/Sanov). D1D2 has eigenvalue mu^2, mu = (17 + sqrt 285)/2, so lambda = (287 + 17 sqrt 285)/2 in Q(sqrt 285).
5. The four-day product has an eigenvalue > 1 (hyperbolic, grows exponentially); a body at rest m = kw has mass^2 growing like lambda_P^(2 cycles). Orderings: not all conjugate (cyclic shifts are). A time-like fixed direction: I expect NONE (the fixed space of the product is inside E8 perp b plus something null).

## Results
(see below, appended after the run)

1. D_j = exp(X_j) exactly (all four j), X^3=0, X^2 != 0; D^k = 1 + kX + k^2/2 X^2 (checked k<=6); X^2 x = -30 (x.delta) delta. Block form on (m,e), a = m.delta (conserved): m_k = m + (k e.b + 15 a k^2) n_1, e_k = e + k a b (200 random general states, all j).
2. mass^2(k) := -Q_M(m_k) = -Q_M(m) + 2 k a (e.b) + 30 a^2 k^2; x.x = Q_M + e.e invariant (60 states x k<=4). In the invariant 3-space (n_1,n_2,b): n_1 -> n_1, n_2 -> n_2 + 15 n_1 + b, b -> b + 30 n_1; in orthonormal (tau,sigma,y) = ((n1+n2)/sqrt2,(n2-n1)/sqrt2,b/sqrt30): [[17/2,15/2,sqrt15],[-15/2,-13/2,-sqrt15],[sqrt15,sqrt15,1]]; charpoly (x-1)^3, (M-1)^2 != 0: a null rotation.
3. Same m, different e: separation after k days is k (e-e').b along n_1, no quadratic part (computed k=3: 6). Equal Q_M=-6 but a = 2, 3, 2 for (1,1,1,0),(0,1,1,1),(1,0,1,1): the quadratic coefficient is not a function of the Q_M-mass.
4. D_1 = Ad[[1,sqrt15],[0,1]], D_2 = Ad[[1,0],[sqrt15,1]] exactly in the 3-space (symmetric 2x2 matrices, det = -Q). tr(g1g2)=17, tr(g1g2^-1)=-13. xy = 15 >= 4: the pair is free of rank 2 (Brenner/Sanov, textbook ping-pong; not redone). D_1D_2: lambda = mu^2, mu=(17+sqrt285)/2, (17,1) fundamental for a^2-285b^2=+-4 (searched to b<60); rapidity 2 arccosh(17/2)... ln lambda = 5.6639. All six pairs D_iD_j have charpoly (x-1)^10 (x^2-287x+1).
5. P = D_4D_3D_2D_1: all 24 orderings have charpoly (x-1)^8 (x^4 - 100039x^3 - 32799x^2 - 100039x + 1). With y = x+1/x: y^2 - 100039 y - 32801 = 0, disc 3^4 5^2 7^2 17^2 349 (field Q(sqrt349)); y1 = 100039.3279 (hyperbolic, lambda = 100039.32787, rapidity 11.5133), y2 = -0.32788 (elliptic, rotation by 99.4357 deg, theta/2pi = 0.27621). Fixed space 8-dim and positive definite (no time-like fixed direction); moving 4-space lies in span(n_1..n_4,b); the 5th direction is f = 2n_1-2n_2+2n_3-2n_4+b (norm 46). Rest state m=w (a_j = 3): mass^2 per cycle 12, 7841156682, 7.847e19, ...: ratio -> 10007867120.8925 = lambda^2. Reduced words of the four D_j^{+-1} up to length 5: 0 of 22408 equal to 1 (evidence for freeness of all four, not proof).

## Predictions vs results
1, 2, 3, 4 confirmed. 5: confirmed (hyperbolic, orderings, no time-like fixed direction), but I missed the elliptic plane: the product is a boost composed with a rotation (loxodromic), not a pure boost. All 24 orderings have the SAME charpoly (I expected differences); conjugacy not tested.
## Slips / limits
Freeness of the pair rests on the textbook criterion xy >= 4, applied after the exact identification D_i = Ad(unipotent); freeness of all four not proved. "Kinematic" is a verdict about what the formulas contain, not a Lean statement. No Lean, no registry. Galilean/Bargmann reading is a reading (shape), not a derivation.
