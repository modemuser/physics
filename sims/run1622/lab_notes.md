# run1622: complex time made exact (spiral = Coxeter turn, arrow = null link)

## Searched first
registry find "complex time spiral translation" (46 records, none on T_9^30 as a translation), "Coxeter element affine translation"; seen.py "affine E9 null root Coxeter", "Eichler translation Heisenberg". Builds on runs 1532/1539/1576/1577 (turns), 1612, 1614 (turn(N) = G*F), 1619 (n_j, delta=-n_1), Physics/SpaceTime/FourNullLinks.lean. CRY-080, CRY-384 not redone.

## Predictions (before running)
1. T_8 order 30, eigenphases m in {1,7,11,13,17,19,23,29}/30.
2. T_9 charpoly (x-1)^2 * Phi_30-type? My guess: (x-1)^2 times the E8 Coxeter polynomial Phi_30(x) (degree 8) -> degree 9?? that is 10, so wrong: degree 9 = (x-1) * Phi_30 only if E9 radical gives one (x-1); Q(E9) has dim 9 = 8 + delta. So predict (x-1)*Phi_30(x), a 2x2 Jordan block only on the 10-dim extension (with Lambda_0 or d), NOT on Q(E9). Task text expected (x-1)^2 and cyclotomics 2,3,5; I predict instead Phi_30 only, since T_9 mod delta is the E8 Coxeter element.
   T_9^30 = translation t_b, T^30 x = x - (x.b) delta, b in Q(E8); guess b = h*(something) such as 2rho or 30*omega_8-type; unsure.
3. In E12: T_9^30 is an Eichler (Siegel) transformation with isotropic vector delta = -n_1: x -> x - (x.b)delta + (x.delta) b - (1/2)(b.b)(x.delta) delta. So E8 charge shifts by (x.delta) b: only states with n_1-pairing nonzero move in E8; the link n_1 itself only rescales along itself.
4. The four days D_j do NOT commute (delta_i.delta_j = -1 != 0); generate an infinite non-abelian group.
5. Salem factors from N=10: Lehmer 1.17628 at E10; E11, E12 larger.

## Results (run.py, part2.py; exact sympy; results.json). Convention: T_N = G*F, F = s2 s3 s5 s7 s9.. first, G = s1 s4 s6 s8 ..; column vectors in simple-root coordinates, Bourbaki nodes (as run 1614).
1. E8: charpoly T_8 = Phi_30 exactly, order 30, phases m/30 for m in {1,7,11,13,17,19,23,29}. Verified.
2. E9 on Q(E9): charpoly T_9 = (x-1)^2 (x+1)(x^2+x+1)(x^4+x^3+x^2+x+1): cyclotomic orders 1,1,2,3,5 (the three arms, A1 x A2 x A4: this is NOT Phi_30). One 2x2 Jordan block at eigenvalue 1 (delta fixed, T v = v + c delta). T_9^30 - 1 has rank 1, square 0: T_9^30 x = x - (x.b) delta, delta = (2,3,4,6,5,4,3,2,1).
   b = -(1,0,0,3,0,2,0,1) in E8 simple-root coordinates (= minus the CRY-265/WebMotion day vector Tday); alpha_j.b = (-2,3,4,-6,5,-4,3,-2), alpha_9.b = 1; b.b = 30. b is the primitive vector orthogonal to the 28 roots of A1+A2+A4 (28 roots, rank 7; norm 30 = 2*3*5 = det); it is NOT 2 rho (2rho has norm 2480), not a weight multiple. Spectrum of e.b over the 240 roots: 0:28, +-1:30, +-2:30, +-3:20, +-4:15, +-5:6, +-6:5.
   Level one (basis alpha_1..9, Lambda_0; Lambda_0.alpha_9=1, Lambda_0^2=0): T^30 Lambda_0 = Lambda_0 + b - 15 delta (checked), the standard translation t_b: 30 ticks = translation by b of the level-one state, with (1/2) b.b = 15.
   Powers: dim fixed space of T_9^k on Q(E9): k=1:1, 2:2, 3:3, 5:5, 6:4, 10:6, 15:7, 30:8 (+ the delta direction handled by the Jordan block: fully trivial only at 30 up to the shift). Ring lengths 2,3,5 are the arms' orders (CRY-252, CRY-249 already carry this, as does the day vector Tday: that part is textbook and already in Lean).
3. E12: T_9 as element of W(E12) restricted to Q(E9) is turn(9) (checked), acts as identity on the n_j-orthogonal part. T_9^30 is exactly the Eichler (Siegel) transformation with isotropic vector delta = -n_1:
   T^30 x = x - (x.b) delta + (x.delta) b - 15 (x.delta) delta,   delta = -n_1, b in E8.
   Verified on random vectors and on all n_j + e (4 x 4 x 240). On (m,e), m in M, e in E8 (x.b = e.b, x.delta = -m.n_1):
   m' = m + [-(e.b) - 15 (m.delta)] delta ;   e' = e + (m.delta) b.
   Links: n_1 + e -> (1 + e.b) n_1 + e (stays on the link, e unchanged; for e.b = -1 the link is consumed: m' = 0, pure E8 root). n_i + e (i != 1) -> n_i + (15 + e.b) n_1 + (e + b): one day moves the E8 charge by +b and the M-part along n_1. k days: n_i + e -> n_i + (k e.b + 15 k^2) n_1 + (e + k b) (checked k=1,2,3). So "one day = one step along n_1 by an amount set by the carried E8 vector" is exact for the M-part on n_1 (but only the n_1-pairing carrying states move in e; the amount is e.b + 15 for the first pairing, quadratic in days).
4. Four days: for each j, beta_j = -n_j - theta is a real root (norm 2), E8 nodes + beta_j give an E9 sharing the SAME E8 (M-perp unique), null root -n_j. D_j := (turn with beta_j)^30 = Eichler E(-n_j, b), same b, verified. D_{j+1} = s_{9+j} D_j s_{9+j} (A3/A4 reflections conjugate them exactly). They do NOT commute (D_i D_j hyperbolic: charpoly (x-1)^10 (x^2 - 287x + 1) for D1D2, 167 for D1 D2^-1, 1022 for D1^2 D2; commutator has trace 51527). So the days generate an infinite non-abelian group (not a lattice of translations); on E8 charge every word moves e only inside e + Z b (checked 200 random words). Freeness not proved.
5. Salem: T_10: Lehmer's polynomial x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1, root 1.176281; T_11: (x+1)(x^10-x^7-x^5-x^3+1), 1.230391; T_12: (x^2+x+1)(x^10-x^8-x^5-x^2+1), 1.261231; T_13: (x+1)(x^4+1)(x^8-x^5-x^4-x^3+1), 1.280638. Spectral radius > 1, so no power of T_N (N>=10) is the identity or unipotent.

## Predictions vs results
P1 confirmed. P2 FAILED in part: I predicted (x-1)Phi_30 and a Jordan block only on the extension; actual charpoly (x-1)^2 times cyclotomic 2,3,5 with the Jordan block already on Q(E9) (the task's expectation was right, mine wrong: T_9 projects to an A1xA2xA4 Coxeter element, not to the E8 Coxeter element). b is not 2rho, not h*weight. P3 confirmed (Eichler form, with e' = e + (m.delta) b). P4 confirmed (non-commuting). P5 confirmed.
Slips: first part2 import clashed with run.py name (fixed). A misprinting debug line for D_1 on n_1 (e=0 case) harmless.
Limits: freeness of the day group not proved; T bipartite cut as run 1614 (all orders conjugate for E9, so b up to conjugacy); no Lean; textbook in kind (affine Coxeter element = translation t_b; Eichler transformation), CRY-252/265 already hold the E9 day in Lean. New here: the Eichler formula inside E12 with delta = -n_1, the four conjugate days, the M-part law k e.b + 15 k^2, b as the primitive vector perpendicular to A1A2A4.
Readings (not results): spiral = T_8 phases (period 30); arrow = n_1; frame = translation by b.
