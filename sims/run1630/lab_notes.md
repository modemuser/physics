# run1630: the 240 roots on eight rings of the Coxeter plane; radii = Perron-Frobenius vector

## Searched first
registry find "Coxeter plane rings" (CRY-053: 8 cycles of 30 under T_8, proven; no radii), seen.py "Zamolodchikov golden ratio mass", "Perron Frobenius" (no record of ring radii or Cartan eigenvector). Read runs 1621, 1622, 1619, 1614. Kostant 2010 is the known mathematics tested here.

## Predictions (before running)
1. 8 orbits of 30, each a regular 30-gon in plane m=1; radii proportional to the PF vector; each orbit holds +-one simple root (T^15=-1 so alpha and -alpha share an orbit).
2. Other planes: radii are a permutation of the same eight numbers (guess: r_m(k) = 2|q_m(k)|, q_m the unit eigenvector of the Cartan matrix for 2-2cos(m pi/30)).
3. F, G are reflections in each plane with mirror lines m pi/30 apart.
4. T_9 on n_1+e: I expected the E8 part to follow T_8 (wrong, see run 1622 P2: T_9 mod delta is the A1A2A4 element).
5. Arrow coordinate = projection of the ring: only true if the E8 part runs on the T_8 ring.

## Results (run.py, part2.py, part3.py, part4.py, results.json; mpmath 40 digits)
1. Orbits: 240 = 8 x 30, constant radius on each orbit to 1e-39. Radii r_m(orbit) in planes m=1,7,11,13; sum over planes r^2 = 2 exactly. Orbit-node: every orbit contains alpha_k and -alpha_k of exactly one node k. m=1 radius r_1(k) = 2 q_1(k), q_1 the unit PF eigenvector (eigenvalue 2-2cos(pi/30), checked 1e-40), with Bourbaki PF (min=1): node8 1, node1 1.618, node7 1.989, node2 2.405, node6 2.956, node3 3.218, node5 3.891, node4 4.783 = Zamolodchikov m_1..m_8 (agree 1e-39). General plane: r_m(k) = 2|q_m(k)|, q_m unit eigenvector of C8 for 2-2cos(m pi/30) (err 1e-40): the planes' radii are the Galois-conjugate permutations (all positive). Radii^2 lie in Q(zeta_15)^+ (PSLQ relations in basis 1, 2cos(2pi/15), 2cos(4pi/15), 2cos(8pi/15), denominators 15).
   Exact forms of the ratios (PSLQ-free, brute force, 1e-30): 1 = sin2/sin2, m2 = sin5/sin3, m3 = sin2/sin1, m4 = sin5/sin2, m5 = sin3/sin1, m6 = sin7/sin2, m7 = sin4/sin1, m8 = sin5/sin1 = 1/(2 sin(pi/30)) x ... (sin(k pi/30)); sum of squares of PF (min=1) S = 26+18c1+8c2-4c4 (c_j=2cos(2 pi j/15)), S=70.4770; r_1(node 8)=2/sqrt(S)=0.23824.
2. T_8 = G F, F = nodes 2,3,5,7, G = nodes 1,4,6,8. In each plane F, G are reflections of the ring plane; their mirror lines are m pi/30 apart (arg difference exactly 2m in units pi/30, 1e-30). Each ring is a regular 30-gon, step 2 pi/30 per tick; ring = 15 antipodal pairs (alpha,-alpha). Colour classes: sum of PF^2 over G nodes = over F nodes = S/2 exactly (bipartite sign flip q_29 vs q_1). Radius rank by class: G = ranks 2,8,5,1; F = 4,6,7,3 (no simple pattern). Count only: 4+4 here, E9 adds node 9 to F: 5+4 (CRY-262's five-first/four-first); no radius statement links them.
3. E12, real T_9 (not T_8): T_9(n_1+e) stays n_1 coefficient k1 + E8 root, other M coefficients 0 in all 8 x 31 states; the E8 part stays a root (norm 2) but runs on T_9's own orbits (lengths 2, 5, 30 among the sampled), NOT on the T_8 ring (matches to T_8 orbit at only 2-5 of 31 ticks); 30-periodic. k1(30)-k1(0) = e.b exactly as Eichler. Per-tick increments are small integers in {-2..2}, no ring-radius law (correlation 0.0 with ring e.b sequence).
   On the T_8 ring itself: f_t = (T_8^t e).b is exactly sum_m r_m(e) |P_m b| cos(2 pi m t/30 + phi_m) (ratio 1.000000 for all 8 orbits x 4 planes), mean 0; |P_m b|^2 = 29.7135, 0.18328, 0.04451, 0.05867 (m=1,7,11,13; sum 30 = b.b), so plane 1 carries 99.0% of b^2. Max |e.b| on the ring by orbit rank light to heavy: 2,2,3,3,4,4,5,6, monotone with the radius; the plane-1 amplitude = 1.2986 x m_a.
4. Chord per tick in plane 1 = 2 r_1 sin(pi/30); the heaviest chord equals the lightest radius exactly (m_8 = 1/(2 sin(pi/30))). Sum rule sum_m r_m^2 cos(2 pi m/30) = e.T_8 e (orbit constant: -1,-1,0,-1,0,0,0,1 from light to heavy), checked 1e-39.
   Body law (run 1621): the flat band is E = theta, so mass = theta; ratio of masses = ratio of theta. theta proportional to r_1 keeps the Zamolodchikov ratios exactly but leaves ONE scale lambda (theta_a = lambda r_a) put in; nonlinear choices (arcsin(r/rmax): 12.07, 19.77, 24.57, 30.18, 38.17, 42.28, 54.44, 90 degrees; theta=arcsin q) break the ratios. Mass-shell M^2 = e.e-2 = 0 for all roots (run 1619).

## Predictions vs results
1 confirmed. 2 confirmed (r_m = 2|q_m|). 3 confirmed. 4 FAILED (as predicted by run 1622 on reflection): E8 part of T_9 is not the T_8 ring. 5 therefore holds only for the T_8 ring, not for the T_9 spiral.
Slips: none in numbers; a first reading of the "orbits 2,5,30" says only that the T_9-induced map on the 240 roots is the A1A2A4 element's, not checked beyond the sampled orbit starts.
Limits: no Lean; the radii/PF equality is textbook (Kostant, Coxeter-plane projection of E8); b = -(1,0,0,3,0,2,0,1) from run 1622. Zamolodchikov exact quotient forms by search, not proof. No physics comparison.
