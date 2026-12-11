# run2170: predictions (closed before run.py was written; 9 Dec 2026)

Question (our guess of 9 Dec: the missing structures are further up, 'our islands'): run 2166 found that
orthogonal to t = 3N - (k-1)(n_1+n_2) the complement M_n of E8 in E_n holds E3..E8 at n = 12..17. Is E_n > E8 +
E_(n-9) + line for every n, what does the chain give up to E40, does the turn follow it, and what sits at E18, E21,
E25/26, E29, E30, E38.

Searched first (registry.py find, seen.py): 'shift by nine', 'E_(n-9)', 'tower inside', 'second modem', 'E21', 'E29',
'islands', 'E8 + E8', 'Niemeier'. On file: CRY-1902 (t-perp at n = 12..17; E18 null, E19 by hand), CRY-1907 (E17's
three E8s; floor((n-1)/8) orthogonal E8s; E25 = E8^3 + <-16> = E8 + D16+ + <-16>; E33), CRY-1753, CRY-1759, CRY-1769,
CRY-1775 (returns n = k mod h; E21, E29 as overlaps of clocks), CRY-1757, CRY-1760. NOT on file (0 hits): the shift by
nine as a statement for all n; the chain; other pairs (a, b); the turn against the splitting; the rest lattices at
E18 to E21.

Worked by hand before computing (so these are predictions with a derivation, to be checked by the script):
E_n is the lattice orthogonal to K = (3; 1^n) in Z^(n,1) (textbook, from memory, not opened); in the links'
coordinates <t, a> = -(k-1)(2(a_1+a_2) + a_3 + .. + a_k).

P1. t-perp in M_n is exactly the root lattice of the diagram T(2,3,n-12) = E_(n-9) for every n >= 12, with the simple
    system n_1-n_2, n_(k-1)+n_k-n_1, n_3-n_4, .., n_(k-1)-n_k; determinant 18 - n; index of E8 + E_(n-9) + Z t_0 in E_n
    equal to |n - 18| / gcd(n - 9, 3) (t_0 = t made primitive; <t_0,t_0> = (n-9)(n-18)/gcd^2). Bookkeeping:
    (9 - n) index^2 = (18 - n) <t_0,t_0>. At n = 10: A1 (det 2, E1). At n = 11: Gram [[2,1],[1,4]], det 7: NOT the
    tower's latch A1 x A1 (det 4). At n = 18 the form on t-perp is degenerate (E9, radical t_0).
    Other pairs with E_a the first a nodes: I expect (7, n-8) and (4, n-5) for every n (a branch root exists by hand
    for 9 - a = 1, 2, 5, the divisors of 10 below 10), and NOT (6, n-7), (5, n-6), (3, n-4) with E_a in standard
    position (6, 5, 3 occur only as the partner of 8: n = 15, 14, 12). Not sure the search is complete.
P2. Chain: E_n > E8^j + E_r + j lines, r = n - 9j in 1..9 (r = 9: the degenerate E9; r = 2: the det-7 lattice).
    E38 = 4 x 9 + 2 is NOT special in this table (same class as 11, 20, 29). No one rule joins the returns
    (9, 13, 18, 25, 38: n = k mod h_k) to the new E8s of run 2168 (17, 25, 33: n = 1 mod 8) and to the shift by nine
    (holons at n = 8 mod 9: 17, 26, 35); 25 is on two lists because h(E7) = 18 is a multiple of nine. Three counts of
    E8s differ: floor((n-1)/8) (largest), the nine-chain's.
P3. The turn does not follow the nesting: the compression of c_n to the E_(n-9) part is not conjugate to c_(n-9)
    (not even an isometry); chi_n is not chi_8 chi_(n-9) plus a short correction (the true identity is the edge
    formula chi(E_n) = chi(E8) chi(A_(n-8)) - x chi(E7) chi(A_(n-9)), textbook, from memory). lambda_n and
    lambda_(n-9) are unrelated algebraically (different Salem numbers). So 'shift by nine' is NOT the mechanism of
    CRY-1759's returns (those are sub-diagrams E_k + A_(h-1)).
P4. E18: t_0 = (-2,-2,1^8) null with <t_0, M> = 3Z; M_18 = E8' + H, H of rank 2, det -9, two null lines; guess
    H = [[0,3],[3,2]]-like, not U(3). <t_0, n_1> = -6. Two null directions are not related by a boost of their plane
    (a boost keeps each); the map is a reflection. E19 = E8 + E8' + U + <10> exactly. E20 = E8 + E8' + (rank 4,
    signature (3,1), det -11). E21 = E8 + E12' + <4> exactly (index 1), so E21 = E8 + E8' + (U + A2)' + <4>: the
    second (3,1) lattice is isometric to ours; it cannot be orthogonal to ours (one time direction); I do not know how
    many links it shares. E26: three E8s by the chain, rest of rank 2, det -17. E30 > E8 + E21' : three E8s, ONE
    (3,1) lattice, two space-like lines; never two orthogonal space-times (signature). E38: four E8s + det-7 rank 2 +
    4 lines.
P5. cosh^2 of the rapidity between N and t: (k+2)^2 / (k (10 - k)): 3/2 at E12, 49/25 at E13, 8/3, 27/7, 25/4,
    121/9 at E17 (CRY-1907's 11/3). A holons with a (3,1) rest: n = 8A + 4 = 12, 20, 28, 36, det -3, -11, -19, -27.
    Whether E33 or E36 (four holons) is distinguished: I do not know; I expect nothing that singles out four.
