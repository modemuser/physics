# Run 1812: the row, the cuts and rho at every storey E9 .. E16 (exact)

Exploration; a lead, not a result. Exact (Fractions for the lattice vectors, integer matrices for Weyl words); not Lean.
Run: `.venv/bin/python sims/run1812/run.py` -> output.txt, results.json. Reused: E_n Cartan form and delta_j, tau_j, w of sims/run1804/run.py
(generalised from N = 12 to N = n), E8 roots and Tvec of sims/run1780/base.py, the construction of sims/run1805/run.py.

## Searched first
`registry.py find` / `seen.py`, three word sets: "row of eleven E16 seats", "which copy is displaced stack cut", "cuts every storey generations three".
Hits: CRY-951 (35 cuts of E12), CRY-952 (one lattice, 35 descriptions), CRY-899 (E16: any four of eight links have E12's Gram, 70 lattices; row 11 = 3+1+7, notes/batch4/E16SubStages.md),
CRY-532/CRY-879 (d+1 links, Gram 1-J, Lean d = 1..8), CRY-295 (fourth copy and three generations E8 to E13), CRY-867/868 (row of seven). Nothing on the row at every storey or on cuts at E9..E16.
New here: the row at E9..E16, rho_n, the cuts C(d+4,3), the E9 cuts, the embedding of E12/E13/E14 cuts in E16's 11550 pairs.

## Predictions (BEFORE computing; hand derivations)
Hand: <E_a,E_b> = delta for all d (<tau4 - n_i, tau4 - n_j> = 1 + <n_i,n_j>); alpha_{6+a} = E_{a+1} - E_a for a = 1..d+3 (as at E12).
w = sum of d+1 links, <w,n_j> = -d, <w,w> = -d(d+1). rho_n = w - d tau_4: <rho,E_{3+j}> = d - d = 0, <rho,rho> = -d(d+1) + d^2 = -d.
tau_4 = E_4 + .. + E_{d+4} + rho_n. v_S = sum_{b in S} E_b + rho, n_{S,a} = v_S - E_a, Gram 1 - J for |S| = d+1.
- P1 (0.95) row orthonormal at all n; nodes 7..n are the successive differences; rho_n = w - d tau_4, norm -d; signature (d+4,1) for d >= 1, and for d = 0 rho = n_1 is null (Gram diag(1,1,1,1,0), rank 4).
- P2 (0.95) tau_4 = sum_{link seats} E_b + rho_n at every n.
- P3 (0.9) all C(d+4,3) cuts: Gram 1-J, integral, null, imaginary roots; each is sigma_pi(standard), pi in S_{d+4} = <s_7..s_n>; E8's distinct (stabiliser S3 x S_{d+1}). Three generations from nodes 7,8: A2 (nodes 7,8) is the Weyl group S3 of the three seats at the left end; the number of non-link seats d+4-(d+1) = 3 is a count of seats, not a free choice: the three E_a with a <= 3 read tau_1, tau_2, tau_3.
- P4 (0.9) E9: all four cuts have the same link rho = n_1 (n_{S,c} = v_S - E_c = rho); cut c has generations the seats other than c, its fourth copy E_c + rho = tau_c + n_1, the copy one frame on being E_c; the four cuts are the S4 = <s7,s8,s9> cosets.
- P5 (0.7) the day (1,0,-1,-2 on tau_1..4, 0 on the links) reads -2 on every link seat of our cut at every n, and only our cut has equal readings on all links for d >= 1; at d = 0 every cut is trivially alike.
- P6 (0.85) E16: 165 x 70 = 11550 four-link lattices, all distinct (the 4 vectors are the 7-subsets S\a of 11; S = union), 165 distinct E8's; they are 11550 distinct pairs with the E8 of the complement of S. E12's 35 four-link lattices: each is exactly one (S16 = S12 u {8..11}, T = S12): so each lies in exactly 1 eight-link set; E13's: 56 cuts x 5; E14's: 84 x 15 = 1260.
  Reason: rho_12 = sum_{b=8..11} E_b + rho_16.
- P7 (0.6) the 70 four-link lattices of one eight-link set are orthogonal to ours only for the cut itself; some pairs (E8_G, L) may be orthogonal beyond the 11550 "own-cut" pairs (unknown).

## Results
All computed exactly (run.py -> output.txt, results.json). Status: computed exactly (not Lean); the formulas in d are by hand and checked at the seven n.
1. (exact) n = 9..14, 16: row E_1..E_(d+4) orthonormal; alpha_(6+a) = E_(a+1) - E_a, a = 1..d+3; rho_n = w - d tau_4, <rho,rho> = -d, orthogonal to the row; Gram(row, rho) = diag(1^(d+4), -d), signature (d+4, 1) for d >= 1, det -d; at d = 0 rho = n_1 is null (Gram diag(1,1,1,1,0), rank 4). tau_4 = E_4 + .. + E_(d+4) + rho_n at every n. rank span(tau, n) = d+5 = row + rho. <w,w> = -d(d+1).
2. (exact) all C(d+4,3) cuts: 4, 10, 20, 35, 56, 84, 165; n_(S,a) = v_S - E_a, v_S = sum_(b in S) E_b + rho, Gram 1 - J_(d+1); each = sigma_pi(n_j) for pi in S_(d+4) = <s_7..s_n> (word by sorting, max length 3, 6, 9, 12, 15, 18, 24); sigma_pi fixes rho; E8's distinct (4, 10, 20, 35, 56, 84, 165); stabiliser of E8 in S_(d+4) has order 3!(d+1)! (counted). Nodes 7, 8, 10..n preserve the E8 root set; node 9 alone does not: it is the swap of seats 3 and 4 (a generation with the first link seat). Reading: 3 = the three seats left of node 9 = A_2 on nodes 7, 8 (S3 = the row permutations inside W(E8)), the tail nodes 10..n (A_d) commute with E8; seats = 3 + (d+1) because the E8 end of the diagram is fixed and the tail adds one seat per node.
3. (exact) E9: four cuts, words [7,8,9], [8,9], [9], [] ; all four have the same link rho = n_1 (n_(S,c) = v_S - E_c = rho); cut c: sigma(tau_4) = E_c + rho = tau^S_4, and sigma(E_4) = E_c = tau^S_4 - n_1: the copy displaced along the stack is seat c. Roots shared with our E8: 240 (c=4), 126 (c = 1, 2, 3).
   Day on the generations of cut c: (1,0,-1) for c=4; (1,0,-2) c=3; (1,-1,-2) c=2; (0,-1,-2) c=1.
4. (exact) E16: 165 x 70 = 11550 pairs (S,T) give 11550 distinct sets of four vectors and 11550 distinct Q-spans (a vector n_(S,a) = indicator of the 7-set S\a plus rho; S is the union), 165 distinct E8's; every four-link lattice has Gram 1-J_4. A pair (E8_G, L): among all 11550 L, each E8_G is orthogonal to exactly 8 of the 330 vectors v_R, i.e. only the L of its own cut: 11550 pairs, no more. Embedding: rho_12 = sum_(b=8..11) E_b + rho_16 (and rho_m = sum_(b>d+4) E_b + rho_16 generally), so E12's lattice (S12, links S12) is (S8 = S12 u {8..11}, T = S12): each of E12's 35 is exactly one pair, with the same E8 (35 of 35). Inside the E_m root lattice (zero coordinates beyond node m): E12: 35, E13: 280 = 56 x 5, E14: 1260 = 84 x 15, E15: 4200 = 120 x 35, E16: 11550; the cuts' E8's in E_m: 35, 56, 84, 120, 165, i.e. C(m-5,3).
   Our eight links (seats 4..11) hold 70 of the 11550; their E8 = our E8 (generations 1,2,3).
5. (exact) day: <b,E_a> = (1, 0, -1, -2 x (d+1)) at every n; -2 on every link seat of our cut, <b,rho> = 2d. Our cut is the only one whose links read alike for n = 10..16 (1 of 10, 20, 35, 56, 84, 165); at E9 every cut is trivially alike (a single link seat).

## Failed predictions, slips, limits
- P7: no orthogonal pairs beyond the own-cut ones (each E8_G sees only 8 of the 330 vectors) - the 'unknown' resolved as none among these 330 vectors; other four-link lattices of the E_n root lattice, not of seat form, were not searched.
- P5 at E9 was as predicted (vacuous); so what picks copy 4 at E9 is not forced by the day: the day reads the four seats (1,0,-1,-2) in any case. The seat 4 is picked by continuity with E10..E16, where the day's equal readings single out seats 4..d+4. A reading.
- Slips: a dead placeholder line in run.py (`diff`), and the printed expectation 'nodes 10..n' is meaningless at n=9.
- Limits: imaginary-root status of n_(S,a) holds as W-image of n_j (n_j's own class from earlier runs, not reclassified here); E8's compared as sets of 240 images; Q-span distinctness by rref; no Lean; no statement about E15 beyond the counts; only roots of E8 seat form searched.
