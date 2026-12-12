# Run 2326: why a body's source is the average of its four links (asking the framework)
Run 2324 took a body's source on E12's four null links to be s = (1,1,1,1)/4 (CRY-1204, CRY-1238). Why the average?
## Searched
registry 'average four links body rest', 'observer time sum links', 'permutations four links symmetric', 'shares links
speed', 'body at rest time direction' (none); seen 'average four links source': CRY-1238 (Lean,
Physics/Tick/RankKSignRule: Gram 1 - J_4, signature (3,1), the four-tick average has norm -3/4, sign rule (-1)^(k+1));
HL-39 (old map: a vertex sum a_j n_j has lattice time T = sum a_j and place x = sum a_j s_j, s_j half-diagonals of the
cube); HL-50 (one day on one link is null, four days time-like); CRY-NEW-84 (S4 = W(A3) permutes the four copies);
CRY-853 (the four copies and the four links are one tetrahedron); CRY-NEW-104 (run 2321: one link light, more body).
New here: the question asked of the framework, with the source written as shares of a body's steps over its links.
## Put in for this run
- A body's source is the shares p_j of its steps taken along each link: p_j >= 0, sum p_j = 1 (counts are not below
  nothing and add to one). Its place change per step is x = sum p_j s_j with s_j the link's direction in space
  (hydrogen.bcc_to_minimal_link: s_0 = (1,1,1)/2, s_1 = (1,-1,-1)/2, s_2 = (-1,1,-1)/2, s_3 = (-1,-1,1)/2).
## Predicted
W1. The four directions are a regular tetrahedron: s_j . s_j = 3/4, s_i . s_j = -1/4.
W2. A body at rest (x = 0) has equal shares and no other: the s_j are affinely independent. The equal shares are also
    the only shares fixed by all 24 permutations of the links. So 'the average' = 'at rest', forced by the geometry.
W3. For any two sources <s_a, s_b> = x_a . x_b - 3/4 = -(3/4)(1 - v_a . v_b) with v = x/(sqrt3/2), exactly: one link
    (v = 1) is null, light (run 2321); the average (v = 0) is the most time-like; every other share a body in motion.
W4. Hence the exchange of run 2324 between moving sources carries (1 - v_a . v_b)^k, CRY-1204's moving-source factor,
    as a consequence; at rank 1 it is the electric meeting with its magnetic correction's form.
## Results (light.exchange: LINK_DIRECTIONS, source, velocity, speed_squared, at_rest_shares;
## test_light.test_a_body_at_rest_is_the_average_of_its_links; run.py, out.txt)
- W1 HELD: s_i . s_j = 3/4 (i = j), -1/4 (i != j): a regular tetrahedron.
- W2 HELD: sum p_j s_j = 0 with sum p_j = 1 has the one solution p = (1/4, 1/4, 1/4, 1/4) (sympy, exact); the shares
  fixed by all 24 permutations of the links are only the equal ones.
- W3 HELD exactly (2,000 random rational pairs in the run, 500 in the test, error 0):
  <s_a, s_b> = x_a . x_b - 3/4 = -(3/4)(1 - v_a . v_b), v = x/(sqrt3/2). One link: v^2 = 1, norm 0 (light); two links:
  v^2 = 1/3, norm -1/2; the average: v = 0, norm -3/4.
- W4 follows: the rank-k exchange carries <s_a, s_b>^k = (-3/4)^k (1 - v_a . v_b)^k, CRY-1204's moving-source factor.
## The answer, as the framework gives it
A body's source is the average of its four links because that is what 'at rest' is on the links: a source is the shares
of a body's steps over its four links, the links point along a regular tetrahedron, and the only shares that go nowhere
are equal shares (also the only ones no permutation of the links can tell apart). The norm of a source is minus 3/4 of
1 - v^2: it measures how far a body is from light. Light (one link) is null, rest (the average) the most time-like.
## Notes and leads
- At rank 1 the meeting carries 1 - v_a . v_b, the form of the electric meeting of two moving charges with its magnetic
  part (current-current coupling u_a . u_b): like charges moving together repel less.
- At rank 2 it carries (1 - v_a . v_b)^2, while linearised gravity's spin-2 exchange carries 2 (u_a . u_b)^2 - 1 (the
  trace part, behind light bending twice Newton). Different: a lead on what the rank-2 coupling is missing (CRY-1204
  also found equivalence does not follow).
- Units: v here is in units of one link's step in space (|s_j| = sqrt3/2), with one link = light as in run 2321.
