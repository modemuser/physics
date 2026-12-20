# Run 2296: the square and the triangle: the generations' group is S4 = W(A3) on the stack's last three nodes
The picture (12 Dec): the generations are the loosest label; the structure for the generations is a square and a triangle.
Searched: CRY-1468 (four copies differ by one in day sum), CRY-1470 (the square of the copies: reflections in nodes 7,
8 and the highest root, the node E9 adds), CRY-231 (node 6 sorts: three copies once, the fourth thrice), CRY-232 (three
copies alike under every label), CRY-1512 (copies and links weights of one A6 sharing the fourth copy, the link along
the level), CRY-647, CRY-654 (a phase on the diagonal cannot give Koide); the code: tick.turn_of_three P = s7 s8,
tick.turn_of_four C4 = s0 s8 s7.
Computed (a few seconds, exact integer matrices):
- s0, s7, s8 generate a group of order 24 = W(A3) = S4, the full symmetry group of the tetrahedron; the square C4 and the
  triangle P both lie in it and generate it.
- It keeps the electron's four copies as a set and acts on them as all 24 permutations: C4 = (1 2 3 4) -> (4 1 2 3),
  P = the 3-cycle (1 2 3) fixing copy 4.
- The four copies as a representation of S4: 1 + 3 (the sum of the four, and the three differences).
- What breaks it: node 6's coordinate on the copies is (1, 1, 1, -3), one direction inside the 3, kept by the triangle
  only (S3, a vertex's stabilizer); the day sums are 6, 5, 4, 3 for copies 1, 2, 3, 4 (CRY-1468), which keep nothing.
Reading (not tested): the old labels took "three copies and a fourth" (a vertex and its opposite face); S4 offers the
other split, 1 + 3: three generations as the 3 (the differences of the four copies), the fourth as their sum. The 3 of
S4 restricted to the triangle is 1 + w + w^2, Koide's circulant. Published relatives (from memory, to be checked):
A4 and S4 as flavour groups (Ma and Rajasekaran 2001; Altarelli and Feruglio 2005; Lam 2008 on S4 and tribimaximal
mixing).
- Shape noted (12 Dec, from run 2295's numbers, no new run): the electron copies' tick periods 5, 6, 10, 15 are the
  products of the modem's carriers 2, 3, 5 (5; 2 x 3; 2 x 5; 3 x 5), whose full product is the day, 30. CRY-1893: the
  eight reflections' turn keeps nested rasters of E8 scaled by sqrt2, sqrt3, sqrt5 (index 16, 81, 625), each with the
  same turn. Lead: a copy's mass read from which carriers (which nested rasters, drawn as membranes, WAL-021) its ring
  rides. Not tested.
