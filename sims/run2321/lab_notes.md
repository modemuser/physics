# Run 2321: one E8 at a place and four: light and body as two readings of one complement
The picture (12 Dec, side chat and main): two views of one structure, both true at once. The algebra at E12: one E8 at
right angles to the whole (3,1) complement: one E8 at every place, which reads light-like. The four links at every
place, each with its own stack: four E8s at every place, which reads body-like (a frame is 4 x 30 ticks). The four E8s
need not be four things in the machine: they are a reading.
## Searched
registry: "four null links" (CRY-130 proven: the links' form sum a_i^2 - (sum a_i)^2 has signature (3,1); CRY-1512:
w = sum of links, <w,w> = -12), "four links stack", "E8 complement E12" (none). Package: physics.spacetime.null_links,
link_gram, observer_time. Related: run 2304 (one frame light-like, four frames body-like); a photon is one frame of E9
until it meets; matter spans at least two places. New here: each link as its own affine E8 over the one E8, and the
light/body reading of how many links a thing uses, as package functions with tests.
## Predicted
L1. For each of the four links n_j (null, orthogonal to E8's eight simple roots), delta_j = -n_j and a_0 = delta_j -
    theta with a_1..a_8 have the Cartan matrix of affine E8: four stacks (E9s) sharing one E8.
L2. For counts a_j >= 0 on the links, <sum a_j n_j, sum a_j n_j> = -2 sum_(i<j) a_i a_j: zero (light) exactly when one
    link is used, negative (body) when two or more; all four alike gives -12 a^2, the observer's time.
## Results (physics.spacetime.link_stacks, link_reading; tests/test_paper.py::test_one_e8_and_four_light_and_body)
- L1 HELD: for all four links, (delta_j - theta, a_1..a_8) has exactly E9's Cartan matrix: four stacks over one E8.
- L2 HELD (exact, all counts 0..2 on four links): <v,v> = -2 sum_(i<j) a_i a_j; one link used: light; two or more:
  body; all four alike: -12, the observer's time (CRY-1512).
## Reading, as code
One complement, two readings at once: a light-like thing uses one link, so it sees one E8 at its place (the E8 at
right angles to the whole complement, one stack); a body uses two or more links, and at rest all four alike, so it
sees one stack a link: four E8s at its place. Nothing in the machine needs to hold four E8s; the count of stacks is
how a thing reads the one complement. This agrees with: a photon is one frame of E9 until it meets; matter spans at
least two places; run 2304's one frame light-like, four frames body-like.
- Related, proven before (CRY-853, SpaceTime/FourCopiesAndFourLinks): the four copies inside E8 and the four links of E12 have one Gram matrix, one tetrahedron: a third face of the same mirror.
