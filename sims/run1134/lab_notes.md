# Run 1134: rung five: the ten counts as the ten links of five cells (2026-11-20)



By hand.
Four cells. The body's table at a site is K = cos^2(dwell) (n_a.n_b - sin^2(beta) (n_a.b)(n_b.b)) (the law with a
frame). That is cos^2(dwell) times the table of products of three arrows n'_a = n_a squashed along b by
cos(beta). Three arrows from one corner are a tetrahedron: four cells. Its six edges: |n'_a| (three lengths)
and |n'_a - n'_b| (three tilts, by the law of cosines). So frame and direction together are one solid in spin
space, and the recipe of run 1106 is "find three arrows with a given table of products", which always has
a solution for a positive table (and is fixed up to turning the whole solid).
Five cells. Add the first cell a tick later. Metric -N^2 (dt - F.dx)^2 + g. Link from a cell to itself a tick
later: -N^2, the clock. Links to the neighbours along an axis on either side, a tick later:
-N^2 (1 -+ F)^2 + g_aa. Their difference is 4 N^2 F: the flow is the lopsidedness of the two time-links;
"a hop arrives a step later one way and a step earlier the other".
Ten: six links in space, one clock link, three lopsidednesses.

## Predictions
V1. For 200 random frames, directions and dwells: the lattice's table (from the body's exact law on waves)
    equals cos^2(dwell) x the table of products of the squashed arrows, to 1e-12; and each off-diagonal entry
    equals half of (two squared lengths less the squared link between the tips), to 1e-12.
V2. The other way: for 50 random positive tables, three arrows found directly (the lower-triangular root of
    the table), then turned into unit frame directions, a direction and a dwell; the body's law gives back the
    table to 1e-9. No choice of signs is needed.
V3. Lean: `squash_gram`, `cosines`, `time_links`, `links_four`, `links_five` check.

## Results
V1. Held: 200 random cases: the body's table equals cos^2(dwell) x the products of the squashed arrows to 4e-16,
    and each off-diagonal entry is the law of cosines of three squared link lengths to 6e-16.
V2. Held: 50 of 50 random positive tables, turned into three arrows directly and from them into a dwell, a
    unit frame and a direction, give the table back from the body's law to 4e-16. No signs chosen: the
    freedom of run 1106's recipe is only how the solid is turned in spin space.
V3. Held: `Physics/FiveCells.lean` checks (`squash_gram`, `cosines`, `time_links`, `time_links_mean`,
    `links_four`, `links_five`).

## What it means
Rung four, as geometry: the frame of the move and the site's one direction are together one solid of four
cells drawn in spin space; its six edges are the ruler's six entries. Rung five: the same cell a tick later
adds four links; the clock is the link to itself, the flow the lopsidedness of the two links to the
neighbours on either side. Six, one and three: the ten counts.
This is a reorganising of what we have, exact, and it removes one loose end (the recipe's signs). It is not
a new test of the lattice against Einstein. What it suggests and does not show: that the field's reading
(weights on fourteen links) and the body's (three arrows in spin space) are two views of the same solid;
and that beyond five cells the question is how neighbouring solids fit together.
