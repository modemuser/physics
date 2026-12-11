# run 2165: does the structure give a net of twelve neighbours in three directions of space? (9 Dec 2026)

A subagent's run. One script, `run.py` -> `out.txt`, `results.json`; exact (integers, Fractions, sympy); 23 checks,
none failing at the end (two were first written wrong, see FAILED). Nothing put in; no measured value used.

## Searched first
`registry.py find` and `seen.py`: 'twelve neighbours', 'face-centred', 'A3 subsystem', 'D3', 'three directions',
'projection of the raster', 'hop raster'. Found: CRY-1835 (raster = E8's lattice; four places give an A3 kept only by
W^5), CRY-1836 (the four links are four of the still five for q5; Phi_5, Phi_Z, Phi_tau), CRY-1620 / CRY-1692 (space
= the three pairings of the four links), CRY-200 / CRY-204 (old map: a face-centred net, twelve steps 'one arm less
another'), HL-40 (the links' body-centred lattice), CRY-1887..1894, CRY-1890 (the net of twelve, PUT IN). Nothing for
'A3 subsystem', 'projection of the raster', 'hop raster'. New relative to these is said at the end.

## Objects and frames (which projection each statement uses)
Raster = E8's root lattice; W the tick (standard order; orbit counts repeated for the literal order); c = the eight
reflections. P1, P2, P3, P5 the tick's projectors (b; u2; plane of thirds; fifths), V4 = P1 + P2 + P3. The still five
c1..c5 (weights of the still A4 in V4), links n1, n2, n3, n4 = c1, c2, c3, -c4 (Phi_5 of CRY-1836; re-derived here
from `core`: all five null for q5 = -5|P1|^2 + 3|P2|^2 + |P3|^2, Gram of the links 0 / -1).
- Frame (T): Phi_5, time = tau = n1 + n2 + n3 + n4 (E12's own; q5(tau) = -12), place = sum a_j s_j,
  s_j = (1/2)(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1). Depends on WHICH of c4, c5 is the fourth link (a mirror).
  The tick does not keep tau: g_5 n4 = n1 + n2 + n3 - n4; tau = 3b/10 - u2/2 in V4 (the record's 'tau -> 3b/10' is
  its part along b).
- Frame (B): time = b (what the tick fixes; in M: n1 + n2 + n3, norm -6), space = u2 + thirds with
  c2 sigma^2/2 + c3 |a_3|^2, sigma = <a, u2>; q5: (3, 1); Phi_Z: (1, 1); Phi_tau: (1/6, 1); the day map
  D4 = P1 + 15 P2 + 10 P3 + 6 P5 restricted: (225, 100).

## Results (STRUCTURE)
**1. The 240 steps in space.** 240 = 20 (moving A4, no part in V4) + 20 (still A4, wholly in V4) + 100 + 100.

Frame (T): 43 distinct space steps. |place|^2 -> (steps, roots): 0 (1, 20); 3/4 (8, 90); 1 (6, 36); 2 (12, 36);
11/4 (6, 30); 3 (2, 20); 19/4 (6, 6); 27/4 (2, 2). At one place: exactly the 20 movers among the five places.
The image is the BODY-CENTRED lattice (A3*), the links' own: nearest steps the eight +-s_j (10 roots each, 15 on
+-s_4). The twelve face-centred steps s_i - s_j are all there: six with one root (c_i - c_j, i, j <= 3: the A2 of
the thirds) and six with five roots (+-(c_k + c_4)); so are the six cube-axis steps (6 roots each). The image is not
closed under the cube's symmetries (c5 -> 2 s_4, u2 -> -3 s_4: link 4 is singled out).

Frame (B): 29 distinct steps; 30 roots stay at one place (the 20 movers and +-the five places).
(sigma, |a_3|^2) -> roots: (0,0) 30; (0, 2/3) 90; (0, 2) 6; (+-1, 0) 20 each; (+-1, 2/3) 36 each; (+-2, 0) 1 each.
The image is a hexagonal PRISM lattice, A2* (|w_k|^2 = 2/3) + Z u2/2, orthogonal, for every form; nearest steps 6
(q5, D4) or 2 (Phi_Z, Phi_tau), never 12 or 8. A face-centred lattice sits inside the prism iff
c2/c3 = 8/(3 m^2) (by hand), a body-centred one iff c2/c3 = 1/(6 m^2): neither for q5 (3), Phi_Z (1), D4 (9/4); both
for Phi_tau (1/6), but there six of the twelve steps (w +- 2 u2) are images of no root. The tick acts on this space as
-1 along u2 with a third of a turn in the plane, and permutes the image.

The nine pixels of S_a in frame (B): six at ONE point (origin and the five places), the three added places at
u2/2 - w_k: squared distances c2/2 + 2 c3/3 (apex to added), 2 c3 (added to added): a regular tetrahedron iff
c2/c3 = 8/3 (the m = 1 case above). q5 has 3: 13/6 against 2. Not regular; no form on file has 8/3.

Scan: M projected along each of the 401 primitive time-like t with |t_i| <= 3 (box |a_i| <= 7 for the nearest
vectors): nearest-neighbour numbers 2 (368 axes), 6 (28), 8 (5: tau and its four images (2,2,2,-1) etc.), 12 (NONE).
The tick's fixed axis (1,1,1,0) gives 6.

**2. A3 inside E8.** 7560 subsystems. Orbits under W: lengths 2 (1), 3 (1), 5 (15), 10 (22), 15 (104), 30 (190);
under c: 504 orbits, all of length 15. NONE kept by W, none by c. Kept by W^k: k = 2: 2; 3: 3; 5: 75; 6: 5; 10: 297;
15: 1638. The two kept by W^2 are the A3 on {c1,c2,c3,c4} and on {c1,c2,c3,c5} (roots c_i - c_j; inside the still
A4): W exchanges them, W^2 turns each by a third. The first is the links' own four: in link coordinates its roots are
n_i - n_j (q5 = +2; six) and +-(n_k + n_4) (q5 = -2; six); q5 on its three-space has signature (2, 1) (det -8): it is
NOT space. E12's own twelve n_i - n_j differ in the six with n_4: +-(c_k + c_4), squared length 6/5 in E8, not roots
(five roots project on each). The only rank-three root system the tick keeps is A2 + A1 (the six roots of the plane
of thirds and +-u2): eight neighbours, largest clique three pixels. The moving A4 holds 5 A3 (four of the five
places; one orbit of 5, kept by W^5), the still A4 holds 5, the A7 of the eight places 70; the three added places
give an A2. The tick's twelve pixels (S_a with S_b) have 9 or 11 neighbours among themselves: not a net of twelve.

**3. Closed fours.** With the tick's kinds: 30 fours, five coarse steps 2h_k (six each), ten with opposites; none on
the three added places. The net of the ten steps spans FIVE dimensions and has no triangle. In space the five places
are one point (frame B) or one and the same step s_4 (frame T): no extension in space. Without kinds, about every
root h there are 630 orthogonal fours with sum 2h: that net is 2 E8, 240 neighbours. The four pixels of a closed four
are a regular tetrahedron of side 2; their twelve differences are an A3 scaled by sqrt2 (30 of 30), in the three
directions perpendicular to h in the four's four-space; of those three directions ONE is u2 and two are in the
fifths (ranks (b, u2, thirds, fifths) = (0, 1, 0, 2)); in space a closed four is two points, P at -u2/2 and N at
+u2/2 (frame B), rank 1 in frame (T).

**4. Saturation.** On an A3 sub-raster: 12 links, 24 triangles, 8 tetrahedra at a pixel, no five mutually adjacent;
in E8 each of those tetrahedra has 16 further common neighbours and extends to nine. Largest mutually adjacent sets:
A2 + A1: 3; A3: 4; A4: 5; A5: 6; A7: 8; E8: 9 (rank + 1). An A3 holds at most TWO mutually orthogonal roots: a closed
four fits in no A3. The 24 roots orthogonal to a closed four are a D4; inside its own D4 no root is two apart from
all four.

## READING (item 5)
The papers get three directions as the complement of E8 at twelve nodes: the three pairings of four null links,
perpendicular to their sum. On the raster's side the tick offers one four with the same shape, four of the still
five, and two ticks turn its A3 by a third; but that A3 is twelve roots of E8's positive lattice with signature
(2, 1) for the form that makes the links null, and it shares with space's twelve only the A2 in the plane of thirds;
the other six steps differ by the sign of the fourth link (n_k + n_4 against n_k - n_4) and space's are not roots.
So for the nuclei: the same number, and two of the three directions in common (the plane of thirds); not the same
three. What saturates at four is rank three, wherever it comes from; the structure names no rank-three net of twelve
that the tick keeps. The closed four is a different four (orthogonal, rank four, mostly in the fifths).

## Predictions FAILED, slips
- P4b said 'at most three orthogonal roots in A3': it is two (the conclusion holds, more strongly).
- A check first written 'ten further common neighbours of a tetrahedron in E8': it is 16 (a slip by hand, not in
  predictions.md).
- P1d guess 'a few time axes give twelve': none in the scan.
- P2c 'orbits of length 30 mostly': 190 of 333 orbits (5700 of 7560 subsystems): held; under c all orbits have 15.
- P1c 'not sure of the last': held (six of the twelve are images of no root under Phi_tau's form).
- Not predicted: the three-space of a closed four's twelve is u2 + two of the fifths; S_a in space is a point and a
  triangle, regular iff c2/c3 = 8/3.
- Slip in code: sympy has no smith_normal_form on a Matrix; replaced by 'the four unit vectors are images'.
Held: P1a, P1b, P1c, P2a, P2b, P2c (the only two), P2d, P3a, P3b, P3c, P3d, P4a.

## Limits
The scan of time axes is bounded (|t_i| <= 3, box 7). 'Face-centred inside the prism iff c2/c3 = 8/(3 m^2)' is by
hand. Frame (T) depends on the choice of fourth link (c4 or c5) and on Phi_5 among the maps of CRY-1836; frame (B)
statements hold for every form c2, c3 > 0 unless a form is named. Orbit counts do not depend on the order of the
reflections (conjugate; checked for the literal order); c depends on which eight stand beside the tick. Nothing in
Lean. No dynamics: nothing here says a nucleon is a pixel.

## New relative to
CRY-1835 (an A3 of four places, kept by W^5): all 7560 counted; the two kept by W^2. CRY-1836 (links = four of the
still five): the 240 in space in both frames; that link-four's A3 has signature (2, 1) and differs from space's
twelve in six steps. CRY-1890 (net of twelve put in): no such net comes out. CRY-1894 (a closed four is a coarse
step): the net of those steps (ten, five dimensions, a point in space); the four's own scaled A3.
Next computation: the day's hop D4 on the nine pixels of S_a as a body: does the triangle of the added three with the
point of six keep its shape over a day, and at which ratio c2/c3 does the day map itself put it.
