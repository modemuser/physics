# Run 1054: a ruler for each link direction: how much of the stress can the eight links hold? (2026-11-18)

We asked to test whether writing the five unwritten stress numbers fixes the radiation. That was already
done and I had forgotten it: run 1026 (corrections) and run 1028. The body's stress m v_i v_j alone gives 5/8,
so 1/6 - 5/3 + 5/8 = -7/8, still a gain. The whole stress (of the motion and of the force between the bodies)
gives +5/2 and the total 1.000. Run 1028 also has the way it would be written: the stress potential W enters a
body's energy as a ruler that differs by direction, -2 W_ij p_i p_j / E, and then its source is forced.
New here (arithmetic, no lattice run): the eight links have four directions (the body diagonals). A ruler on
each link direction is four numbers. Which parts of a ruler-by-direction (six numbers) are they?

Predictions.
R1. With a ruler L_a on each of the four link directions and the body's law E = sqrt(m^2 + (3/4) sum_a
    (p.n_a)^2 / L_a^2), the forced amounts -dH/dU_a at a flat field add up to p.v (the second term of
    paper II's E + p.v), exactly; each is (3/4)(p.n_a)(v.n_a). So "momentum times speed" is already a sum
    of four link terms.
R2. The four link terms hold the trace and the three off-diagonal parts xy, xz, yz of p_i v_j, and nothing of
    the two diagonal differences (xx - yy, 2zz - xx - yy): exact.
R3. Radiation with the stress written through link rulers only (three of the five trace-free parts, the
    whole stress, run 1028's weights): for a circular orbit in a lattice plane (xy) half of +5/2, total
    1/6 - 5/3 + 5/4 = -1/4; averaged over all orientations of the orbit 3/5 of +5/2, total 0.

Results (`linkruler1054.py`, `res_linkruler.json`). All three held.
R1: 3e-10 (the accuracy of the difference). R2: 2e-10; the two diagonal differences are seen as 0, 0, 0, 0 on
the four link directions, the three off-diagonal parts as +-0.4714.
R3: orbit in the xy plane: share 0.5000, total -0.2500. Over 2000 random orientations the share is between
0.500 and 0.667, mean 0.599 (3/5), total between -0.249 and +0.167, mean -0.004 (0 with 3/5).

Summary.
- Not new: writing the stress fixes the radiation only if the whole stress is written (runs 1026, 1028).
- New: paper II's "momentum times speed" is already a sum over the four link directions. If each link
  direction had its own ruler, a body would be forced to write its stress along that link, by the theorem we
  have for any potential in a body's energy. Four link rulers hold the trace and three of the five other
  parts. With those alone the radiation is between -1/4 and +1/6 of general relativity's, 0 on average over
  the orientation of the orbit. The other two parts need links of two steps (as for the field's own stress).
- In the tower space-time is grown from little bits and is more like a fluid; the papers'
  grid is rigid. A ruler that differs by direction is a grid that stretches. Counting the field's side: the
  clock is 1 number, a flow of space is 3 (the label, the offset of the step count), a stretch is 6:
  1 + 3 + 6. The model has the 1 and, tied to it, one of the 6 (the ruler is the same in all directions).
  Box W47. Nothing built.
