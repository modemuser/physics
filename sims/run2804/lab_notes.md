# Run 2804: the window two link sets share drifts; what lands does not

**Searched first.** `registry.py find drift neighbour third`, `find shared wall E16 dark`: CRY-2095 (drift 1/3 of the
shared plane, overlap 1/3), CRY-902 (Lean: the shared plane and its drift), CRY-1518 (bodies of other stages landed),
ONE-535 (what is new lands at rest), ONE-536 (it lands on every place once). New here: the drift and the landing are
told apart, the tilt is read off the principal cosines, and the law is checked both ways.

**Tested, and why.** If dark matter is the sixteen sets sharing three links, and the shared plane drifts at a third of
light's speed, is that the motion of what we would measure? That would kill "cold".

**Predicted before running.** Window speed^2 1/9, 1/3, 1 for s = 3, 2, 1; squared principal cosines 1, 1, 1, 1/9 for
s = 3; what is new at rest by the whole projection, at speed^2 1/9 through the window alone; the law the same both
ways; sixteen drifts in four directions adding to zero. All held.

**Results (exact, fractions; test written first, seen red, now ok).**

| s shared | sets | window speed^2 | squared principal cosines | new, whole projection | new, window alone |
|---|---|---|---|---|---|
| 3 | 16 | 1/9 | 1, 1, 1, 1/9 | T_A/3, at rest, m^2 = 4/3 | (n0+n1+n2)/2, speed^2 1/9, m^2 = 3/2 |
| 2 | 36 | 1/3 | 1, 1, 4/9, 0 | (2/3) T_A, at rest | 2(n0+n1), speed^2 1/3 |
| 1 | 16 | 1 | 1, 1, 0, 0 | T_A, at rest | (a ray of light) |
| 0 | 1 | - | 16/9, 0, 0, 0 | (4/3) T_A, at rest | - |

- The drift is the motion of the places both sets have: on a slice of our time a plane, crossing our space along
  T_A/3 - n_i of the dropped link i. Four neighbours drop each link; the sixteen drifts add to zero.
- The sets differ by one tilted direction, cosine 1/3; three directions are the same. The overlap is that cosine.
- Both ways: overlap of ours on B = overlap of B on ours for all 69; what is new in ours lands in B at the speed at
  which what is new in B lands in ours.

**What it means.** Cold stands with the whole projection. It fails if content came through the window alone: sixteen
streams at a third of light's speed. The package does not yet say which; the whole projection is what the places of
run 2803 use (one to one, every place of ours).

**Slips.** None in the computation. The value 16/9 for the set sharing nothing is larger than one: the form is not
positive, so "cosine" there is a hyperbolic one.

**Limits.** Not shown: that content is read by the whole projection; that the overlap is a weight (the target stays
an expected failure).
