# run 2162: which counted quantities of a cluster of pixels the measured binding follows (9 Dec 2026)

A subagent's run to our lead of 9 Dec (the table of nuclei as a target that says how the E8 pixels are connected).
`predictions.md` (closed before `run.py`), `run.py` (2.5 min; `PYTHONPATH=. .venv/bin/python sims/run2162/run.py >
sims/run2162/out.txt`), `out.txt`, `results.json`, `err.txt` (exit 0), `draft_record.json` (a list of three drafts).
Nothing outside this folder touched; nothing filed; no git. The counts are exact integers (STRUCTURE). Every number set
against the measured table is a float and a GUIDE; nothing here is forced by the tower. No particle labels used.

## Searched first
`registry.py find` 'nucleus binding edges triangles', 'deuteron helium alpha cluster'; `seen.py` 'mirror nuclei pairing
symmetry', 'densest cluster twelve neighbours contacts'. On file: CRY-1869 (the formula, a flashlight), CRY-1870
(10 B(d); 8.0 / 2.7 MeV a further alpha), CRY-1872 (closed threes 1, 4, 10, 20), CRY-1874, CRY-1883 to CRY-1886;
CRY-158 / CRY-491 (old target archive: bonds of a cluster on twelve neighbours <= 6(A-1), 'shape, not a result').
Not on file: binding against edges, triangles, fours; mirror differences; the pairing step; a link's worth; the
symmetry coefficient from isobars. New relative to CRY-1869 / CRY-1870: everything below except 10 B(d) and 8.0 / 2.7.

## Table and units
`registry/data/iaea_ground_states.csv`, run 2158's loader widened to Z, N >= 1 (2547 measured bindings; 2540 with
Z, N >= 2), no rounding. Units, all from A <= 4: B(d) = 2.2246, B(t) = 8.4818, B(He-3) = 7.7180, B(He-4) = 28.2957 MeV;
B(t) - B(He-3) = 0.7638 (the push of one pair of protons one link apart: a reading).

## STRUCTURE: the counts (exact)
Densest clusters on the net of twelve neighbours (x + y + z even): most edges, then triangles, then fours, by an
integer programme in a box of 63 sites (|x|,|y|,|z| <= 2), all 'optimal'; for n <= 6 checked against every connected
cluster (6, 50, 475, 4881, 52835 translation classes):

    n      1  2  3  4  5   6   7   8   9  10  11  12  13  14  15  16
    E      0  1  3  6  8  12  15  18  21  25  28  32  36  40  44  48
    T      0  0  1  4  5   8  11  14  17  20  23  27  32  36  40  44
    Q      0  0  0  1  1   0   1   2   3   2   4   4   8   8   8   8        (T, Q: the most among clusters of most E)
    simplex: E = C(n,2), T = C(n,3), Q = C(n,4), n <= 9: equal to the net's up to n = 4, then 10/10/5 against 8/5/1.

From 17 on the edges are a greedy lower bound (6n - 7.6..7.9 n^(2/3)); the greedy misses the exact count by one at
n = 10..13 and meets it elsewhere. E(1..10) agrees with `src/python/physics/nucleus.py`'s counted pairs but for 10: 25 here, 24 there.

## GUIDE: results against the table
**1. Light nuclei.**
- d : t : He-4 = 1 : 3.813 : 12.720 (He-3 3.469). Edges 1 : 3 : 6 miss by 1.27 and 2.12. With unit B(d): closed
  threes 1, 4, 10 (C(k,2)+C(k,3), CRY-1872): t 0.953, He-4 1.272; the maxima 1, 4, 16: t 0.953, He-4 0.795. So the
  triton is 4.7 per cent under four deuterons, and helium-4 sits between the two candidates: 16 is 25.8 per cent
  over, 10 is 21.4 per cent under (logs +0.229, -0.241): the data prefer neither; they sit within 0.6 per cent of
  the geometric mean sqrt(160), which is not a count. Triangles alone (unit B(t)): He-4 / t = 3.336 against 4.
- Link, triangle and four fixed at A <= 4: a = B(d), b = B(t) - 3 B(d) = 1.808 = 0.813 B(d), q = 7.716 = 3.468 B(d):
  27 per cent of helium-4 is neither pairs nor triangles at the smaller nuclei's rates. With these, ONE SIMPLEX
  gives A = 5..9 at 2.9, 5.8, 9.7, 12.5, 20.7 times the measured binding. On the net of twelve: a E alone is
  0.77 to 0.86 of B for A = 6..16 (0.47 at He-4); a E + b T 1.16 to 1.47; with q Q up to 2.06.
- Breaks: He-5 -0.73 MeV for two new links, Li-5 -1.97, Be-8 -0.09 for one link between two fours. No count of
  links, triangles or fours is negative: the breaks need a rule, not a unit.
- Fours as units (N = Z even-even, u = A/4, links between u units on the net): (B - u B(He-4)) / links =
  2.425, 2.406, 2.396, 2.374, 2.564, 2.523, 2.479, 2.364 for u = 3..10 (C-12 to Ca-40): mean 2.441 MeV = 1.097 B(d);
  to u = 14 it falls to 2.196 (mean 2.374 = 1.067 B(d)); behind 14: 2.06, 1.94, 1.83, 1.74, 1.67. The flat stretch is
  the published observation of Hafstad and Teller (1938; from memory, source not checked); the tower adds nothing
  to it here. It is net of the protons' push: with the push put back (reading N below) a link between fours is
  5.1 to 6.0 MeV and rises.
**2. What depends on kind.**
- Mirror nuclei, NO adjusted number: B(n-rich) - B(p-rich) against [C(Z>,2) - C(Z<,2)] [B(t) - B(He-3)] S1(k),
  S1 = mean of 1/distance over the pairs of k pixels of the grown cluster. A nucleon a pixel (k = A): measured/count
  = 0.856, spread 0.038 over 37 pairs of T = 1/2 (0.857, spread 0.013 for A >= 41); T = 1: 0.853, spread 0.022. A pair
  a pixel (k = A/2): 0.725. So the count gives the SHAPE to 1.5 per cent and the unit from A = 3 is 14 per cent too
  large (38 per cent with a pair a pixel). With one adjusted number the unit is 0.655 MeV, leaving 0.11 MeV of 7.
- Pairing: the odd-even step falls 2.0 to 2.5 MeV (A 9-15) to 0.70 / 0.87 (A > 208): 1.02 to 0.35 B(d). No count per
  pair. Step x A^(1/3) / B(d) = 2.2 to 2.6 from A = 9 up: a pair's worth falls as 1 / radius (a reading; one adjusted
  number). The step is larger when the other kind is even (1.47 against 1.00 at A 60-99).
- Unequal kinds, from odd-A isobars with no fit: a = A (-D2 - push'') / 8: medians 15.5 (A 5-15), 20.1, 19.8, 18.4,
  18.6, 20.0, 25.7 (A > 208); all 995: 19.6 (quartiles 13.9 to 26.7). 10 B(d) = 22.25 is 12 per cent above the
  median, inside the quartiles; with no push taken off the median is 24.3. The isobars neither confirm nor refuse
  10 B(d) to better than 15 per cent.
**3. Heavier nuclei, units from A <= 4 only** (mean signed miss, MeV; five fitted terms: 2.5 in size).
- B(d) x links, a nucleon a pixel: +0.6 (A 4-15), -1.2 (16-39), then +46, +189, +404, +669: it is the binding of
  light nuclei with nothing taken off, and has no push. With push and symmetry: -27 to -625.
- Fours + B(d) x links between fours: on N = Z within 5.4 MeV from He-4 to Ni-56 (2 per cent), +7 at Zn-60, +99 at
  Xe-108; with the push taken off -17 at O-16, -149 at Ni-56: the B(d) is a net worth.
- Every link at B(He-4)/6 with push and symmetry: -1.3 (A 4-15), -11, -63, -148, -239, -334.
- What a link would have to be worth, (B + push + symmetry) / links, a nucleon a pixel: medians 3.11 (A 4-15), 2.863,
  2.809, 2.801, 2.805, 2.799: flat to 1.3 per cent over A >= 16 (2457 nuclei: mean 2.811, spread 0.036). B(t)/3 = 2.827.
- POST HOC (3b, added after seeing the line above; not predicted): X5 = [B(t)/3] E(A) - [B(t) - B(He-3)] C(Z,2) S1(A)
  - 10 B(d) (N-Z)^2 / A, nothing adjusted: -10.6, -4.8, +5.4, +14.7, +17.4, +30.7 by region; mean size 15.4 MeV on
  the 2540, 1.5 per cent of B for A >= 16; the five fitted terms 2.5 MeV. It fails below A = 16 (He-4 -12, triton -7.4
  from the symmetry term alone).
- The two no-adjusted readings DISAGREE: the push that makes the link flat is 14 per cent larger than the mirror
  nuclei take. With the mirror's unit the link needed drifts 2.81 to 2.66 and X5 misses by +184 at the heavy end.
  So the flatness may be two errors cancelling (too much push, too few links), and is a lead, not a finding.
- What each failure asks for, in pixels and links: (i) A <= 15: a four is worth more than its six links (6.6 MeV a
  link at He-4 against 2.8): a closed four needs its own unit; (ii) the surface is already in the count (pixels with
  fewer than twelve neighbours; 7.9 A^(2/3) missing links, at 2.8 MeV = 22 against the textbook's 16.5, which says
  the cluster is rounder or the surface links cost less); (iii) the push: every pair of proton pixels by 1/distance,
  shape right, unit 14 per cent off; (iv) kind: 10 B(d) within the isobars' spread; (v) the odd-even step and the
  closures: not in any count here.

## Predictions: held and FAILED
Held: P1a, P1b, P1c, P1d (break behind u = 14), P2a for a nucleon a pixel (14 per cent over), P2b, P2c (12 per cent).
FAILED or off: P2a's 'a pair a pixel overshoots by 40 per cent or more' (38); P3 'every count-only expression misses
by more than 100 MeV at A > 150' (X5, found afterwards, misses by 17 to 31; the ones I had in mind do miss by more);
P3 'about 5 MeV between fours' is 5.4 to 6.2 and not flat. Not predicted: B(d) x E within 20 per cent for A = 6..16;
the flat 2.80; the disagreement of the two push readings; step x A^(1/3) flat.

## Slips, limits
- 'Exact' for the densest clusters means within the box of 63 sites (n <= 16); T and Q are lexicographic maxima.
- From 17 pixels the cluster is a greedy pile: a lower bound on links; S1 is of one pile (grown from a tetrahedron).
- (c) 'alphas touching' was done as fours being units on the same net, not as tetrahedra of four pixels sharing faces.
- The symmetry and mirror tables use the push reading; a_sym depends on it (19.6 with, 24.3 without).
- Hafstad and Teller, and the textbook form, are from memory. One round; no remainder chased. 3b is one post hoc line.
- The light-nuclei table takes the most bound isobar of each A.

## READING (mine)
See the hand-back and draft 3: a pixel as a nucleon with links worth one third of a triton, the four as its own closed
unit, the push by distance; the test on the algebra is the value of a closed four against its six pairs and four threes.
