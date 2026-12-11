# run 2162: predictions, closed before run.py was written or run (9 Dec 2026)

Subject: which counted quantities of a cluster of pixels the measured binding follows (our lead of 9 Dec).
Measured values only from `registry/data/iaea_ground_states.csv`. Units allowed: B(d), B(t), B(He-3), B(He-4)
(and their differences). Any number beyond these is a GUIDE (a fit) and is called so.

Searched first: `registry.py find` 'nucleus binding edges triangles', 'deuteron helium alpha cluster'; `seen.py`
'mirror nuclei pairing symmetry', 'densest cluster twelve neighbours contacts'. On file: CRY-1869, CRY-1870 (the
formula as a flashlight; 10 B(d); 8.0 / 2.7 MeV a further alpha), CRY-1872 (closed threes 1, 4, 10, 20), CRY-1874,
CRY-1883 to CRY-1886, CRY-158 / CRY-491 (old target archive: a bound on bonds of a cluster on twelve neighbours,
6(A-1); 'shape, not a result'). Not on file: B against edges, triangles, fours of a cluster; mirror differences;
the pairing staircase; a link's worth between fours; the symmetry coefficient read from isobars. So new relative to
CRY-1869 / CRY-1870: every table below.

1. Light nuclei.
   - P1a. No single count gives d : t : He-4 = 1 : 3.8 : 12.7. Edges (1 : 3 : 6) fall short at He-4 by a factor 2;
     closed threes 1, 4, 16 overshoot He-4 by about a quarter, C(k,2)+C(k,3) = 1, 4, 10 undershoot by about a
     quarter; I expect the data to sit between the two and prefer neither clearly. The triton against 4 will be
     about 5 per cent low.
   - P1b. One simplex (complete graph) with units fixed at A <= 4 overshoots A = 5..9 by a factor 2 or more:
     the table says a nucleon is NOT linked to all others (saturation), so nine mutually adjacent pixels are not
     nine nucleons.
   - P1c. On the net of twelve neighbours with a link at B(d): too little at A = 4 (13 against 28), so a link
     between nucleon pixels is not one deuteron either; no single unit carries A = 2..16.
   - P1d. Fours as units: (B - u B(He-4)) / (links between u fours) is flat near 2.4 MeV for u = 3..10 (this is
     the published observation of Hafstad and Teller, 1938, from memory), about 1.08 B(d); it breaks at Be-8
     (-0.09 MeV for one link) and again behind u = 10 to 14. A = 5 and A = 8 unbound: no count of links alone
     gives a negative step; it needs a rule (a fifth has no place in a full four).
2. What depends on kind.
   - P2a. Mirror differences follow (Z - 1) x (mean of 1/distance over the cluster's pixel pairs) x [B(t) - B(He-3)]
     with NO adjusted number to within 20 per cent, overshooting, with a nucleon a pixel; with a deuteron a pixel
     the overshoot is larger (40 per cent or more). I do not know how flat the ratio is.
   - P2b. Pairing: no constant count per pair: the odd-even step falls from about 3 MeV near A = 16 to under 1 MeV
     at A = 200. B(d) matches only around A = 30.
   - P2c. Symmetry: from odd-A isobars with the push taken off, the coefficient is 15 to 25 MeV, lower in light
     nuclei, and 10 B(d) = 22.24 sits within 15 per cent of the median for A > 60.
3. Heavy nuclei with units from A <= 4 only: every count-only expression misses by more than 100 MeV at
   A > 150 (five terms: 2.5 MeV). The link's gross worth that the table would take is about 5 MeV between fours
   and 2.2 to 2.8 MeV between nucleon pixels; I do not know which is flatter across the table.
4. Do not know: whether the data separate 'a pixel is a nucleon' from 'a pixel is a pair' (I lean to the former
   from the mirror differences).
