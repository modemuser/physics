# run2182: predictions (closed before run.py was written; 9 Dec 2026)

Tested: where a seventh and further nucleon direction can come from (one E8 has six, CRY-1936), in four exact settings,
and whether 'sums inside a unit, a product across units' with a natural completion gives lithium bound, A = 5 and Be-8
not. Why: CRY-1936/1937 gave the hard stop at six
and a neutral wedge between orthogonal E8s; CRY-1927 a second pixel does not help.

Searched first (registry.py find, seen.py): 'second E6', 'E6 x E6', 'not orthogonal E8', 'overlapping E8',
'rank of nucleon roots': 0 hits each; 'E6 + A2': CRY-557, CRY-558, CRY-1082 (E6 + A2 in one E8, the family SU(3)),
none on nucleon directions; 'shared directions': CRY-957 (another cut), not this; 'principal angles': CRY-1937 only;
'capacity': heat capacities only. On file and built on: CRY-1936, CRY-1937 (run 2179), CRY-1925/1926 (run 2174),
CRY-1927 (run 2176), CRY-1907/1902 (E17's E8s, the mirror r), run 2170 (E_n > E8 + E_(n-9) + line), CRY-1887 (raster).
NOT on file: any capacity by storey; nucleon-type roots of E4..E7; a volume across the two E8s of E17's links.

Definition used (frame-free, to be checked on E8 in the tick's frame): nucleon-type roots of a root system with a colour
A2 and a changer A1 at right angles = the colourless roots a (product 0 with the A2) with <a, c> = +-1.
In E8 (tick's frame: gluons, changer) these are the 20 nucleon roots and their 20 opposites.

## Item 1
(a) One E8: colourless = E6, rank 6; all roots with <a,c> = +-1 that add rank are coloured. Eight places: the 56
    triples have rank 8 (run 2179); a 7th independent member must be a coloured root (Q or d^c type in the tick's
    labels), never a colourless one. I expect rank 7 and 8 are reached only with members of colour 3 / 3bar.
(b) Pixels: members at different pixels are still roots of the one lattice: the Gram matrix is unchanged, rank <= 6.
    If the displacement between two pixels is counted as a vector: +1 direction when it is a coloured root (168 of 240),
    0 when colourless (72). Guess.
(c) Second part E_(n-9), labels on ITS nodes (colour 1, 3; changer 2; old labels, CRY-213); I expect the count not to
    depend on which A2 + A1 at right angles is taken (one class), to be checked by all placements.
      n = 13 (A4):  colourless = +-changer only; nucleon-type 0; capacity 6; orthogonal 4
      n = 14 (D5):  nucleon-type 0; capacity 6; orthogonal 4
      n = 15 (E6):  nucleon-type +-2 (one slot: p, n), rank 2; capacity 8; orthogonal 4 + 1 = 5
      n = 16 (E7):  nucleon-type +-8 (four slots), rank 5; capacity 11; orthogonal 4 + 2 = 6
      n = 17 (E8):  +-20, rank 6; capacity 12; orthogonal 4 + 4 = 8
    So steps at 15, 16, 17: capacity 6, 6, 8, 11, 12. Guide: this does NOT stop at A = 5 (5 <= 6), puts the first need
    for a new storey at A = 7 (measured: gap at 5, and 8 = two alphas), and gives no 2, 8, 20, 28, 50 (per full holon:
    6 by rank, 4 at right angles: alpha nuclei 4j). I expect no match with the magic numbers.
(d) E17's links: E8' = r(E8''), r = reflection in d_0 (norm 6), identity on the shared seven dimensions. So for any
    subspace S of E8'', S + r(S) is inside S + Q d_0: AT MOST ONE new direction. Hence closed four + k mirrored
    members: k = 4 (and every A = 8) has V = 0 identically; k = 1, 2, 3 can be non-zero. One non-trivial 'angle' with
    cos = 1 - 14p/3, p = share of tau_0 inside S; the form on the nine links is Lorentzian, so for p > 3/7 the ratio
    V(C1 u rC2)/(V(C1)V(C2)) can be NEGATIVE or above 1 (Fischer does not hold). I expect: ratios depend on the
    placement of the labels against the two links t singles out (72 placements: 2 eights x 36 pairs of links; labels
    carried by run 2168's isometry phi); k = 4 always 0; k = 1 NOT singled out against k = 2, 3 (non-zero for some
    fifth member in most placements). So Be-8 (and all A = 8) out, A = 5 not out. Do not know the values.

## Item 2: the completions, fixed here
Unit = a set of nucleon roots mutually at right angles in one E8 (a closed four or a sub-set: I expect exactly the
(z, n) with z <= 2, n <= 2). A nuclide is called bound iff some choice of sets satisfies the rule.
  Q0  one unit (= R12 of run 2174; baseline 20/27).
  QA  two units in two E8s at right angles (storey 17, setting c): any (Z,N) = u1 + u2. V = V1 V2 always non-zero.
  QF  two units in ONE E8 (run 2179's setting), union independent: V(C1 u C2) > 0.
  QC  two units in E17's two E8s (setting d): one unit, or V(C1 u r C2) != 0. Scored for each placement class.
  QD  as QC with the ratio strictly between 0 and 1 (overlapping, neither collapsed nor free).
  QN  as QC with ratio not in {0, 1} (any sign).
  Qcap by storey (A <= 16 only as a count): bound iff A <= capacity 12 of storey 17.
Baselines: nothing bound 16/27; R12 20/27.
Predicted scores (A <= 8, 27): Q0 20; QA about 14 (calls He-5, Li-5, Be-8 and the neutron-rich ones bound); QF about 17;
QC 18 to 21 in its best class (gets Li-6, Li-7, Be-7, He-6 and Be-8 right; calls A = 5 bound and He-8, Li-8, B-8
unbound); QD, QN not above QC + 1. THE ONE QUESTION (Li-6, Li-7 bound; He-5, Li-5, Be-8 unbound): I expect NO for every
completion, the failure being A = 5 each time. A placement class picked after the scores is a selection: say so.
A <= 16 (73): every rule with two units calls all A >= 9 unbound (QC from 8): scores near 32 to 40, baseline 32.

## Item 3
One holon: 6 independent nucleon directions, 4 at right angles. Next unit by storey: +0, +0, +2, +5, +6 at n = 13..17.
