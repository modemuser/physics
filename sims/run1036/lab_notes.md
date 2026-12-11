# Run 1036: a mass when the fours are kept apart; and where the angle has to go (2026-11-18)

Probe what a mass does when the two fours are kept apart. Probing.

A scratch scan first (so what follows are checks, not predictions): the two rules of interest, each with an
angle 0.7 put on every subset of the three patterns besides "all equal", against four candidate laws at 60
random momenta. Two placements gave a law exact to 1e-15; all others missed by 0.01 to 0.17.
  two fours apart, angle on "direction" and "two directions":   cos E = cos m sqrt((ccc)^2 + (sss)^2)
  the field, angle on "direction", "two directions" and "three": cos E = cos m ccc
In both cases the angle sits on exactly the patterns that bounce. In run 1033 I had put the angle on one
bouncing pattern only, which is why the law held along the axes and nowhere else. That reading of run 1033 is
corrected here: put on everything that bounces, the law is exact at every momentum.

By hand, after seeing it. Write a turning rule as "these patterns pass, the rest bounce". Let A be "go your
link and be counted from the other end" and G the rule itself. Both, done twice, change nothing. The step is
W0 = A G. Give what bounces the phase e^{iD}. Then the step W satisfies

    e^{-iD/2} W  +  its inverse   =   cos(D/2) x ( W0 + its inverse ),

as an identity between the two steps, for any set of links and any choice of what passes. So every phase nu0
of the massless thing becomes a pair D/2 +- E with cos E = cos(D/2) cos nu0: a mass D/2, exactly, at every
momentum. Paper II's law cos E = cos m cos p is this with one axis.
At D = pi nothing passes: everything bounces, cos E = 0, and nothing moves in any direction.

Checks. `massrule1036.py`
C1. The field with the angle on all that bounces: cos E = cos(D/2) ccc at random momenta, D = 0.2, 0.7, 2, pi.
C2. Two fours apart with the angle on all that bounces: cos E = cos(D/2) sqrt((ccc)^2 + (sss)^2).
C3. The identity between the steps, as matrices, for the eight links (both rules) and for the 27 links with a
    random choice of what passes.
C4. The field with a mass against paper II's body and its mirror image: cos of its phase is the mean of the
    cosines of theirs, at every momentum and mass.

## Results (`res_massrule.json`). All four checks exact.

C1. The field with the angle on all that bounces: the travelling phases are D/2 +- arccos(cos(D/2) ccc), to
    1e-15 at 300 random momenta, for D = 0.2, 0.7, 2 and pi.
C2. Two fours apart with the angle on all that bounces: D/2 +- arccos(cos(D/2) sqrt((ccc)^2 + (sss)^2)) and the
    same about pi, to 1e-15.
C3. The identity between the steps: 1e-15 on the eight links (both rules, three angles); 2e-15 on the 27 links
    with twenty random choices of what passes.
C4. The field with a mass: the cosine of its phase is the mean of the cosines of the body's and of its mirror
    image's, to 6e-16; on a face diagonal the field with a mass and paper II's body have the same phase.

Summary of run 1036.
- A phase on what bounces is a mass, exactly: cos E = cos(D/2) x (the law without mass), for every rule of the
  kind "these pass, the rest bounce", on any set of links. Proven: `Kinds.mass_law`.
- For the field: cos E = cos m ccc at every momentum. This is the mean of paper II's body and its mirror image.
  At the largest angle everything bounces and nothing moves in any direction. So the rule "everything goes one
  link and comes back" of run 1030 is the field at its largest mass.
- With the two fours kept apart: cos E = cos m sqrt((ccc)^2 + (sss)^2).
- Correction to run 1033: "the law holds along an axis only" was for the angle on one bouncing pattern. On all
  that bounces it holds everywhere. My guess M2 there was right for the right rule.
