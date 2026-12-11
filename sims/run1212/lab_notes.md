# Run 1212: the hand angle as a phase along links; do the two masses fall alike?

24 Nov 2026. Kinds.twist_law (18 Nov) already has the handed law.

## Predictions
 H1 a phase on each of the four lines (opposite going back) = a shift of the wave number + one hand
    angle (the mean): cos E = cos th (cos b ccc - sin b sss) at the shifted wave number.
 H2 three axis lines: every phase is a shift.
 K1 hand angle fixed in a sloping clock: falls too slowly.  K2 following the clock: Einstein.

## Results: all HELD
 H1 7e-16 over 200 random cases.  H2 0 over 100.
 K (th = 0.2 N, hand angle 0.2; fall along an axis, a sheet):
   fixed:   0.17038 0.21864 0.27300 0.30476  (its law 0.17059 0.21891 0.27329 0.30506)
   follows: 0.24166 0.30881 0.38894 0.43159  (its law 0.24193 0.30907 0.38925 0.43192)
   no hand: 0.24246 0.31073 0.39207 0.43527;  Einstein 0.24580 0.31382 0.39484 0.43786

## Sign of the handed term (added 25 Nov)
Here a link d gets e^{-i(k.d - b chi(d))}, so the law has - sin b sss. MassLaw.twist_law sums
cos(p.e + b chi(e)) and has + sin b sss. This run's b is -b of twist_law, the mirror image
(Handedness.mirror_flips_hand): the same law, the sign is only how b is counted. Stated once in
the header of TopDown/Body/Handedness.lean.

## Limits
The fall is along a lattice axis with no change across, where sss = 0: the handed term is not at work
there, only the hand angle's mass.
