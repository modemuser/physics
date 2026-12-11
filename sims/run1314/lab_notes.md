# Run 1314: two slits (QUA-119)

## Searched first
`registry.py find two slits` / `superposition interference`, `seen.py double slit` / `Sorkin fringes`
(26-27 Nov state of the map). Found: QUA-119 (the outline circle, nothing run), BOT-005 (what is written is
the sum of the tick's readings), STA-044 (superposition of sources, statics), QUA-086 (Sorkin: only an idea,
order not traced), WAL-185 (a phase at an edge: interference of parts that entered a different number of
times, one line), QUA-096/QUA-089 (a mark needs a meeting), WAL-142/146 (the mark is the gate's heat; what
the heat is beyond the inputs kept is open), WAL-134 (carry rule), QUA-074 (the reading by a race is put in),
BOT-131 (amounts owed by the angle), BOT-303 (a mean of bits gives |theta|/pi, the event of two gives sin^2).
sims/run1400 D has a related counting note. No run or Lean file on the map does two slits. Name
TopDown/Quantum/TwoSlits.lean and sims/run1314 were free.

## Tested
(a) A packet on a square net of four links a place (the tick of TopDown/Rule/FourLinks: scattering at the place,
then every link turned round; theta = 0 is the field's rule, theta = 0.3 the body's) sent at a wall with
two openings, read on a far column by the squares of what arrives, summed over ticks. Both open, A only,
B only, and all seven subsets of three openings (Sorkin quantity).
(b) The diamond of events of two, by fractions (and in Lean).
(c) A which-way marker at opening A: a one-bit register, 0 at the start, put to cos(phi)|0>+sin(phi)|1>
by a passage through A. phi = pi/2 is the orthogonal mark.
(d) contrast of the fringes against phi.

## Predicted before (saved before the first real run)
- (a) fringes with both open, a smooth single hump for one open; Sorkin quantity 0 to rounding (~1e-15 of the
  peak); a non-square reading (sum of |amount|^3 or ^4) gives a Sorkin quantity that is not 0.
- (b) both open: share 1 at the first output, 0 at the second; one open: 1/4 and 1/4. Not additive.
- (c) fringes gone for phi = pi/2.
- (d) contrast = |cos phi| times the unmarked contrast, to rounding (it is linear).
- The marker's states are put in. The absorbing wall and screen (every arriving amount read and removed:
  a horizon marks every arriving tick) are put in as horizons; the Born reading (squares) is put in
  (QUA-022/074).

## Setup actually run (computed)
Square net 160 x 256 (y periodic), four links a place, tick = scatter (2cos(theta)/4)*sum - e^{i theta}*own,
then every link turned round (b[-d][x+d] = S[d][x]). theta = 0 (field) and 0.3 (body). Packet: the
positive-group-velocity eigenvector of the one-tick operator at k = 1.0 (v = 0.66 field, 0.59 body), gaussian
envelope sigma 12 (x) and 40 (y), centre x = 25. Wall at column 60 (openings 3 places wide, centres 8 above
and below the middle; the third opening of the Sorkin test in the middle), screen at column 120 (60 away),
330 ticks. The screen reads and removes what arrives: the tally is sum over ticks and links of |amount|^2
(put in as the reading: a horizon marks every arriving tick; squares per QUA-022/074). Wall variants:
(hand) an opening is a place that hands on what arrives from the left to the next column with no scatter,
a closed place reads and absorbs, nothing is taken from the right; (scatter) an opening is an ordinary
place that scatters, with and without absorbing arrivals from the right.
No random numbers. results.json (hand wall), results_scatter_wall.json (scatter wall), log_hand.txt.

## Results
(a) Both open, field and body: fringes, peaks 28 rows apart (two spacings: 28, 28), Michelson contrast over
the central 81 rows 0.990 (field 0.9899, body 0.9900); one opening alone: a smooth hump (contrast 0.30
field, 0.36 body, the envelope's own); incoherent sum I_A + I_B: contrast 0.24. Computed.
Sorkin quantity, hand wall, field / body: |kappa|/peak = 1.4e-15 / 1.4e-15 for squares (rounding: exact by
linearity, all seven subsets of three openings). Control: the same quantity for a reading by |amount|^3 is
0.214 of the peak and for |amount|^4 0.434: it can fail. Computed; the exactness is the Lean theorem
`sorkin_squares` for any amounts.
Scatter wall (openings are ordinary places, so a path can touch more than one opening without crossing):
kappa/peak = 0.57 percent (two-way) and 0.41 percent (arrivals from the right absorbed), field. Computed,
one round, not chased. It is mostly paths that touch two openings (hostile read: the pair part psi_AB - psi_A - psi_B is 1.35 percent of one opening's amount, the triple part 0.49 percent, two-way; 1.03 and 0.085 percent one-way), the looped-path effect known with the Born rule exact; not a bug, not a non-linear reading, not a departure from squares: psi_S is then not the sum of the
single-opening amounts. So Sorkin's quantity is 0 for squares exactly when an opening is a plain
hand-on, and about half a percent here when it is a place of the walk.
(b) Exact, by fractions, in Lean (TwoSlits.lean, proven): both paths open: shares 1 and 0 at the two
outputs; one path open: 1/4 and 1/4; both-open is not the sum 1/4 + 1/4 at either output (1 against 1/2,
0 against 1/2). General: the excess over the sum of the one-open squares is 2uv at one output and -2uv at the
other, cancelling in the total.
(c) hand wall, marker bit at opening A, phi = pi/2: I equals I_A + I_B to 6e-16 of the peak: the fringes
are gone. The marker is put in: a one-bit register, 0 at the start, put to cos(phi)|0> + sin(phi)|1> by a
passage through A (WAL-143: what a keep must hold; for phi = pi/2 it is the which-opening of the input kept).
(d) Exact identity, computed to 1.6e-15 of the peak for 7 values of phi, both theta:
I_phi = I_A + I_B + cos(phi) * (I_AB - I_A - I_B). In Lean (marker_cross_term, any amplitudes). So the
fringe term scales with the marker states' overlap cos(phi).

## Slips and failed predictions
- First runs (scatter wall) gave kappa about 0.6 percent and a marker curve not linear in cos(phi). Cause 1:
  the packet's gaussian tail lay behind the wall at the start: a source common to every opening, so psi_S was
  affine, not additive; fixed (start cut at the wall), after which the hand wall gives 1e-15. Cause 2
  (genuine): openings that scatter. The scatter-wall figures above are from the fixed start (rerun in
  run_scatter_wall.py).
- Prediction (d) "contrast equals the overlap" was too loose: the Michelson contrast over a window is NOT
  cos(phi) times the unmarked one (0.97, 0.87, 0.72, 0.52, 0.37, 0.20 against cos 0.97, 0.87, 0.71, 0.50, 0.26,
  0.00), because the envelopes of I_A + I_B vary. The exact statement is the identity above for the fringe
  term; at phi = pi/2 the pattern is I_A + I_B, not flat.
- Fringe spacing 28 rows: a plain lambda L / d with k = 1 gives about 24; the net's dispersion is not
  isotropic. Not compared further; not a result.

## Limits
One net size, one k, one separation, one slit width, one distance, one run each; screen is a horizon that
reads squares (put in). The "hand on" opening is put in (a new, named wall rule, not adopted). The marker is a
put-in controlled rotation, not built from a gate. Nothing on ones and zeros: the amplitudes are the owed
amounts of BOT-131; BOT-303 says a mean of bits gives |theta|/pi, not sin^2. Wavelength/spacing law not derived.

## What it is and is not
It shows that the map's tick, with a reading by squares, gives two-slit fringes, no fringes for one opening,
Sorkin 0 exactly for plain hand-on openings, fringes lost as the marker's states stop overlapping. It does not
derive the reading by squares, the marker, or the openings from bits and ticks.
