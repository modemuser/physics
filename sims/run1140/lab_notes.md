# Run 1140: a body past a gap: four blocks of differently shaped solids round one line

(after: remove the lattice if we
can; space-time as a net of connected pieces). The test named the turn before: a body crossing from one solid into
a differently shaped one; does it turn by what the gap says?

Setup: 64^3, the body of run 1107 (mass angle 0.3, background 0.02), tilts only, no direction, no clock or ruler
field. Tilt of the x-y pair a0 = -phi * sign(x - c) * sign(y - c), c = 31.5; so the body's table has unit
diagonal and K_xy = sin(a0). The solid's own lengths are g = K^-1: the x and y links have equal length in all
four blocks (shared links agree), and the angle between them at the line is 90 degrees - phi in every block. The
four blocks are each flat; round the line x = y = c the angles add to 2 pi - 4 phi: a gap of 4 phi.
Two packets (width 4) start at x = c - 16, y = c + 9 and y = c - 9, each with the momentum whose velocity is
along +x in its block (so both move along the shared -x link: parallel). phi = 0.05 and -0.05; control phi = 0.
Velocities from straight-line fits to the mean position before x = c - 6 and after x = c + 6.

## Predictions (written before the run)
H0. Control, phi = 0: no turn (below 1e-3 rad).
H1. After the face the velocity is what the law of the new block gives for the same energy and the same momentum
    along the face: turn in lattice terms within 3% of that.
H2. Straight through the face: the angle between the velocity and the shared y link, each measured with its own
    block's lengths, is the same before and after, within 5% of 2 phi.
H3. The two packets come out converging by the gap, 4 phi = 0.2 rad, within 5% (angle of each to the shared +x
    link, in its block's lengths, added). With phi = -0.05 they diverge by 0.2.
H4. Less than 1% of the weight is thrown back at the face.

## First pass: my fault, not a result
H0 FAILED on the first pass: with phi = 0 the two packets came together by 0.058 rad. Cause: the packet filter
divides by exp(-2iE) - exp(2iE), which vanishes where E = pi/2; that left a faint background over the whole box
(kept 0.982 only; energy 0.580 against the law's 0.554), and a background drags the plain mean position to the
box's centre. Also the law was taken at the centre momentum, not averaged over the packet (width 4, spread 0.125).
Second pass: filter guarded (momenta with |denominator| < 0.3 dropped), width 5, offset 11, law averaged over the
packet's momenta. Predictions unchanged.
Second pass: energy and speed now agree with the averaged law (0.5705 against 0.5704; 0.7526 against 0.7527), but
H0 still FAILED (0.068 rad with phi = 0). Cause: plain mean position on a closed box; the 1.2% of the packet that
is not of the forward kind spreads and wraps round the box in y (the same fault as in run 1117). Third pass: mean
position inside a window of 13 cells round the packet's own centre.

## Third pass (log_p05.txt): momentum 0.5, wavelength 12.6 cells, 11 cells from the line
H0. Held: phi = 0: 0.0002 rad.
H1. FAILED: turn in lattice terms over the law's: 1.17, 1.17 (phi = +0.05) and 1.09, 1.09 (phi = -0.05).
H2. FAILED: the angle to the shared y link changes by 0.018 and 0.010, that is 18% and 10% of 2 phi (said 5%).
H3. FAILED at 5%: come together by +0.238 (gap +0.2) and -0.222 (gap -0.2): ratios 1.19 and 1.11. Sign and
    rough size right.
H4. Held, weakly: 0.4% behind the face, but the same 0.4% with phi = 0, so it is the packet's own impurity.

## One more run, with a prediction
Along the face nothing changes (away from the line), so the momentum along it and the energy are kept, and the
law of the new block then fixes the velocity: H1 should be exact for a wave that does not feel the line. The
packet's wavelength (12.6) is more than its distance from the line (11): suspect the line's edge.
H5. At momentum 1.0 (wavelength 6.3), same geometry: turn over the law's within 5% for both signs.
    If H5 fails, the excess is not the wavelength and I do not understand it.

## Fourth pass (log_p10.txt): momentum 1.0, wavelength 6.3 cells
H5. Mostly held: turn over the law's 1.018, 1.055, 1.050, 1.009 (said within 5%; one is 5.5%). Mean excess 3.3%
    against 13% at momentum 0.5: the excess was mainly the wave feeling the line.
    The two come together by +0.2104 and -0.2097; the gap is +-0.2 (5% over; the law's own figure at this
    momentum is +-0.2039, 2% over the gap, the lattice's bending of the law at large momentum).
    Change of the angle to the shared y link: 0.003 to 0.007 (3 to 7% of 2 phi).

## What it means
A body that reads only the shapes of the solids it is in goes straight through a shared face, and two bodies
passing either side of a line where the solids do not close come together by the gap round that line: sign right
for both signs of the gap, size to 5% at wavelength 6 cells, 11 to 19% at wavelength 12 cells (11 cells from the
line). No field of force, no clock, no ruler field: only four blocks of flat, differently shaped solids.
Limits: the solids still sit on the cubic grid (the shapes are tilts of grid cells, not a free net); one gap, one
size (0.2 rad), one distance; the remaining 1 to 5% is not understood and not chased (the argument that the
energy and the momentum along the face are kept says the law's figure should be exact for a wave far from the
line; that is an argument, not a proof here). The failures of my first two passes were faults of measuring.
