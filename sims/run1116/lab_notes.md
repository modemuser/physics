# Run 1116: a turning body lays down a flow, and a second body is dragged by it (2026-11-20; probing)



Part 1. A packet with mass 0.3 at rest, width 6, with one unit of turning about z (the wave multiplied by
x + i y about its centre), on both sublattices, bare step, no flow yet. Read over 10 steps: the net hopping
across every link (what the body writes into the offsets, run 1115), times its energy.
Part 2. The offsets that source lays down at rest: the lattice's own static solution. Against (a) the same
source solved with the continuum's Laplacian in the same box, (b) the far form of a turning body,
F_a = (g_F / 2 pi) M_ba x_b / r^3, M the source's first moment (`static_flow_moment`, `turning_exterior`).
Part 3. A second body: plane wave k = (2,3,3) x 2 pi/64 of the bare step, turned into k' by that flow (scaled
down to the linear range), the 2 x 2 block summed over the pair, against |sum_a v_a(midway) theta_a(k'-k)|^2.

## Predictions
D1. The source is a closed circulation about z: its divergence on the lattice is under 5% of its size (the
    packet is not quite steady); its first moment is antisymmetric (symmetric part under 5% of M_xy); the z
    links carry under 5% of what the x, y links do; M_xy has the sign of the turning.
D2. (a) lattice against continuum operator: within 2% of the largest value. (b) against the far form at
    distances 10 to 16 from the centre: within 25% (the box closes on itself at 64, and the body is 6 wide).
D3. Six targets k' with whole numbers within 2 of k's: strength over the prediction within 5% for each; for
    targets within 4: within 20%.

## Results
(First start of the script stopped on an undefined constant; no results from it.)
D1. FAILED: the packet is not steady. In 10 steps its weight moves by 17% of its largest value (it spreads),
    and the spreading is an outward current: first moment diagonal 0.137, 0.137, 0.069 against the turning's
    M_xy = +0.0231 (M_yx = -0.0218). Right: sign of the turning; divergence 3.3% of the source's largest;
    z links 8% of x, y links (bound 5%: failed).
D2. (a) Held: lattice against the continuum's operator 1.5%.
    (b) FAILED for the packet (36 to 105%; the part round the axis 2 to 6 times the far form): the packet's
    weight peaks 8.5 cells from its centre, so distances of 8 to 20 are not far, and its moment is mostly
    the spreading. Badly designed by me.
    Done again with a source steady by construction, a closed square of links (loop1116.py; sides 2 and 4):
    the part of the laid-down flow that goes round the axis, over the far form (g_F/2 pi) M x / r^3:
       distance 5-7: 1.055 / 0.938;  7-10: 0.982 / 0.997;  10-13: 0.972 / 0.978;  13-16: 0.950 / 0.951;
       16-20: 0.906 / 0.903;  20-26: 0.798 / 0.801.
    Within 2-5% out to 16 cells, falling beyond as the box closes on itself. Point by point the difference
    is 100%: the lattice mean over eight corners joins only cells of one class (four classes that never
    meet), so a source on a few links leaves three quarters of the cells empty; summed over a shell it is
    right. (My reading of the 100%; consistent with the modes the static solution has to leave out.)
D3. Held but for one figure: a second body's plane wave turned by the flow the packet lays down: strength
    over prediction 1.002, 0.986, 1.020, 0.992 (targets one step away), 1.044, 1.057 (two steps; bound 5%),
    1.10, 1.13, 1.15 (three or four steps). The two spin states are turned alike to 0.0-0.5% for targets
    along y or z and 3 to 10% apart where the target differs along x (the axis of the parity).

## What it means
A flow laid down by the rule of run 1115 from a steady circulation is the turning body's flow,
M x / r^3 round the axis, to a few per cent; and a second body is turned by a laid-down flow with the
strength the law's slope gives, to 0.2-6%. So dragging works on the lattice with the offsets on the links.
Not shown: a steady turning BODY (the packet spreads; a bound or heavier body is needed); the factor 4 and
the sign against (eq:rule) and `dragging_rate` (g_F is put in); the spin of the second body (precession).
