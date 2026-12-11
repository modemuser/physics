# Run 1089: pinning down the sizes of run 1088 (2026-11-20)

Run 1088: written over minus the slope 1.044 with a wobble; deflection 1.04 to 1.23
of my first-order estimate; a body at rest gained 0.5% of a passing one.

My suspicions, before any run:
(a) The comparison was of a packet with the law at one momentum and one slope. A packet 5 sites wide has
    momenta spread by 0.1 about (0, 0.3, 0.25), and what is written goes as p_y p_z: it must be compared with
    the law averaged over the packet's momenta. (My own standing rule, which I did not follow.)
(b) The packet of run 1088 was made for the step WITHOUT tilt and then run with a tilt of 0.1: it is not a
    state of one sign of the energy of the tilted step. That gives the wobble.
(c) The deflection estimate used one slope for the whole packet. As the packet flies apart its faster parts,
    which write and feel more (p_y p_z larger), are ahead, where the tilt's slope is different.

Tests (`pin1089.py`).
P1. Single waves, exactly (4 x 4): the mean over the two steps of what is written against minus the slope of
    the phase in a uniform tilt. Prediction: equal to 1e-8 (it is a theorem for a state of one phase).
P2. The packet of run 1088: minus the slope averaged over its momenta, at tilt 0.10 and at no tilt, against
    run 1088's written -0.1235 and -0.1282. Prediction: within 1%.
P3. Rays: 20,000 points drawn from the packet in place and momentum, each moved by the law's speed and pushed
    by its own slope times the tilt's slope where it is. Mean momentum gained in 30 steps against run 1088's
    lattice values, both geometries, y and z. Prediction: within 3%.
P4. The same rays for a body at rest: gain of the order of 1e-5, as the lattice showed.

## Results so far (`pin1089.py`, `res_pin.json`)

P1 held: 200 single waves, any momentum and tilt: the mean over the two steps of what is written is minus the
   slope of the phase, to 2e-10. (Step by step the two amounts differ, by any factor where the slope is small.)
P2 held: minus the slope averaged over the packet's momenta is -0.12295 at tilt 0.10 and -0.12681 at no tilt
   (at the central momentum alone: -0.13644 and -0.14098, 11% more); run 1088 wrote -0.12349 and -0.12822:
   0.4% and 1.1% above the average. So the 4% of run 1088 was my comparison, as suspected in (a) and (b).
P3 FAILED as a bound: lattice over rays 1.10 and 1.05 for the bump beside, 0.96 and 0.92 for the bump ahead
   (I said 3%). Better than the one-slope estimate (1.23, 1.18; 1.07, 1.04) but not it.
P4: rays for a body at rest gain about 1e-5 per component, the order the lattice showed (signs differ).

Rays are themselves only an estimate: the packet is 5 sites wide, the bump 8, the wavelength about 16.
The exact statement to test is the one behind the balance of momentum: in a tilt given from outside, the
body's momentum changes in one step by the sum over sites of what it writes there times the tilt's slope
there (with the derivative that the momentum generates, the Fourier one), exactly, for any state.
P5 (`exact1089.py`, the lattice of run 1088): gain of momentum against that sum, step by step, both
   geometries. Prediction: equal to 1e-10 along y and z.

P5 held (`exact1089.py`, `res_exact.json`): in every one of the 30 steps, in both geometries and for the body
   at rest, the body's gain of momentum along y and z equals the sum over sites of (what it writes) x (the
   tilt's slope), to 2e-15. Totals: (0.003219, 0.002670) and (0.004457, -0.002447), the lattice's own numbers.
   Along x the two differ, as expected: the dwell's sign is the parity of x.

## Summary: the sizes are pinned down

- What a body writes into a tilt: exactly minus the slope of its phase, as a mean over the two steps, for
  every single wave (2e-10); for a packet, the law averaged over its momenta (0.4% and 1.1%).
- How a tilt given from outside moves a body: exactly, step by step, the amount written times the tilt's
  slope (2e-15). The 4% to 23% of run 1088, and the 5% to 10% against rays here, were my estimates of that
  sum, not a wrong factor in the rule: a packet 5 sites wide in a bump 8 sites wide with a wavelength of 16
  is not a bundle of rays.
- A body at rest is moved a little (1e-5) because a packet at rest holds momenta; the exact balance covers
  that too.
- So nothing in the rule for one tilt is off by a factor. The x axis stays special for the body on both
  sublattices; that is older than the frame.
