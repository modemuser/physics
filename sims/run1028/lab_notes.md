# Run 1028: probing the obvious carriers (2026-11-18)

Try the obvious carriers; no new kinds of particle; it is probing: take the links and the counts, put the
formulas down, see whether the right numbers come out; tie down in Lean afterwards. Nothing here is adopted.

## The formulas being probed (by hand)

"Carrier" here means only this: the same rule in time, fed by a count. The field U is the rule fed by what is
written. The label is the rule fed by the first count. The probe adds the rule fed by the second count.

Counts, of a body (lowest order) and of the field's links:
    zeroth   m                     sum over links of d^2
    first    m v_i                 sum of e_i d^2
    second   m v_i v_j             sum of e_i e_j d^2        (the stress)
Potentials, each by the rule, written in units where a mass at rest has U = M/r:
    Phi    from the energy (the zeroth count)
    L_i    from the first count
    W_ij   from the second count, of the bodies and of the field's links
    U = Phi + W_kk: this is the forced source of paper II, energy plus trace of the stress, which came out of
    paper I's clock and ruler and the conservation of momentum. So U is not a new assumption here.
How they enter a body's energy: U through clock and ruler (paper I); L as + 4 L.p (the label); W as
- 2 W_ij p_i p_j / E, which is a ruler that differs by direction: (ruler)^2 along a direction n is
1 + 2U - 4 (W_kk - W_nn), with W_nn = W_ij n_i n_j. The 4 is the same 4 as the label's and as the
4 in (clock / ruler)^2 = 1 - 4U. Said in one line: light that moves along a direction n is slowed by 4 times
the potential of the count taken along n, m (1 - n.v)^2.
Energy of each potential, forced by how it enters the body's energy (as for the label): weight +1 for U, -4
for L, and for W: + 2 (W_t : W_t) - 2 (trace of W_t)^2, all times (1/4 pi) per unit area far away.
Radiated power, with W far away equal to (1/2) Q''_ij / r (the bodies' m v v plus the stress of the force):
    P = [1/30 Q''':Q''' + 13/30 T^2]  +  [-1/3 Q''':Q''']  +  [1/2 Q''':Q''' - 1/2 T^2]  =  1/5 (Q''':Q''' - T^2/3),
which is general relativity's formula, for any orbit. For a circle: 1/6 - 5/3 + 5/2 = 1.

## The run. `carriers1028.py`

  assemble  exact retarded sums for U (forced source), L and the bodies' part of W, the force's part of W at
            lowest order (-m1 m2 r_i r_j / r^3 at the retarded time); the three powers through a far sphere,
            for a circular and an eccentric orbit, against general relativity
  orbit     the rule on the lattice (256 sites across): two blobs moved round a circle of radius 8 at the speed
            a Kepler orbit of their masses has (0.18); three runs side by side (one blob, the other, both);
            the part of the links' second count that needs both fields, step by step over half a turn

Predictions, written before the runs.
C1. assemble, circle at v = 0.02: stress part +2.50, total 1.000 to 0.005. At v = 0.1: total within 3% of one.
C2. assemble, eccentricity 0.5 (speeds near 0.04), equal masses and 3 to 1: total within 1% of one.
C3. orbit: the xy part of the links' second count that needs both fields follows
    -(M1 M2 / r) (1 - 6 sigma^2 / r^2) r_x r_y / r^2 along the half turn, amplitude within 5%, and is within 5%
    of the bodies' own sum of M v_x v_y at this speed; so the two together are (1/2) Q''_xy within 5%.
    The same for xx - yy taken from neighbours two sites apart, within 10%.

## Results (`res_assemble.json`, `res_orbit.json`)

assemble, over general relativity's rate. C1 and C2 held.
                                        field     label     stress potential   together
  circle, v = 0.02                      +0.1667   -1.6665   +2.5000            1.0002
  circle, v = 0.1                       +0.1660   -1.6594   +2.4961            1.0027
  eccentricity 0.5                      +0.1875   -1.6731   +2.4856            1.0000
  eccentricity 0.5, masses 3 to 1       +0.1882   -1.6775   +2.4863            0.9969
  eccentricity 0.8                      +0.2025   -1.6966   +2.5059            1.0117

orbit, the rule on the lattice, two blobs at the speed of a Kepler orbit (0.181), half a turn of 139 steps,
masses 1.0507 each. C3 held but for one bound.
  xy part of the links' second count that needs both fields: -0.03257 sin(2 angle) + 0.0006 cos(2 angle);
    expected from the force between the bodies, with their width: -0.03126 sin; ratio 1.042.
    The bodies' own sum of M v_x v_y: -0.03443 sin; 1.057 times the links' part (I had said within 5%; the
    blobs' width takes 9% off the force's part, which point bodies would not have).
    Together -0.0670 against (1/2) Q''_xy = -0.0689: 0.973.
  xx - yy from neighbours two sites apart: -0.0654 cos (-0.0020 sin); expected -0.0625 cos; ratio 1.046.

Summary of run 1028.
- With the rule fed by the second count as well (the bodies' m v_i v_j and the stress of the force between
  them, which run 1027 found on the field's links), and each potential's energy weighted as its place in the
  body's energy forces, two bodies in orbit radiate general relativity's power: 1.000 for a circle, 1.000 and
  0.997 at eccentricity 0.5, 1.012 at 0.8 (where the speeds are higher).
- On the lattice the links' second count follows the force between two moving blobs (1.04) and at Kepler
  speed is the same size as the bodies' own part, so the two together are (1/2) Q'' (0.97).
- What was put in by hand in this probe: that the second count feeds the rule; that W enters the body's energy
  as -2 W_ij p_i p_j / E (the 4 of the label again); and in `assemble` the force's part was taken from the
  formula, not from links.

## Formulas to tie down (Lean, when adopted)

F1. Energy of the field = (1/32g) sum over links of d^2, d = U(t+1, x) - U(t, x + e).
F2. Momentum of the field = (1/32g) sum over links of e_i d^2, with the derivative D_i f = (1/8) sum_e e_i f(x + e).
F3. Second count: (1/32g) sum_e e_i e_j d^2 is the stress for i != j; the local law (momentum on a site changes
    by the difference of this count) is still to be written down and checked.
F4. The source of every potential in a body's energy is the slope of the energy in it (`forced_proportional`
    read for U, L, W): energy plus trace of stress; momentum; p_i p_j / E.
F5. The energy weight of a potential equals its coefficient in the body's energy (the companion of
    `field_energy` for a body): +1, -4, and for W: +2 on W:W, -2 on the trace squared.
F6. The sum over directions: (1/30 Q:Q + 13/30 T^2) + (-1/3 Q:Q) + (1/2 Q:Q - 1/2 T^2) = 1/5 (Q:Q - T^2/3).
F7. One line for all three: light along n is slowed by 4 times the potential of m (1 - n.v)^2.
    (h00 + 2 h0i n_i + hij n_i n_j = 4 Phi - 8 L.n + 4 W_nn.)
