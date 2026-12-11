# Run 1026: what two bodies in orbit radiate (2026-11-18)

Take the hardest path first. Two bodies that circle each other shake the field and the field carries
energy away. General relativity gives the rate, and double pulsars confirm it to a fraction of a per cent.

## By hand, before any run

The field. In the continuum the rule in time with what is written as its source,
U(t+1) + U(t-1) = 2 avg U(t) + 2 g s(t), is the wave equation with speed one. On the lattice of the papers
(a quarter of a site per unit volume) the static field of a source S is U = 2 g S / (pi r). Write G S / r with
G = 2 g / pi; in the runs with matter cells g S is the source strength Q and M = 2Q/pi.

Its energy. The count of momentum that is kept has the field's part -(1/2g) sum U_t dU (`Momentum.lean`). The
energy that goes with it is

    E_f(t + 1/2) = (1/4g) sum over sites of [ U(t+1)^2 + U(t)^2 - 2 U(t+1) avg U(t) ],

which is (1/4g)(U_t^2 + |grad U|^2) per site for smooth fields. One step of the rule changes it by
sum s(t) (U(t+1) - U(t-1)) / 2: the work of the sources (two lines, using that avg is symmetric; to be put in
Lean). A point body with the energy H(U, p) of paper I changes its energy by (dH/dU) U_t = -sigma U_t when the
field at it changes in time. So with the forced source the energy of bodies and field together is kept, and
what the field carries away the bodies lose. Far from the sources the flux is U_t^2 / (4 pi G) per unit area.

The far field of moving sources is the retarded sum (section 3 of paper II, numerical there):
U = G sum_a sigma_a / (R_a (1 - n.v_a)), taken at the retarded time. Far away,

    U_t = (G/r) [ dM/dt + n.d^2 D/dt^2 + (1/2) n_i n_j d^3 Q_ij/dt^3 + ... ],
    M = sum sigma_a,  D = sum sigma_a x_a,  Q_ij = sum sigma_a x_a,i x_a,j.

For two bodies that move by their own forces D'' = 0 at lowest order. With the forced source
sigma = m (1 + (3/2) v^2 - U_other), M changes with (3/2) sum m v^2 - 2 G m1 m2 / r = 2 KE + PE + const, whose
time derivative is half the third derivative of the trace of Q (virial). So at lowest order

    U_t = (G/r) [ (1/2) T + (1/2) n_i n_j Q'''_ij ],   T = trace of Q''',
    P_U = G [ (1/30) Q''':Q''' + (13/30) T^2 ].

General relativity: P = (G/5) [ Q''':Q''' - (1/3) T^2 ]. For a circular orbit T = 0, so the field radiates
ONE SIXTH of general relativity's rate.

The label. L_i obeys the same rule with the source sigma v_i and enters a body's energy as +4 L.p. The body's
energy then changes by +4 p.L_t when the label field changes in time. For the sum of energies to be kept the
label field must be counted with MINUS four times the energy of the rule: it carries negative energy. Far away
L_i,t = (G/r) (1/2) n_j Q'''_ij (the momentum and the angular momentum of the pair do not change), which gives

    P_L = -4 x (G/12) Q''':Q''' = -(G/3) Q''':Q''',   minus five thirds of general relativity's rate for a circle.

Together: P = G [ -(3/10) Q''':Q''' + (13/30) T^2 ]; for a circular orbit MINUS three halves of general
relativity's rate. The pair would gain energy and the orbit would widen.

Check against general relativity in harmonic gauge (by hand): there the flux is
(1/32 pi G) [ h00'^2 - 2 h0i'^2 + hij'^2 - (1/2)(-h00' + hii')^2 ] in the trace-reversed fields, with
h00 = 4 x (potential of the energy), h0i = -4 x (potential of the momentum), hij = 4 x (potential of the stress).
Keeping the first two gives exactly P_U (without T) and P_L above; adding the third, the potential of the
stress, gives (G/5)[Q''':Q''' - T^2/3]. So what the model lacks is the part sourced by the stress, m v_i v_j:
six fields. Its trace is already in the forced source (energy plus trace of the stress); the other five are not
in the model at all. They would have to supply +5/2 of general relativity's rate for a circle.

## The run. `radiate1026.py`

  exact     the power through a far sphere from the exact retarded sum, for one body forced round a circle
            (dipole) and for two equal bodies on a circle, against the formulas above, for the field and for the
            label
  lattice   the rule itself on the lattice (384 sites across): the same two cases with blobs of matter moved
            round a circle by hand; the work of the sources per step, sum of m (U(t+1) - U(t-1)) / 2 with
            m = 2 q / pi, against the exact retarded sum; and the energy balance of the field step by step

Predictions, written before the runs.
R1. exact, two equal bodies of mass M on a circle of radius R: as the speed goes to zero the power of the field
    over (128/30) M^2 R^4 omega^6 tends to one (within 2% at v = 0.05), that is a sixth of general relativity's
    (32/5) mu^2 d^4 omega^6; for the label, counted with -4, to minus five thirds; together minus three halves.
R2. exact, one body forced round a circle: the field's power tends to (1/3) M^2 R^2 omega^4.
R3. lattice, energy balance: E_f(t + 1/2) - E_f(t - 1/2) equals the work of the sources at step t to 1e-10 of it,
    at every step (it is an identity).
R4. lattice, one blob (width 2, v = 0.3, R = 8): the mean work per step over a full turn, once the field has
    formed, is within 5% of the exact retarded value for the measured M.
R5. lattice, two blobs opposite each other (width 2, R = 8, v = 0.3 and 0.4): the mean work per step is within
    10% of the exact retarded value. (The signal is small: about 1e-4 per step.)

## Results

exact (`res_exact.json`). R1 and R2 held.
  two equal bodies on a circle, over general relativity's rate:
    v      field      label (x -4)   together
    0.02   +0.1666    -1.6661        -1.4995
    0.05   +0.1664    -1.6634        -1.4970
    0.1    +0.1658    -1.6542        -1.4884
    0.2    +0.1643    -1.6263        -1.4621
    0.3    +0.1649    -1.6085        -1.4436
    0.4    +0.1722    -1.6377        -1.4654
  masses 1 and 1/3 about their centre of mass, relative speed 0.05: +0.1668, -1.6676; at 0.2: +0.1693, -1.6830.
  one body forced round a circle, over (1/3) M^2 R^2 omega^4: 1.0012 (v = 0.02), 1.031 (0.1), 1.327 (0.3), 1.687 (0.4).

lattice (`res_lattice.json`, `log_lattice.txt`; 384 sites across, blobs 2 sites wide, circle of radius 8).
R3, R4, R5 held.
  one blob, v = 0.3 (a turn of 168 steps): mass 1.0826; work per step 6.480e-5 (6.41e-5 to 6.55e-5); exact retarded
    sum 6.561e-5; ratio 0.988. (The lowest-order dipole formula gives 4.94e-5: at this speed it is a third low.)
  two blobs, v = 0.3: mass of each 1.0485; work per step 5.180e-5 (4.19e-5 to 6.17e-5 within the turn); exact
    5.286e-5; ratio 0.980; lowest-order formula 5.342e-5.
  two blobs, v = 0.4 (a turn of 126 steps): 2.930e-4 against 3.084e-4; ratio 0.950.
  Energy balance of the field at every step: largest error 1e-11 to 2e-11 of the largest work.
  The source strength of a blob swings by 2e-6 (one) and 1e-4 (two) within a turn.

Lean: `Momentum.field_energy` (the energy of the field changes by the work of the sources, abstract setting).

Summary of run 1026.
- With the field alone, two bodies on a circular orbit radiate one sixth of general relativity's power. By
  hand to lowest order; the exact retarded sum agrees (0.1666 at v = 0.02); the rule on the lattice puts 0.98
  and 0.95 of the exact value into the field for a pair forced round a circle.
- The label must be counted with minus four times the field's energy if energy is to be kept, and then takes
  away minus five thirds. Together minus three halves: the pair would gain energy and the orbit widen.
- So the model with one field and the label is excluded by the decay of double pulsars. What is missing is
  the potential of the stress m v_i v_j: its trace is in the forced source, its other five parts are not in
  the model. With them the count is that of general relativity (by hand).
- Not done: a free pair on the lattice whose orbit changes by what it radiates (point bodies here do not read
  their own field); the label on the lattice (it obeys the same rule). (Eccentric orbits: added below.)
- Predictions: all five held.

## Added: an eccentric orbit (`radiate1026.py eccentric`)

The term (13/30) T^2 of the formula was not tested by the circular cases. Two bodies on a Kepler orbit with
eccentricity 0.5 (semi-major axis 1, total mass 1e-3, so speeds near 0.03 to 0.05), each writing the forced source
m (1 + (3/2) v^2 - m_other / r); the power through a far sphere from the exact retarded sum, averaged over one
period, against the period average of the formulas.
R6 (before the run). Field: within 3% of the average of (1/30) Q''':Q''' + (13/30) T^2. Label: within 3% of
-(1/3) Q''':Q'''. For equal masses and for masses 3 to 1.
Result (`res_eccentric.json`). R6 held.
  equal masses:      field 1.0011 of the formula, label 1.0008; over general relativity's rate: field +0.1875,
                     label -1.6731, together -1.4856
  masses 3 to 1:     field 1.0043, label 1.0034; over general relativity: +0.1882, -1.6775, -1.4894
  The mean of T^2 is 0.0093 of the mean of Q''':Q''' at this eccentricity, so the term (13/30) T^2 is a ninth of
  the field's power; the agreement to 0.1% tests the coefficient 13/30 to about 1%.

## After a referee's read of this result (18 Nov). The chain and the numbers stood; corrected:

- "What is missing is the potential of the stress m v_i v_j" was wrong. Far away the stress potential is
  (1/2) Q''_ij, the stress of the motion AND of the forces between the bodies. For a circular orbit the motion's
  part is half of it, so five fields sourced by m v_i v_j alone give 5/8, and 1/6 - 5/3 + 5/8 = -7/8: still a
  gain. The missing five parts are the trace-free part of the whole stress.
- For orbits that are not circular the trace must be counted once more by itself (-T^2/3 in general
  relativity's flux): the model plus five trace-free parts gives (1/5) Q''':Q''' + (4/15) T^2, 1.5% above
  general relativity at eccentricity 0.5 (the referee's number; not rerun by me).
- "With them the label's negative energy is cancelled": outweighed for a circle, not cancelled. In general
  relativity the conservation of the source ties the potentials together; in the model the label is a field by
  itself and the forced source is not conserved. Free waves of the label carry negative energy whatever is
  added. A defect of its own.
- The -4 holds to lowest order (the body gains 4 p dL/dt over ruler^2; the label's source is sigma v).
- The lattice run moves sources by hand, with paper I's rule: it tests the rule's radiation and the energy, not
  an orbit. Its deficits (0.988, 0.980, 0.950) are of the size of the blob's width (the referee: weighting each
  harmonic by exp(-(n omega sigma)^2) gives 0.988, 0.975, 0.946).
- Without the label, a sixth already excludes the model; pulsars are not weak-field bodies (a dipole term
  would add, with the same signs).
