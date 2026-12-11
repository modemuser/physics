# Run 1085: the step in a field as an exact identity (2026-11-20)

Overall goal bits and ticks -> Schwarzschild -> Einstein -> Dirac -> Schrodinger, ideally exactly.


By hand, then Lean (`FieldStep.lean`, any ring): the step is W = F S, S the move, F = c0 + cm Y + cd X at the
sites (c0 = cos theta cos mu, cm = cos theta sin mu, cd = s sin theta with s the parity; `Dwell.step_one_flip`).
Y and X send the move into its inverse. Then for ANY field
   W - W^-1 = (c0 S - S^-1 c0) + (cm S^-1 + S^-1 cm) Y + s (d S^-1 - S^-1 d) X,   d = sin theta,
and twice the first term is {c0, S - S^-1} + [c0, S + S^-1].
Read: psi(t+1) - psi(t-1) = (W - W^-1) psi(t). So the body in any field obeys Dirac's equation
H = (1/2){alpha.p, c} + beta M with a centred difference in time, the lattice's momentum (S - S^-1)/2i,
c = cos theta cos mu, the mass term cos theta sin mu on both sides of the move, and two terms more that hold
only differences of the field between neighbouring sites: [c0, S + S^-1]/2 and s [sin theta, S^-1] X.
A state of one phase per step, W psi = e^{-iE} psi, has (i/2)(W - W^-1) psi = sin E psi exactly.

Check on the lattice code (`field1085.py`, one dimension, four numbers per site, run 1079's adopted step).
Prediction F1: W = F S and the identity hold to rounding (1e-13) for a random field.
Prediction F2: in the gentle well of run 1071 the two extra terms are small against the mass term: the first
   of the order of the field's change per site times the momentum; the second of the order of the change of
   sin theta per site, which is the larger of the two because theta goes as the square root of the field.
Prediction F3: without the two extra terms the operator's bound state is off the lattice's sin E by about
   the 1e-6 that run 1071 found against Dirac's equation.

## Results (`field1085.py`, `res_field.json`)

F1 held: on a random field (64 sites, fields 0.01 to 0.4, m = 0.7) W = F S to 1e-16, Y and X send the move into
its inverse exactly, the parity sign anticommutes with the move exactly, and W - W^-1 is the right side to
2e-16.
A state of one phase per step has (i/2)(W - W^-1) psi = sin E psi to 1e-14 in all four wells.
F2 held in part: in the lowest bound state the two extra terms are 8e-9 and 2e-9 where the mass term is 0.19
and the speed term 1.3e-3 (gentle well); 4e-5 and 2e-6 (medium); 5e-4 and 6e-5 (steep). By largest entry the
ruler's term is the larger (9e-4 against 2e-4, gentle) as I said; in the state it is the smaller.
F3 held: the two Dirac terms alone, {c0, (S - S^-1)}/2 and the mass on both sides, give the binding (in sin E)
to 4e-7 (gentle, also at a background of 1e-5), 2.5e-5 (medium), 9e-4 (steep).

So what run 1071 measured (1e-6 against Dirac's equation) is now an identity plus two named terms: the body
in any field obeys Dirac's equation with a centred difference in time and the lattice's momentum, exactly,
with c = cos theta cos mu and the mass term cos theta sin mu, and two further terms that hold only the change
of the field from site to site. Not in Lean: that the lattice's step with a field is of the form F S (it is
`step_one_flip` at each site; checked here to 1e-16). Not done: the size of the two extra terms as a bound;
the slow limit (Schrodinger) from this identity.
The square root shows in exactly one place: the ruler's term s [sin theta, S^-1] X, sin theta about 2 sqrt U.
