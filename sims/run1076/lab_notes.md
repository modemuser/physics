# Run 1076: special relativity at long wavelengths, by algebra (19 Nov 2026)

Why: For the shortcut to general relativity (Lovelock; the bootstrap) the
long-wavelength limit must obey special relativity. Per the rule agreed that day this is algebra first (sympy,
exact series), not runs. Four things: (1) a free body's law is E^2 = m^2 + p^2; (2) free waves of the field go
at one speed in every direction; (3) the two speeds are the same; (4) the coupling of bodies and field does not
single out a frame.

Laws used, both theorems: the body, cos E = cos(mu) (ccc + sss) at a flat field (`dwell3_dispersion`, with
theta = 0); the field's waves, cos(omega) = cos kx cos ky cos kz (`Tick.plane_wave`).

Predictions, before the algebra:
- L1. Body: E^2 = mu_eff^2 + p^2 to second order in p, the same in all directions, limiting speed 1.
- L2. Its first departure is at third order, a term in px py pz, odd under p -> -p.
- L3. Field: omega^2 = k^2 to second order; first departure at fourth order, depending on direction.
- L4. The same speed, one site per tick.
- L5. What a body must write, sigma = -dH/dU for H = N sqrt(m^2 + p^2/L^2), is at a flat field T^00 + T^kk of
  the body (E + p.v), which is the source of h_00 in linearised general relativity in the harmonic gauge.
- L6. The one rule, light along n reads (t - x.n)^2/t, is k_mu k_nu T^{mu nu} of a body with k = (1, n) and
  T^{mu nu} = p^mu p^nu / E: unchanged in form by a boost.

## Results (exact series; `sr1076.py`)

Body, cos E = cos(mu)(ccc + sss):
  E = mu + (cot mu / 2) p^2 - cot(mu) px py pz + (fourth order),
  E^2 = mu^2 + (mu cot mu) p^2 - 2 (mu cot mu) px py pz + ...
  for a small mass: E^2 = mu^2 + p^2 (1 - mu^2/3) - 2 px py pz (1 - mu^2/3) + ...
Field, cos(omega) = cos kx cos ky cos kz:
  omega^2 = k^2 - (kx^2 ky^2 + ky^2 kz^2 + kz^2 kx^2)/3 + (sixth order)   (checked: the difference vanishes up to
  fifth order). Along an axis the fourth-order term is 0 (one site per tick at every wavelength, `axis_wave`);
  along a body diagonal it is -q^4/9.
Coupling: -dH/dU at a flat field for H = N sqrt(m^2 + p^2/L^2) is (m^2 + 2 p^2)/E = E + p^2/E exactly.
One rule: k.p with k = (1, n) is unchanged by a boost (identically zero difference).

Against the predictions:
- L1 held, with one thing I had not written down: the second-order term of E^2 is (mu cot mu) p^2, not p^2. For
  light (mu = 0) the speed is exactly 1. A body with mass has the limiting speed sqrt(mu cot mu) = 1 - mu^2/6:
  the mass is an angle. (This is the 2 - mu cot mu of the fall, ticking.tex.)
- L2 held: -2 (mu cot mu) px py pz, odd under p -> -p; zero whenever one component of p is zero.
- L3 held: -(1/3)(kx^2 ky^2 + ...): waves along the diagonals are slower by q^2/18 in speed.
- L4 held for light: body and field both at one site per tick.
- L5 held: T^00 + T^kk. L6 held.

What this says about special relativity at long wavelengths:
- (1), (2), (3) hold at leading order. The lattice departs from them in three places, each a definite term:
  a body's limiting speed is lower than light's by mu^2/6; a body's energy has a part that changes sign with its
  momentum, px py pz; the field's waves are slower off the axes at fourth order.
- (4): the source of the clock that exact momentum forces on a body is the source that linearised general
  relativity gives h_00, and the one rule has the form k_mu k_nu T^{mu nu}, which no boost changes. So the
  coupling does not single out a frame IF all ten counts are written as that rule says. The lattice writes the
  field and the trace of the tensor count; the flow and the rest of the tensor count are put in. So (4) rests
  on the same open item as before: what writes the flow and the tensor count.
Not done: these as theorems with bounds; whether the three departures are bounded by observation (no
comparison with measurements yet).
