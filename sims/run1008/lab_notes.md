# Run 1008: two free bodies, three rules for the source (2026-11-17)

Question (17 Nov): do not choose a conversion rule; see whether research forces one. Can the model already
use movement?

Idea. Paper I gives a body in a field U the energy H = N(U) E(p/L(U)), N = (1 - U/2)/(1 + U/2), L = (1 + U/2)^2.
So a body in the field of another feels the force c grad U with c = -dH/dU. Paper I's matter also writes bits and
is a source of strength sigma. If body a feels c_a sigma_b K_ab and body b feels c_b sigma_a K_ba = -c_b sigma_a
K_ab, the two forces cancel only if c_a sigma_b = c_b sigma_a (`Source.total_force_zero_iff`): momentum is
conserved only if sigma is proportional to c. For paper I's H that is
sigma = (E(q) + (1 - U/2) q E'(q))/(1 + U/2)^2, q = p/(1 + U/2)^2 (`Source.hasDerivAt_H`).

This run: two point bodies, m_1 = 1, m_2 = 0.25, moving by Hamilton's equations for H in each other's field,
U_a = sigma_b/r (the far field of the lattice Green's function, acting at once: no retardation, no label, no
self-field). Eccentric orbit, a = 60, e = 0.5, 20 orbits. Three rules for sigma:
- absorber (paper I): sigma = m (1 - U/2), no dependence on speed;
- clocked (runs 998-1001): sigma = m N(U), no dependence on speed;
- forced: sigma = -dH/dU.

Predictions, written before the run.
P1. Forced: total momentum stays at zero to the accuracy of the integrator (below 1e-8 of a body's momentum),
    and W = H_1 + H_2 + sigma_1 sigma_2/r is constant to 1e-8.
P2. Absorber and clocked: the two forces do not cancel. To first post-Newtonian order the net force along the line
    between the bodies is m_1 m_2 [(3/2)(v_1^2 - v_2^2) - (U_1 - U_2)/2]/r^2 for the absorber and
    m_1 m_2 (3/2)(v_1^2 - v_2^2)/r^2 for the clocked rule. At periastron (r = 30) the brackets are -0.044 and
    -0.056. The measured net force there agrees with these to 10%.
P3. Their total momentum swings by about 3% of a body's momentum within an orbit and does not return: a drift of
    order 1e-3 per orbit (2% of a body's momentum), roughly along the major axis, the clocked rule about 1.3 times
    the absorber. After 20 orbits the pair as a whole moves.

Results (`source1008.py`, `res_source.json`, `res_formula.json`).
- P1 held, by a wide margin. Forced: total momentum stays below 8e-15 of a body's momentum over 20 orbits (the
  rounding of the machine), W constant to 1.5e-13.
- P2 held in the limit, missed at r = 27, and I had the sign convention of the formula reversed (the net force along
  x_1 - x_2 is c_2 sigma_1 - c_1 sigma_2, the negative of what I wrote). Measured over formula: absorber 1.238 at
  r = 27, 1.020 at 270, 1.002 at 2700, 1.0002 at 27000; clocked 1.136, 1.013, 1.0013, 1.0001. The difference falls
  as 1/r: it is the next order. At periastron of the run (r = 27.2, v = 0.052 and 0.195) the net force is 1.59e-5
  (absorber) and 1.99e-5 (clocked).
- P3 held in kind, wrong in size. Momentum is not conserved: after the first orbit the pair has gained
  (-2.5e-3, -4.7e-4) (absorber) and (-3.0e-3, -5.2e-4) (clocked), about twice my estimate and 15 to 18% of a body's
  momentum at apastron (0.0167; my 2% was taken against the periastron value and too small anyway). Over 20 orbits
  the total momentum reaches 1.1 and 1.3 times a body's momentum and does not grow steadily, since the periastron
  turns. Clocked over absorber: 1.19 for the gain per orbit (predicted about 1.3). W changes by 1.1e-4 and 1.7e-4.

So with the rules that do not rise with speed a pair of unequal bodies pushes itself along. Only the forced rule
gives a conservative system, and then it is exactly conservative: the pair has the Hamiltonian
W = sum_a H_a(U_a, p_a) + (1/2) sum_{a != b} sigma_a sigma_b G_ab, stationary in the sigma's exactly at
sigma_a = -dH_a/dU, and its equations of motion are those of each body in the field of the other.

Not covered: retardation, the label, self-fields, extended bodies, strong fields, and a rule in ticks and bits that
writes the forced amount. At a horizon (alpha = 0) the forced source of a body at rest is m/4, where no tick
arrives to be written.
