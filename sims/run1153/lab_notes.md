# Run 1153: looking for a rule in ticks and bits that gives the energy equation's world

Run 1152 left three laws for the bit share in an empty cell and no rule for
the third, lap(omega) = 48 omega^5 (omega-dot/alpha)^2.

## By hand, before any run
The third law is a condition on a state at one instant, not a rule for the next step. So ask instead what
Einstein's own swelling world with one mass looks like in ticks and bits. It is known exactly (McVittie 1933):
clock (1-u)/(1+u), ruler a(t) (1+u)^2, u = m/(2 a(t) r), no flow. That is our form, clock tau/eta and ruler
(2 eta)^2, with the COUNTS (not shares)
     tau = (1/2) sqrt(a) (1 - u),      eta = (1/2) sqrt(a) (1 + u).
Then, with h = a-dot/(2a) (so H = a-dot/a = 2h):
  - tau + eta = sqrt(a): the budget is alike in every cell and GROWS;
  - eta - tau = m/(2 sqrt(a) r): the mass's field, counted, shrinks at the same rate;
  - d eta/dt = h tau,   d tau/dt = h eta;
  - lap(tau) = lap(eta) = 0 outside the mass at every instant: the plain rule.
Read as a rule (call it the swelling rule): each step, ticks and bits hop as in paper one; every tick is marked
with chance h, in every cell; every thing present, tick or bit, brings in one new tick with chance h.
(d tau = h (tau + eta) - h tau = h eta; d eta = h tau.) Space itself marks; time is made.

## Predictions
E1. Exact algebra on the full equations, any a(t): the mixed equations vanish; (eta/tau)^2 G_00 = 3 (a-dot/a)^2,
    the same in every cell (so the density is uniform and 3 H^2 = 8 pi rho); the six space equations are those of
    a fluid at rest (alike in all directions: no five-number part).
E2. Lean, from RicciSharesTime: for any shares with omega-dot = h alpha, h alike in space, and lap(omega) = 0:
    no mixed part, and G_00 = (alpha/omega)^2 12 h^2.
E3. Lattice, the swelling rule with paper one's matter (one cell, marking chance k = 0.5) on 40^3 closed on
    itself, h = 0.01 and h = 0.0025: the budget stays alike in every cell (1e-12) and grows by 1 + h a step; the
    shares settle to a steady state; and the field U = 2(eta - tau)/(eta + tau) round the matter is CUT OFF:
    U ~ exp(-r/l)/r with l = 1/(2 sqrt(h)) (5 and 10 cells), slope of ln(r U) within 5% of -1/l.
    That is not Einstein's world, where the field in the comoving labelling is m/(a r), a full 1/r that fades in
    time. Reason expected: paper one's matter makes heat in proportion to the ticks that arrive, which grow with
    the budget; in Einstein's swelling world the mass's count of heat must FALL as one over the budget.

## Results so far
E2. Held (SwellingWorld.lean): counts_budget, counts_field, exchange, swelling_rule, swelling_no_flow,
    swelling_energy.
E3. Held for h = 0.01, FAILED its bound for h = 0.0025 (lattice1153.py):
    budget alike in every cell to 2e-15 and growing by exactly 1 + h a step, both cases; shares settle (1e-15).
    h = 0.01:   r U falls from 0.183 (4 to 7 cells) to 0.046 (11 to 14 cells); slope of ln(r U) -0.1968 against
                -2 sqrt(h) = -0.2000 (ratio 0.984).
    h = 0.0025: r U from 0.323 to 0.187; slope -0.0751 against -0.1000 (ratio 0.751; I said within 5%). The
                cut-off length there is 10 cells and the box is 40, closed on itself: too small to fit a slope.
    So with paper one's matter the swelling rule does cut the field off, over 1/(2 sqrt(h)) cells where the box
    allows the fit. That is not Einstein's world.

E1. Held (mcvittie1153.py; to 30 digits at two points, for a = 1 + t/5 + t^2/7 and a = (1 + t)^(2/3), m = 0.3):
    budget, d eta/dt = h tau, d tau/dt = h eta, lap eta = 0: all to 1e-165 or exactly;
    mixed equations 1e-166; (eta/tau)^2 G_00 = 3 H^2 to 1e-31; off-diagonal space parts 1e-168; the three
    diagonal space parts equal, and equal to the textbook pressure -(3H^2 + 2H'(1+u)/(1-u))/8 pi.
    My first attempt, full symbolic simplification with a free a(t), ran 21 minutes without finishing and was
    stopped; this replaces it. It is a check at points, not a symbolic identity; the mixed and energy parts are
    in Lean for any such counts (SwellingWorld.lean).

## What it means
A rule for the third law was the wrong thing to look for: the third law is a condition on one instant.
What Einstein's swelling world with one mass looks like in ticks and bits is exact and simple:
   ticks and bits each obey the plain rule in space; the budget is alike in every cell and grows;
   bits are made at h times the ticks present, ticks at h times the bits present; H = 2h.
As a rule: every tick is marked with chance h, in every cell; every thing present brings in one new tick with
chance h. Then no cell is empty, and the energy equation is met by a density alike everywhere, 3 H^2 = 8 pi rho,
with the bits still obeying the plain rule round the mass.
What this is NOT: (1) a rule taken from ticks and bits; it is Einstein's solution read in our counts, and it
needs two things the papers do not have: space that marks, and ticks that are made. Both are new and for us to weigh. (2) complete: nothing here sets h; in Einstein's world the fluid's own law does, and the fluid here has
a pressure that is not alike in space (it is what the six space equations leave). (3) right with paper one's
matter: on the lattice the swelling rule with a matter cell of fixed marking chance cuts the field off over
1/(2 sqrt(h)) cells (slope -0.197 against -0.200 at h = 0.01), because that matter makes heat in proportion to
the ticks that arrive, which grow with the budget; in Einstein's world the mass's count of heat falls as one over
the budget.
