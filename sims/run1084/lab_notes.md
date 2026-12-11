# Run 1084: paper I's binding energy against the forced source (box W46; 2026-11-20)



The disagreement. Paper I (cells at rest): each source is reduced by HALF the potential of the others
(`Half.source_half`), so a pair weighs M1 + M2 - W with W = M1 M2/d (`binding_energy'`): Newton's binding
energy. The dynamic half: exact momentum forces a body to write sigma = -dH/dU, which for a body at rest is
its mass over the ruler, reduced by ALL the potential of the others (`forcedSource_rest_slope`): a pair at
rest would weigh M1 + M2 - 2W.

By hand, before the run. The forced amount of a moving body is its energy plus its momentum times its speed
(`forced_T00_Tkk`), to first order sigma = m + K + p.v - m U'. Add it up for a pair, to first order in W:
   sum of sigma = M + K + sum p.v - 2W.
- Bodies in orbit. The virial theorem for a 1/r attraction: the time mean of sum p.v is the time mean of W.
  So the mean of the sum is M + <K> - <W>: the pair's total energy, binding energy with coefficient one.
  For a circular orbit K = W/2 and the sum is M - W/2 at every instant.
- Bodies held at rest. Something holds them, and it carries stress: a strut of length d under the force
  W/d has the integral of its stress along itself equal to W. If the holder writes by the same rule (energy
  plus the trace of the stress), the sum is M - 2W + W = M - W: paper I's number.
So the two papers do not disagree if paper I's "half" is read as the full reduction plus what the holder of
the cells writes. A free pair needs no half: moving bodies write p.v, and the virial theorem does the rest.
Not free of a problem: for a free pair that is not on a circle the sum is not constant in time, it swings
by 2K - W about its mean. That is a source of the field that changes with no direction: the field alone
would radiate from it (box W42 has this as the field's 1/6 with the wrong sign cured by the tensor count).

Check by a run (`virial1084.py`): two point bodies under Newton's attraction (the first-order law of the
dynamic half), eccentricities 0, 0.3, 0.7; time means over whole orbits of M + K + sum p.v - 2W against the
total energy M + K - W.
Prediction V1: equal to 1e-6 of W for each eccentricity (the limit is the integration).
Prediction V2: the swing about the mean is zero on the circle and of the order of W e for eccentricity e.
