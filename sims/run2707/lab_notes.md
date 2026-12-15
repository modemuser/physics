# Run 2707: one spinning charge, two g's

## Searched first (coordinator, rule 20)
CRY-1975 (run 2186): the walk's own link current gives g = 2 exactly (sum x x j = 2S/tan m against L/tan m); as a
gravity source the energy flux drags spin twice per unit J; the symmetric source (w j_N + pi)/2 gives 2r/(1+r),
r = m/tan m. EIN-083 (failed, spin counted twice), EIN-079 (dragging 2J/r^3). No Kerr-Newman record. Run 2706:
spacetime/spinning.py (Lense-Thirring from moving sources; Kerr put in). In the package: modem.walk_spin has the link
current moment and gordon_ratio; particles.anomalous_moment.dirac_g reads it. New here: the Kerr-Newman exterior,
the gravitational ratio as a package function, the electron's (M, a, Q) from CODATA.

## Targets (tests/spacetime/test_kerr_newman.py, written first, seen red: ModuleNotFoundError)
(a) Kerr-Newman mu = Q a, g = 2 M mu/(Q J) = 2 (Carter 1968). (b) the walk's g = 2 (Dirac) and the electron's g - 2
through particles.anomalous_moment (expected failure there, lined up). (c) spin/orbit drag ratio 1 (Lense-Thirring,
equivalence). (d) r_+- = M +- sqrt(M^2 - a^2 - Q^2), the clock stops only for a^2 + Q^2 <= M^2. (e) the electron:
a/M ~ 1e44, Q/M ~ 1e21, no stop; the package's electron regular, g = 2, far fields Q/r^2, Q a, -2J sin^2 theta/r.

## Predictions BEFORE computing
1. KN potential A = Q r/Sigma (dt - a sin^2 theta dphi): far A_phi -> -Q a sin^2 theta/r, so mu = Q a, g = 2 exact (sympy).
2. Walk: g_EM = 2 to 1e-5 at every m (as run 2186).
3. g_grav with the package's reading of a moving source (the rest excess moving with the number current): 2,
   exactly the g_EM; (c) stays an expected failure. With the symmetric source: 2r/(1+r) = 1 - m^2/6, not 1 at finite m.
   Nothing in the package forces the symmetrisation or the weight tan m: I expect not to find it.
4. Electron: a/M = hbar c/(2 G m_e^2) ~ 2.6e44, Q/M = e/(m_e sqrt(4 pi eps0 G)) ~ 2.0e21: no stop by 44 orders.
5. The walk's packet has link fluxes bounded by its norm: nothing singular.

## Results (spacetime/kerr_newman.py; tests/spacetime/test_kerr_newman.py: 8 ok, 1 xfail)
1. KN far potential A_phi -> -Q a sin^2(theta)/r (sympy limit): mu = Q a, g = 2. Algebra of the put-in exterior. Hit.
2. g_EM = 1.9999993, 1.99999992, 1.99999998 at m = 0.1, 0.3, 0.6 (anomalous_moment.dirac_g, one code). Hit.
3. g_grav with 'link current': 2.00005, 2.000005, 2.000001 (finite differences; exact 2 by hand: spin 2/tan m, orbit
   1/tan m, the orbit coefficient now from the package's shell, tan m x coefficient = 0.99998 to 0.9999994).
   Momentum density's spin part: 0.0 exactly. 'symmetric': 2r/(1+r) to 1e-5. Target (c) EXPECTED FAILURE. Hit
   (prediction 3), including "not found": the boosted rest field is symmetric by construction but takes the velocity
   as given; the clock/ruler are static; the walk's rest frequency is m. Nothing forces the symmetrisation or tan m.
4. Electron: a/M = 2.854e44, Q/M = 2.041e21 (CODATA 2022). Clock never stops. Hit.
5. A normed spin-up packet on an 8^3 net: max link flux < 1. Hit (a weak check: boundedness, not a regular interior
   proven).

## Slips
- First extremal test used (a, Q) = (0.6, 0.8): 0.36 + 0.64 rounds above 1 in floats; changed to (0, 1).
- First orbit coefficient used q = 1e-3: 2.5e-5 error at m = 0.1; q = 1e-4.
- First version read codata and particles.anomalous_moment inside spacetime (test_sides failed): constants now handed in by the caller, g_EM read from modem.walk_spin.gordon_ratio (the code dirac_g reads; a test checks they agree).

## Limits
- Kerr-Newman exterior put in (extends 'spinning_exterior'); Coulomb's Q/r^2 put in (Gauss), not derived here.
- 'spin_drag_source' is a new put-in switch ('link current' default: what the package's reading gives).
- g_grav is per unit J at first order, free walker, wide packet; no bound body; no well.
- "Regular" is shown only as bounded link fluxes of a normed walker; the package has no interior metric for the
  electron at all (that is the claim: it is a walker, not KN's naked ring).
- Electron's own mass angle m in walk units not used (needs a tick length): with the symmetric source the deviation
  m^2/6 would be tiny for any tick near the Planck time, but that is a reading, not tested.
