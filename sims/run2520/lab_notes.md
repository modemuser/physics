# Run 2520: the cheat sheet's third page, the constants

Tested: that each constant of the sheet (c, hbar, k_B, G, alpha, sin^2 theta_W, alpha_s, m_p/m_e, the lepton mass ratios)
can be pointed at tests the suite already has, layer by layer, with the concept rows it ties.

Searched first: `registry.py find` (fine structure, Koide, weak mixing, proton electron mass ratio, Boltzmann constant,
hbar, speed of light, Newton constant), `seen.py` (proton electron mirror), grep of tests for alpha, Koide, weak mixing,
strong, mass_ratio, screening. CRY-NEW-340 (hydrogen's alpha read at E_m), CRY-NEW-178 (proton and electron mirror roots,
ratio 1), CRY-NEW-182 (alpha_s = 3/30), CRY-NEW-158 (1/128 at the hinge) are the earlier records.

Filled (27 of 90 cells), each from an existing test or function:
- c: holon (seesaw sides, one unit), projection (E^2 - p^2 = m^2), screen (half a cube side a step), relativistic (tanh), Newtonian (c to infinity).
- hbar: quantum (Schrodinger on the walk, E = omega, p = k).
- k_B: holon (1/T = ln(E_o/E_e)), statistical (dE = eps dH), Newtonian (dE = T dS).
- G: projection, screen, relativistic (Schwarzschild), Newtonian.
- alpha: holon (body 120), projection (1/128 at u = -1/4), lens (screened, E_m owed), quantum (pair screening).
- sin^2 theta_W: holon (3/8 on a family), projection (15/64 at the hinge).
- alpha_s: projection (3/30), lens (running on the Mercator).
- m_p/m_e: holon (both days 15, ratio 1), lens (the scale audit's 2.5 per cent miss).
- lepton ratios: waves (Q = 2/3 for every delta), projection (koide_sqrt_masses), lens (places at delta = 2/9), quantum (tau from Koide, within one sigma).

Stayed grey: all other cells. No test for: hbar below the quantum view; G in the holon, the holons and the waves; k_B in
the waves, projection, screen, lens and relativistic views; alpha_s in the holon, screen and views; sin^2 theta_W at the
screen and in the views; m_p/m_e on the waves, projection, screen and views (6 pi^5 was withdrawn, CRY-NEW-178).
No new physics test was written; the only new tests are the sheet's own (ties are ROWS keys, groups hold each constant once).

Cleanup: tests/modem/test_modem.py takes the lepton, top and Z masses from physics.particles.measured (S003, S004, S035,
Q007, S044; MeV to GeV). Every assertion holds with the PDG 2026 values unchanged. Still typed there as passed-in
inputs: alpha(0), the hadron part 0.0276, the quoted 127.951 and the proton mass 1836.15267343.

Slips: none.
