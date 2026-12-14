# Run 2530: gravity as the charge halved once per tick of the body, put in (cells: G x one holon; gravity and charge x holons; charge x projection)

Searched first: CRY-NEW-343..345 (runs 2468-2469), modem.projection.fine_structure and body (4 x 30 = 120, machine.tick.BODY).
Put in (counted once, on its cells and record): the machine's gravitational coupling is the charge's halved once per
tick of the body, alpha_G(u) = alpha(u) 2^-body = (1 - u^2)/120 x 2^-120; at the hinge 2^-127.
Predictions (CODATA 2022): alpha_G(world)/alpha_G(hinge) = 1.0049; the Planck mass over the proton's
sqrt(1/alpha_G): 2^63.5 = 1.3044e19 in the machine, CODATA 1.3012e19 (0.9976); two protons, gravity over charge:
machine 2^-120 = 7.52e-37, world 8.09e-37 (1.076: the charge's 6.6 per cent and gravity's 0.49 per cent together).

Results (tests/modem/test_modem.py::test_gravity_is_the_charge_halved_once_per_tick_of_the_body, red first:
gravitational_coupling missing; then passes): as predicted. alpha_G(hinge) = 2^-127; CODATA 1.0049 x; Planck mass
over proton 2^63.5 = 1.3044e19, measured 1.3012e19; gravity over charge between two protons 2^-120, measured 1.076 x.
Part 2, an area row (the surface where gravity writes information):
tests/spacetime/test_gravity.py::test_the_horizon_is_where_the_inversion_meets_itself (no new code, never red):
rho -> M^2/(4 rho) keeps the areal radius and turns N to -N on every M, rho tried; it meets itself at rho = M/2,
the least areal radius 2M; S/pi = (2M)^2; with alpha_G = 2^-127 a hole of N protons holds 4 pi N^2 2^-127 nats.
Cells: gravity x holons, charge x holons, charge x projection (the fine-structure test existed; nothing pointed at
it), the new row area (holons, projection, relativistic, statistical). The concepts page set one size smaller.
