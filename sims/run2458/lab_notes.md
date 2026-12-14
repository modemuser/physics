# Run 2458: hydrogen's levels at the lens, the hunt for 13.6 eV (cell: atom x lens)

Excluded so far: one root (runs 2454), the projection of the four holons (run 2457: the pair p, e weighs exactly
its two rest masses). Searched: modem/lens.py (carrier d dimmed by sech(y)^(2d)), modem/projection.py (interval(u) =
N psi^2 = 1 - u^2 = cos^2 theta; fine_structure(u) = (1 - u^2)/120, 1/128 at the hinge u = -1/4),
quantum/spin.py::dirac_level (exact Dirac Coulomb levels), atoms.measured (NIST H I ionization 13.598434599702 eV),
CRY-NEW-266 (p = E tanh y = m sinh y at the lens).

By hand, before running: Dirac's E_{n kappa}/m = (1 + x^2)^(-1/2), x = alpha/(n - delta), delta = |kappa| - gamma,
gamma = sqrt(kappa^2 - alpha^2), is cos theta = sech y with
    u_{n kappa} = sin theta = tanh y = alpha / sqrt(n_r^2 + 2 n_r gamma + kappa^2),   n_r = n - |kappa|,
so every level is the electron's mass through the projection at a speed u; circular levels (n_r = 0) u = alpha/n,
Bohr's speed. Ground: B = m(1 - sech y), tanh y = alpha.
Predictions (tests/atoms/test_binding.py, before running):
1. dirac_level(n, j) + m = m sqrt(interval(u_{n kappa})) for n = 1..6, all j, to 1e-14; circular u = alpha/n.
2. With the reduced mass mu (PDG m_e, m_p) and alpha (config, put in): B_1s = mu (1 - sqrt(1 - alpha^2)) lies above
   NIST's 13.598434599702 eV by about the 1s Lamb shift, 3.4e-5 eV (Dirac has no Lamb shift), less than 4e-5.
Put in: alpha (measured), the Coulomb potential behind Dirac's levels. Not yet: what sets the electron's depth.

Results (tests/atoms/test_binding.py; modem.lens.level_speed and seen_binding; all pass):
1. Right: dirac_level(n, j) + m = m sqrt(interval(u_{n kappa})) for n = 1..6 and every j, to 1e-14; on the
   circular levels u = alpha/n.
2. Right: B_1s = mu (1 - sech y), tanh y = alpha, = 13.598468 eV against NIST 13.598434600 eV: Dirac lies above by
   3.37e-5 eV = 8.15 GHz; the 1s Lamb shift is 8.17 GHz.
3. The slow limit is Bohr's (1/2) mu alpha^2, the electron's kinetic energy at Bohr's speed, next term mu alpha^4/8.
So the 13.6 eV is at the lens: the electron's mass read at depth tanh y = alpha. Put in: alpha (measured), and the
Coulomb potential behind Dirac's levels. Left for the hunt: what sets the electron's speed u = alpha relative to the
proton. Alpha itself is read through the modem, alpha = (1 - u^2)/120 (projection.fine_structure, 1/128 at the hinge
u = -1/4); with 1/128 the same lens gives 15.586 eV (computed with the package's functions, not asserted).
