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

## Part 2: every hydrogen-like level against NIST (predictions before running)

H I, D I, He II, Li III (registry/data/nist_levels_*.csv), each level n, j against the lens:
E(nj) - E(1s) = mu (sech y_nj - sech y_1s), tanh y = level_speed(n, j, Z alpha), mu = m_e M/(m_e + M), M the
nucleus: m_p (PDG) for H, Z m_p + N m_n - B (PDG, IAEA binding, new accessor nuclei.measured.binding) for D, He-4,
Li-7. Prediction: NIST - lens = L(1s) - L(nl) > 0 for every level (the lens has no Lamb shift), at most the ground's
Lamb shift (H: 8.17 GHz = 0.27 cm^-1), growing about as Z^4 (He II about 13 times H's).

Results, part 2 (test_every_hydrogen_like_level_is_the_lens_plus_the_lamb_shift; nuclei.measured.binding added):
- Slip: my sign was wrong. Measured from the ground, NIST lies BELOW the lens by L(nl) - L(1s) (the Lamb shift lifts
  1s the most). And my first filter compared J with '1s', so the ground stayed in; fixed.
- All 382 non-ground levels of H I (65), D I (65), He II (126), Li III (126) lie below the lens; the s levels follow
  L(1s)(1/n^3 - 1) to half a per cent for n = 2..6; the largest gap is 0.2724 cm^-1 for H (the 1s Lamb shift found
  from the ionization energy, to a per cent), 0.2732 D, 3.597 He II (13.2 x H), 15.98 Li III (58.7 x H): Z^4
  softened by the logarithm, as Lamb's shift grows.
