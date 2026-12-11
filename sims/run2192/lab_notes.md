# Run 2192: hydrogen's fine structure on the modem's slide rule

Searched first: registry find "hydrogen fine structure" (closest CRY-1569, Bohr shells on the net; nothing on
Dirac-Coulomb in angle variables), seen.py "Sommerfeld hydrogen" (nothing).

Tested: whether Dirac's exact Coulomb levels are one angle addition plus one projection in the modem's variables.
Result:
- P1 held: E/m = cos(theta), theta the angle of n_r + kappa e^{i psi}, sin psi = Za/kappa. Numerically equal to
  1e-36 at 40 digits on every level (sympy did not simplify the expression, but by hand it is immediate:
  n_r + kappa cos psi = n - delta_j, and kappa sin psi = Za).
- P2 held: ground state cos psi = sqrt(1 - (Za)^2).
- P3 held: 2p3/2 - 2p1/2 = 4.528e-5 eV = 10.95 GHz; 2s1/2 = 2p1/2 exactly (Dirac, no Lamb shift).
- P4 held: H-alpha's five fine-structure lines agree with the textbook formula (identical numbers).
Slips/limits: no reduced mass, so 13.6059 eV against the measured 13.5984, and H-alpha 656.10 nm against
about 656.47 nm in vacuum (the factor 1 + m_e/m_p); Lamb shift, hyperfine structure absent. Constants from memory.

Honest reading: the identity is a rewrite, almost trivial once written. What it shows is the SHAPE: Dirac's
levels are a vector sum of the radial count n_r and the spin-orbit count kappa turned by psi = arcsin(Za/kappa),
read back by the projection cos. The fine structure is the turn psi: j enters only through kappa. That is the
slide rule in its honest form: elementary on the counting side ONCE the Coulomb binding and alpha are given.
Not shown: that the walk bound by a Coulomb phase produces this angle (that needs the walk's levels, like run
2187, with K(r) = Za/r); nor alpha, which is put in. Not a registry record yet (discussion).
