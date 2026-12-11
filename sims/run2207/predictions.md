# Run 2207: predictions (written before computing, 9 Dec)

Searched first (see lab_notes.md): `registry.py find Bertrand` 0; `find radial angular frequency ratio` (CRY-752, the
near-circular Omega_r^2/Omega_phi^2 = 1 - 6M/R of gravity; nothing on the atom); `find Woods-Saxon` (CRY-1993, 1994,
2011); `find power law well exponent` (nothing on gradings); `seen.py Bertrand`, `Kholodenko` (only the hostile read of
9 Dec night naming Kholodenko-Kauffman, Demkov-Ostrovsky, Kitagawara-Barut), `Thomas-Fermi` (CRY-2000, 2001),
`Kustaanheimo` (CRY-1986, 1987, 1990). No record has a dial w, Bertrand's ratio, or the price of a trace.

Notation: the dial is the classical frequency ratio of the torus

$$W = \frac{\omega_r}{\omega_\varphi} = \frac{2\pi}{\Delta\varphi},$$

Delta phi the angle swept in one radial period. By EBK, near a torus E (or, at zero energy, sqrt of the coupling)
depends on W (n_r + 1/2) + (l + 1/2): the grading W n_r + l. Hydrogen 1, oscillator 2, lens 1/2.

## P1 (exact; by hand, check by computer) R^4 = R^3 + R
- Sym^N(R^4) = sum_{m=0}^{N} Sym^m(R^3) (x) t^{N-m}, dims C(N+3,3) = sum_m C(m+2,2). Confidence 99 %.
- The time part of a holon: the holon is chi1 chi2^dagger, a 2x2 complex matrix (1/2,1/2); under the diagonal SU(2) its
  trace (the contraction of its two chronons, <chi2, chi1>) is the scalar = the real part = time (CRY-1995's plain
  split), the traceless part the three Pauli components = space. So a "time quantum" is one holon whose two chronons
  are contracted with each other. Shell m of N holons: m space quanta, N - m self-contracted holons. 95 %.
- In R^4 = t + x the three gradings read as costs of index types: hydrogen's harmonic (k/2,k/2) has n_r = number of
  time indices (Gegenbauer degree in t), so n_r + l counts time and space indices at 1 each; the oscillator's n_r is
  the number of SPACE traces |x|^2 (2 indices each), time outside the shell; Madelung's n_r is the degree in the S^4's
  fifth coordinate with l costing 2 chronon indices (x quadratic in q). 85 % that this bookkeeping holds as stated.

## P2 The dial
- (by hand) W = sqrt(p + 2) near circular orbits with p the FORCE exponent p = 1 + d ln|V'|/d ln r. The brief's
  r d ln|V|/d ln r is identically -2 on every zero-energy circular orbit, so it cannot be the dial. 95 %.
- (by hand) At zero energy, in t = ln r with Q(t) = r^2 U(r), W(L) = pi / int L dt / sqrt(g Q - L^2); the threshold
  grading of the coupling is governed by the same W as the zero-energy orbits; at the circular orbit (max of Q)
  W^2 = -Q''/(2Q). 90 %.
- Poschl-Teller in t (the fish-eye family, Q ~ sech^2(mu t)): W = mu for EVERY orbit (exact). Lens (Tietz, mu = 1/2):
  W = 1/2 exactly, also from the quantum thresholds (s = n_r + 2l + 1). 95 %.
- Radial limit L -> 0 for exponential tails Q ~ e^{k1 t} inside, e^{-k2 t} outside: W -> k1 k2/(k1 + k2). Lens 1/2;
  Thomas-Fermi (Coulomb core k1 = 1, tail 144/x^3 so Q ~ x^-2, k2 = 2): W -> 2/3. 85 %.
- Thomas-Fermi circular W at the max of x chi(x): 0.53 to 0.60. 55 %.
- Thomas-Fermi quantum W from finite differences of sqrt(g_c): between 0.5 and 0.62, larger for low l, nearer 0.5 for
  high l. 60 %.
- (by hand) Madelung's order (n + l, then n) through groups with l <= l_max is the linear grading W n_r + l exactly
  for 1/2 < W < l_max/(2 l_max - 1): (1/2, 3/5) for the real table (l <= 3), shrinking to 1/2 + 0 as l_max grows. 90 %.
- Woods-Saxon (Pb-208-like, no spin-orbit): quantum W_eff between 2 and 3; the window of linear W reproducing its order
  roughly (2, 2.5). 60 %. Run 2200's walk levels (rv = 0, R = 24, a = 2.4): 1d below 2s, W_eff > 2. 80 %.
- (by hand) Woods-Saxon circular orbits: W^2 = 3 - (r/a) tanh((r - R)/2a): sqrt 3 at r -> 0 and at r = R, larger
  between. 90 %.
- Where they sit: atom (TF) just above 1/2, nucleus just above 2. 75 %.

## P3 The square (the key test)
- (by hand, check by computer) Zero energy, r = rho^gamma, t = gamma tau: the radial equation goes to the same form
  with Q -> gamma^2 Q(gamma tau), L -> gamma L. For the KS square gamma = 2 the 3D Langer value l + 1/2 becomes
  2l + 1 = L4 + 1, the 4D Langer value with L4 = 2l: exact for EVERY potential; W in its own angular unit doubles.
  90 %.
- In the plane: the pull-back of a zero-energy problem by z -> z^gamma multiplies W by gamma (Maxwell's fish-eye pulled
  back by z^mu is the mu-lens; exact). 90 %.
- At E != 0 the square swaps energy and coupling (KS): Coulomb (1) -> 4D oscillator (2). Known.
- So each square doubles W: lens 1/2 -> 4D Maxwell 1; Coulomb 1 -> 4D oscillator 2. The LADDER OF VALUES 1/2, 1, 2 holds.
  The CHAIN OF MAPS does not compose: the image of the first square (4D Maxwell at E = 0, S^4) is not the source of
  the second (3D Coulomb at E < 0, Fock's S^3); the middle rung W = 1 is held by two problems joined by Fock's
  identification (3D Maxwell = Fock's S^3 in position space, CRY-1999) and a change of dimension. 70 %.

## P4 The modem's two wells
- Atom: Q = (lambda/4) 4 alpha omega(phi) with phi = mu ln(r/R): W = mu for all orbits; phi = ln|q| = (1/2) ln r
  gives 1/2. Exact. 95 %.
- Nucleus: V = -V0 alpha((r - R)/2a) on the linear radius, E < 0: W not constant, > 2 near the Fermi level. 80 %.
- In Mercator's coordinate every radial problem is Q_E(t) = 2m r^2 (E - V) with L^2 as the 'energy', and W is the
  inverse width of that well in units of L. The atom's well is wide in ln r (W small), the nucleus's narrow (flat
  bottom, sharp edge: W large). The step from nucleus to atom is NOT the Mercator map r -> ln r applied to the share:
  Mercator is how both are read; the nucleus's share is alpha on linear r at E < 0, the atom's is alpha omega
  (= -(1/2) d alpha/d phi) times r^-2 on ln r at E = 0. 75 %.
