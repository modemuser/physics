# run2206: predictions, written before any binding or half-life was computed

Searched first (registry find, seen.py; twice): no Strutinsky record anywhere on either map. Nearest: CRY-1869 (the binding
formula, a fit, mean miss 1.687 MeV), CRY-1912 (the chart and half-lives, rho = 0.859), CRY-1993 / CRY-2012..2014 (the walk's
control B in the share well: Mayer and Jensen's closures at g_v/g_s = 0.8), CRY-1868 / CRY-1981 (closure counts). The formula
of src/python/physics/nucleus.py ALREADY carries closure terms (open layers with closures 2, 6, 8, 14, 20, 28, 50, 82, 126, 184; the
inner term up to 28): a Strutinsky term partly double counts them. This is the main reason for caution below.

Done before predicting (a check of the tool, not a test): the free spinors of control B at m = pi/4 have
<X> = 1 - k^2 + ... (the Dirac form M/E would give 1 - k^2/2), kinetic w - m = k^2/2 + ..., anisotropy below 1 per cent
for k < 0.8; the lower component's phase is constant (cos m = sin m), so a partial-wave no-pair solver with
a(k)^2 = (1 + <X>)/2, b(k)^2 = (1 - <X>)/2 reproduces control B if the box effects are small.

## The set-up (all put in; a GUIDE)

Well as run 2200 / CRY-2014: share (Woods-Saxon) f = alpha((r - R)/2a), R = r0 A^(1/3), r0 = 24/100^(1/3) net units,
a = 2.4, central depth D = 0.10 (walker kinetic mass 1), g_v/g_s = 0.8, cut q < 0.8. Added put-ins: the isospin term of the
textbook well, depth D (1 -+ 0.647 (N - Z)/A) for neutrons / protons (33/51 MeV); Coulomb of a uniform sphere of radius R,
Z alpha_fs / r (hbar = c = 1 in the walk's units: no extra number). Strutinsky: Gaussian width gamma = 1.1 hw(A), curvature
order 6 (Laguerre L_3^(1/2)), continuum taken off by subtracting the free pseudo-spectrum on the same momentum grid
(Kruppa's way). Spherical only: no deformation.

## Predictions

P0 (solver check). Levels within 3e-4 (walk units) of run 2200's control B at R = 24, r_v = 0.8 for the 1s to 1g9/2.

P1 (unit). If the walk's mass is tied to the nucleon's (unit 939 MeV, the tie with no fitted number), hw(100) ~ 0.018 x 939 =
17 MeV, about twice the textbook's 41 A^(-1/3) = 8.8 MeV: the well is twice too deep, so the tied shell correction is about
twice too strong. The fitted c will come out between 300 and 600 MeV per walk unit (not 939).

P2 (binding, with ONE fitted c, PAIR and UNIT kept). Mean miss 1.687 -> 1.45 to 1.60 MeV; rms 2.213 -> 1.9 to 2.1. Modest,
because the formula's layer term already carries the closures.
  N or Z = 50: +2.70 -> about +1.5.  N or Z = 82: +1.92 -> about +1.0.  A > 208: -1.90 -> about -1.0 (the spherical shell
  correction of the actinides is positive, so it takes binding off there).
  Worse: the deformed rare earths (150 <= A <= 208, where the formula is best, 0.94): spherical shell corrections are too
  positive mid-shell; expect 0.94 -> 1.2 or worse.

P3 (control, not asked: the textbook five terms plus c dE_shell, six fitted). 2.506 -> 1.7 to 2.0 MeV mean miss. If the
shell term does not help the textbook formula, the shell correction itself is broken.

P4 (half-lives, same rules and same refit of the three clock numbers). Rank correlation 0.859 -> 0.85 to 0.87 (little
change); beta direction 1838 of 1863 -> within +-10; measured-stable called stable 158 of 241 -> within +-10.

P5 (plateau). For Pb-208 and Sn-132 dE_shell changes by less than 1.5 MeV (tied unit) between gamma = 1.0 and 1.3 hw; light
nuclei (A < 40) do not plateau.

Not to be chased: one round. If the term does not help, say so.
