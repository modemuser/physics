# Run 2220: the full Bell chain, predictions (written before any computation)

Searched first (registry find / seen; the brief's list plus my own read): CRY-097, CRY-100, CRY-740
(Lean: Rebit on R^n, E = cos 2(a - b), CHSH 2 sqrt2, `tsirelson_vec` with no commutation needed;
`tsirelson_corr` for any real psi on n x n), CRY-098 (no signalling, real), CRY-170 (open audit),
CRY-642/CRY-650 (light pair), CRY-854/857/860 (one i), CRY-2006/2007 (difference channel = singlet;
half turn m), CRY-2026..2036 (Born chain), CRY-1281/1312/1314/1317/1318 (Lean: modem's Hinge,
Mercator, Bloch table), CRY-1990/1995/1996 (two squares), QUA-089/090/092/093/094/095/096/122.
QUA-094 left open "whether a setting turns by its angle or twice its angle" and QUA-092 "how one bit
becomes two marks": both are in scope here.

Notation. A chronon chi = (z1, z2) in C^2, |chi| = 1. Hopf square (the note):
h(chi) = (2 Re z2 conj z1, 2 Im z2 conj z1, |z2|^2 - |z1|^2) in S^2, with u = h_3 = omega - alpha =
sin theta, cos theta = 2 sqrt(alpha omega), tanh phi = u (Mercator). chi chi^+ = (1 + h.sigma)/2 in
the matching Pauli convention (the modem's table, CRY-1317). The singlet S = (|01> - |10>)/sqrt2.

## P1 (target 1): E(a, b) = -a.b from the projection
- P1a (by hand, to be computed exactly): P3's difference channel on chi1 (x) chi2 is det[chi1 chi2] S.
- P1b: |<chi_a, chi>|^2 = (1 + a.h(chi))/2 exactly (the half angle cos^2(Theta/2) is the Hopf square).
- P1c: h(U chi) = R(U) h(chi) with R(U) in SO(3), U -> R(U) two-to-one, R(exp(-i g n.sigma/2)) the
  turn by g: a turn of the sphere by g is a turn of the chronon by g/2.
- P1d: with a reading along a = the chronon state chi_a with h(chi_a) = a (and chi_a^perp, image -a),
  P(x, y | a, b) = (1 - x y a.b)/4 for all a, b, so E(a, b) = -a.b = -cos Theta_ab. It comes from
  P1a + P1b + CRY-2006's |det|^2 = 1 - |<,>|^2; only the identification "E12 direction = Hopf image of
  the reading chronon" is put in.
- P1e (Mercator): after A's mark +, B's chronon has image -a; relative to b its shares are
  omega_b = (1 - a.b)/2, u = -a.b = E(a, b) = tanh phi_ab. At the CHSH optimum a.b = +-1/sqrt2:
  theta = -+pi/4 (an eighth turn), phi = -+ln(1 + sqrt2) (the silver unit), N = e^{-2phi} = 3 -+ 2 sqrt2.
- P1f (relation to CRY-100): CRY-100's Rebit with n = 2, J = m (the chronon's half turn of
  CRY-2007), Z = sigma_z is exactly the chronon on the x-z great circle; its psi = (e0e0 + e1e1)/sqrt2
  is Phi+ = (1 (x) m^{-1}) S up to sign; obs(a) is the reading along (sin 2a, 0, cos 2a): the doubled
  angle is the Hopf square's doubling, a = chronon (S^3) angle, Theta = 2a sphere angle. One chain read
  two ways. For a physical turn of E12 by g about the beam: helicity h states take e^{-i h g}, so the
  sphere angle is 2 h g: h = 1/2 (spin, Stern-Gerlach) gives -cos g, h = 1 (light) gives cos 2g:
  CRY-100's cos 2(a - b) is the light reading. Prediction: both exact.
- P1g: QUA-094's one bit at the meeting (P3's own sum/difference event on the turned pair) has
  P(difference) = |tr(U_a U_b^+)/2|^2 = cos^2(g/2), g the angle of the relative turn; it equals the
  law of the parity of the two product marks only when the turns are about an axis perpendicular to
  the reading axis. Two marks = the parity bit + one fair bit.
- P1h (one i): over R^4 (x) R^4 (two quaternion chronons, no shared i) with readings
  A_n = L_n R_i (left unit n, right i), the P3 antisymmetric state does NOT give -a.b on all three
  directions with |E| = 1 at a = b; guess: correlations are halved or the y axis misbehaves.
  Low confidence (50%).

## P2 (target 2): no signalling
- Marginal P(x | a, b) = 1/2 for all a, b, both sides, exact (rho_A = 1/2 for every far turn,
  CRY-2029 A). Also with A read locally by a meeting with a detector chronon and B turned and read
  (kept, unread), A's detector's reduced state does not change with b. Certain.

## P3 (target 3): CHSH
- S = -[a.(b + b') + a'.(b - b')] <= |b + b'| + |b - b'| <= 2 sqrt2, equality iff b perp b',
  a, a' along b +- b'. By hand; numeric max 2.8284271.
- CRY-097/CRY-740's Lean `tsirelson_vec` (no commutation, any real vector, any real symmetric
  involutions) covers this chain after realification C^4 -> R^8 (Hermitian -> symmetric, involution
  kept, <psi|H|psi> = psi_R^T H_R psi_R): citable as is; `tsirelson_corr` covers R^4 (x) R^4 directly.
  The attainment on the singlet with sphere directions is not in Lean (CRY-097's chsh_two_sqrt_two is
  the Rebit form, which P1f identifies with the great-circle slice).

## P4 (target 4): the machine's angles
- E12's directions from the four null vectors: axes x, y, z (6), A3 roots n_i - n_j = face
  diagonals (12), space parts of n_i, -n_i = body diagonals (8): 26 directions.
- The optimum (a, a', b, b') = (x, y, (x+y)/sqrt2, (x-y)/sqrt2)-type is among axes + face diagonals:
  CHSH = 2 sqrt2 exactly at the machine's own directions. Prediction: hundreds of optimal quadruples.
- Every correlation among axes and face diagonals is in {0, +-1/2, +-1/sqrt2, +-1}, in Z[sqrt2, 1/2]
  (so in Z[zeta8, 1/2]); every one involving a body diagonal (the light-like n_i's directions) has
  1/sqrt3, sqrt(2/3) or 1/3: outside. Between two different null directions E = +1/3 exactly (the
  tetrahedral angle of CRY-2036): non-dyadic, so not reachable by P3's events (CRY-2027).
- Reading states chi_a for axes and face diagonals are in Z[zeta8, 1/2]^2 up to a phase, reached by
  H, S, T words; body diagonals are not (R(U) entries lie in Q(sqrt2) for U over Q(zeta8), and
  1/sqrt3 is not in Q(sqrt2)); even the odd-prime meetings of CRY-2035 (Q(zeta8, 1/p)) do not reach
  them. Body diagonals only: max CHSH < 2 sqrt2 (guess about 2.31 = 4/sqrt3).
- CRY-097's optimum (0, pi/4, pi/8, -pi/8) in chronon angle is (0, pi/2, pi/4, -pi/4) on the sphere:
  the pi/8 chronon turn is the eighth turn T (up to the phase zeta16, which no reading sees). The real
  rotation R(pi/8) is NOT in Z[zeta8, 1/2]; the projective one is.
- General angles: E = -cos Theta for every Theta; a setting outside the machine's set needs the
  continuum (CRY-2030) or the odd-prime meetings (CRY-2035/2036).

## What rests on what (prediction)
- QUA-089: the setting is a turn at the far place; the marks are at the meeting; Bell's local bound
  (QUA-122) is then not what the chain tests (marks at one place); the numbers are the same as with
  two local readings.
- QUA-096: the readings are at a meeting (with each other, or with a detector chronon).
- CRY-2028 (reading rule) / Born chain: P(x, y) = |amplitude|^2 rests on the Born chain of
  CRY-2026..2035; E is the counted share difference.
- Put in: the E12 directions as settings and their identification with the Hopf sphere (an
  SO(3)-equivariant isometry Im H -> span(x, y, z), the same at both ends); the one i (only for the
  y-type directions / the complex singlet as a state of C^2 (x)_C C^2).
