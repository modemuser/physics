# Run 2220: the full Bell chain, from P3's difference channel through the modem to E12's directions

Date 10 Dec 2026. One run, one round. Exact sympy (and exact Fractions in Q(sqrt2)); one line in
digits (marked). `run.py` -> `out.txt` (4.6 s). Predictions written first: `predictions.md`.

## Searched first

`scripts/registry.py find` (Bell CHSH; Hopf Mercator modem spin) and `scripts/seen.py` (singlet Hopf
E12 directions; Bell singlet modem), plus the brief's list. Read: CRY-097, CRY-100, CRY-740 (Lean:
Rebit on R^n, E = cos 2(a - b), CHSH 2 sqrt2; `tsirelson_vec` needs no commutation; `tsirelson_corr`
for any real psi on n x n), CRY-098 (no signalling, real), CRY-170 (open audit; its Lean is a target
on hand-written objects), CRY-642/CRY-650 (light pair), CRY-854/857/860 (one i; "no third setting
Y" in the real records), CRY-2006/2007 (difference channel = singlet; the half turn m), CRY-2026..2036
(Born chain: Z0..Z4, counting, the continuum, Z0L by meetings, the primes), CRY-1281/1312/1314/1317/
1318 (Lean: the modem's Hinge, Mercator, the Bloch table, Wigner's flip), CRY-1990/1995/1996 (the two
squares), QUA-089, QUA-090, QUA-092..096, QUA-122, diamonds H-010, H-011. The note's paragraph "The
modem and the chronon's two squares". `Physics/SpaceTime/BellOnThePair.lean`,
`Reached/CheapRebases.lean` (sections 3-4).

Most relevant earlier open points: QUA-094 left "whether a setting turns by its angle or by twice its
angle" undecided; QUA-092 "how the meeting's one bit becomes two marks"; CRY-854 "no third setting
Y" without the one i; CRY-097's audit (a textbook statement on hand-written objects).

## Tested, and results

Notation. Chronon chi = (z1, z2), Pauli convention n = chi^+ sigma chi (Hopf's square; the note's
(omega - alpha, 2 z2 conj z1) lists the same three numbers in another order and labelling of the
shares). S = (|01> - |10>)/sqrt2.

**A. P3 makes the singlet** (exact, symbolic chronons). (chi1 (x) chi2 - chi2 (x) chi1)/sqrt2 =
det[chi1 chi2] S; (U (x) U) S = det(U) S. (Restates CRY-2006.)

**B. The projection turns overlaps into directions** (exact polynomial identities):
$$|\langle\chi_A,\chi\rangle|^2=\tfrac12\big(|\chi_A|^2|\chi|^2+h(\chi_A)\cdot h(\chi)\big),\qquad
\chi\chi^\dagger=\tfrac12\big(|\chi|^2+h(\chi)\cdot\sigma\big)$$
(the modem's table, CRY-1317). With chi = (sqrt(omega) e^{ia}, sqrt(alpha) e^{ib}):
h_3 = omega - alpha = u = sin theta, |h_1 + i h_2| = 2 sqrt(alpha omega) = cos theta. A reading along a
unit a is the chronon chi_a with h(chi_a) = a (outcome +) and its Wigner flip (h = -a, outcome -):
P(+) = (1 + a.h)/2 = omega_a, the share; the half angle cos^2(Theta/2) IS the Hopf square.

**C. Equivariance** (exact): h(U chi) = R(U) h(chi), R^T R = |U|^4, det R = |U|^6, R(-U) = R(U);
U = exp(-i g sigma_z/2) gives the turn by g. A turn of the sphere by g is a turn of the chronon by g/2.

**D. The correlation** (exact polynomial identity for any two chronons):
$$|\langle\chi_A\otimes\chi_B,S\rangle|^2=\tfrac14\big(|\chi_A|^2|\chi_B|^2-h(\chi_A)\cdot h(\chi_B)\big)
\;\Rightarrow\;P(x,y\mid a,b)=\tfrac14(1-xy\,a\cdot b),\quad E(a,b)=-a\cdot b=-\cos\Theta_{ab}.$$
The same numbers as "far turn U_a, U_b, then the fixed z1|z2 reading": U_a chi_a^+- = |0>, |1>; the
reading direction is a = R(U_a)^T z. Nothing of -a.b is put in except that E12's direction a is the
Hopf image of the reading chronon.

**E. Mercator.** After A's mark + along a, B's chronon has image -a; along b its shares are
omega_b = (1 - a.b)/2, so
$$E(a,b)=u_b=\omega_b-\alpha_b=\sin\theta_b=\tanh\varphi_b,\qquad \cos^2\theta_b=4\alpha_b\omega_b=1-(a\cdot b)^2 .$$
Every marginal sits on the modem's equator (rho = 1/2, u = 0, phi = 0, stretch sec^2 theta = 1). At
the CHSH point a.b = -+1/sqrt2: theta = +-pi/4 (an eighth turn), phi = +-ln(1 + sqrt2) (the silver
unit lambda of CRY-2035), N = e^{-2 phi} = 3 -+ 2 sqrt2, omega = cos^2(pi/8) = (2 + sqrt2)/4.

**F. CRY-100 is the same chain read two ways** (exact). CRY-100's Rebit with n = 2, J = m (the
chronon's half turn of CRY-2007), Z = sigma_z, e0 = |0>: JZ = sigma_x, obs(a) = reading along
n(a) = (sin 2a, 0, cos 2a); its pair state psi = Phi+ = (m (x) 1) S = -(1 (x) m) S; E_Phi+ =
cos 2(a - b), E_S(n(a), n(b)) = -cos 2(a - b); R(a) = cos a + sin a J = exp(-i(2a) sigma_y/2). So a is
the chronon's angle (on S^3) and 2a the sphere's: the "doubled angle" of CRY-100 is the Hopf square's
doubling. Which physical angle a is: for a turn of E12's space by g about the beam, helicity h states
take e^{-+ i h g} (Wigner D^1_{+-1,+-1} = e^{-+ig} checked), so the sphere turns by 2hg: spin 1/2
(h = 1/2) gives E = -cos(g_a - g_b) (Stern-Gerlach: E12 direction = Hopf direction), light (h = 1)
gives E = -+cos 2(g_a - g_b) (the polariser angle is the chronon's angle). This answers QUA-094's open
"its angle or twice its angle": both, on two different objects; a setting turns the chronon by a and
the E12 direction of a spin reading by 2a; for light the E12 angle is a itself. Phi+ is not rotation
invariant (E = a1 b1 - a2 b2 + a3 b3); only S gives -a.b on all directions.

**G. QUA-094's one bit against two marks** (exact). P3's own event on the turned pair at the
meeting has P(difference channel) = |tr(U_a U_b^+)|^2/4 = cos^2(g/2), g the angle of the relative
turn ((U_a (x) U_b) S = (U_a U_b^{-1} (x) 1) S). It equals the law of the PARITY of the two z1|z2
marks for turns about an axis perpendicular to the reading axis (x or y: both (1 + cos(g_A - g_B))/2)
and not for turns about the reading axis (parity always 'differ'). From D: P(x, same) = (1 + E)/4 for
each x, so the two marks are the meeting's parity bit plus one fair bit independent of it. This is
how one bit becomes two marks (QUA-092), as a computation; which reading the meeting makes is not
decided by it.

**H. The one i is what makes P3's difference the singlet** (exact). Two chronons as quaternions
on R^4 (x) R^4 (CRY-2029 B), complex scalars on the left (q = z1 + z2 j), readings
A_n = -L_i R_n: symmetric involutions, commuting with L_i, <q|A_n|q> = h(q).n with h(q) = conj(q) i q.
P3's real difference D = 1 (x) j - j (x) 1 (opposite spins, h = +-x) gives
$$E_{\mathbb R}(a,b)=-a_1b_1-a_3b_3 :$$
the y direction is dead (E(y, .) = 0): the correlation matrix is diag(-1, 0, -1), exactly CRY-100's
real great circle and CRY-854's "no third setting Y". D splits into two halves of equal weight
(|D|^2 = 2 = 1 + 1): the part with (I (x) 1) D = (1 (x) I) D (the one i, CRY-857) gives
E = -a.b exactly for all a, b; the conjugate part gives -a1 b1 + a2 b2 - a3 b3 (one side mirrored).
CHSH (Horodecki, by hand: 2 sqrt(t1^2 + t2^2)) is 2 sqrt2 in all three cases; only the one-i part is
rotation invariant.

**I. CHSH and Tsirelson.** By hand: S = -[a.(b + b') + a'.(b - b')] <= |b + b'| + |b - b'| <=
2 sqrt2, equality iff b perp b', a || b + b', a' || b - b' (digits: 2.8284271105 at 20,000 random
draws). Realification C^4 -> R^8 sends a.sigma (x) 1 to a symmetric matrix with square |a|^2 and keeps
<S|H|S> (exact). So `Reached/CheapRebases.tsirelson_vec` (any real vector, any symmetric involutions,
no commutation) gives |S| <= 2 sqrt2 for every setting and every +-1 reading on this chain with
iota = Fin 8, as it stands; `tsirelson_corr` covers section H's R^4 (x) R^4 with n = Fin 4. The bound
in Lean is CRY-097's lemma applied to a second object; the attainment on S with sphere directions is
not in Lean (CRY-097's `chsh_two_sqrt_two` is the Rebit form, which F identifies with the x-z great
circle of this chain).

**J/K. The machine's directions** (exact). From E12's four null vectors (Gram 0 / -1): x, y, z
perpendicular, norm 4, w^2 = -12; 26 directions: 6 axes, 12 A3 roots n_i - n_j (purely spatial, face
diagonals), 8 null directions +-n_i (space parts on the body diagonals, time part +-1/4). Correlations
E = -a.b: among axes and A3 roots {0, +-1/2, +-1/sqrt2, +-1}, all in Z[sqrt2, 1/2]; every pair with a
null direction has +-1/sqrt3, +-sqrt(2/3), +-1/3: outside. Two different null directions: E = 1/3,
P(x, y) = (1 + xy/3)/4 = 1/3, 1/6: non-dyadic (the tetrahedral angle of CRY-2036). Max |CHSH| over all
26^4 quadruples:

| settings drawn from | max |S| | optimal quadruples |
|---|---|---|
| axes | 2 | 168 |
| A3 roots | 5/2 | 192 |
| null directions (light's) | 2 | 512 |
| axes + A3 roots | 2 sqrt2 | 48 |
| all 26 | 2 sqrt2 | 48 (none uses a null direction) |

e.g. a = n1 - n2, a' = n3 - n4 (face diagonals of the y-z plane), b = -y, b' = -z.

**L. Which settings the machine's turns reach** (exact in Q(sqrt2)). Words in H, S, T acting on the
sphere (T the eighth turn) reach 109 directions from z by depth 10, among them all 6 axes and all 12
A3 roots, and no null direction (R(U) has entries in Q(sqrt2) for U over Q(zeta8); 1/sqrt3 is not in
Q(sqrt2); also not over Q(zeta8, 1/p), the odd-prime meetings of CRY-2035, whose real subfield
entries are still in Q(sqrt2)). Reading chronons: x: H|0>, y: SH|0>, (x + y)/sqrt2: TH|0>,
(x - y)/sqrt2: THSH|0>, all with entries in Z[zeta8, 1/2]; at (x, y, (x+y)/sqrt2, (x-y)/sqrt2) the four
joint laws are ((2 -+ sqrt2)/8, (2 +- sqrt2)/8, ...), E = -+1/sqrt2 and S = -2 sqrt2 exactly.

**M. CRY-097's optimum** (0, pi/4, pi/8, -pi/8) in chronon angle is (0, pi/2, pi/4, -pi/4) on the
sphere. The real turn R(pi/8) is not over Q(zeta8) (cos(pi/8) has minimal polynomial 8t^4 - 8t^2 + 1);
zeta16 R(pi/8) = [[(1 + z8)/2, -(z8 - 1)/2i], [(z8 - 1)/2i, (1 + z8)/2]] = H S H T H S exactly. So the
eighth turn T gives CRY-097's optimum up to the global phase zeta16, which no reading sees; the
analyser A(pi/8) = (Z + JZ)/sqrt2 itself is in Z[zeta8, 1/2].

**N. No signalling with local readings** (exact at 64 setting pairs of rational unit quaternions,
by hand for all). Each chronon turned, then met by a fresh detector chronon (controlled flip copies the
z1|z2 label); E_B kept unread: rho(E_A) = 1/2 for every pair of settings; the detectors' joint law is
(1 - xy a.b)/4 (256 checks). Marginals P(x | a, b) = 1/2 for every a, b, both sides (also from D).

## What rests on what

- **QUA-089** (far places only turn): the settings are turns U_a, U_b at the far places; with it the
  marks are made at the meeting (G, D), and Bell's local bound (QUA-122, marks made at two far places)
  is not what the chain tests: the sum above 2 is a statement about marks made where both turned
  chronons arrive. Without it (N: local detector meetings) the numbers are identical; QUA-089 changes
  where the marks are, not the statistics.
- **QUA-096** (a mark needs a meeting): every reading here is a meeting (the two chronons with each
  other in D/G, or each with a detector chronon in N).
- **Reading rule / Born chain** (CRY-2028 counting; CRY-2026..2035): P = |amplitude|^2 and E as the
  counted share difference. For the machine's settings (axes, A3) the weights are in Z[sqrt2, 1/2]:
  (2 +- sqrt2)/8 is irrational, so even there the chance rests on CRY-2030's continuum premise (or a
  non-periodic tape); the 1/2, 1/4 cases are dyadic and need only counting.
- **No signalling** uses CRY-2029 (A) (unitary far turns leave rho_A) and is exact; it does not need
  the one i (true in H's real picture too, CRY-098).
- **Put in:** (1) that a reading direction in E12 is the Hopf image of the reading chronon, through an
  SO(3)-equivariant isometry Im H -> span(x, y, z), the same at both ends (a mirror at one end gives
  H's conjugate part, -a1b1 + a2b2 - a3b3); (2) the one i (CRY-857), needed for -a.b on all three
  directions (H); (3) the detector meeting as a controlled flip (N only); (4) the Born chain's
  put-ins; (5) general angles need the continuum (CRY-2030) or odd-prime meetings (CRY-2035/2036);
  the machine's own turns give a dense set of directions with entries in Q(sqrt2), not every one.
- **Derived here, not put in:** the half angle (B, C), E = -a.b from P3's state and the Hopf square
  (D), the Mercator form of E (E), the identity of CRY-100's chain with this one (F), the reach of the
  CHSH optimum at the machine's directions (K, L, M).

## Failed predictions

- "Hundreds of optimal quadruples" among the machine's directions: 48.
- "Null directions only: max CHSH about 2.31 (4/sqrt3)": it is exactly 2. Light's four directions
  alone give no violation; the A3 roots alone give 5/2.
- P1h (without the one i, "correlations halved or the y axis misbehaves", 50%): the y axis is dead
  and x, z keep full strength; half right.
- Everything else as predicted.

## Slips

- First pass: sympy `simplify` failed to close two true identities (the trig form of D and
  atanh(1/sqrt2) = ln(1 + sqrt2)); replaced by a polynomial identity and an exact algebraic check.
  The trig simplification of D then hung (killed my own process after 4 min); the polynomial form
  runs in under a second.
- One "rational unit quaternion" in N was not unit ((1, 4, 4, -8)/9 has norm 97/81); replaced
  before the reported run.
- Two background copies of run.py overlapped once (an old shell appended its exit line); the
  reported out.txt is from one clean run (elapsed 4.6 s).

## Limits

- The identification of E12's (x, y, z) with the chronon's Pauli frame is put in; the "reach" of L
  (axes and A3 roots yes, null directions no) holds for this alignment. Under another alignment the
  set changes; the field argument (null directions need sqrt3) holds for any alignment that sends the
  Pauli axes to E12's axes up to the octahedral group.
- QUA-089's meeting: where it is in E12 and how spacelike-separated records (Hensen et al. 2015,
  diamond H-010) fit the "marks at one meeting" picture is not addressed: the model's reading is that
  the meeting is below the modem (no position there) and its two marks are projected to two places.
  A reading, not derived.
- Pure states only; one pair; no loopholes, no superdeterminism (Hall's bound in CRY-170 untouched),
  no information causality (H-011).
- G compares P3's event with the parity for turns about the three axes only; the general relative
  turn law cos^2(g/2) is by hand.
- N is exact at 64 rational setting pairs, by hand for all.
- The A3 roots, axes and null vectors are E12's complement of E8 only; E8's own 240 roots as settings
  are not considered (the tower sees no position).

## NEW relative to earlier records

- CRY-097 / CRY-740: same Tsirelson bound, now on the complex singlet over E12's sphere of
  directions, by the same Lean lemma (`tsirelson_vec`, after realification, Fin 8) — citable, no new
  Lean needed for the bound; the attainment at E12's own directions (48 quadruples, axes + A3 roots)
  is new; CRY-097's optimum is the eighth turn T up to zeta16.
- CRY-100: its Rebit on Fin 2 with J = m is the x-z great circle of this chain; Phi+ = (m (x) 1) S;
  the doubled angle is the Hopf square; spin vs light (h = 1/2 vs 1) decides what the E12 angle is.
- CRY-170: the open audit's (1) and (2) (CHSH 2 sqrt2 on an E12 singlet, partial-trace no
  signalling) now have a bottom-up chain from P3, computed, with the put-ins listed; its (3)-(5) are
  untouched.
- CRY-854/857: the one i is exactly what turns P3's real difference into the rotation-invariant
  singlet; without it the correlation matrix is diag(-1, 0, -1) (the y direction dead).
- CRY-2026..2036: the Born chain is used, not extended; new: E(a, b) = tanh of the partner's Mercator
  height; the machine's settings give irrational weights (2 +- sqrt2)/8, so the continuum premise
  (CRY-2030) is used even at the machine's own angles; the null directions' 1/3, 1/6 tie to CRY-2036's
  prime 3 (a lead, no mechanism).
- QUA-092/094: the angle question answered (chronon angle vs sphere angle; spin vs light); one bit at
  the meeting = the parity of the two marks on settings turned about an axis perpendicular to the
  reading axis; two marks = parity + a fair bit.

## Diamonds (sources from memory where marked)

- H-010 (Bell / CHSH, part): moves within part. Reached now: the chain from P3's difference channel
  to E = -a.b on E12's directions, settings as far turns, no signalling exact, 2 sqrt2 at E12's own
  directions. Still missing: loopholes, freedom of choice, superdeterminism, and how QUA-089's single
  meeting fits spacelike-separated records (Hensen et al. 2015, per the diamond's page source).
- H-011 (Tsirelson and information causality, part): the bound for every setting on this chain via
  the existing Lean lemma; attained exactly at machine directions. Information causality (Pawlowski
  et al. 2009, from the diamond's source) not touched: stays part.

## Lean statements (text only; not written)

```lean
-- over ℂ, chronons χ : Fin 2 → ℂ; S the singlet; hopf χ i = star χ ⬝ᵥ (σ i *ᵥ χ)
theorem diff_channel_eq_det (ψ φ : Fin 2 → ℂ) :
    (ψ ⊗ φ - φ ⊗ ψ) / √2 = (ψ 0 * φ 1 - ψ 1 * φ 0) • S
theorem fierz (χA χ : Fin 2 → ℂ) :
    ‖star χA ⬝ᵥ χ‖^2 = (‖χA‖^2 * ‖χ‖^2 + ∑ i, hopf χA i * hopf χ i) / 2
theorem singlet_overlap (χA χB : Fin 2 → ℂ) :
    ‖⟪χA ⊗ χB, S⟫‖^2 = (‖χA‖^2 * ‖χB‖^2 - ∑ i, hopf χA i * hopf χB i) / 4
theorem singlet_corr (a b : Fin 3 → ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ⟪S, ((a ⬝ σ) ⊗ (b ⬝ σ)) S⟫ = -(a ⬝ᵥ b)
theorem singlet_marginal (a : Fin 3 → ℝ) (V : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    ⟪(1 ⊗ V) S, ((a ⬝ σ) ⊗ 1) (1 ⊗ V) S⟫ = 0
theorem chsh_E12 : -- at a = (n1-n2)/|.|, a' = (n3-n4)/|.|, b = -y, b' = -z
    |E a b + E a b' + E a' b - E a' b'| = 2 * √2
theorem null_dirs_chsh_le_two : ∀ a a' b b' ∈ nullDirs, |S a a' b b'| ≤ 2   -- by decide on 8^4
theorem realify_tsirelson : -- reuse Reached/CheapRebases.tsirelson_vec with ι = Fin 8
    |⟪S, (A⊗1)(1⊗B) + (A⊗1)(1⊗B') + (A'⊗1)(1⊗B) - (A'⊗1)(1⊗B')) S⟫| ≤ 2 * √2
```
