# Run 2235: the dictionary by a uniqueness theorem (B80), and a place's shares as its chronons' pooled (B81)

## Searched first

- `registry.py find moment map` (1011 records hold half the words; nothing on the moment map of SU(2) on C^2),
  `find Hopf equivariant`, `find pooled shares chronons place`, `find dictionary derived Hopf unique`;
  `seen.py moment map`, `seen.py pooled shares place`.
- Read in full: CRY-777 (Born at a reading, put in), CRY-2039 (the continuum relocated into the dictionary),
  CRY-2041 (the Cauchy step; "taken as given: a share is phase-blind per half"), BOT-244 (plain squares against
  sizes squared), CRY-1990 (q i conj q is Hopf/KS, by construction), CRY-1583 (the step's identities, Lean),
  CRY-1317 (the table [[omega, c], [conj c, alpha]]; it does NOT show which of |z1|^2, |z2|^2 is which share,
  BOT-340), CRY-2037 (h(U chi) = R(U) h(chi), the Bell chain), CRY-857 (the one i, adopted), CRY-660, CRY-662 (the
  clock as one event of two per link per tick dealt to one place), CRY-1676, CRY-1679, CRY-1829 (a root's bits),
  CRY-096 (a C^4 Born rule "for a chosen complex structure"), BOT-341 (the determinant of an averaged chi).
- Found before predicting, closest earlier records:
  - CRY-1723 (batch 29 B6 to B8): "a place's shares from several roots, two rules tried": rule A adds counts,
    rule B adds bits tick by tick. It asked which numbers a body's place has; it did not ask whether pooled shares
    equal the crowd's Born weights, nor what the event ladder of CRY-662 reads from a crowd.
  - CRY-1317 and CRY-1990: the Hopf map is used, never shown to be the only map.
- Run 2234 (is phase-blindness derived?) has NOT landed: its folder holds predictions only. It is not used.

## Tested

(1) B80. Classify all maps F: C^2 \ {0} -> R x R^3, chi -> (t, x), alpha = (t - x_3)/2, omega = (t + x_3)/2,
under ladders of premises:
  E_SU: x(U chi) = R(U) x(chi) for U in SU(2), t(U chi) = t(chi);
  E_U: the same for U in U(2), the phase acting on the sphere by SOME rotation (any homomorphism U(2) -> SO(3)
       that extends R);
  Z: a half with zero amplitude has zero share (equivalently: the pole of the sphere is reached; the table's
     alpha = 0 row, the two W);
  S: alpha + omega = 1 for a unit chronon;
  K: the count is kept by the event of two, (a, b) -> ((a + b)/sqrt2, (a - b)/sqrt2), and is not negative.
No continuity, no homogeneity assumed: see whether either is needed.
(2) B81. On the 240 roots with the tick (src/python/physics/, standard order): each root's (E_r, Q_r); a place as a crowd.
Compare (a) the place's shares as the pool of its visitors' ticks, (b) the crowd's Born weights (density matrix
of the dictionary's chronons), (c) the clock read by CRY-662's event ladder with the two slots of an event drawn
three ways (two visitors independently; one visitor at independent phases; one visitor, consecutive ticks),
(d) simultaneous visitors with one bit for the place (OR; sum of bits, CRY-1723's rule B), (e) partial days.

## Predictions (before computing)

Coordinator's: (1) 70% that SU(2)-equivariance + non-negativity + alpha + omega = a fixed power forces Hopf with
alpha = |z1|^2 and d = 2 then from (d). (2) 50% that pooling is exact at the level of counts.

Mine:
- (1a) 95%: the SU(2)-equivariant maps alone are NOT unique: since SU(2) acts simply transitively on S^3,
  x(chi) = R(U_chi) v for ANY fixed v, i.e. q -> q v conj q: a Hopf map for the complex structure v, a sphere's
  worth of them. Continuity is not needed for this (the orbit is the whole sphere). So equivariance alone does not
  give the dictionary; it gives "a Hopf map".
- (1b) 90%: adding that the chronon's phase (the one i, the scalar of C^2) acts on the sphere by any rotation
  forces that rotation to be the identity (SO(3) has trivial centre), hence v || e_3 and the map is Hopf's for C^2's
  own i: phase-blindness is then derived from "every turn of the chronon, phase included, is a turn of the modem's
  sphere", not put in separately. The overall phase only: "each half's phase" follows.
- (1c) 85%: with only E_U and S the dictionary is alpha = (1 - a0 h_3)/2, a0 in [-1, 1] by non-negativity: the
  affine family g(x) = a0 x + (1 - a0)/2 of CRY-2041; Z (zero amplitude, zero share) gives a0 = 1. The sign of a0
  is a label (which half is omega, BOT-340).
- (1d) 85%: the degree is NOT forced by equivariance (the radial factor is free); the shares as fractions are the
  same for every d. K alone (event of two, non-negativity) forces t = c|chi|^2 through Jensen's equation, with no
  continuity and no homogeneity. So the answer to "can the degree be forced by the event of two alone": yes.
- (2a) 90%: alpha_place = sum_r w_r alpha_r exactly by counting, IF each tick of the place is one tick of one
  visitor and visits are whole days (or phase-averaged); partial days depart by the ripples, bounded.
- (2b) 90%: the pooled shares equal the diagonal of the crowd's density matrix, sum_r w_r chi_r chi_r^dagger,
  exactly, for any phases: Born for a chronon drawn from the crowd reads the place's (alpha, omega). u pools
  linearly; the clock N = alpha/omega does NOT (mean of clocks differs: Jensen).
- (2c) 70%: the event ladder reads the pooled shares exactly only when the two slots are independent draws from the
  crowd; one visitor's two slots give sum w alpha_r omega_r / sum w omega_r^2, which departs; consecutive ticks of
  one root depart further (CRY-660's night-17 correction already saw this for one ring).
- (2d) 80%: simultaneous visitors with one bit for the place (OR, or the sum of bits) do not pool linearly.
- Overall: B80 closes given E_U, S, Z (and K for the counts' scale); B81 closes as an identity of counting given
  "one visitor per tick of the place" and the event's slots independent; it is one pair of numbers read at two
  grains only under those two conditions, which are CRY-662's own assumptions (dealt to ONE place; independent
  slots, batch 17).

## Results

Run: `.venv/bin/python run.py` (one process, a few seconds, small memory); output in `out.txt`.

### (1) B80: the dictionary is forced (by hand; each step checked in sympy)

Notation: $\chi = (z_1, z_2) \in \mathbb C^2$, $h(\chi) = \chi^\dagger \vec\sigma \chi$ (Hopf), $R(U)_{jk} = \tfrac12 \operatorname{tr}(\sigma_j U \sigma_k U^\dagger)$,
a reading $F(\chi) = (t, \vec x)$, $\alpha = (t - x_3)/2$, $\omega = (t + x_3)/2$, $u = x_3/t$.

**Step 1 (SU(2) alone is not enough).** SU(2) acts simply transitively on $S^3$: $U_\chi = \begin{pmatrix} z_1 & -\bar z_2 \\ z_2 & \bar z_1\end{pmatrix}$
sends $e_1$ to $\chi$ and $U U_\chi = U_{U\chi}$ (sympy). So an equivariant $\vec x$ on the unit sphere is fixed by one
vector $v = \vec x(e_1)$, with no condition on it and no continuity used:
$$\vec x_v(\chi) = R(U_\chi)\, v, \qquad R(U_\chi) e_3 = h(\chi), \qquad R(U_\chi)(e_1 + i e_2) = (z_1^2 - z_2^2,\ i(z_1^2 + z_2^2),\ -2 z_1 z_2) .$$
In quaternions this is $q \mapsto q\, v\, \bar q$: a Hopf map for the complex structure $v$, a sphere's worth of them.
Under the phase (sympy): $\vec x_v(e^{i\phi}\chi) = R(U_\chi) R_3(-2\phi) v$, so $\vec x_v$ is blind to the phase of
$\mathbb C^2$ exactly when $v \parallel e_3$. For $v$ off the axis the phase is not one turn of the sphere: the turn it
makes differs from chronon to chronon ($\max|G_a - G_b| = 1.01$ for two random chronons).

**Step 2 (the phase as a turn of the sphere forces phase-blindness).** Suppose the phase $e^{i\phi}$, which commutes with
every $U \in SU(2)$, acts on the sphere by some rotation $P_\phi$, the same for every chronon (U(2) acting through any
homomorphism to SO(3) that extends $R$). Then $P_\phi R(U) = R(U) P_\phi$ for all $U$; the commutant of SO(3) is the
scalars (sympy, two generic turns), so $P_\phi = 1$. Equivalently: the stabiliser of $e_1$ in U(2) is
$\operatorname{diag}(1, e^{i\psi})$, $R(\operatorname{diag}(1, e^{i\psi})) = R_3(\psi)$ (sympy), whose only fixed vectors are on $e_3$. So
$$\vec x(\chi) = a_0\, h(\chi) \quad (|\chi| = 1), \qquad t = \text{const}.$$
"Each half's phase" ($\operatorname{diag}(e^{ia}, e^{ib}) \in U(2)$, a turn about $e_3$) then leaves $x_3$, hence $(\alpha,\omega)$, unchanged.

**Step 3 (the shares).** With $\alpha + \omega = 1$ on the unit sphere (P1):
$$\alpha = \tfrac12(1 - a_0 h_3) = \tfrac{1 - a_0}{2} + a_0 |z_2|^2 ,$$
$\alpha, \omega \ge 0$ iff $|a_0| \le 1$; this is CRY-2041's affine family $g(x) = a_0 x + (1 - a_0)/2$ on one line. Zero
amplitude, zero share ($\alpha = 0$ at $z_2 = 0$; CRY-2028's zero weight, zero count; on the machine the pole is reached by
the 2 roots of class (0, 30), $\alpha = 0$) gives $a_0 = 1$:
$$\alpha = |z_2|^2, \qquad \omega = |z_1|^2, \qquad u = \omega - \alpha = h_3 .$$
$a_0 = -1$ swaps the labels (BOT-340, CRY-1317's open). This is the moment map of SU(2) on $\mathbb C^2$, unique (here,
with no continuity) once the phase is a turn of nothing.

**Step 4 (the degree).** Equivariance says nothing about the radial factor: with $\alpha + \omega = |\chi|^d$ one gets
$\alpha = |\chi|^{d-2}|z_2|^2$, and the shares as fractions $\alpha/(\alpha+\omega) = |z_2|^2/|\chi|^2$ for every $d$ (sympy). So
equivariance needs no (d) for the shares; (d) is needed only for the counts' scale, i.e. when chronons of different
size are added (B81). The event of two forces it alone: with $t = T(|\chi|^2)$ (invariance) and the count kept by
$(a, b) \mapsto ((a+b)/\sqrt2, (a-b)/\sqrt2)$, orthogonal $a = \sqrt x\, e_1$, $b = \sqrt y\, e_2$ give $|s|^2 = |d|^2 = (x+y)/2$, so
$$T(x) + T(y) = 2\,T\!\left(\tfrac{x+y}{2}\right),$$
Jensen's equation; $T \ge 0$ (P4) and $T(0) = 0$ leave only $T(x) = c\,x$ (standard: a Jensen solution bounded below on an
interval is affine; by hand, cited). $x^p$ passes only at $p = 1$, $d = 2$ (sympy for $p = 1/2, 1, 3/2, 2, 3$), and
$|s|^2 + |d|^2 = |a|^2 + |b|^2$ for every $a, b$ (sympy). No homogeneity and no continuity assumed.

**Weakest set found.** (a) the chronon is a point of $\mathbb C^2$ with its i (adopted 25 Nov; the one i, CRY-857);
(E) every turn of the chronon, its phase included, is a turn of the modem's sphere of directions, through $R$ on SU(2)
(CRY-2037 (C) computed the turn for $h$; that a direction is the Hopf image through an equivariant isometry is
CRY-2037's put-in (1)); (S) $\alpha + \omega = 1$ (P1); (Z) zero amplitude, zero share (CRY-2028; or the pole reached by
the class (0, 30)); (K) for the counts' scale only: the event of two keeps the count and counts are not negative
(P3, P4, CRY-2041 (2)). Continuity: not needed. Homogeneity: not needed.
Which are the framework's own: (a), (S), (Z), (K) are records already on the map. (E) restricted to SU(2) is
CRY-2037's put-in (1); its extension to the phase replaces the put-in "a share is blind to the phase in each half"
(CRY-2041's "taken as given") by "the phase turns the sphere like any other turn of the chronon", which, since SO(3)
has no centre, makes it a turn of nothing. That extension is NEW as a stated premise; it is weaker than (iv) only in
form (it is equivalent to it given SU(2)-equivariance). Run 2234 (whether the discrete turns supply it) has not
landed; nothing here uses it.

**Verdict on B80.** Closes, by hand with sympy checks, on (a), (E), (S), (Z), and (K) for the scale. The dictionary
is not a separate put-in: it merges with CRY-2037's put-in (1) (the sphere of directions is turned by the chronon's
turns) plus the phase as a turn of nothing. What it does NOT give: which root is which chronon (the identification of
a root's counted $(E, Q)/30$ with some chronon's $(|z_2|^2, |z_1|^2)$), and the real place of CRY-2039 (left as it is:
$|z|^2$ is a norm and twist-stable; $\sin\theta$ is not).

Predictions: coordinator's 70% held in substance but not in the route (SU(2)-equivariance + non-negativity does NOT
force Hopf; the phase is needed; d = 2 does not follow from equivariance and comes from the event of two). Mine:
(1a) held, (1b) held, (1c) held, (1d) held.

### (2) B81: the place's shares are its chronons' pooled (exact, computed on the 240 roots)

Census of a root's day, $(E, Q)$: (0, 30) x2, (10, 20) x6, (14, 16) x60, (15, 15) x52, (16, 14) x60, (18, 12) x50,
(24, 6) x10. Bits take the values $-2, -1, 0, 1, 2$ (30, 1680, 3780, 1680, 30).

(a) With each tick of the place one tick of one visitor and visits in whole days, the place's count is the pool:
$$\alpha_{\rm place} = \sum_r w_r \alpha_r, \qquad u_{\rm place} = \sum_r w_r u_r, \qquad w_r = \frac{v_r}{\sum_s v_s},$$
exact in all 7 classes, for all 240 together ($\alpha = 21/40$, $u = -1/20$) and in 300/300 random crowds. This is an
identity of counting (a sum of counts over a sum of days). Partial days depart by at most $47/15$ empty ticks (class
(14, 16), 11 ticks from phase 10) and the mean over the 30 phases is exactly zero for every root and length.

(b) Born's side: with the dictionary's chronons $\chi_r = (\sqrt{\omega_r} e^{ib_r}, \sqrt{\alpha_r} e^{ia_r})$ and the crowd's table
$\rho = \sum_r w_r \chi_r\chi_r^\dagger$,
$$\rho_{22} = \sum_r w_r |z_2^{(r)}|^2 = \alpha_{\rm place}, \qquad \rho_{11} - \rho_{22} = u_{\rm place},$$
for every phase (sympy, symbolic phases; example 19/45). Born's chance for a chronon drawn from the crowd, read along
the machine's own axis, is the place's share. The off-diagonal $\rho_{12}$ depends on the phases and is not a count: the
place reads the crowd's table only along the one axis.

(c) The clock. $N_{\rm place} = \alpha_{\rm place}/\omega_{\rm place} = (1 - \bar u)/(1 + \bar u)$ is a function of the pooled
latitude, not the mean of the chronons' clocks (all 240: $21/19 = 1.105$ against $815/672 = 1.213$). CRY-662's event
ladder (per tick one event of two, TT : TB : BB; per-place rate $(TB/2)/BB$) reads the pooled shares only when the two
slots of the event are two visitors drawn independently: (A) $\alpha^2 : 2\alpha\omega : \omega^2$ gives $\alpha/\omega$ in 300/300.
Both slots from one visitor at free phases: (B) $\sum w\alpha_r\omega_r / \sum w \omega_r^2$, equal in 2/300 (median departure
-2.4 per cent, down to -76); consecutive ticks of one root: (C) 0/300 (median -18 per cent, range -69 to +163; all 240:
9/10 against 21/19).

(d) Several visitors on one tick with one bit for the place do not pool: OR (empty iff all empty) departs by -0.25 to
-0.52 in alpha for 2 to 8 visitors; the sum of bits (CRY-1723's rule B) by -0.15 to -0.32; for all 240 at once the
sum of bits is zero on every tick (alpha = 1) and OR gives alpha = 0, against the pooled 21/40.

**Verdict on B81.** Closes at the level of counts, exactly, on two conditions that are CRY-662's own: (i) one tick of
the place is one tick of one visitor (the event "dealt to ONE place", a body at rest at one place); (ii) the two slots
of an event are independent draws from the crowd (batch 17's correction to CRY-660/662: slots at independent ring
phases). Given them, the clock and Born read one pair of numbers, $(\alpha, \omega)$ = the diagonal of the crowd's table:
the clock at the grain of a place, Born at the grain of one chronon. Without (i) or (ii) it fails, and the run says by
how much. The linear objects pool ($\alpha$, $\omega$, $u = \sin\theta$); the clock $N$ and the angle $\theta$ do not, being
functions of the pooled $u$.

Predictions: coordinator's 50% (exact at the level of counts) held, with the two conditions. Mine: (2a), (2b), (2d)
held; (2c) held (B and C depart; C further in the median).

### New relative to earlier records

- CRY-1317, CRY-1990 used the Hopf map; CRY-2041 found the dictionary's degree from P3 and took phase-blindness as
  given. New here: the Hopf reading is the only one given equivariance with the phase as a turn; SU(2) alone leaves a
  sphere of Hopf maps; the degree comes from the event of two by Jensen with no continuity; the dictionary merges with
  CRY-2037's put-in (1).
- CRY-1723 tried pooled counts against pooled bits for named generations. New here: pooled counts = the diagonal of
  the crowd's Born table, exactly; the clock of CRY-662 reads the pool only with independent slots; simultaneous
  visitors with one bit do not pool.
- A side fact: the whole of E8 on one place, one day each, has $\alpha = 21/40$ (126 of 240 roots meet the reading root
  at 0 each tick, the E7), $u = -1/20$, $N = 21/19$: not empty space.

## Slips

- (3) first written with $R_3(2\phi)$; the sympy check said False; the phase $\operatorname{diag}(e^{i\phi}, e^{-i\phi}) =
  e^{i\phi}\operatorname{diag}(1, e^{-2i\phi})$ turns by $-2\phi$. Fixed and re-run: True. No conclusion changed (blindness iff
  $v \parallel e_3$ either way).
- The first launch's wrapper returned exit 1 from a `ps` on a finished process, not from the script.

## Limits

- The theorem's steps are by hand; sympy checks identities and solves the stabiliser and commutant at sample turns;
  Jensen's theorem (bounded below gives affine) is cited, not proven here. No Lean.
- B80 derives the form of the dictionary, not which chronon a root is: that a root's counted $(E, Q)/30$ is the
  $(|z_2|^2, |z_1|^2)$ of some chronon is still the reading that a root's day is a point of the modem's sphere.
- (E) for the phase is a premise in a new form, equivalent to phase-blindness given SU(2)-equivariance; it is not
  derived from the discrete turns (run 2234's question).
- B81's conditions (i), (ii) are CRY-662's assumptions, not derived; standard order only; crowds are sets of roots
  with whole-day visits; no walk, no net.
