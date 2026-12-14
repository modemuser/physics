# Run 2578: the X's spin with both turns (left and right), and its parts

Exploring (a guess is a guide and is said to be one). Code: `physics.modem.x_spin`, test
`physics/tests/modem/test_x_spin.py`.

## Searched first

`registry.py find leptoquark spin` (CRY-460 only: the (B, L) vertex census, 144 leptoquark transitions violate B;
no record of the X's spin), `find X boson` and `find X boson spin` (nothing on spin), `find both hands spin vector`
(0), `find year amplitude chronon` (0 beyond run 2573), `find hypercharge amplitude` (old BOT records only),
`find Z5 grading` (CRY-NEW-45: the hand from E8's Z5 grading by SU(5) x SU(5), left on Q, u^c, e^c, d^c, L, right on
their conjugates, none on gluon, W, X, ring; package `Particle.grade`, `Particle.hand`), `find chirality families`
(CRY-NEW-105: no Z2 grading makes the fermions odd), `seen.py leptoquark spin` (CRY-460 again).

What stands and is not repeated:
- CRY-NEW-388 (run 2573): the year's link amplitude u(a) = sum_t g_t e_l(t) = f(a)(1, 1, 1, 1) = 2 f w,
  f = -6 Y, non-zero on the 200 family roots and the 12 X; under the LEFT turn alone it spans spin 1/2. The X is the
  miss. The two hands' walk spins S^L, S^R (bilinear in the root) and sigma = (S~L + S~R)/2.
- CRY-NEW-387 (run 2575): X = Q + e | L + d | Q + u (and conjugates, and W + X, gluon + X); E(X) = E(L) = 15.
- CRY-NEW-45: the hand from the Z5 grade.

New here: (1) the so(4) = su(2)_L + su(2)_R content, both turns, of the year amplitude u (linear) and of the
year's density rho = sum_t psi_t psi_t^dag, psi_t = x_t + i p_t (quadratic), by kind; (2) the hands of the parts in
every root sum that makes an X (and a W or a gluon); (3) whether the X's loop closes, over one year or two, and what
pairs it with its opposite; (4) the verdict on the X.

## Definitions

On the four links the left turns L_a (u -> e_a u) and right turns R_a (u -> u e_a) commute and generate
so(4) = su(2)_L + su(2)_R; R^4 itself is (1/2, 1/2). The year's density rho(a) = sum_t psi_t psi_t^dag (4 x 4,
Hermitian, whole numbers) splits into the four so(4) pieces of (1/2, 1/2) x (1/2, 1/2):

    (0, 0)  N = tr rho = sum_t |x_t|^2 + |p_t|^2
    (1, 0)  S^L_b = sum_t psi_t^dag (s_L i/2) L_b psi_t        (the left hand's walk spin, run 2573, times the year)
    (0, 1)  S^R_b = sum_t psi_t^dag (s_R i/2) R_b psi_t
    (1, 1)  T_bc  = sum_t psi_t^dag L_b R_c psi_t = sum_t x_t^T L_b R_c x_t + p_t^T L_b R_c p_t   (L_b R_c symmetric)

A state reads (j_L, j_R) = (1/2, 0) when only (1, 0) is present beyond the trace (the right factor a bare
multiplicity), (0, 1/2) when only (0, 1), (1/2, 1/2) when the two factors are correlated (T != 0) or both polarised,
(0, 0) when rho is a multiple of 1.
The plane test: the year's area bivector A = sum_t (x_t p_t^T - p_t x_t^T) has self-dual part S^L and anti-self-dual
part S^R; |S^L|^2 = |S^R|^2 iff A is a rotation in one plane (a vector's circular motion); |S^R| = 0 is an isoclinic
left turn (a left spinor's motion).

## Predictions (written before any number of this run was computed)

P1. Linear, both turns. For every root with u != 0 the span of {u, L_a u, R_b u, L_a R_b u} is all of R^4 with both
    Casimirs 3/4: (1/2, 1/2); its stabiliser in so(4) is three-dimensional (an so(3)) under which u is j = 0. The map
    a -> u(a) has rank one (u = -6 Y (1, 1, 1, 1)), so no linear reading of u tells an X from a family: u is the
    root's hypercharge, a charge, not a spin. Expected to hold (it is linear algebra once rank one is checked).
P2. The year's density. Guess (a guide): every root carries all four pieces (N, S^L, S^R, T all non-zero), so every
    root reads (1/2, 1/2) by the rule above and the density alone does not tell a Weyl state. rho(-a) = rho(a)
    exactly (quadratic): a root and its opposite carry the same so(4) content.
P3. The plane test. |S^L|^2 = |S^R|^2 on the 28 roots of the tick's clocks (W, gluons, ring: run 2573 found their two
    halves equal along the screen's axis); unequal on every family root; guess: unequal on the X as well (the X with
    the families).
P4. Cross term. S(a + b) = S(a) + S(b) + C(a, b) with a bilinear C; guess: C != 0 on most of the X's decompositions,
    so the X's spin is neither S(Q) + S(e) nor S(Q) - S(e).
P5. The parts' hands. Every root sum a + b = X with a, b family roots joins a left and a right root (the grades of
    a and b are k and -k, since the X has grade 0 and 5 is prime); the same for W and gluons. Two roots of one hand
    never sum to a gauge root (their grades add to +-2 or +-4 mod 5: a family root, or nothing). So the X's parts
    are (1/2, 0) x (0, 1/2) = (1/2, 1/2), as for W and the gluon: the structure picks the vector, not the scalar
    (a scalar leptoquark would join two of one hand). Expected to hold (a theorem of the grading).
P6. Closing. The bits are periodic with the day, so over two years u doubles; the X's loop never closes (u = 0 only
    on the 28 clock roots), and its opposite gives -u: X and Xbar together close.
P7 (added after the first table, before computing it). The area of an open loop depends on where it starts: it
    holds the drift's orbital part. In the drift's rest frame, x~_t = x_t - (t / YEAR) u, p~_t = p_t - u / YEAR, the
    intrinsic area A~ = sum_t x~_t p~_t^T - p~_t x~_t^T. Guess: the X's two halves become equal in size there (one
    plane, like the W and the gluons), the families' stay unequal.
Verdict guessed before computing: the X is a vector (1/2, 1/2) like W and the gluons; its non-zero u is its
hypercharge (Y = -/+5/6), and run 2573's "spin 1/2 of u" is the hypercharge read under the left turn alone.

## Results (computed exactly, `physics.modem.x_spin`; every number below is asserted in the test)

### P1, hit: the amplitude is the hypercharge, a four-vector under both turns

The map a -> u(a) has rank one on the eight simple roots, and u(a) = -6 Y(a) (1, 1, 1, 1) on all 240. For every
root with u != 0 (the 200 family roots and the 12 X),

$$ \dim\operatorname{span}\{u,\ L_a u,\ R_b u,\ L_a R_b u\} = 4,\qquad
   \frac{\langle u|-\sum_a (L_a/2)^2|u\rangle}{\langle u|u\rangle} = \frac{\langle u|-\sum_a (R_a/2)^2|u\rangle}{\langle u|u\rangle} = \frac34, $$

so (j_L, j_R) = (1/2, 1/2), and the stabiliser of u in so(4) is three-dimensional, an so(3) under which u is j = 0.
So u is the time component of a four-vector, and what it measures is Y. Under the left turn alone (run 2573) the
same u reads spin 1/2. Under both turns it reads (1/2, 1/2). Either way the X and the families read alike, because
u sees only the hypercharge. Run 2573's "the X would carry spin 1/2" is the X's hypercharge (Y = -/+5/6) read with one
turn.

### P2, hit: the year's density carries all four pieces on every root

rho(-a) = rho(a) for every root. On all 240 roots N, S^L, S^R and T are all non-zero, so the rule gives
(j_L, j_R) = (1/2, 1/2) to every root, family, X or force alike. The density tells no Weyl state from a vector.

The table by kind (S per year, whole link units; |S|^2 per hand):

| kind | roots | (|S^L|^2, |S^R|^2) | plane (with drift) |
|---|---|---|---|
| W | 2 | (3600, 3600) | 2 of 2 |
| gluon | 6 | (3600, 3600) | 6 of 6 |
| ring | 20 | (144, 144), (2304, 2304) | 20 of 20 |
| X | 12 | (200, 100) x4, (500, 600) x4, (600, 500) x4 | 0 of 12 |
| Q, Qbar | 30 each | (36, 120), (40, 68), ... | 0 |
| L, Lbar | 20 each | (72, 612), (216, 756), (360, 180), ... | 0 |
| d, d^c | 30 each | (176, 816), (208, 464), (288, 288), ... | 10 each |
| u, u^c | 15 each | (64, 64), (128, 384), (320, 320), ... | 6 each |
| e, e^c | 5 each | (432, 432), (576, 1152), (1152, 576) | 2 each |

### P3: the X as guessed, the families a miss

With the drift left in (the loop from x_0 = 0), |S^L|^2 = |S^R|^2 holds on the 28 clock roots and on 36 family
roots, all of them weak singlets (d, d^c 10 each, u, u^c 6, e, e^c 2). It fails on every Q, L and X. The guess
"unequal on every family root" fails on the singlets. The X sides with the doublets.

### P7: in the drift's rest frame every root turns one plane, both hands on the screen's axis

Taking the drift out, x~_t = x_t - (t / YEAR) u and p~_t = p_t - u / YEAR, closes the loop every year, so its area
is the root's own and does not depend on where the year starts. There, for all 240 roots,

$$ \tilde S^L = \tilde S^R = (\tilde\sigma, 0, 0) $$

in the screen's axes: the two chronons' spins are equal and aligned on the screen's axis. Run 2573 found that
shape only on the gluons and the W. Its "families and X tilt off the axis in opposite senses" is entirely the
drift's orbital part. The guess "the families stay unequal" fails: every root is alike in shape. sigma~ per tick, in
link units, by kind (a root and its opposite alike):

| kind | sigma~ = S~L = S~R |
|---|---|
| gluon | +1/2 |
| W | -1/2 |
| ring | -2/5, -1/10 |
| X | +1/24 |
| e | -1/10 |
| u | +1/15 |
| d | +1/6, -2/15 |
| Q | -7/120 |
| L | -1/8, -17/40 |

Only the 8 roots of the W and the gluons carry +-1/2 in each hand, so +-1 together. The X carries 1/24 in each
hand, a twelfth of the W's. This is the miss of the X against the gauge bosons: it has the vector's shape but not
the vector's unit. The ring's gauge roots (2/5, 1/10) fall short as well.

### P4, miss as predicted: the X's spin is not the sum of its parts'

S(a + b) - S(a) - S(b) = C(a, b) != 0 on every decomposition of an X into two family roots. A root sum adds
amplitudes (a superposition), and a superposition keeps the representation. Two spins (1/2 x 1/2 = 0 + 1) would
need a product. The sum alone does not choose 0 or 1.

### P5, hit: the X's parts are one left and one right, so the X is (1/2, 1/2)

The family pairs with a + b an X are (left part first)

    Q + e,  L + d,  Q + u,  e^c + Qbar,  d^c + Lbar,  u^c + Qbar,

and in every one the hands (Particle.hand, the Z5 grade, CRY-NEW-45) are +1 and -1. The same holds for every pair
making a W or a gluon. Two family roots of one hand never sum to a gauge or ring root: their grades add to +-2 or
+-4 mod 5, so the sum, when a root, is a family root. The reason is structural: X, W and the gluons have grade 0, the
families have grades +-1, +-2, and 5 is prime, so a + b of grade 0 has grades k and -k. So the X joins
(1/2, 0) x (0, 1/2) = (1/2, 1/2), as W and the gluons do. A scalar leptoquark would join two of one hand
(Q L, u^c e^c), and no such pair sums to an X. The structure picks the vector.

### P6, hit: the X never closes; its opposite closes it

The year's bits repeat (the day divides the year), so after two years the loop stands at 2u. It closes only where
u = 0, on the 28 clock roots. The X drifts by u = -6 Y = +-5 per link per year. X and Xbar give u and -u. Over two
years nothing changes: the X's amplitude is not a vector that closes. Its rest-frame loop closes, and there it is
one plane (P7).

## The verdict on the X

By its parts (P5, a theorem of the Z5 grading) the X is (1/2, 1/2), a vector, exactly as the W and the gluons are.
By the shape of its own year in the drift's rest frame (P7) it turns one plane with both hands aligned, as they do.
The "spin 1/2" of run 2573 is the X's hypercharge u = -6 Y (1, 1, 1, 1) read under the left turn alone (P1). With
both turns u is the time part of a four-vector for every mover. So run 2573's split "u != 0 means a fermion" puts the
X among the fermions only because the X carries hypercharge. Among the gauge roots the X is the only one that does.
Structurally the X is the grade-0 root with Y != 0, which is why it differs from W and gluons in u.

What stays a miss: the size. In the rest frame only the W and gluons carry 1/2 per hand. The X carries 1/24, and the
ring's roots 2/5 and 1/10. The unit of a gauge boson's spin is reached by the eight SU(3) x SU(2) roots only.

Proton decay: the X's vertices change B (CRY-460, an open record on the old line: 144 leptoquark transitions, 72 with
|Delta B| = 2/3 and 72 with |Delta B| = 1/3, |Delta L| = 1).
Exchange of a vector X between Q e and Q u gives the standard dimension-6 four-fermion decay, with lifetime
proportional to M_X^4. That is the reading this run supports, since the X is a vector. Why the X is unobserved rests
on its mass, and nothing in this run sets M_X: the sides give m_X = 10 sqrt2 against m_L = 6 sqrt6 (run 2575), no
large ratio. The spin does not bear on the suppression.

## Slips

- The brief said X's |f| = 5 is the largest. It is not: e and e^c have |f| = 6. The X's distinction is grade 0 with
  Y != 0, not the size of Y.
- First draft of the test held a guessed "X's left half larger" assertion before the numbers. It was removed before
  any run; the table now asserts the computed values.

## Limits

- The units are run 2571's per-tick link units. The state x + i p is not normalised, so 1/2 per hand is in those
  units and not yet in units of hbar.
- The rest frame takes out the mean drift (t / YEAR) u, the uniform path. That is a choice of frame, the natural
  one: it is the only one in which the loop closes.
- The (j_L, j_R) rule on the density reads every root (1/2, 1/2) (P2). It is the parts' hands (P5) that separate a
  vector from a scalar, and the rest loop's size (P7) that separates the gauge bosons' unit.
- Hands come from the Z5 grade (CRY-NEW-45). That the grade's sign is the walk's hand is the package's labelling,
  adopted there.
