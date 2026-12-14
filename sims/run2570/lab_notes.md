# Run 2570: Koide's angle for the quarks, against the holon's ladder of u

Exploring (a guess is a guide and is said to be one). Code: `physics.particles.quark_angle`, test
`physics/tests/particles/test_quark_angle.py`.

## Searched first

`registry.py find Koide quark`, `find quark masses`, `find Koide waterfall Higgs`. What stands and is not repeated:

- CRY-725: three events of two with hop share p give Q = (1 + 2p)/3; Koide's 2/3 is p = 1/2. By hand after the fact:
  Q_down near 11/15 (p = 3/5), Q_up near 8/9 (p = 5/6), scale-dependent.
- CRY-843: leptons with delta = 2/9, amplitude sqrt2: ratios within 1e-5 to 3e-5; delta = 2/9 + (2.5 +- 6.3)e-6 with A free.
- CRY-1112: a fit of both parameters at mixed scales (masses then from the PDG service): (u, c, t) A^2 = 5.2,
  delta = 0.0724 +- 0.0028; (d, s, b) A^2 = 2.93, delta = 0.1662 +- 0.0006; 2/27 = (2/9)/3 within 0.6 sigma for the up
  type, run to M_Z it becomes 0.0507 (8 sigma off). delta = 2/9 caps m_3/m_2 at 58.76 for every amplitude.
- CRY-837: named readings (hop shares 3/5, 1/2; phases 2/9, 1/9, 2/27) excluded at three scales.
- CRY-1141: sqrt(m) as one linear reading for all kinds fails; CRY-1171: on the ring of nine the phase between
  generations is three hops, 2/27 a hop.
- CRY-NEW-164: the counting of chance for a hit in a declared alphabet.

New here: (1) the parameters (r, delta) of all five triples from the package's PDG table with propagated errors, in
the package, with the quarks also run to one scale; (2) the candidates computed from the holon's own sides of the 240
roots (u = (E_e - E_o)/(E_e + E_o)), for delta AND for the amplitude (a hop share equal to a share of the holon:
r^2 = 2p, p = (1 +- u)/2); (3) the question whether a law of the package picks a u for a kind of particle; (4) the
Higgs guides.

The form: sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)), k = 0, 1, 2; Q = sum m/(sum sqrt m)^2 = (1 + r^2)/3,
so r = 1 is Q = 2/3 and r^2 = 2p. delta is read in [0, pi/3] (the heaviest at k = 0; relabelling and reflection
fold the circle onto that sixth).

## Predictions (written before any number of this run was computed)

1. Leptons: r = 1 within 1e-5, delta = 2/9 within its error (about 6e-6): the control.
2. (d, s, b) at the quoted scales: delta near 0.17, r near 1.2 (r^2 near 1.46). No delta candidate within 2 sigma
   (the candidates are near 1/4, near 3/4, or near 1/12); no r candidate (the largest is r^2 = 4/3).
3. (u, c, t) at the quoted scales: delta near 0.07, r near 1.6. delta/3 at u = 1/3 (2/27) close at the quoted scales,
   far at one common scale (delta near 0.05). r: miss.
4. The waterfall triples: (c, b, t) with r near 1 (Q near 2/3, the literature's observation), (-s, c, b) with r near 1
   when the strange root is taken negative. Their delta: no hit.
5. A law that picks u by kind: the sides of the roots will depend on the kind (they are a reading of the day on each
   root); if the lepton doublet does not sit at |u| = 1/3, the leptons' 2/9 is not picked by its own kind's u.
6. Chance of a delta hit at 2 sigma among the candidates: of order 1e-2 for the quark triples (their errors are
   percent-level), so a single hit is weak.
7. Higgs: m_H = v/2 misses by about 2 per cent; m_W^2 + m_Z^2 + m_H^2 = v^2/2 holds to about half a per cent;
   (m_W^2 + m_Z^2 + m_t^2)/2 = m_H^2 misses badly; Koide's Q of (W, Z, H) is near 1/3 (three nearby masses), not 2/3.

Note on prediction 5: the table of u by kind was computed during the search (to find the holon's u values), before
the predictions were written; it is a finding of the search, not a blind prediction.

## Results (computed, `physics.particles.quark_angle`; every number below is asserted in the test)

### The holon's ladder and the law that picks u by kind

u = (E_e - E_o)/(E_e + E_o) over the 240 roots (machine.reflect.sides): |u| in {0, 1/19, 1/5, 1/3}, angle per tick
alpha omega = (1 - u^2)/4 in {1/4, 90/361, 6/25, 2/9} (equal to observer.from_u(u).angle_per_tick).

Every root of a kind has one pair of sides up to exchange (a law of the package):

| kind | sides (E_e, E_o) | \|u\| | alpha omega | m = 2 sqrt(E_e E_o) |
|---|---|---|---|---|
| Q, Qbar (quark doublet) | (10, 9) | 1/19 | 90/361 | 6 sqrt10 |
| L, Lbar (lepton doublet) | (6, 9) | 1/5 | 6/25 | 6 sqrt6 |
| X (leptoquark gauge) | (10, 5) | 1/3 | 2/9 | 10 sqrt2 |
| u^c, u; ring | (6, 6) | 0 | 1/4 | 12 |
| d^c, d | (7, 7) | 0 | 1/4 | 14 |
| e^c, e | (3, 3) | 0 | 1/4 | 6 |
| gluon | (10, 10) | 0 | 1/4 | 20 |
| W | (15, 15) | 0 | 1/4 | 30 |

So the law by kind gives delta_lepton = 6/25 (the lepton doublet), delta_up = delta_down = 90/361 (the quark doublet).
The Dirac pair on summed sides (doublet + singlet, the mediant): u = 1/7 (leptons), 1/31 (up), 1/33 (down), angles
12/49, 240/961, 272/1089. The measured lepton delta = 2/9 is the X's u = 1/3 and NO law tried here gives it to the
leptons: the doublet's own u misses by 0.0178, the pair's by 0.0227, both thousands of the error 6.0e-6. Where Koide's
2/9 comes from on the roots: the only kind at |u| = 1/3 is the leptoquark gauge root X (12 roots). A guide for the
next run: a lepton's mass term that passes through an X (a lepton turned into a quark and back) would carry the X's
angle; untested.

### The triples (r, delta) with errors from the PDG errors

sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)), Q = (1 + r^2)/3. Quoted scales: e, mu, tau pole; u, d, s MS-bar at
2 GeV; c, b MS-bar at their own mass; t direct (taken as pole). One scale: one-loop running (b0 = 11 - (2/3) n_f from
E8's gluon roots, gamma0 = 6 C_F = 8 borrowed, top pole to m_t(m_t) = M/(1 + C_F alpha_s/pi) borrowed), anchor the
package's 1/alpha_s = day/strong_per_day = 10 read at m_Z. At m_Z: u 1.556, d 3.386, s 66.92, c 865.2, b 3273,
t 172295 MeV. "minus" = the lightest root taken negative (the second branch of the form).

| triple | scale | Q | r | delta | nearest delta candidate (pull) | nearest r (pull) |
|---|---|---|---|---|---|---|
| e, mu, tau | pole | 0.666665 | 0.999997(7) | 0.2222246(60) | 2/9 (+0.4) HIT | 1 (-0.4) HIT |
| u, c, t | quoted | 0.8488 | 1.24356(31) | 0.07451(16) | 2/27 (+2.7) | r^2 = 4/3 (+291) |
| u, c, t | one scale | 0.8715 | 1.27065(29) | 0.06095(15) | 2/27 (-88.5) | 4/3 (+399) |
| -u, c, t | quoted | 0.8599 | 1.25691(30) | 0.08058(16) | 2/25 (+3.6) | 4/3 (+336) |
| -u, c, t | one scale | 0.8814 | 1.28221(29) | 0.06612(15) | 2/27 (-53) | 4/3 (+441) |
| d, s, b | quoted | 0.73185 | 1.09341(91) | 0.10959(61) | 1/12 (+43) | 6/5 (-2.2) |
| d, s, b | one scale | 0.73967 | 1.10409(89) | 0.10481(58) | 1/12 (+37) | 6/5 (+9.7) |
| -d, s, b | quoted | 0.8224 | 1.21131(99) | 0.16617(60) | 2/9 (-94) | 4/3 (+57) |
| -d, s, b | one scale | 0.8278 | 1.21797(96) | 0.15923(58) | 2/9 (-109) | 4/3 (+66) |
| s, c, b | quoted | 0.4587 | 0.61326(76) | 0.4923(15) | 2/3 (-120) | 2/3 (-269) |
| s, c, b | one scale | 0.4679 | 0.63528(81) | 0.4465(15) | 1/4 (+130) | 2/3 (-225) |
| -s, c, b | quoted | 0.67430 | 1.01138(109) | 0.6495(11) | 2/3 (-16) | 1 (+10.4) |
| -s, c, b | one scale | 0.68337 | 1.02475(114) | 0.6099(12) | 2/3 (-49) | 1 + 1/19 (-1.1) HIT |
| c, b, t | quoted | 0.66920 | 1.00379(37) | 0.06870(19) | 2/27 (-28) | 1 (+10.3) |
| c, b, t | one scale | 0.70093 | 1.05014(36) | 0.06466(18) | 2/27 (-52) | 1 + 1/19 (+66) |

(The nearest r is written by r^2; 2/27 = alpha omega(1/3)/3, 2/25 = alpha omega(1/5)/3, 1/12 = alpha omega(0)/3,
2/3 = 3 alpha omega(1/3).)

### The count and the chance

Candidates: 12 for delta (alpha omega(u) times 1/3, 1, 3 for the four u) and 7 for r (r^2 = 1 +- u). Tests: 14
quark entries (7 triples and branches, two scales) times (12 + 7). Hit = within 2 standard deviations of the PDG
errors. Chance per entry = the share of the domain covered by the windows (delta uniform on [0, pi/3], r on
[0, sqrt2]): 0.6 to 5 per cent for delta, 0.6 to 2.3 per cent for r. Summed over the 14 entries the expected number of
hits by chance is 0.32 (delta) + 0.19 (r) = 0.51; observed: 1 (r of (-s, c, b) at one scale, chance 2.3 per cent for
that entry). The chance of at least one hit somewhere is about 40 per cent: the one hit is what chance gives. It also
leaves when the anchor moves: with the world average's stronger alpha_s at m_Z (not in the package's PDG table, used
here only to see the sensitivity) the same entry stands 4.0 sigma from 1 + 1/19.

No quark delta hits any candidate at any scale. The closest, the up triple at the quoted scales 2.7 sigma from
2/27 = (2/9)/3 (the old lead of CRY-1112), moves to 89 sigma at one scale: the scheme moves delta by 0.0136, 85 of its
PDG errors. For the quarks the scheme, not the PDG error, is the uncertainty; a pull at the quoted scales says little.
The down triple's Q = 0.73185 sits 2.2 sigma from 11/15 (r^2 = 6/5, the lepton doublet's u; the by-hand remark of
CRY-725) at the quoted scales and 9.7 sigma at one scale: a near-miss that the running removes.

No law of the package selects a candidate for a quark sector: the law by kind gives 90/361 for both quark sectors
(missed by 1000 sigma and more at every scale, both branches), and no rule tried assigns the hop, the tick or the ring
of nine to a sector.

### Third masses (Koide's r = 1, the literature's waterfall relations, quoted scales)

- tau from (e, mu): 1776.969 MeV, +0.42 sigma (the control, CRY-843).
- top from (c, b): 168.67 GeV against 172.60 +- 0.27: -14.4 sigma.
- strange from (c, b), its root negative: 84.46 MeV against 92.9 +- 0.7: -12.1 sigma.
- (-s, c) makes Q = 2/3 with no bottom at all (the quadratic has no real root).
Since no holon candidate holds for a quark sector, no quark mass law with a holon u was written, and no third quark
mass was predicted from one.

### The Higgs, guides only (v = (sqrt2 G_F)^(-1/2) = 246.2197 GeV from CODATA's G_F)

| relation | value | measured | off |
|---|---|---|---|
| m_H = v/2 | 123.11 GeV | 125.13 GeV | -1.6 % |
| m_W^2 + m_Z^2 + m_H^2 = v^2/2 | | | +0.39 % |
| m_W^2 + m_Z^2 + m_H^2 + m_t^2 = v^2 | | | -0.66 % |
| m_H^2 = (m_W^2 + m_Z^2 + m_t^2)/2 | 149.27 GeV | 125.13 GeV | +19 % |
| Koide's Q of (W, Z, H) | 0.3363 | 2/3 | three nearby masses: Q near 1/3 |
| m_H/m_W = m(L root)/m(W root) on m = 2 sqrt(E_e E_o) | sqrt216/30 = 0.490 | 1.557 | -69 % |

The holon's ladder does not place the Higgs: on m = 2 sqrt(E_e E_o) the W root (15, 15) is the heaviest kind, so no
single root stands above the W, and the Higgs-shaped (L) root stands at 0.49 of it. The sum m_W^2 + m_Z^2 + m_H^2 =
v^2/2 (0.4 per cent) is the best of the guides; it is the literature's observation that the bosons' couplings to the
Higgs add to one half (and the top's Yukawa near 1 the other half); no law of the package gives it here.

## Predictions against results

1. Held (r = 0.999997(7), delta = 0.2222246(60), 2/9 at +0.4 sigma).
2. Failed in part: I took CRY-1112's (d, s, b) figures as the all-positive branch; they are the branch with the down
   root negative (delta 0.1662, 2r^2 = 2.93, reproduced). The all-positive branch has delta = 0.110, r = 1.093. The
   misses held.
3. delta near 0.07 held (0.0745); r near 1.6 failed (1.24; CRY-1112's up amplitude A^2 = 5.2 is not reproduced by
   either branch, 2r^2 = 3.09 or 3.16; its masses were older and mixed). 2/27 "close at the quoted scales": 2.7 sigma,
   a miss at the two-sigma rule; far at one scale: held (89 sigma).
4. r near 1 for the waterfall triples held only roughly (1.0038 and 1.011, both 10 sigma from 1 at the quoted scales,
   further at one scale); no delta hit held.
5. Held (the lepton doublet is at 1/5; see the note above).
6. Held (0.6 to 5 per cent an entry).
7. Held, all four.

## Slips

- The first code for the (-s, c, b) prediction took the square root of a negative discriminant: (-s, c) cannot make
  Q = 2/3 with any third mass. Now the strange is solved from (c, b) (the smaller root), and the no-solution case is
  a test.
- The first table had only the all-positive branches; the comparison with CRY-1112 showed that its down fit was the
  other branch, so both branches are now carried for up and down.

## Limits

- One-loop running only, with the package's alpha_s = 1/10 put at m_Z: where the package reads its alpha_s is open
  (CRY-NEW-180). The one-scale numbers move with the anchor (the up triple's delta by 0.0036 between 1/alpha_s = 10 and
  the world's value); two-loop running and threshold matching would move them further. The PDG table the package holds
  has no alpha_s.
- The top's direct mass is taken as its pole mass.
- Errors are the PDG mass errors propagated linearly; the scheme spread, which is far larger for the quarks, is shown
  by the two scales and not given a number.
- The candidate set is the holon's four u with three multiples, and r^2 = 1 +- u; phases from other storeys (the
  ring of five, E12's tilt, the Coxeter boosts) were not tried.

## What this changes

- Where Koide's 2/9 comes from on the roots: u = 1/3 belongs to the leptoquark gauge roots X alone; the lepton
  doublet's own u is 1/5 (6/25). This is new (u by kind) and turns the question into: why the leptons' mass carries
  the X's u.
- The quarks' angle: delta_(u,c,t) = 0.0745 (quoted) / 0.061 (one scale), delta_(d,s,b) = 0.110 / 0.105 (all-positive
  branch), with no candidate of the holon's ladder; the earlier records' fits are reproduced or corrected (down: the
  negative branch; up: not reproduced).
- No universal mass law follows from the ladder; the Higgs is not placed by it.

## For config (not edited here)

- Borrowed laws used and not yet in config: the one-loop quark mass anomalous dimension gamma0 = 6 C_F, and the one-
  loop pole to MS-bar step m(m) = M/(1 + C_F alpha_s/pi). Both should become config Settings of kind "borrowed" with
  used_by particles.quark_angle (then the module declares them in BORROWED_LAWS).
- config "spin_screening_law" is read by particles.quark_angle.strong_b0 (a copy of modem.screening's b0, because the
  module stands on the machine's side and may not read the modem); add it to used_by, or register
  physics.particles.quark_angle as "application" in sides.py and call modem.screening.strong_b0_from_roots instead.
- The anchor (the package's alpha_s read at m_Z) is a choice of this run and would be a put-in with a price if kept.
- No candidate u is put in: none held.
