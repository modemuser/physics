# Run 2583: guessing the universal mass law for the particles, and the Higgs from it

Guessing mode (the owner: "the universal mass law for our particles", and the Higgs from it). Exploring is free; a
guess is a guide and is said to be one; every family of guesses is counted with its chance. Code:
`physics.particles.mass_law_guesses`, test `physics/tests/particles/test_mass_law_guesses.py`.

## Searched first

`registry.py find Higgs mass` (1067 records hold half the words: too wide), `find mass law` (1341, too wide),
`find Higgs quartic` (254; the relevant: CRY-156, CRY-352, CRY-353 open targets, the Higgs, m_H/m_Z, lambda_H and
v/M_Pl; CRY-457 a Lean showcase of E8's Yang-Mills quartic templates, labels only; CRY-1013: E8's tree Yang-Mills
quartic on the Higgs-shaped roots has its minimum at 1/4 in both readings, neither 2/9 nor 1/9), `find Higgs radial`,
`find Higgs v/2`, `find universal mass`, `find neutrino mass prediction`, `find X mass leptoquark` (0 each);
`seen.py Higgs` (the docs list CRY-156, CRY-352, CRY-353 open), `seen.py neutrino mass` (CRY-349 open, H-049 hollow),
`seen.py leptoquark mass` (0). And the run notes of runs 2570, 2575, 2576. What stands and is not repeated:

- Run 2570 (CRY-NEW-384): sides by kind, m = 2 sqrt(E_e E_o) a root; the W root (15, 15) the heaviest kind, so no
  single root stands above it; the Higgs guides m_H = v/2 (-1.6 per cent), m_W^2 + m_Z^2 + m_H^2 = v^2/2 (+0.39 per
  cent, measured masses on both sides), with the top = v^2 (-0.66 per cent); the quark triples' (r, delta) at the
  quoted scales and at one scale (one-loop running, the package's alpha_s = 1/10 read at m_Z).
- Run 2575 (CRY-NEW-387): sides are quadratic forms, m^2 = E^2 - D^2; parts (free) and whole (fused) rules; fusing
  binds on every root sum; the proton whole (24, 27), parts (28, 29).
- Run 2576: the Dirac table's joined pairs fused: leptons (9, 18), |u| = 1/3, delta = 2/9 (hit); up (21, 26), down
  (25, 26), delta near 1/4 (misses by 2.4 and 4.1 times); no pair of two roots reaches the quarks' small angles.
- In the package: m_W from Fermi's constant with alpha_W = 1/30 (within 1.5 per cent), m_Z = m_W/cos theta_W with
  sin^2 theta_W = 15/64 at the hinge (within 1 per cent), m_W/m_Z = 7/8; the lepton ratios from Koide at 2/9;
  alpha_em = 1/128 at the hinge; the X roots' mass where alpha_2 = alpha_3 meet (modem.unification, the proton's
  lifetime above the limit) and where alpha_1 = alpha_2 meet (excluded by the proton).

New here: the Higgs scored against all the structure's candidates in one table with a count; uniform mass forms for
all measured particles with one scale, scored by the rms of the log-masses; the best form's predictions for the
neutrinos and the X.

## Predictions (written before any number of this run was computed by code)

Honesty note: while planning, one candidate was worked by hand before these lines (the sum rule below with the
package's own W and Z and the top's Yukawa 1); it came out near 125.2 GeV. That number is a finding of the planning,
not a blind prediction, and its family is counted with every other candidate.

P1. Higgs-shaped roots fused (neutral L with neutral L, with neutral Lbar, with its opposite): the opposite gives the
    zero vector (massless); every other fused pair lies at or below the W root on m = 2 sqrt(E_e E_o) when the parts
    are two L roots (E <= 30 for free parts, binding for fused). Predicted: m_H/m_W from any such pair between 0.5
    and 1.2, against the measured 1.56: no hit. The parts rule of two L roots gives m near the W (m^2 = 900 - D^2).
P2. The radial mode m_H^2 = 2 lambda v^2: measured lambda = 0.129. In the vocabulary (the four angles per tick 1/4,
    90/361, 6/25, 2/9; 15/64; 3/8; the couplings 1/30, 1/10, 1/128) with the factors 1/2, 1, 2: the hit is
    lambda = (1/4)/2 = 1/8 (m_H = v/2, -1.6 per cent, outside 1 per cent). Predicted: no candidate within 1 per cent;
    1/8 the nearest. Chance of a 1 per cent hit among about 30 candidates on a log-range of two decades: about 30
    per cent, so a hit would be weak.
P3. The sum rule m_W^2 + m_Z^2 + m_H^2 + m_t^2 = v^2 with the package's m_W, m_Z (alpha_W = 1/30, cos^2 = 49/64)
    and the top's Yukawa 1 (m_t = v/sqrt2): m_H near 125.2 GeV (by hand, above), within one PDG error of the Higgs.
    The same with the measured top: m_H near 123 GeV (-1.5 per cent). The weights (the bosons half, the top half)
    are not fixed by the structure; whether a root count gives the half is tested (the share of the gauge roots in
    the 240 is not a half; predicted: no root count gives exactly 1/2 for the bosons, so the half stays a guide).
P4. Ratios m_H/m_Z, m_H/m_W, m_H/m_t (measured 1.373, 1.557, 0.725) against the structure's numbers: no hit within
    0.5 per cent except by chance (expected hits about 0.3).
P5. Uniform forms for all (e, mu, tau, u, d, s, c, b, t at one scale; W, Z, H, proton): m = M g h with g from the
    fused pair's sides (sqrt(E_e E_o), E, |D|) and h Koide's ring factor at (delta = alpha omega of the fused pair,
    r = 1): the leptons fit, the quarks miss by orders of magnitude (the light quarks are 1e-5 of the top, the rule
    gives 4e-5 and 2.5e-5 but the middle ones are 13 and 3 times off). Predicted rms of log10 m: about 1 (a factor
    10) for every form; none below 0.5. g changes the masses between sectors by at most a factor 2 to 10 (sides 9
    to 51), so g cannot carry the up/down/lepton scales (m_t/m_tau = 97).
P6. The best uniform form's neutrinos: the ring|L(0) Dirac pair fused gives a delta near a quarter (like the quarks);
    with r = 1 the neutrino ratios are lepton-like (m_1/m_3 small, m_2/m_3 about 0.06), so Delta m^2_21/Delta m^2_31
    about 0.004, against the measured 0.03: a miss. The Dirac scale of the uniform form puts the neutrinos at MeV
    to GeV: broken by the cosmological and beta-decay limits; only a seesaw saves it (the package's seesaw has a free
    weight G).
P7. The X: on any uniform form with one scale set by the W, the X root (10, 5), m = 10 sqrt2 = 14.1 against the W's
    30, puts m_X near 38 GeV: excluded (a leptoquark gauge boson that light makes the proton decay at once). The
    package's own X mass is the meeting of alpha_2 and alpha_3 (modem.unification), far above.

## Results (computed, `physics.particles.mass_law_guesses`; every value below is asserted in the test)

Scale: v = (sqrt2 G_F)^(-1/2) = 246.2197 GeV (CODATA's G_F). The package's bosons: m_W = v sqrt(pi alpha_W) =
79.678 GeV (alpha_W = 1/30), m_Z = m_W/(7/8) = 91.060 GeV. Measured lambda = m_H^2/(2 v^2) = 0.1291.

### 1. The Higgs

**Roots.** Every ordered pair of distinct Higgs-shaped roots (10 neutral L = H_d, 10 neutral Lbar = H_u), sum
neutral:

| pair | <a, b> | fused sides | E, D | m/m_W(root) | count |
|---|---|---|---|---|---|
| H_d + H_d (or H_u + H_u) | 1 | (30, 18) | 48, 12 | sqrt(12/5) = 1.5492 | 60 + 60 |
| H_d + H_d (or H_u + H_u) | 0 | (24, 12) | 36, 12 | sqrt(32/25) = 1.1314 | 30 + 30 |
| H_d + H_u | 0 | (12, 12) | 24, 0 | 0.8 | 60 |
| H_d + H_u | -1 | (6, 6) | 12, 0 | 0.4 | 120 |
| H_d + H_u = 0 (a root with its opposite) | -2 | (0, 0) | 0 | 0 | 20 |
| any pair, free parts | | (18, 12) | 30, 6 | sqrt(24/25) = 0.9798 | all |

The Higgs pair: two Higgs-shaped roots of one hand that differ by a root (<a, b> = 1), fused:

$$ \mathrm{sides}=(30,18),\quad E=48,\ D=12,\quad u=\tfrac14,\quad \alpha\omega=\tfrac{1-u^2}{4}=\tfrac{15}{64}=\sin^2\theta_W^{\rm hinge},
   \quad \frac{m_H^2}{m_W^2}=\frac{E^2-D^2}{30^2}=\frac{2160}{900}=\frac{12}{5}. $$

So the Higgs pair sits at the hinge's own u = 1/4 (the u where the package reads 15/64 and 1/128): a shape to point
out. m_H = sqrt(12/5) m_W = 124.50 GeV on the measured W (-0.51 per cent, -5.7 Higgs errors; the ratio m_H/m_W is
measured to 0.09 per cent, so the miss is 5.6 of its errors); 123.44 GeV on the package's W (-1.35 per cent).
In the SM's terms m_H^2/m_W^2 = 8 lambda/g^2, so lambda = (12/5) pi alpha_W/2 = pi/25 = 0.1257 (-2.7 per cent).

**Radial**, m_H^2 = 2 lambda v^2, lambda = f x, f in {1/2, 1, 2}, x in the vocabulary {alpha omega(u) at u = 0,
1/19, 1/5, 1/3: 1/4, 90/361, 6/25, 2/9; sin^2 theta_W = 15/64 at the hinge; the hinge's shares alpha = 3/8,
omega = 5/8; alpha_W = 1/30, alpha_s = 1/10, alpha_em = 1/128}: 30 candidates, no hit within 1 per cent. Best
lambda = (1/4)/2 = 1/8, m_H = v/2 = 123.11 GeV (-1.6 per cent); then (1/19)'s 45/361 (-1.75 per cent).

**Sums** (package W and Z unless said):

| rule | m_H (GeV) | off |
|---|---|---|
| m_W^2 + m_Z^2 + m_H^2 = v^2/2 (the same as + m_t^2 = v^2 with the top's Yukawa 1) | 125.186 | +0.044 %, +0.49 Higgs errors |
| the same, measured W and Z | 124.654 | -0.38 % |
| m_W^2 + m_Z^2 + m_H^2 + m_t^2 = v^2, measured top | 127.246 | +1.7 % |
| Veltman, m_H^2 = 4 m_t^2 - 2 m_W^2 - m_Z^2 | 313.3 | +150 % |

With the package's bosons the rule reads

$$ m_H^2 = v^2\Big[\tfrac12-\pi\alpha_W\Big(1+\frac{1}{\cos^2\theta_W}\Big)\Big]
        = v^2\Big[\tfrac12-\frac{\pi}{30}\cdot\frac{113}{49}\Big],\quad m_H = 0.50843\,v = 125.19\ \mathrm{GeV}. $$

The hit rests on the package's W being 0.86 per cent low and its Z 0.14 per cent low (the rule moves m_H by about
0.4 per cent for 1 per cent in m_W); with the measured bosons it is -0.38 per cent. The half for the bosons is no root
count: the gauge kinds (W, gluon, X) hold 20/240 = 1/12 of the roots, the neutral Higgs-shaped 1/12, the doublets
L, Lbar 1/6.

**Ratios** (each root candidate read against the W root, the Z = W root/(7/8), the top's fused Dirac pair (21, 26)):
m_H/m_W: the Higgs pair, -0.51 per cent (hit, as above). m_H/m_Z: no hit; best the Higgs pair, -1.22 per cent
(sqrt(12/5) x 7/8 = 1.3555 against 1.3723). m_H/m_t: hit by the OTHER same-hand pair (24, 12), sqrt(1152/2184) =
0.7263 against 0.7254 (+0.18 per cent); the Higgs pair (30, 18) gives 0.9946 there (+37 per cent). No one pair holds
the W and the top together.

### 2. One law for all

m_i = M g(i) h(i), M fitted (one number), rms of log10(m_model/m_measured) over 13 masses (e, mu, tau pole; u, d,
s, c, b, t at the Z mass, one loop; W, Z, H, p). Sides used: leptons (18, 9), up (26, 21), down (26, 25), W
(15, 15), Z = W/cos, H the Higgs pair (30, 18), proton whole (24, 27).

| g \ h | tick (delta = alpha omega, r = 1) | hop (alpha omega/3 for quarks) | measured (delta, r) a sector |
|---|---|---|---|
| 2 sqrt(E_e E_o) | 0.939 | 1.081 | 0.945 |
| E | 0.943 | 1.082 | 0.949 |
| \|D\| | 0.940 (W, Z massless) | 0.895 (W, Z massless) | 0.852 (W, Z massless) |
| 1 | 0.953 | 1.065 | 0.955 |

Every form misses by about a decade (rms 0.85 to 1.08 in log10). The best law-like form that leaves nothing massless
is g = 2 sqrt(E_e E_o), h at delta = alpha omega, r = 1: rms 0.939, M = 3.2e-4 v. With the measured (delta, r) (h
exact inside each sector) the residual is one number a sector: leptons +0.80, up -0.78, down +0.90, W, Z, H -1.23,
proton +0.93 decades. So the sides do not carry the scales between sectors: the leptons need g 6 times smaller, the up
quarks 6 times larger, the bosons 17 times larger than the sides give; the sides span a factor 2 (E from 27 to 51)
where a factor 40 is needed between the up quarks and the leptons.

### 3. Predictions of the best law-like form (labelled, to stick our neck out; both are already broken)

- Neutrinos. The ring|L(0) Dirac table's joined pairs (60, all <a, b> = 1) fuse to (21, 18): u = 1/13,
  delta = alpha omega = 42/169 = 0.2485. On the best form the Dirac masses are 0.54 MeV, 1.15 GeV, 17.0 GeV:
  broken by the beta-decay limit 0.45 eV (PDG S066MAE). Ratios alone: (Delta m^2_21/Delta m^2_31) = 0.0046 against
  the measured 0.0301 (normal ordering): broken by a factor 6.6. Scaled to the measured Delta m^2_31 (normal
  ordering): m = 1.6e-6, 0.0034, 0.0502 eV, sum 0.054 eV; this would be the prediction if the splitting ratio held;
  it does not (m_2 = 3.4 meV against sqrt(Delta m^2_21) = 8.7 meV).
- The X root (10, 5): m_X/m_W = sqrt(200)/30 = 0.471 on the sides, 37.9 GeV on the measured W; 2.2 GeV on the best
  form's scale. Both broken: a leptoquark gauge boson that light decays the proton at once and would be seen at
  colliders. The package's own X mass is where two couplings meet: 6.0e12 GeV (alpha_1 = alpha_2, excluded by the
  proton) and 1.6e16 GeV (alpha_2 = alpha_3, above the limit). The mass law on the sides does not hold the X; the
  running does.

## The count and the chance

| family | candidates | hits (1 per cent) | chance (share of the log-domain the windows cover) |
|---|---|---|---|
| roots (= ratios m_H/m_W) | 5 | 1: the Higgs pair, -0.51 % | 6.3 % |
| radial | 30 | 0 | 17 % |
| sums | 4 | 2 (the bosons' half, package and measured bosons: one rule, two inputs) | 4.4 % |
| ratios m_H/m_Z | 5 | 0 | 6.6 % |
| ratios m_H/m_t | 5 | 1: (24, 12) on the top's pair, +0.18 % | 5.9 % |
| uniform forms | 12 | 0 below 0.5 decades | |

49 distinct Higgs candidates (the W ratios are the roots); expected hits by chance 0.40 summed over the families;
observed 3 (counting the sum rule once). Poisson at 0.40: P(3 or more) about 0.8 per cent. Against that: the sum rule
is the literature's observation (known at +0.39 per cent in run 2570 and worked by hand before these predictions), and
the m_H/m_t hit uses a different pair from the W hit; counting only the blind, self-consistent one (the Higgs pair on
the W) the chance is 6.3 per cent, and it misses by 5.6 of the ratio's errors.

## Predictions against results

P1. Failed: the fused pair of two same-hand Higgs-shaped roots with <a, b> = 1 reaches 1.549 m_W, not "at or below
    the W"; I had not thought of the fused norm-6 vector (|a + b|^2 = 6) whose E can reach 48. The parts rule's m near
    the W held (0.98).
P2. Held: no radial hit; 1/8 nearest (-1.6 per cent).
P3. Held for the bosons' half (125.19 GeV, +0.044 per cent; worked by hand before). Failed for the measured top: I
    wrote 123 GeV (-1.5 per cent), it is 127.25 GeV (+1.7 per cent): the sign by hand was wrong. No root count gives
    the half: held (1/12, 1/12, 1/6).
P4. Failed in part: two ratio hits (m_H/m_W by the Higgs pair, m_H/m_t by another pair) against about 0.2 expected.
P5. Held: rms 0.85 to 1.08; none below 0.5; g spans a factor 2 only.
P6. Held: delta = 42/169 near a quarter; splitting ratio 0.0046 (predicted about 0.004) against 0.030; Dirac masses
    MeV to GeV, broken by 0.45 eV.
P7. Held: 37.9 GeV on the W (predicted 38).

## What the values say

- The Higgs is two roots: two Higgs-shaped roots of one hand that differ by a root, fused, sit at u = 1/4, the hinge's
  u, and stand at sqrt(12/5) of the W: m_H = 124.5 GeV on the measured W (-0.51 per cent). This places the Higgs above
  the W on the holon's own mass law, which no single root can (run 2570). 60 ordered pairs of each hand do it.
- The bosons' half (m_W^2 + m_Z^2 + m_H^2 = v^2/2) gives 125.19 GeV with the package's own W and Z; the half is not a
  root count and stays a guide.
- No uniform form m = M g h with g on the sides holds the particles: every one misses by about a decade. The sides
  span a factor 2 between sectors; the measured sectors differ by factors 6 to 40. The universal law, if there is one,
  needs a sector factor the sides do not have (from the modem, the running, or the ring), and the quarks' Koide angle
  is already missed (run 2576).
- The neutrinos and the X on the uniform forms are broken by the measured limits; their predictions are not usable.

## Slips

- The first sum-rule table listed "bosons + top with the top's Yukawa 1" as a fourth candidate; it is the bosons'
  half rewritten (v^2 - v^2/2 = v^2/2). Replaced by the same rule on the measured bosons, as a check, and counted once.
- The X's sides came in both orders; the first code asked for one set and failed; now sorted.
- The first vocabulary typed the hinge's u; now read from the package (thermo.modem_information.HINGE_U).

## Limits

- One-loop running for the quarks (quark_angle), the package's alpha_s at the Z mass.
- The Higgs pair is read against the W root's 30 at tree level; no running between the sides and the measured masses.
- The window (1 per cent) and the chance as covered log-domain are this run's choices; the radial family's domain is
  narrow (all candidates between 0.0039 and 1.25 in lambda), which makes its chance high.
- Three-root Higgs candidates and the Higgs with a gauge root were not tried.

## Tests

`PYTHONPATH=. python -m physics.tests.particles.test_mass_law_guesses`: 12 ok (seen red first: ImportError).
test_numbers: ok (the hinge's u read from the package, no bare number). test_config: ok. test_sides: fails on the
reads of `physics.particles.mass_law_guesses` (codata, modem.projection, modem.unification, particles.composites,
hand_pairing, masses, quark_angle, thermo.modem_information) until it is registered (and on another agent's
angle_guesses).

## For the coordinator

- Register `"physics.particles.mass_law_guesses": "application"` in `physics/sides.py`.
- No put-in: no config Setting read or needed. ONE_PER_CENT is the comparison's window, ENTRY_TOL a numerics tolerance.
  It reads `hand_pairing._day` (a private function) for the neutrino table; a public `day()` there would be cleaner.
- Worth a record: the Higgs pair (two same-hand Higgs-shaped roots, <a, b> = 1, fused (30, 18), u = 1/4, m_H/m_W =
  sqrt(12/5), -0.51 per cent; a guide, 5.6 errors off).
