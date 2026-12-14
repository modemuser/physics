# Run 2579: the gluons put in, two ways (the running and colour), on the quarks' Koide angle

Exploring (a guess is a guide and is said to be one). The owner: the gluons through colour or the running is the
normal picture, "so it's a good guess. Let's put it in." Code: `physics.particles.quark_colour`, test
`physics/tests/particles/test_quark_colour.py`.

## Searched first

`registry.py find quark running Koide` (72 records), `find unification scale`, `find hinge scale`, `find Planck scale
quark`, `find mass ratios scale invariant`, `find colour factor Koide`; `seen.py quark running angle`. What stands and
is not repeated:

- CRY-NEW-384 (run 2570): (r, delta) of every triple from the PDG table, quoted scales and one scale (one-loop running,
  b0 = 11 - (2/3) n_f on E8's gluon roots, gamma0 = 6 C_F, the top's pole step, anchor 1/alpha_s = 10 read at m_Z);
  the one-scale ratios do not depend on which common scale (the docstring of particles.quark_angle).
- CRY-NEW-390 (run 2576): the Dirac table's joined pairs fused: leptons (9, 18), |u| = 1/3, delta = 2/9, r = 1; up
  |u| = 5/47, delta = 546/2209; down |u| = 1/51, delta = 650/2601; the colour sum (15/61, 3/73) and one gluon keep
  delta above 2/9; any fused pair has delta >= 4/25; one hop a colour (delta/3) hits the up triple at the quoted scales
  only.
- CRY-NEW-360 (run 2543): the package's own high scales: alpha_1 = alpha_2 at 432/109 turns (6e12 GeV), alpha_2 =
  alpha_3 at 120/23 turns (1.6e16 GeV), from the hinge's couplings read at m_Z (modem.unification).
- CRY-723: with the family phase counted against the body's own events all three masses slow together and their ratios
  are fixed: the same shape as below (a common factor leaves the angle).
- CRY-NEW-163: the route to 1/alpha(0) needs the top at one scale (the machine's energy, 185 GeV).

New here: (1) the angle as a function of the scale, delta(mu) and r(mu) for (u, c, t), (d, s, b) and (-d, s, b) from
2 GeV to the Planck scale, in two conventions (all six run to mu; each heavy quark held at its own mass below it), and
the crossings with the Dirac table's angles against the package's own scales; (2) the colour factors of SU(3) applied
to the Dirac table's angle, counted, at every scale and scheme; (3) the change of the heavy masses the angle would need
to reach the rule (what the running would have to do).

## Before computing: what the running can do (by hand, from the form)

Koide's form sqrt(m_k) = A (1 + r sqrt2 cos(delta + 2 pi k/3)) gives (r, delta) as functions of the ratios only: a
common factor lambda on all three masses moves A by sqrt(lambda) and leaves r and delta. QCD's mass anomalous dimension
is the same for every flavour (in MS-bar, at every order):

$$ \frac{d \ln m_q}{d \ln \mu} = -\gamma_m(\alpha_s),\quad \text{the same for } q = u, d, s, c, b, t
   \;\Rightarrow\; \frac{m_q(\mu)}{m_{q'}(\mu)} = \text{const}. $$

So at one common scale delta and r cannot run at all under the gluons, at one loop or any loop: what "moves with
scale" (85 PDG errors between the quoted set and one scale) is the convention of quoting each heavy quark at its own
mass, not a running of the angle.

## Predictions (written before any number of this run was computed)

P1. All six at one scale mu: delta and r of every triple are the same at every mu from 2 GeV to the Planck scale (to
    the bisection's rounding): up 0.06095, down 0.10481, -d 0.15923 (run 2570's one-scale values). No crossing of the
    rule's angles (546/2209, 650/2601), 1/4 or 2/9 at any scale: the package's high scales (the two meetings, the
    Planck scale) all give the one-scale value.
P2. Heavy quarks held at their own mass below it (m_q(max(mu, m_q(m_q))), u, d, s run to mu): delta moves only between
    2 GeV and m_t(m_t), monotonically, from near the quoted value (up near 0.07 to 0.08, down near 0.11) to the
    one-scale value, and is flat above m_t(m_t). No crossing of the rule's angles or of 2/9 anywhere (all >= 0.22,
    the curves stay below 0.12). The -d branch runs from near 0.166 to 0.159 and crosses 4/25 (the floor of any fused
    pair) somewhere between 2 GeV and m_t; that scale is none of the package's (a guide).
P3. Pole masses for c and b (one-loop step M = m(m)(1 + C_F alpha_s/pi)) with the top's pole: delta moves by under 0.01
    from the quoted value; no hit.
P4. Colour factors (the ratios below one of SU(3)'s invariants 1, T_F = 1/2, C_F = 4/3, C_A = 3, d_A = 8: eight values
    1/2, 3/4, 1/3, 1/8, 3/8, 1/6, 1/16, 4/9) on two bases a sector (the joined pair's angle, the colour-summed pair's
    angle): 16 candidates a sector, between 0.016 and 0.19. With windows as wide as the scheme spread (0.014 up, 0.005
    down) the chance of a hit per entry is tens of per cent: hits are expected by chance and will be counted as guides.
    Expected: up near (1/3) x the rule (0.082) and 1/3 x the colour sum (0.078) at the quoted scales; down near 4/9 x the
    rule (0.111) at the quoted scales. At one scale no candidate the structure singles out.
P5. What the running would need: to bring the one-scale up triple to delta = 546/2209 with the two lighter masses kept,
    the top must move by a large factor (of order ten), far beyond any running of ratios (the Yukawas move m_c/m_t by
    tens of per cent between m_Z and the high scales); if no top mass gives that delta, the form has no such solution.

Order kept: the predictions above were written before any number of this run was computed; the tests were then written
(red: ImportError, no module), the module after them. The values in the tests that the predictions did not state (the
crossing's place, the colour count) were filled in from the first green run, and are listed under slips where they
differ from a prediction.

## Results (computed, `physics.particles.quark_colour`; every value below is asserted in the test)

### The package's scales (MeV), and the running used

m_c(m_c) 1273, m_b(m_b) 4186, m_Z 91 188 (where the couplings are read), m_t(m_t) = M/(1 + C_F alpha_s(M)/pi) = 166 065,
the meetings of the couplings run from the hinge (modem.unification): alpha_1 = alpha_2 at 5.95e15 (5.95e12 GeV),
alpha_1 = alpha_3 at 9.05e16, alpha_2 = alpha_3 at 1.57e19, and the Planck mass 1.22e22 (CODATA). The strong coupling:

$$ \frac{1}{\alpha_s(\mu)} = \frac{\text{day}}{\text{strong\_per\_day}} + \frac{b_0(n_f)}{2\pi}\ln\frac{\mu}{m_Z},\quad
   b_0 = 11 - \tfrac23 n_f,\quad \frac{1}{\alpha_s} = 10\ (m_Z),\ 5.26\ (2\ \text{GeV}),\ 54.0\ (\text{Planck}), $$

$$ \frac{m(\mu_2)}{m(\mu_1)} = \Big(\frac{\alpha_s(\mu_2)}{\alpha_s(\mu_1)}\Big)^{\gamma_0/(2 b_0)},\quad \gamma_0 = 6 C_F = 8. $$

### (1) The running: delta(mu), r(mu) from 2 GeV to the Planck mass (400 scales and every package scale)

All six at one scale: one value at every scale, to 1e-9 (P1 held):

| branch | delta(mu), every mu | r(mu), every mu | the Dirac table's angle | rule / delta |
|---|---|---|---|---|
| (u, c, t) | 0.06095 | 1.27065 | 546/2209 = 0.24717 | 4.06 |
| (-u, c, t) | 0.06612 | 1.28221 | 546/2209 | 3.74 |
| (d, s, b) | 0.10481 | 1.10409 | 650/2601 = 0.24990 | 2.38 |
| (-d, s, b) | 0.15923 | 1.21797 | 650/2601 | 1.57 |

Each heavy quark held at its own mass below it: the angle falls monotonically from 2 GeV to its heaviest's own mass and
is the one-scale angle above (P2 held):

| branch | delta at 2 GeV -> at m_Z -> flat from | r at 2 GeV -> flat |
|---|---|---|
| (u, c, t) | 0.07367 -> 0.06212 -> 0.06095 from m_t(m_t) | 1.24484 -> 1.27065 |
| (-u, c, t) | 0.07986 -> 0.06739 -> 0.06612 from m_t(m_t) | 1.25848 -> 1.28221 |
| (d, s, b) | 0.10959 (the quoted value) -> 0.10481 from m_b(m_b) | 1.09341 -> 1.10409 |
| (-d, s, b) | 0.16617 -> 0.15923 from m_b(m_b) | 1.21131 -> 1.21797 |

Crossings, five targets a sector (the Dirac-table angle, the colour-summed angle 0.23488 up / 0.24958 down, a quarter,
the leptons' 2/9, the floor 4/25 of any fused pair), four branches, two conventions: 40 curves, one crossing. No quark
angle reaches its Dirac-table angle, the colour-summed angle, a quarter or 2/9 at any scale from 2 GeV to the Planck
mass. At every package scale above the top (the meetings, the Planck mass) the angle is the one-scale angle, under 0.7 of
the rule's.

The one crossing: (-d, s, b) held at own masses crosses 4/25 at 3.82 GeV, 0.09 e-folds below m_b(m_b). That place is
set by the end of the curve, not by the crossing: at m_b(m_b) the curve lands on the one-scale value 0.15923(58), which
is 1.33 PDG errors below 4/25 = 0.16, so a crossing can only fall next to m_b. It is run 2576's floor remark (4/25 between
the quoted and one-scale values) seen along the scale, and no pairing rule gives 4/25 to the down sector (run 2576's
down census: 1/51, 1/31, 1/39, 1/19).

The one-loop uncertainty at one scale (every conversion of a PDG mass to one scale scaled in its logarithm by
(1 +- alpha_s(2 GeV)/pi)): 0.00074 (up), 0.00079 (-u), 0.00028 (down), 0.00041 (-d). The misses are 0.186 (up) and
0.145 (down): 250 and 520 times the next loop. Two loops cannot close them, and at one common scale cannot move the
angle at all (the flavour-blind running holds at every loop); they move only the conversions into one scale, by about
this spread.

What the running would need (P5 held): with the two lighter masses kept at one scale, the one-scale angle reaches the
Dirac-table angle only if m_2/m_3 grows by

$$ k_{(u,c,t)} = 13.7,\quad k_{(-u,c,t)} = 12.1,\quad k_{(d,s,b)} = 4.65,\quad k_{(-d,s,b)} = 2.37 , $$

where the gluons give k = 1 exactly. The flavour-dependent running the package does not hold (the Yukawas, the top's
most) moves third-family ratios by tens of per cent between m_Z and the high scales: a factor 2.4 to 14 lies beyond it.

So the running reading is excluded for the gluons: the quarks' angle at the scale where the masses would be set (any
scale above the top, the package's meetings and the Planck mass included) is the one-scale angle we measure, 0.061 and
0.105, not the Dirac table's quarter. Leptons do not run under QCD, and under QED their running is the same for the
three charged leptons (one charge), so their 2/9 is scale-free in the same way: the Dirac table's angle stands for them
at every scale, and the quarks' does not at any.

### (2) Colour: SU(3)'s ratios on the Dirac table's angle

The invariants counted on E8's roots: 1, T_F = 1/2, C_F = (N^2 - 1)/(2N) = 4/3, C_A = N = 3, d_A = N^2 - 1 = 8 (N the
colour roots' count, N^2 - 1 the gluon roots plus the colour rank). Their ratios below one, each value once: 8 factors

$$ f \in \{\tfrac34, \tfrac13, \tfrac18, \tfrac12, \tfrac38, \tfrac16, \tfrac1{16}, \tfrac49\}
   = \{1/C_F,\ 1/C_A,\ 1/d_A,\ T_F,\ T_F/C_F,\ T_F/C_A,\ T_F/d_A,\ C_F/C_A\}, $$

on two bases a sector, alpha omega(5/47) = 0.24717 and alpha omega(15/61) = 0.23488 (up), alpha omega(1/51) = 0.24990
and alpha omega(3/73) = 0.24958 (down): 16 candidates a sector, 0.0147 to 0.1874.

Entries: 4 branches x 3 schemes (quoted; one scale; c and b at their one-loop pole masses 1389 and 4471 MeV, the top's
direct mass, u, d, s at 2 GeV). Two windows: wide, the larger of 2 PDG errors and the scheme spread (0.0136 up, 0.0145
-u, 0.0048 down, 0.0069 -d); narrow, the larger of 2 PDG errors and the next loop's size in that scheme (0 quoted; the
one-scale spread above; the pole step's C_F alpha_s/pi scaled by (1 +- alpha_s/pi): 0.00024 up, 0.00019 down).

| branch, scheme | delta | nearest candidate | off (PDG errors) | wide hits | narrow hits |
|---|---|---|---|---|---|
| (u, c, t) quoted | 0.07451 | (1/C_A) alpha omega(15/61) = 0.07829 | -23.2 | 1/C_A x both | - |
| (u, c, t) one scale | 0.06095 | the same | -106 | - | - |
| (u, c, t) pole | 0.07811 | the same | -1.14 | 1/C_A x both, T_F/C_F x colour sum | (1/C_A) alpha omega(15/61) |
| (-u, c, t) quoted | 0.08058 | (1/C_A) alpha omega(5/47) = 0.08239 | -11.0 | 4 | - |
| (-u, c, t) one scale | 0.06612 | (1/C_A) alpha omega(15/61) | -74 | 1 | - |
| (-u, c, t) pole | 0.08418 | (1/C_A) alpha omega(5/47) | +10.9 | 4 | - |
| (d, s, b) quoted | 0.10959 | (C_F/C_A) alpha omega(3/73) = 0.11092 | -2.18 | C_F/C_A x both | - |
| (d, s, b) one scale | 0.10481 | the same | -10.0 | - | - |
| (d, s, b) pole | 0.10573 | the same | -8.5 | - | - |
| (-d, s, b) all three | 0.159 to 0.166 | (1/C_F) alpha omega(3/73) = 0.18719 | -35 to -47 | - | - |

The count: wide window, 16 candidate hits in 6 of 12 entries, chance gives 1.47 entries (the entries are not
independent: the minus branches follow the plain ones, the schemes one another). Narrow window, 1 hit in 1 entry, chance
gives 0.20 (about 18 per cent for at least one somewhere): the up triple with c and b at their pole masses sits
0.00018 below a third of the colour-summed pair's angle,

$$ \delta_{(u,c,t)}^{\text{pole}} = 0.07811 \approx \frac{1}{C_A}\,\alpha\omega\big(\tfrac{15}{61}\big)
   = \frac13\cdot\frac{1 - (15/61)^2}{4} = \frac{874}{11163} = 0.07829 , $$

1.1 PDG errors and inside the next loop of the pole step (0.00024). A guide, counted at chance 0.2: the same factor
gives the down triple 0.0833 against its 0.1057 in that scheme (37 PDG errors off), and no colour
factor hits an up and a down branch in one scheme (`shared_factor`: none at the quoted scales, at one scale, or at the
pole masses). At one scale, where the running would set the masses, no candidate lies within 2 PDG errors and the next
loop for any branch. The down triple's nearest, (C_F/C_A) times its angle (4/9 of a quarter, 0.1109 to 0.1111), sits
2.2 PDG errors off at the quoted scales only, and 10 off at one scale.

## Predictions against results

P1. Held exactly: flat to 1e-9 at every scale, the run 2570 values; no crossing.
P2. Held: monotone, flat above the heaviest's own mass (m_b for the down triples, not m_t: the down triple has no top);
    no crossing of the rule, 2/9 or a quarter; the -d branch crosses 4/25 once. Slip: predicted at none of the package's
    scales; it falls 0.09 e-folds below m_b(m_b), forced there by the curve's end (above).
P3. Held: the pole step moves delta by 0.0036 (up) to 0.0056 (-d); no hit for down; the up triple's one narrow hit is
    in this scheme (not predicted).
P4. Held in the wide window as predicted (up near 1/3 of either base at the quoted scales, down near 4/9 x the rule at
    the quoted scales, nothing singled out at one scale); in the narrow window only the up pole entry hits.
P5. Held: factors 13.7 (up) and 4.65 (down), of the order predicted.

## What the values say

- The gluons through the running cannot carry the quark angle: a common factor on three masses leaves Koide's angle and
  amplitude, and QCD's running is a common factor at every loop. The angle "moves with scale" only through the
  convention of quoting c, b and t at their own masses, and that motion stops at the heaviest's own mass. At the
  package's high scales (the meetings, the Planck mass) the quark angles are 0.061 (up) and 0.105 (down), 4.06 and 2.38
  times below the Dirac table's. To reach it the heaviest would have to fall against the middle by 13.7 (up) and 4.65
  (down), against a factor 1 from the gluons.
- The gluons through colour: SU(3)'s ratios on the Dirac table's angle give the up triple a third (1/C_A) in the pole
  scheme to 1.1 PDG errors, and nothing that serves both sectors; at one scale nothing. With 16 candidates on 12 entries,
  one narrow hit is what chance gives at about one in five.
- So neither picture of the gluons, as tried, turns the Dirac table's quarter into the quark angles. Left: a
  flavour-dependent force on the masses (the Yukawas, the Higgs-shaped roots), or a quark mass that is not the MS-bar
  one (the pole scheme hit points there for the up sector only).

## Slips

- The crossing of 4/25 was predicted at none of the package's scales and the test first asserted more than a tenth of
  an e-fold from each; it is 0.09 e-folds from m_b(m_b), for the reason above. The test now states the place and the
  reason (the one-scale value's pull, -1.33 PDG errors).
- The first colour count counted candidates, not entries (16 hits against 1.47 expected entries); entries with a hit
  (6) and the narrow window were added after the first green run, before these notes' verdict was written.
- The grid first took m_c(m_c) = 1.27 GeV below the 2 GeV the run reads from; m_c stays a package scale, the grid
  starts at 2 GeV.

## Limits

- One loop throughout (the package's level). Two loops at one common scale leave the angle exactly (flavour-blind); they
  move the conversions into one scale by about the one-loop spread (under 0.0008), and the pole step of the charm by
  more than one loop suggests (its series converges slowly; the narrow hit in the pole scheme rests on it).
- The Yukawa running (flavour-dependent) is not in the package; the needed factors are stated instead.
- The anchor: alpha_s = strong_per_day/day read at m_Z (config "strong_reading", an interpretation). The one-scale
  angle depends on it only through the conversions (the spread above); the decoupled curve's shape between 2 GeV and
  the top depends on it more.
- Lepton running (QED, one charge for the three) is not computed: it is a common factor, as for the quarks under QCD.
- The colour alphabet is SU(3)'s five invariants and their ratios below one; products of two factors and the gluon
  fused with a pair (run 2576) are not in the count.

## Tests

`PYTHONPATH=. python -m physics.tests.particles.test_quark_colour`: 11 ok (about 10 s). test_config: 4 ok. test_numbers:
ok (no bare number in the new module). particles.test_quark_angle: ok. test_sides: fails on the four reads of
`physics.particles.quark_colour` (codata, modem.unification, particles.hand_pairing, particles.quark_angle) until it is
registered.

## For the coordinator

- Register `"physics.particles.quark_colour": "application"` in `physics/sides.py`.
- config: new borrowed laws `quark_mass_running` (gamma0 = 6 C_F, flavour-blind) and `pole_mass_step`
  (m(m) = M/(1 + C_F alpha_s/pi)), used by particles.quark_angle and particles.quark_colour; new interpretation
  `strong_reading` = "m_Z" (where the package's alpha_s is read; its value strong_per_day is already priced); added
  `particles.quark_angle` to the used_by of `spin_screening_law` and `one_loop_running` (it reads the one and runs the
  other), and `particles.quark_colour` to `one_loop_running`. particles.quark_angle now declares
  `BORROWED_LAWS = ("spin_screening_law", "one_loop_running", "quark_mass_running", "pole_mass_step")`; nothing else in
  it changed.
