# Run 2591: the anomalous magnetic moment on the signed histories (Schwinger's alpha/(2 pi), one round)

Code: `physics.particles.anomalous_moment` (wraps `physics.particles.feynman`, not edited), test
`physics/tests/particles/test_anomalous_moment.py`.

## Searched first

`registry.py find anomalous moment` (1: CRY-NEW-341, the Lamb shift, where the 3/8 of the anomalous moment is put in),
`find g-2` (4 hits on the words, none on the moment: CRY-647, CRY-709, CRY-2024, CRY-2025), `find Schwinger` (2:
CRY-448, a parked top-down archive; CRY-666, the walk's pair creation in a field, the Schwinger exponent; neither the
moment), `find histories corners` (0), `find magnetic moment` (0); `seen.py anomalous moment` (only CRY-NEW-341 and run
2467), `seen.py Schwinger alpha 2 pi` (0), `seen.py signed histories photon` (0). In the package: `modem.walk_spin`
(run 2573) has the walk's Gordon split, sum x x j = 2 S/tan m, g = 2 (`gordon_ratio`); `modem.angular_momentum` (run
2571) the screen's turn of a root (`screen_spin`); `light` (run 2275) the photon as six pairs of a root with its
opposite (five chronons, the e^c roots, weight 1/6, and the W root, weight 1/2); `particles.feynman` (runs 2282, 2313)
the signed histories with the lifted tick of order 30.

New relative to these: no record or module computes a moment beyond g = 2; nothing inserts an external field into the
histories; nothing sends the photon's roots round a loop.

## The constructions (fixed in the test before any comparison)

A line is a charged lepton root a: the five right singlets e and the ten L of charge -1. It ticks with the lifted tick
S (order 30) and may take one corner a tick, g eps(a, h), as `feynman.histories`. An external field acts at one tick
by a diagonal insertion X on the line's root at that tick. Two insertions:

    the charge   Q(a) = (1/6) sum_i <chi_i, a> + (1/2) <u2, a>       (light.light_charge: the photon's Cartan element)
    the turn     J(a) = sigma(a), the screen's turn of the root     (modem.angular_momentum.screen_spin, run 2571)
                 J_theta(a) = <a, theta>/2, E9's theta su(2)        (second turn, walk_spin item 4)

The insertion amplitude of a line over N ticks, k corners, is

    A_X^(k)(N) = sum over histories a -> a with k corners of  amp(history) x sum_(t=0)^(N-1) X(line at t)

computed as sum_t row_(N-t) X col_t, the matrix power of (1 + g C) S cut by order, never history by history. The
g-factor is the walk's Dirac value times the loop's change of the turn's coupling relative to the charge's:

    g(g_c) = g_Dirac x [A_J(g_c)/A_J^(0)] / [A_Q(g_c)/A_Q^(0)],     a = g/2 - 1 = sum_k a_k g_c^k

The return amplitude (the self-energy, the wave function's renormalization) cancels in the ratio, as Ward's identity
makes it cancel in QED: only the time the line spends as another root while the field acts moves a.

Two photons:
- (P1) the photon as its Cartan element: the corner keeps the root and multiplies it by Q(a), [h_q, E_a] = Q(a) E_a;
- (P2) the photon's twelve roots: +-chi_1..+-chi_5 and +-u2 stand, each corner g eps(a, h) with amplitude one (the
  set is closed under the tick: W chi_k = chi_(k+1), W u2 = -u2). A loop emits beta and takes back -beta.

Coupling: the corner's amplitude squared g_c^2 is read as the fine-structure constant, alpha = g_c^2 (one meeting a
pair of corners), once with the measured alpha (physics.codata) and once with the hinge's 1/128 (modem.tick_laws).
Choices of this construction, for the ledger (not in config; the brief forbids config edits): the photon's twelve
roots at amplitude one, the screen's turn as the spin, alpha = g_c^2, the day N = 30 as the loop's window.

Textbook series, compared only, never an input: a_e = (1/2)(alpha/pi) - 0.328478965...(alpha/pi)^2 + ...;
the first term J. Schwinger, Phys. Rev. 73, 416 (1948); the second A. Petermann, Helv. Phys. Acta 30, 407 (1957) and
C. M. Sommerfield, Phys. Rev. 107, 328 (1957), in closed form 197/144 + pi^2/12 - (pi^2/2) ln 2 + (3/4) zeta(3).
So the coefficients of alpha and alpha^2 are 1/(2 pi) = 0.159155 and -0.328479/pi^2 = -0.033282.

## Predictions (written before computing)

1. At zero corners the walk's Dirac table gives g = 2 (Gordon's split), within the finite difference (1e-6).
2. (P1) A photon that keeps the root gives a = 0 at every order, exactly: its corners factor out of both insertions.
3. (P2) Odd orders vanish (every photon root moves the charge by one, so a return needs as many up as down).
4. (P2) a_2 is a non-zero rational (exact integers over a day), of size 0.01 to 10; it is not 1/(2 pi), which is
   transcendental: the sum over a finite day cannot give a pi. Where a 2 pi could come from is the modem's turn (a
   coupling counted in full turns); the sum itself will not supply it.
5. (P2) a_2 grows with the window: the loop's two corners are free in time, a_2(2 days)/a_2(1 day) between 2 and 8;
   the machine's loop is a rate per tick, not a constant, unless the signs cancel it.
6. a_4 has no relation to -0.033282 beyond sign (a guess: negative, half a chance).
7. Counts: returning histories with two corners in the hundreds to thousands a day, with four in 1e5 to 1e6; the
   matrix power costs N (k + 1) products with a 240 x 240 sparse table.

## Order kept

The construction tests (the Dirac value, the lines and their return, the photon's twelve roots and their weights, the
insertion against `feynman.returns`, the turn on each orbit, the Cartan photon) were written first and seen red
(ImportError), then the module; they passed before any coefficient was compared. One construction test was corrected
on first run: the screen's turn on L(-1) is -1/8 on five roots and -17/40 on the other five, not -1/8 on all (slip in
the test, from looking at one root). The tests of what was found (the last six) were written after computing and state
the values found.

## Results (computed exactly, `physics.particles.anomalous_moment`; every value is asserted in the test)

1. g at zero corners: the walk's Gordon split gives g = 2 (2 x gordon_ratio(m) = 2 to 4e-7 at m = 0.1, 0.3, 0.6, the
   finite difference's error). Prediction 1 held.
2. (P1) The Cartan photon: a = 0 at every order through four, both turns, e and L. The corner keeps the root, so
   A_X(g_c) = prod_t (1 + g_c Q(a_t)) A_X^(0) for both insertions and the ratio is one. Prediction 2 held. An abelian
   photon that never changes the root cannot move g: the moment needs the photon's roots.
3. (P2) The photon's twelve roots. Odd orders vanish (prediction 3 held). With alpha = g_c^2,

       a = a_2 alpha + a_4 alpha^2 + ...

   | line | turn | a_2 | a_4 (one day) | a_4 with the window |
   |---|---|---|---|---|
   | e, all five families | E9's theta | 8/5 | -196/25, -227/50, -17/50, -246/25, -296/25 | the same at 1, 2, 4 days |
   | L(-1), all ten | E9's theta | -18/5 | -2596/25 ... -1771/25 | grows by -72 a day |
   | e | screen | 17, 9, 17, 11, 11 | -1644/5, -196, -1644/5, -974/5, -974/5 | changes |
   | L(-1) | screen | 384/25, 132/17, 264/25, 64/17, ... | mixed signs | changes |

   - a_2 does not depend on the window: 8/5 at N = 10, 20, 30, 60 (and 90, 120) ticks. Prediction 5 FAILED: the
     one-loop term is a constant of the loop, not a rate; the loops that move the turn close within the window.
   - With theta's turn the one-loop term is the same for all five families (8/5 on e, -18/5 on L): the universality of
     Schwinger's term (electron and muon alike at order alpha). The screen's turn breaks it (17, 9, 17, 11, 11).
   - a_4 with theta's turn on e has converged by one day and differs by family, as QED's alpha^2 term carries the
     mass ratios of the other leptons (there the differences are small; here they are a factor 35).
4. Against Schwinger (theta's turn, e): a_2 = 8/5 against 1/(2 pi) = 0.159155, a factor 16 pi/5 = 10.05 too large; the
   screen's turn (mean 13) a factor 81.7. Through two loops with CODATA's alpha, a_e = 9.52 to 10.05 times the measured
   1.159652e-3 (the muon's 1.165921e-3: 9.47 to 10.00 times); with the hinge's alpha = 1/128, 10.16 to 10.76 times.
   Prediction 4 held: a_2 is rational and is no 1/(2 pi).
5. Against Petermann (alpha^2 coefficient -0.033282): a_4 negative on all five families (the sign held, prediction 6),
   10 to 356 times larger.
6. The cost: single histories over a day with k = 0..6 corners of the photon's roots, back to the electron root:
   1, 0, 1740, 0, 548100, 0, 66502800 (the L root: 1, 0, 1740, 0, 931770, 0, 219696750); ending anywhere 1, 120, 3480,
   129920, 1753920, 36481536, 304012800; the vertex multiplies each by the 30 insertion ticks. The matrix power needs
   2 x 30 x (k + 1) products of a 240-vector with the step's tables: 300 through k = 4, against 1.6e7 single insertion
   histories (548100 x 30) at k = 4 alone. Prediction 7 held.

## The 2 pi

The machine's one-loop coefficient is a rational, 8/5: a finite signed sum over a day cannot produce 1/(2 pi). The
owner's rule says a 2 pi that is one full turn is the model's unit; the modem's projection as it stands reads the
coupling g_c^2 as alpha with no turn in it, so it supplies no 1/(2 pi) here. A turn read as the coupling's unit would
enter as (2 pi)^2 per pair of corners (an angle squared), the wrong power; one 1/(2 pi) needs the pair of corners read
as a share of one full turn, which nothing in the package does yet.

A guide, found after computing and not used: a_2/10 = 4/25 = 0.16 is 0.53 per cent above 1/(2 pi), i.e. pi read as
25/8, and 10 is the hour and the electron root's tick orbit. Reading the coupling per corner pair as alpha/10 would be a
put-in made to fit; it is not made. Kept as a lead.

## Limits and open

- Choices of the construction, for the ledger (no config edit in this run): the photon's twelve roots standing at
  amplitude one (not the Cartan weights 1/6 and 1/2: weighted corners are the next construction), the turn (theta's
  or the screen's), alpha = g_c^2, the day as the window. Each is a candidate put-in, to be entered with its price.
- The external field is a diagonal insertion at one tick; a field with its own roots (the turn as a root's su(2) that
  changes the line) was not built.
- The physical electron mixes e and L by the Higgs corners; the lines here are e and L apart (8/5 and -18/5 at one
  loop). The mixed line with the Higgs and the photon standing together is the next round.
- Why the one-loop sum closes within an hour (the loops' lengths and signs) is open; the L line's a_4 grows by -72 a
  day, so two loops on L are a rate.
- Registration: the module reads the modem and light, so `sides.py` needs "physics.particles.anomalous_moment":
  "application" (checked: test_sides passes with it) and `run_all.py` the test; both left to the coordinator.

## Tests run

test_anomalous_moment (12 tests, 10 s), test_numbers (ok), test_config (ok); test_sides fails until the registration
above is made (passes with it).
