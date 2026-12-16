# Run 2733: meetings make the gas a fluid?

Test-driven physics: the targets come first as tests (src/python/physics/tests/modem/test_meeting_fluid.py), each a
textbook law with its source, seen red, then the physics goes into the package (a new module
physics.modem.meeting_fluid). e8.bracket, modem.fluid, modem.screen, machine.tick are read, not edited. No scripts
here; the tests are the run.

Run 2732 (CRY-NEW-528) found the holon net's free hop gives on the screen a free gas: count and momentum kept in the
far view, the null energy condition reached, but no pressure (Pi/rho eigenvalues 23/9000 and 30/9000), no sound, no
Euler closure, no viscosity, because the hop has no meetings. Its lead: the bracket's two-body meeting (run 2727,
e8.bracket: Omega the split Casimir, U = exp(i theta Omega), unitary, CPT-whole, keeps the weight, period a day).

## Searched first

The coordinator (brief): `fluid pressure sound viscosity` (CRY-NEW-528 run 2732; CRY-NEW-507 the compact star's
perfect fluid put in as the textbook's form; CRY-930; CRY-NEW-524 run 2727's meetings from the bracket; archive
CRY-454, 445, 442) and `meeting collision equilibrium Boltzmann` (CRY-NEW-515 one arrow from the beginning; CRY-NEW-516;
CRY-NEW-509; CRY-2054 firings mix a crowded plate back to equal weight; CRY-2055; CRY-2050; CRY-2045 equal weight the
plate's invariant measure (Liouville); CRY-1832; CRY-1207 an arrow from a record that only gains; CRY-858 one
temperature 1/T = ln(alpha/omega)).
Mine, other words: `registry.py find kinetic H-theorem entropy relaxation`: CRY-175 and CRY-142 (H-theorems for a
put-in FCC12 Markov chain and a Kac ensemble, archived as top-down targets, not on the package's objects), CRY-479,
CRY-133 (archive). `registry.py find Boltzmann molecular chaos lattice gas`: CRY-1375 (radiation pressure P = rho/3
exact on the four tetrahedral null links, 0.316 to 0.331 for the BCC walk: the radiation equation of state on E12's
net, not on the screen), CRY-111 (Tolman). `seen.py split Casimir two-body`: CRY-NEW-524 and the nucleus records
(pair steps), nothing on a gas.

What is new relative to them: run 2727 built the meeting on the weight-nought pairs only (304 states) and asked what it
does to one pair; no record lets the meeting act in a gas, and no record has a collision operator built from E8's
bracket. CRY-2054 mixes a plate to equal weight with 'passing the bit', not with the bracket; CRY-175/142 are put-in
chains. Here: the meeting on every pair (all 248^2 states, by weight block), in a gas, with Boltzmann's count.

## The setting (how the meeting enters the gas)

    A chronon's state is a vector of g = E8 (248): a root vector E_a (on an edge) or, after a meeting, a Cartan
    vector (no edge: weight nought). Two chronons on one holon at one tick meet by U = exp(i theta Omega) on g (x) g,
    Omega = sum (.|.)^-1_(mu nu) ad b_mu (x) ad b_nu / (2 h^v) (bracket.py's normalisation), block by weight.
    The edge is read after the meeting (a body is never in two places): the state is dephased by weight in each slot.
    Boltzmann's count (Stosszahlansatz, Boltzmann 1872): the partner is drawn from the holon's one-body state
    sigma, every chronon meets once a tick (the dense gas: run 2732's gas at rest has 79 per cent of its chronons
    sharing a holon at every tick). So sigma -> Phi(sigma) = sym. marginal of D[U (sigma (x) sigma) U^+] / Tr sigma.
    Then the tick: x -> x + k(w a) a, a -> w a (HolonNet's rules, the machine's 'bit' first); a Cartan chronon stays,
    its vector turned by w.
    theta: the bracket does not fix it. The run reads it as one full turn a tick (U = exp(2 pi i Omega): with it the
    meeting's period is the day, run 2727), and every test that should not depend on it is run at theta = 0.3, 1.7,
    one turn and seven turns. The transport numbers that do depend on it are reported against it.
    The far view: linear response, a perturbation e^(i K.x) of the uniform 8D gas with K = P^T kappa on the screen;
    M(kappa) = hop(kappa) o turn o Phi'(sigma_eq), 304 x 304 (240 root populations, 64 Cartan entries).

## Looked at before the predictions (disclosed)

Scratch computations (not kept): the tick turns the screen by 72 degrees a tick (P w = R P, R a fifth of a turn); w's
still line P1 has dimension 1 (in V_4), P2 1, P3 2, P5 4. The weight blocks of g (x) g: 304 (weight nought), 72 (a
root: 56 root pairs + 16 with a Cartan vector), 14 (norm 4), 2 (norm 6: (a, b), (b, a)), 1 (norm 8). At theta one
turn a pair with <a, b> = -2, -1, 0 stays as it was with 0.705, 0.782, 0.887 and goes into Cartan states with 0.032,
0.032, 0 (theta 0.3: 0.9985, 0.9992, 0.9997 stay). Pairs with <a, b> >= 1 only exchange (no change of the multiset).

## Predictions (written before the tests ran)

1. Count: kept exactly by the meetings (Phi keeps Tr sigma) and so in the far view: GREEN.
2. Weight: kept exactly by the meetings, at every theta: green guard. But the screen momentum g = sum sigma(a) P a is
   turned by the tick by 72 degrees a tick (R g): a homogeneous flowing gas does NOT keep its screen momentum tick
   by tick: expected failure (it returns every five ticks). The textbook reading would be a uniform field turning
   the flow (Larmor), not a target.
3. The meetings' equilibrium is sigma = 1/248 on every state (including 8/248 = 1/31 of the chronons as Cartan
   states, edgeless); the fixed points of Phi are the Gibbs family exp(lambda . H)/Z, nine invariants (count and
   the 8 weights), no more.
4. Pascal at rest under the machine's rule ('bit'): FAILS. Pi/rho = sum_a k(w a) (P a)(P a)^T / 248, eigenvalues
   about 240/248 of run 2732's per-tick hop flux (0.10 and 0.13): about 0.097 and 0.126. Under 'every' it is exactly
   isotropic, 240/248 x 1/4 = 15/62 (Hermann): a guard.
5. Euler's closure in the flowing Gibbs gas under 'bit': fails (the rest part is not one pressure).
6. H-theorem (Boltzmann 1872): GREEN at every theta. The entropy of sigma rises monotonically to ln 248 from a
   far start (unitarity, dephasing and subadditivity make it a theorem: S(Phi(sigma)) >= S(sigma)).
7. Sound on the screen: NO travelling density wave at any theta: the density's current couples to the screen
   momentum, which the tick turns a fifth of a turn a tick; the slow density mode is diffusive (its phase not
   linear in kappa). Expected failure.
8. Shear on the screen: the in-plane transverse momentum turns with the tick: no slow in-plane shear mode. But the
   momentum along w's still line P1 (8D, out of the screen, in V_4) is conserved by meetings AND tick: with kappa on
   the screen it is a transverse momentum, so I predict ONE diffusive shear mode, 1 - |lambda| = nu kappa^2, with
   nu depending on theta (smaller theta, fewer meetings that change roots, larger nu). Whether that counts as the
   target's shear wave: it is transverse momentum decaying as exp(-nu k^2 t), the textbook's definition (LL sec. 15).
   eta/s against KSS needs eta and s in units with hbar = 1: not built here; stays an expected failure.

## Results (computed; tests/modem/test_meeting_fluid.py: 12 ok, 8 expected failures, about 2 minutes under load)

Red first: the module failed at import (no physics.modem.meeting_fluid). Package: a new module
physics.modem.meeting_fluid (reads e8, counts, alphabet, e8.bracket, machine.tick, modem.fluid). No Setting added or
read. tests/run_all.py runs the new module. modem.fluid, e8.bracket, machine.* untouched.

The meeting on every pair. Omega in the orthonormal frame, block by weight: 1 x 304, 240 x 72, 2160 x 14, 6720 x 2,
240 x 1 (= 248^2); the weight-nought block has bracket.py's spectrum {-1: 1, -1/2: 8, -1/5: 35, 1/30: 120, 0: 140};
every block symmetric to 4e-16, U unitary to 4e-15 at every theta tried. Phi keeps the count and the 8 weights to
1e-12 and gives a state; it commutes with C and with the turn, and T holds in its antiunitary form
Phi_-theta(sigma*) = Phi_theta(sigma)*. The linearised meeting (fast root columns) equals the slow one built input by
input to 2e-15, and is Phi's derivative to second order.

1. Continuity (LL sec. 1): REACHED. Tr Phi(sigma) = Tr sigma; <n| M(0) = <n| to 1e-12 at every theta;
   <n| M(kappa) = <n| - i kappa <j| Phi' + O(kappa^2). Held.
2. Momentum (LL sec. 7): the meetings keep all eight weights; the far view keeps ONE: the still line's,
       m_1 = sum sigma(a) <a, P1>,  w P1 = P1 (the day vector, |P1|^2 = 30, in V_4),
   kept by meetings and turn to 1e-12 (guard). The screen momentum g = sum sigma(a) P a turns by 72 degrees a tick
   (R g, the screen's fifth of a turn): expected failure, as predicted.
3. Equilibrium: equal weight on the 248 states (Phi(1/248) = 1/248 to 2e-17), so 8/248 = 1/31 of the chronons
   rest as Cartan states (0.032258 after 300 ticks from the far start). The fixed points are the Gibbs family
   exp(lambda . H)/Z exactly: the linearised meeting has eigenvalue one nine times (count + 8 weights), the next at
   |lambda| = 1 - g(theta), the relaxation gap
       g = 0.00029, 0.00904, 0.0864, 0.1455   at theta = 0.3, 1.7, one turn, seven turns
   (the mean free time 1/g: 3400, 110, 11.6, 6.9 ticks). With the turn, M(0) has on the unit circle exactly w's
   eigenvalues on the weight: 0 twice (count, P1), +-72, +-144 (P5), +-120 (P3), 180 (P2) degrees. Held.
4. Pascal at rest (LL sec. 2), machine's rule: Pi/rho = sum_a k(w a) (P a)(P a)^T / 248 has eigenvalues
       39/310 = 0.125806 and 3/31 = 0.096774 (ratio 13/10),   per root 13/100 and 1/10,
   axes at 54 and 144 degrees. Expected failure. Predicted 0.126 and 0.097: held. Under 'every': 15/62 on both axes
   (Hermann; guard).
5. Euler's closure (LL sec. 7) in the flowing Gibbs gas (lambda = 0.5 x the faster axis): Pi/rho - u u has eigenvalues
   0.096671 and 0.128419: expected failure. Held. (Under 'every': 0.23818 and 0.24068, isotropic to 1 per cent only.)
6. H-theorem (Boltzmann 1872; Pauli 1928): REACHED. From six roots (S = ln 6 = 1.7918) the entropy never falls at
   any theta and at theta one turn reaches ln 248 = 5.513429 within 1e-6 at tick 85 (S = 2.567, 4.099, 4.903, 5.398,
   5.5129 at ticks 1, 5, 10, 20, 50); after 40 ticks 1.956 at theta 0.3 and 4.005 at 1.7. Held.
7. Sound (LL secs. 64, 134): the far view's two slow fields are the count n and the still line's momentum m_1. Their
   linear equations from the equilibrium's counts,
       dn/dt + i kappa.V m = 0,   dm/dt + i kappa.V n = 0,   V = <p1 v> / sqrt(<p1^2>),   |V|^2 = 9/31000,
   (p1 = <a, P1 unit>, v = P d(a) the screen hop, averages at equal weight) give a damped wave
       omega = +- |kappa.V| - i Gamma kappa^2,   |V| = 3/sqrt(31000) = 0.017039 a tick,
   V along the faster stress axis (54 degrees): the slowest pair of M(kappa) travels at |kappa^.V| to 1 per cent
   along the axis (0.01703), along x (0.01001 = V_x) and at nought across, at every theta (long waves, kappa scaled by
   g). Gamma = 0.0346 along the axis at theta one turn. NOT sound: it travels at c_s = sqrt(dp/drho) = 0.3547 nowhere,
   is not isotropic, and c_s/c = 0.2948, 0.2586 (c = the fastest hop, 1.2030) is not 1/sqrt2. Expected failures.
   Prediction 7 FAILED in its mechanism: I predicted no travelling density wave (the screen momentum turns); a wave
   does travel, carried by the still line's momentum, which the screen hop's bit correlates with the screen
   direction (V = 0 under 'every').
8. Shear (LL sec. 15): no in-plane shear mode (the in-plane momentum turns): expected failure, held. The still line's
   momentum, transverse to every kappa on the screen: across the axis it decays without travelling, one nu,
       nu = 3.8e-5, 0.0012128, 0.011975, 0.019307   at theta = 0.3, 1.7, one turn, seven turns
   (0.3 at the float's resolution, not in the test); along the axis it is the wave of 7. So the target (a diffusive
   transverse mode for every long wave) is an expected failure; across the axis the shear viscosity is defined.
   Prediction 8 FAILED twice: the still line's momentum is a shear mode only across the axis, and nu RISES with
   theta (I predicted it falls: more meetings, shorter free path, less viscosity is the dilute-gas rule; here the
   carriers of m_1 hardly move across the axis between meetings, and the meetings are what move it).
   The density across the axis diffuses with D = 0.0470 (theta one turn). Under 'every' the density does not spread
   at all to order kappa^2 ((1 - |lambda|)/kappa^2 = 1.6e-8 at kappa = 0.005: chronons circle pentagons on the
   screen, five hops closing, and the meetings keep the pentagons' centres' sum), nu = 0.0138.
9. eta/s against KSS: not built (eta and s in units with hbar = k_B = 1 need the reading of a chronon's momentum and
   a tick's action): expected failure.

Run 2732's expected failures: none turns green (modem.fluid untouched; its free gas is what it was).

What it says. The bracket's meeting is a good collision: it keeps count and weight, is CPT-whole in the gas, and
drives any state to Gibbs's equilibrium with the entropy rising (the H-theorem, a theorem here: unitarity, the reading
by weight, subadditivity). But the far view on the screen is not a perfect fluid, for two reasons found in the
structure: (i) the tick turns the screen part of the weight by a fifth of a turn a tick, so the screen has no kept
momentum (the momentum the far view keeps is the still line's, out of the screen, in V_4); (ii) the machine's hop
reads theta, so the rest stress is not one pressure (39/310 against 3/31) and the still line's momentum is carried
across the screen along one axis only. The slow far view is two fields, n and m_1, a damped wave at 3/sqrt(31000) a
tick along the 54-degree axis and diffusion across it. A lead (not tested): a fluid needs the far view's momentum to be
the screen's; the tick keeps only P1's line; an observer whose screen turns with the tick, or a far view in V_4 along
P1, would see a different medium.

## Slips

1. Looked before predicting (disclosed above): the block census, the Cartan shares and the screen's 72 degrees.
2. The T half of the CPT guard was first written as Phi_-theta = Phi_theta; it failed on a state with complex Cartan
   coherences. Time reversal is antiunitary (Wigner): the guard now reads Phi_-theta(sigma*) = Phi_theta(sigma)*.
3. The still-line shear target as first written did not ask that the mode not travel; seen run with the wave of 7 it
   would have passed for the wrong reason along the axis. Tightened to the textbook's definition (phase under a
   hundredth of the decay) before marking it; it is an expected failure.
4. The first run fixed kappa = 0.02 at every theta; at theta = 0.3 (mean free time 3400 ticks) that wave is not long
   and the still-line test failed for that reason. kappa is now scaled by the relaxation gap (kappa l the same at every
   theta) in every linear-response test; the across-the-axis fact test leaves theta = 0.3 out (decay 4e-14 a tick, at
   the float's resolution).
5. The linearised meeting first took 30 s a theta (one input at a time); the root columns are now built at once from
   the unitaries' columns (a guard keeps the slow path on five columns).

## Limits

Boltzmann's count (molecular chaos, every chronon meets one partner a tick) and the uniform 8D gas: the run 2732 gas
on the shown holons is not simulated chronon by chronon with meetings. theta read as one turn a tick; misses checked at
four thetas. The machine's rule 'bit' for the targets; 'every' as a comparison. The far view by linear response, so
Euler's closure is read on the Gibbs states, not from a flowing simulation. No Lean, no hostile read.
