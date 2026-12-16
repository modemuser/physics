# Run 2732: the fluid in observer space

Test-driven physics: the targets come first as tests (src/python/physics/tests/modem/test_fluid.py), each a textbook
law with its source, seen red, then the physics goes into the package (a new module physics.modem.fluid: the chronon
gas on the holon net, its far view on the screen). machine.holons, e8.bracket, modem.screen, spacetime.net are read,
not edited. No scripts here; the tests are the run.

The owner, 16 Dec: "a crystal in E8, a quasi-crystal in E9, and some kind of fluid thing in observer space." Run 2727
reached the first step of the fluid: the screen's own tick keeps exactly the isotropic tensors of rank 2 and 4
(Hermann 1934; Ding et al. 1993) and the shown holons have one density area(W)/sqrt5. Now the flow.

## Searched first

The coordinator (brief): `fluid isotropic far view` (CRY-NEW-524, run 2727; CRY-NEW-507, the compact star's perfect
fluid with an equation of state from counts; CRY-1282, CRY-1284; CRY-NEW-426, Jacobson on the package's objects;
CRY-NEW-354) and `continuity sound viscosity` (CRY-1286, the walk's rate on its shell; old archive records CRY-512,
CRY-500, CRY-454, CRY-429, not to be built on).
Mine, with other words: `registry.py find hydrodynamic Euler sound pressure`: CRY-NEW-507 (the TOV interior from a
perfect fluid, P from the fermion count: a fluid put in as the textbook's form, not derived from chronons), CRY-930,
CRY-445/442 (archive). `seen.py chronon gas drift screen`: CRY-NEW-213 (the universe on E12's tick), CRY-1829 (a root's
bits g_t = f/30 + (sigma/2)(-1)^t + p3 + p5: the period-2 part is its drift; a coarse observer loses the periodic parts),
CRY-NEW-515 (coarse-grained counts on the plate rise from the source both ways), CRY-NEW-516. `registry.py find
viscosity Lorentz isotropy packet`: CRY-1806 (the walk's body: chronons carry energy and momentum, meetings carry the
stress, von Laue), CRY-1414, CRY-1412 (the anisotropy is the hop's), CRY-168 in tests/laws (the leading Lorentz
violation Delta_4 of the walk, in Lean), H-015 (the cavity anisotropy is quadratic in K), test_star's
`test_the_walks_dispersion_is_einsteins_in_the_far_view` (omega^2 = m^2 + q^2, error falling as the square).

What is new relative to them: no record coarse-grains the chronons of the holon net (machine.holons.HolonNet, run 2409)
into a density, a current and a momentum flux on the screen; CRY-NEW-507 takes the perfect fluid as given; CRY-1829
names the drift but not its far view. The dispersion's isotropy is tested already (test_star, CRY-168, H-015: not
repeated); new here is the packet, every direction, its group velocity against the law averaged over its momenta.

## The setting

    A chronon is (x, a): x in E8's lattice (a holon), a a root (its edge). A tick (HolonNet, rule r):
        x -> x + k_r(w a) a,  a -> w a,    k_bit(b) = [<b, theta> != 0],  k_signed(b) = <b, theta>,  k_every = 1.
    Over a day (w^30 = 1) a chronon moves by its day drift D(a) = sum_(t<30) k(w^(t+1) a) w^t a, the same for every
    root of a ring (D(w a) = D(a)); its far-view velocity is v(a) = P D(a)/30, P the screen part (V_(5,1)).
    Far view (coarse-grained with a kernel K_R of width R on the screen):
        rho(y) = sum_i K_R(y - X_i),  j(y) = sum_i v_i K_R(y - X_i),  Pi(y) = sum_i v_i v_i^T K_R(y - X_i).
    Targets: continuity d rho/dt + div j = 0 (LL Fluid Mechanics sec. 1); Pascal: at rest Pi = p 1 (LL sec. 2);
    momentum d g/dt + div Pi = 0 and Euler's closure Pi = p 1 + rho u u (LL sec. 7); sound c_s^2 = dp/drho (LL sec. 64),
    the radiation fluid's c/sqrt3 (LL sec. 134; c/sqrt2 in two dimensions); viscosity, a shear mode decaying as
    exp(-nu k^2 t), and the KSS bound eta/s >= 1/(4 pi) (Kovtun, Son, Starinets 2005, PRL 94, 111601,
    doi 10.1103/PhysRevLett.94.111601); Einstein's dispersion omega^2 = c^2 k^2 + m^2 in every direction (Einstein
    1905); the null energy condition T_ab k^a k^b >= 0 that Jacobson's heat flux needs (Jacobson 1995, PRL 75, 1260,
    doi 10.1103/PhysRevLett.75.1260; Hawking and Ellis 1973).

## Predictions (written before the tests ran)

A disclosure first: before writing these I ran one scratch computation (scratchpad, not kept) of the day drifts D(a)
on the screen for the three rules, to see what the gas is. It showed: under 'bit' the screen drifts lie on two
perpendicular lines (angles about 54 and -36 degrees), with mean nought; the far-view flux Sum v v^T / 240 has
eigenvalues 0.002556 and 0.003333 (23/9000 and 1/300?), the per-tick hop flux 0.10 and 0.13; under 'signed' every
drift is on one line and one way (a net current); under 'every' the drift is nought (P_1 a has no screen part) and the
per-tick hop flux is isotropic, 1/4 each way. Predictions 3 and 4 below therefore rest on that look, not on hand work.

1. Continuity: green. The count is kept tick by tick (the hop moves, never makes or loses, a chronon); the far view's
   remainder |d rho + div j| / |div j| with the mid-tick current falls as (hop/R)^2: from R = 1 to R = 4 by ten or more.
2. The count the screen shows (chronons on holons whose hidden part is in the window) is NOT kept: under 'bit' the
   drift has hidden parts, so chronons leave the window; I guess a quarter of the seen ones gone after one day and
   most after ten. Expected failure stating continuity for the seen count.
3. Pascal at rest (every holon with its 240 chronons, the machine's rule 'bit'): fails, Pi has the eigenvalues
   23/9000 and 1/300 per chronon (ratio 23/30). Expected failure. 'every' flows nowhere (a solid: every chronon closes
   its loop each day) with an isotropic per-tick flux (Hermann); 'signed' has a net current at rest.
4. Equation of state from the counts: p = rho <v_n^2>, linear in rho, so dp/drho = <v_n^2>: c_s = 0.0577 and 0.0506
   per tick along the two axes, against the front speed c = max |v| = 0.2406: c_s/c = 0.24 and 0.21, not 1/sqrt3 =
   0.577 nor 1/sqrt2 = 0.707. Expected failure for the radiation fluid's speed.
5. A density wave does not travel at c_s: with no meeting in the hop the gas streams freely, and the wave's amplitude
   is the mean of cos(k . v t) over the 240 drifts, a sum of a few cosines, not cos(c_s k t). Expected failure.
6. Momentum in the far view, d g/dt + div Pi = 0 over whole days: green (each chronon keeps its day drift).
7. Euler's closure Pi = p 1 + rho u u: expected failure (the stress is not isotropic at rest, and nothing relaxes it).
8. Viscosity: no finite shear viscosity: a shear mode of the free gas decays by phase mixing, at a time ~ 1/(k v), not
   as exp(-nu k^2 t); nu fitted at two k's differs by their ratio. Expected failure; eta/s not defined.
9. Lorentz: a packet of mean momentum q0 in any direction moves at the law's velocity q/sqrt(q^2 + m^2) averaged over
   its momenta, the walk's anisotropy falling as q0^2 (from q0 = 0.2 to 0.05 by about sixteen). Green.
10. The null energy condition for the far-view stress, T_ab k^a k^b = sum_i (1 - n . v_i/c)^2 K >= 0: green (every
   chronon slower than the front). Jacobson's sentence: his derivation takes a conserved T_ab with this sign as given;
   the gas supplies conservation and the sign, not yet the perfect fluid (3, 7).

## Results (computed; tests/modem/test_fluid.py: 7 ok, 8 expected failures, about 20 s)

Red first: the module failed at import (no physics.modem.fluid; the module was first planned in machine/, moved to
modem/ before any code because the machine side may not read the screen, physics.sides). Package: a new module
physics.modem.fluid (reads e8, counts, alphabet, e8.bracket's lattice enumeration, machine.holons, machine.tick,
modem.screen). No Setting added or read. tests/run_all.py runs the new module.

The gas. Under the machine's rule ('bit') the screen drifts v(a) = P D(a)/30 take seven nonzero speeds
(|P D| = 0.4832, 0.6325, 1.2649, 3.3116, 3.7947, 4.4610, 7.2180 a day) and lie on two perpendicular lines, at 144
and 54 degrees (144 = two fifths of a turn: along the screen's own tenfold directions). Their mean is nought.
Under 'every' D(a) = 30 P_1 a: no screen part (each chronon closes its screen loop every day), while the per-tick hop
flux sum_a (P a)(P a)^T / 240 = 1/4 exactly (Hermann: the 240 are carried onto themselves by the screen's turn).
Under 'signed' every drift points one way: a current at rest.

1. Continuity (LL sec. 1), every chronon's screen part, one tick, mid-tick current, Gaussian kernel:
       |rho(t+1) - rho(t) + div j(t+1/2)| / |rho(t+1) - rho(t)| = 0.0306, 0.0085, 0.0028   at R = 1, 2, 4.
   REACHED: falls with R, by 11 from R = 1 to 4 (predicted ten or more: held; the slope is a bit under (hop/R)^2).
2. The count the screen shows (chronons on holons in A4 with the hidden part in the window):
       share left after 1, 2, 5, 30, 60 ticks:  bit 0.539, 0.337, 0.069, 0.00833, 0.00833;
       signed 0.539, 0.324, 0.054, 0, 0;  every 0.035, 0.062, 0.083, 0.117, 0.117.
   Expected failure (continuity for the seen count). After a day only 2 of 240 are left at each holon, the roots 31
   and 208 = plate.U2POS: +-u2, light, which never cross an edge under 'bit' (k(w^t u2) = 0 every tick). Everything
   else leaves our place of spacetime: a crossing along a root with a V_4 part moves the holon in V_4.
   Prediction 2 FAILED in its number: not a quarter gone after a day, but 46 per cent after one tick, 99.2 per cent
   after one day; its direction held.
3. Pascal at rest (LL sec. 2): Pi/rho = sum_a v v^T / 240 has eigenvalues 23/9000 = 0.002556 and 30/9000 = 1/300,
   ratio 23/30 = 0.7667, axes at 144 and 54 degrees. Expected failure. Held as predicted (from the scouted look).
4. Equation of state: p = rho <v_n^2> (Bernoulli's kinetic pressure), linear in the count (doubling the chronons
   doubles p and rho): REACHED as a fact. c_s^2 = dp/drho = <v_n^2>: c_s = sqrt(1/300) = 0.0577 and sqrt(23/9000)
   = 0.0506 a tick; the front c = |P D|max/30 = 7.2180/30 = 0.2406; c_s/c = 0.2400 and 0.2101, against 1/sqrt2 =
   0.707 on the screen's two dimensions (1/sqrt3 = 0.577 in three, LL sec. 134). Expected failure. Held.
5. A density wave of wavelength 4 days of the front (28.87) along the faster axis: the free gas carries it as
   A(t) = <cos(k . P d_a(t))>; after one sound period A = 0.888, and max |A - cos(c_s k t)| over two periods = 1.954.
   Expected failure. Held.
6. Momentum in the far view (LL sec. 7), over whole days:
       |g(t+30) - g(t) + 30 div Pi(t+15)| / |g(t+30) - g(t)| = 0.042, 0.0255, 0.0094   at R = 4, 8, 16.
   REACHED (under one per cent at 16). Held.
7. Euler's closure in a flowing gas (the chronons with v.n > 0 counted twice, n the faster axis): Pi/rho - u u has
   eigenvalues 0.002475 and 0.003316: not one pressure. Expected failure. Held.
8. Shear (LL sec. 15; KSS): along the gas's own axes a shear wave does not decay at all: the chronons with v_y != 0
   all have v_x = 0 (the drifts lie on the two axes), so C(t) = sum v_y^2 cos(k v_x t)/sum v_y^2 = 1 for every t; no
   t_half, no nu, eta/s not defined. Expected failure. Prediction 8 FAILED in its mechanism: I predicted a decay by
   phase mixing at t ~ 1/(k v); along the axes there is none.
9. Lorentz packets (Einstein 1905): a Gaussian packet (mean q0 n, width q0/4, m = q0) moves at the law's velocity
   averaged over its momenta, the relative miss (worst over the axis, face diagonal, body diagonal and (1, 2, 3)):
       0.0186, 0.0046, 0.00116, 0.00029   at q0 = 0.2, 0.1, 0.05, 0.025 (the last a check, not in the test);
   axis 0.00069, face 0.00104, body 0.00116, generic 0.00105 at q0 = 0.05. It falls exactly as q0^2 (by 16 per
   halving of the scale twice), the body diagonal worst: CRY-168's Delta_4. The test asked for under 1e-3 at
   q0 = 0.05 and got 1.16e-3: Expected failure, as the rules say (prediction 9 FAILED in its number; the scaling held).
10. The null energy condition (Hawking and Ellis): T_ab k^a k^b = sum K (1 - n.v/c)^2 >= 0 in 72 directions, at rest
   and flowing: REACHED. Jacobson's sentence: the Einstein equation as an equation of state
   (tests/spacetime/test_jacobson.py) takes a conserved T_ab with this sign as given; the far view of the chronon gas
   supplies conservation (1, 6) and the sign (10); it does not supply the perfect fluid (3, 5, 7, 8): with no meeting
   in the hop nothing relaxes the flux to a pressure.

Guards (pass, pin the code): the gas steps as HolonNet chronon by chronon (three rules, 37 ticks); the day drift is a
ring's (D(w a) = D(a)); 'every' flows nowhere on the screen and its per-tick flux is the unit over four; the far view
at rest reads the drifts; the packet's energy is spacetime.net's dispersion plus m.

What it says. The hop alone makes a free (Knudsen) gas on the screen: count and momentum are conserved in the far
view, but nothing equilibrates it, and the stress at rest is not a pressure because the bit (<w a, theta> != 0) reads
theta, which the screen's fifth of a turn does not keep: the drifts lie on two axes. A fluid needs the meetings: the
bracket's two-body meeting keeps the pair's weight a + b (run 2727), the 8D momentum a collision must keep; that is
the structure in the mathematics (rule 22c) that would make a fluid, the next run. And most of what moves leaves our
place of spacetime: the flow the observer would see lives in V_4 as much as on the screen (the drift's V_4 parts have
flux eigenvalues 0.0013, 0.0041, 0.0056, 0.0462 a tick squared: a lead, not tested).

## Slips

1. The drifts were looked at in a scratch computation before the predictions were written (disclosed above).
2. The module was planned in physics.machine; the machine side may not read the screen (physics.sides), so it went
   to physics.modem before any code was written; the test file moved with it to tests/modem.
3. The first draft of the seen-count test formatted its reason at import (it would compute on import); made lazy.
4. The momentum test's radii were changed from (1, 2, 4) to (4, 8, 16) before the first run, once I saw that a day
   carries a chronon up to seven screen units.
5. The Lorentz test's bar (1e-3 at q0 = 0.05) was a guess and failed by 16 per cent; the test was not changed, it was
   marked an expected failure with the numbers.

## Limits

Free streaming only: no meeting (HolonNet's 'reflect' and 'pass' and the bracket's meeting are not run). The far view
is the screen part of every chronon, chronons at different places of spacetime superposed; the seen count is the one
place's. Gaussian kernel; gas at rest = every shown holon with all 240 chronons in a disc (radius 6 to 10). The front
speed is the fastest drift, not a light speed derived on the screen. The Lorentz packet is the walk's on spacetime.net
(E12's net), not the chronon gas's. Labels of reading A where any are read (none here). No Lean, no hostile read.
