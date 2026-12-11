# Run 1641: Newton's constant in lattice units (l_P^2 per axis-step^2) from the tower's gravity at rest

(Written by a worker agent, 30 Nov. Folder checked free by `ls`. No registry/the working rules/git edits. Not Lean. No comparison with measured values.)

## Searched first
`registry.py find`: "scale Planck cell 1.311" (0), "Watson heat horizon" (0), "write once per beat" (BOD-045, QUA-078, WAL-122, PRJ-017), "area over four" (WAL-023, 027, 032, 037, 049..055, 194), "smallest horizon heaviest" (0), "G coupling" (MAT-109, CRY-345). Direct id reads: STA-064/065/066/067/068, WAL-014/033/036/038/058, BOD-005/052, CRY-344..358, CRY-561/564/566/567/572. `seen.py` returned nothing for two phrasings. Notes read: notes/smallest-horizon-and-g-2026-11-26.md, memory scale-runs.md, sims/run1168 and run1169 lab notes, sims/run1636 lab notes.
Found: the old scale exists and is fully chained (below). Nothing on the new map gives G in lattice units: CRY-354 (alpha_G) is open and "waits for gravity and hadron mass forced together".

## Predictions (written before computing)
P1 (a) with a rate m/T = 2 nu/pi gives G = 48/pi^2 axis-steps^2 (l_P = 2.205); (b) 12/pi^2; (c) 24/pi; (d) 24/(pi^2 (3 G0 - 1)) = 0.7648.
P2 I expect (a) and (d) NOT to agree for light bodies, since the chance reading has m = T q/2 at small q (arrivals are T/2), which would halve the coordinator's 48/pi^2 to 24/pi^2 (my own check of the algebra: m(q) -> T q/2, M = 12 m/(pi T) cube = 6q/pi, not 12q/pi).
P3 I expect the chance form M(q) to agree with (d) exactly at the maximal body (q = 1, nu = pi/2), since M_max = M(q=1).
P4 I expect that demanding action = reaction (gravitational M proportional to inertial nu for all bodies) together with q = 1 at nu = pi/2 pins G = (d), and then q(nu) is not 1/n at small nu.

## Run
`<local-path>` (mpmath, 30 digits; G0 = Gamma(1/4)^4/(4 pi^3) = 1.3932039297), output `results.json`. Units: length axis-step (cube side = 2), time tick, c = 1, hbar = 1, E = nu rad/tick. Geometric mass M_ax = 2 M_cube = 24 m/(pi T). G = l_P^2 = M_ax/nu (axis-steps^2).

## 1. The old scale, exactly (nothing redone)
Chain (notes/smallest-horizon-and-g-2026-11-26.md; runs 1168, 1169, 1192; records STA-064/065/066/067/068, WAL-014/033/036/038/058, premise SCALE):
 1. Smallest membrane = one cell marking every tick (k = 1), heat h = 1/(2 G0) per tick (Lean: Membrane.smallest_heat, algebra given 1/h = 2/k + 2(G0 - 1)); far mass 8h/pi = 4/(pi G0) = 0.9139 "cells" (the old unit; tick = cell/c, so c = 1 cell per tick, NOT the new c = 1/2 cube per tick).
 2. ADOPTED (20 Nov, STA-064): this smallest wall is the heaviest body, a quarter turn per tick (BOD-052). Only that both are extremal is shown (STA-068).
 3. Far mass = g x mass angle (by hand; "mass that writes goes as mass that is pushed"), one g for all bodies: g = (4/(pi G0))/(pi/2) = 8/(pi^2 G0) = 0.5818 cells^2.
 4. By hand: g = (l_P/cell)^2, so cell = l_P/sqrt(g) = pi sqrt(G0/8) l_P = 1.3110 l_P (STA-065, WAL-058; 1.337 on fourteen links, 1.703 for short axis links 8:1: STA-066).
 5. Entropy: a flat square of horizon, area cell^2, holds 1/(4g) = pi^2 G0/32 = 0.4297 nats (WAL-036), given S = A/4 (not derived) and the full turn; "one bit per flat square" (tower, run 190: cell 1.665 = sqrt(4 ln 2); run 346 Lambda route 1.667) was dropped 20 Nov (STA-067, WAL-037); "half a nat per link crossing" (0.496 here) would need G0 = 1.404, 0.8% off (STA-068).
So the old 1.311 is l_P^{-1} in cell units, i.e. a ratio of far mass (a hop number, via Watson's G0) to the quarter turn, the latter set equal to the smallest horizon. It is route (d) below in the old normalisation; its own scratch note says the same step "far mass = g x angle with one g for all" is by hand and gives g depending on n if a body of angle (pi/2)/n marks once in n ticks (lead, WAL-084, BOD-012 open). Unit caveat: the old far mass 0.914 vs the new one-place maximum 0.6007 cube sides (ratio 2 - 2/(3 G0) = 1.5215): the new run 1636 includes the depletion of the place's ticks (3 G0 - 1 in place of 2 G0); the old cell's relation to the cube side/axis step is not stated in the old notes, so the old 0.5818 cannot be quoted in axis-steps without a choice (if old cell = cube, 2.327 axis^2, but with the old c = 1 cell/tick that is a different tick).

## 2. Identifications of m with nu (each a CHOICE until derived)
Algebra checked: run 1636 gives one-place m(q) = T q/(2(1 + q kappa)), kappa = 3 G0 - 2 = 2.1796, so m = T q/2 at small q (arrivals are T/2 a tick), M_cube = 12 m/(pi T) = 6q/(pi(1 + q kappa)). The coordinator's 12 q/pi (cube) / 48/pi^2 for the chance reading was a factor 2 too large (P2 held). The 48/pi^2 stands only for a RATE m/T = q (every place sends one mark per tick with probability q regardless of arrivals), which cannot saturate at q = 1 (m_max = 0.157 T): so (a1) is an unphysical reading at large nu, kept for the record.

| id | reading | G = l_P^2 (axis^2) | l_P (axis) | step in l_P | nats per cube-face site (A = 4 axis^2, S=A/4G) |
| a1 | rate m/T = 2 nu/pi | 48/pi^2 = 4.8634 | 2.2053 | 0.4534 | 0.206 |
| a2 | chance q = 2 nu/pi = 1/n per arriving tick, small nu | 24/pi^2 = 2.4317 | 1.5594 | 0.6413 | 0.411 |
| b | rate m/T = nu/(2 pi) | 12/pi^2 = 1.2159 | 1.1027 | 0.9069 | 0.822 |
| c | rate m/T = nu | 24/pi = 7.6394 | 2.7640 | 0.3618 | 0.131 |
| d | horizon: M_max/(pi/2) | 24/(pi^2 (3 G0 - 1)) = 0.76478 | 0.87452 | 1.14349 | 1.3076 |
| f | chance q = sin nu (coin reflection amplitude; my reading), small nu | 12/pi = 3.8197 | 1.9544 | 0.5117 | 0.262 |
Check: M_max = 0.6006580 cube = 1.2013160 axis; (2 M_max)/(pi/2) = 0.7647815 = (d) to 1e-16.
Do (a) and (d) agree? (a2) is exactly (d) at the maximal body: with q = 1, nu = pi/2, M_ax = 12/(pi(3G0-1)) and M/nu = 24/(pi^2(3G0-1)) (P3 held). But (a2) is a function, not a constant: for the chance reading
  M_ax(nu)/nu = (24/pi^2) / (1 + 2 kappa nu/pi),  kappa = 3 G0 - 2,
falling from 2.4317 (nu -> 0) to 0.7648 (nu = pi/2); ratio 1/(3 G0 - 1) = 0.3145. Values M/nu: nu = 0.01: 2.398; 0.1: 2.135; pi/8: 1.574; pi/4: 1.164; pi/3: 0.991; 1.2: 0.912; pi/2: 0.765. Meaning: gravitational mass of a one-place body is below its inertial mass nu by a factor 1/(1 + 1.39 nu): the body depletes the ticks it marks (self-screening). It is linear in nu, so larger than the walk's own O(nu^2) lattice corrections (c(nu)^2 = nu cot nu/4 at rest, CRY-566; nu cot nu = 0.948 at pi/8). It is O(1) at G nu^2 ~ 1 (Planck mass nu_P = 0.64 for a2, 1.14 for d: the lattice step is the Planck length, to O(1)), so for any nu << 1 the proportionality holds to O(nu).

Universality (the key, by hand + numbers): if action = reaction holds (passive mass = nu, from the walk's phase nu x lapse; ACTIVE mass M from the marks; test body 2 in field of body 1 gives potential energy -nu_2 M_1/d, while run 1636's shortfall is Delta M = -M_1 M_2/d, which in energy is -(M_1/d)(M_2/G); they match iff M_2 = G nu_2 for all bodies), then M must be exactly proportional to nu. Then the chance per visit is not 1/n but
  q(nu) = pi G nu / (12 - pi G kappa nu),
with G free except for the endpoint q(pi/2) = 1 (heaviest body marks every tick, BOD-052 + WAL-084), which gives G = (d) uniquely. Then for small nu q = (2 nu/pi)/(3 G0 - 1) = (1/n)/(3 G0 - 1) = 0.3145/n (q = 0.2002 nu), q(n=2) = 0.239 (not 0.5), q(n=4) = 0.0949, q(n=100) = 0.00317. So (a2) "one mark per bounce" with a universal G is inconsistent for 1 < n < infinity, and consistent only with a constant that is not fixed: (d) plus universality is the single self-consistent pair (P4 held). Caveat: relies on passive mass being nu and on the third law, neither tested on the walk here.
Exact alpha_G of the heaviest body: G nu^2 = 6/(3 G0 - 1) = 1.8870 (no pi; O(1) as expected at the lattice scale).

(e) Horizon entropy. One-place horizon: isotropic radius M/2, areal radius 2M (Schwarzschild), A = 16 pi M^2, S = A/(4 G) = 4 pi M^2/G = 4 pi G nu^2 = 23.7 nats at (d) (continuum formula, out of range for one place: WAL-056 says the continuum gives ~42 cell areas; not a count). Per flat face site: S/site = A_site/(4G) is the old 1/(4g): a bit (ln 2) per cube-face site (A = 4 axis^2) would need G = 1/ln 2 = 1.4427 axis^2, which none of a to f gives (nearest: b 1.216, d 0.765); the table's last column gives nats per site for each. What is missing: a count of states of a horizon in nats (WAL-038, WAL-052), i.e. what a mark is as a state, the "which plane/which area per site" choice, and S = A/4 itself. So (e) pins nothing; I state no clean derivation.

## 3. Consistency and the cleanest test
Consistent set: (d) + universality (third law). (a2)'s small-nu value 24/pi^2 contradicts it unless q != 1/n. (a1) (b) (c) are rate readings that ignore saturation and fail at nu = pi/2: m/T would be 1 (a1), 0.25 (b), 1.57 (c), all above m_max = 0.157 T.
Cleanest test, inside the framework, one run: take two walker bodies on the net (CRY-561 walk, nu_1, nu_2 unequal), the marking bodies of run 1636 (q_1, q_2) at distance d; (i) measure each walker's passive response (its phase/acceleration in the other's counts: should be nu_i M_j/d^2 if passive mass = nu) and (ii) read M_j(q_j) from the marks; the framework passes if M_j/nu_j is the same for both. It is a test of the third law, and it pins q(nu) at every nu. Cheaper first step: check whether the walk's own turn per visit gives q(nu) = pi G nu/(12 - pi G kappa nu) with G = (d) -- i.e. whether the amplitude for the body to "turn" at a visit has small-nu slope 0.2002 nu (not nu, not nu^2, not 2 nu/pi). Also: the one-place horizon's Unruh/Hawking temperature against the walk's tick (WAL-032: T S = M/2, S = A/(8 pi c): c = 1/(2 pi) is the put-in full turn) fixes only a combination with S = A/4 and cannot fix G alone.

## 4. The fifteen constants (reasoned list, not a result)
 (i) structural, in hand (tree level): CRY-344 sin^2 theta_W = 3/8 (Lean; low-energy value needs running), CRY-352 m_W/m_Z = sqrt(5/8) at tree.
 (ii) calculable, mechanism in sight: CRY-358 N_gen (3+1 split, E8 shapes; dynamic choice open), CRY-355 theta_QCD (Lean no-gos, unique theta = 0 for Z(theta)), CRY-347 charged-lepton ratios (8 storey-5 pairing roots, Yukawas open), CRY-348 quark masses, CRY-350 CKM (FN textures proven; basis misalignment open), CRY-351 PMNS (seesaw no-go; open), CRY-349 neutrinos (seesaw open); weakest of the group: 347 to 351 need a Yukawa mechanism that is not in the tower.
 (iii) only through running/strong dynamics once a lattice-scale coupling is known: CRY-345 alpha_s, CRY-346 m_e/m_p, CRY-353 v_EW/M_Pl and lambda_H (dimensional transmutation exp(-2 pi/(7 alpha_0)), alpha_0 unfixed), CRY-354 alpha_G (= G m_p^2; needs G, this run, and m_p from (iii)), plus the low-energy sin^2 theta_W (CRY-344, 23/134 at the QCD pole given n_H = 1).
 (iv) history or age: CRY-356 Lambda l_P^2 (if it counts ticks elapsed; BOT-118 finite start, BOT-093 total grows), CRY-357 eta_B and Omega_DM/Omega_b (cosmic history; Boltzmann washout only on E10 textures).
Missing number: the gauge coupling at the lattice scale alpha_GUT (CRY-344: 1-loop running cannot fix M_GUT/M_Z without alpha_GUT or a scale input; CRY-353: continuum alpha_0 unfixed). Root normalisation of E8 (all roots norm 2) fixes the group factors (3/8, b_i), not the coupling; in a lattice gauge theory the coupling is the plaquette weight beta = 1/g^2, a free number unless the scattering fixes it. The one coupling this run reaches is the gravitational one: G nu^2 = 6/(3 G0 - 1) = 1.887 at the heaviest body, O(1), which suggests all couplings are O(1) at the step and that the root normalisation + the walk's phase per link (quarter turn max) is the place to read alpha_0 off: the phase a root's link carries per tick against the quarter turn. Not derived.

## Failures, slips, limits
 - The coordinator's chance-reading factor (12 q/pi cube, 48/pi^2) was wrong by 2; corrected to 24/pi^2 (a2). Rate reading a1 keeps 48/pi^2.
 - I did not run the walk test; nothing here is Lean; every G in the table is a choice, except the (d)+universality pair which rests on the third law with passive mass nu (untested) and the adopted SCALE identification.
 - Old cell vs axis-step conversion unresolved; the old numbers are quoted in the old unit only.
 - Area-per-site (4 axis^2) in the entropy column is my choice of plane (100 face of the BCC cube).
 - No measurement used.
