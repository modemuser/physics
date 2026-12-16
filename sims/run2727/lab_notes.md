# Run 2727: the meetings from E9's bracket

Test-driven physics: the targets come first as tests (src/python/physics/tests/machine/test_bracket.py), seen red,
then the physics goes into the package (a new module physics.e8.bracket: E8's and E9's Lie bracket). The plate's
meeting rules (machine.plate, machine.world) and machine.meetings, machine.photon are read, not edited. No scripts
here; the tests are the run.

The owner, 16 Dec: "The plate's meeting rules are put in, but why are they put in? They should come out of the algebra
in E9 ... the algebraic raster with 5 rings and 10 rings ... how to connect the holons via their edges. And both of
those things should pop out from the algebra." Then: "it is a holographic screen ... there are ways to show that it
is literally holographic." Then (rule 22c): "we don't want to add structure. We want to find structure and use it."

## Searched first

The coordinator (brief): `registry.py find` and `seen.py` with `affine bracket central cocycle` and `meeting fusion
annihilation holon edges rings`: CRY-282 (Tits double cover to E9..E11, the Chevalley 2-cocycle as a gauge choice
across frames), CRY-416, CRY-675, CRY-991, CRY-1888 (the bracket of E8 as the connection of the raster: pixels close
into a triangle exactly where the bracket is not zero; Jacobi on tetrahedra), CRY-1932 (the photon as a Cartan
direction on a level of the stack; [e_(a+m delta), e_(-a+m' delta)] = -(h_a t^(m+m') + m delta K), computed in run
2177, "that a meeting is the bracket is a reading"), CRY-151, CRY-265; COS-122, CRY-1095, CRY-1131, CRY-1560, CRY-1579,
CRY-1824.
Mine: `registry.py find Kac Moody affine central extension level`: CRY-282, CRY-643, CRY-652, CRY-1810, CRY-303 (Tits
cover and level-L Heisenberg commutator in Lean), CRY-552, CRY-1929, CRY-1932, CRY-NEW-2 (s_0 shifts the stack level by
n -> n - f). `seen.py ring five ten raster holon edge`: HL-75 (points of E8's root lattice connected by E8's own
bracket), CRY-NEW-56 (many E8 on the screen: the window a regular decagon; "the rings are not five and ten": the
prediction that rings concentrate on 5 and 10 failed), CRY-NEW-67, CRY-1894.
Holography (item 6): WAL-194 (open: which count the map bounds by a surface), CRY-178 (open: holographic audit, an
FCC bulk-vs-cut crossover at R >= 73, a top-down specification); the tests S = A/4 (test_horizons, test_jacobson) and
the Bekenstein bound (test_views_of_the_basics), not repeated here.
DOIs checked at api.crossref.org (all resolve): 10.1063/1.531249 (Susskind 1995), 10.1103/PhysRevD.7.2333 (Bekenstein
1973), 10.1103/RevModPhys.74.825 (Bousso 2002), 10.1007/JHEP06(2015)149 (PYHH), 10.1007/JHEP04(2015)163 (ADH),
10.1103/PhysRevLett.96.181602 (Ryu, Takayanagi), 10.1007/BF01391662 (Frenkel, Kac 1980), 10.1016/0550-3213(86)90552-3
(Cardy 1986), 10.1007/BF01211590 (Brown, Henneaux 1986), 10.1088/1126-6708/1998/02/009 (Strominger 1998),
10.1017/CBO9780511626234 (Kac 1990). 't Hooft 1993 has no DOI (gr-qc/9310026).

What is new relative to them: CRY-1888 and CRY-1932 computed the bracket in run scripts, each "a reading" that a
meeting is the bracket; here the bracket lives in the package and is set against the plate's four meeting rules cell
by cell, the two-body meeting it defines (the split Casimir) is built and tested as a unitary step, the tick is lifted
into the algebra, and the holographic targets are posed on E9's level-1 module and the bracket's tensor.

## The setting

    g = E8: basis E_a (a in e8.ROOTS, 240) and H_i (8, the simple coroots). eps(a, b) = (-1)^(a^T B b),
    B = the upper half of the Cartan matrix with ones on the diagonal.
    [H_i, E_a] = <alpha_i, a> E_a;  [E_a, E_b] = eps(a, b) E_(a+b) (a + b a root);  [E_a, E_-a] = eps(a, -a) H_a = -H_a.
    E9: x t^m, K central: [x t^m, y t^n] = [x, y] t^(m+n) + m delta_(m+n,0) (x|y) K, (x|y) = K_Killing(x, y)/60.
    The two-body meeting: Omega = sum_(mu nu) (K^-1)_(mu nu) ad b_mu (x) ad b_nu on g (x) g, U(theta) = exp(i theta Omega).

## Predictions (by hand, written before any computation of this run)

1. The algebra: antisymmetric and Jacobi exact; dim 248; roots e8.ROOTS; Killing = 60 (.|.), h^v = 30; split signature
   (128, 120); compact form closes, negative definite. Cocycle: 2^28 representatives, all coboundary-equivalent: the
   representative is a gauge; the plate reads roots only, so it never sees it.
2. _SIGN from eps: no. a -> eps(a, x) is a character of the lattice, even in a; _SIGN is odd. Expected failure.
3. The three cases: fuse 13440, annihilate 240, commute 43920. The plate's rules do not act exactly on their cases:
   'turn' also exchanges on <a, b> = +1 (13440 commuting pairs) and passes the opposite pairs; 'fuse' acts on a part of
   the fuse case (a + b pure: predicted a few hundred pairs); 'light' on the 126 opposite pairs with sigma 0; 'pass'
   acts across cases. Expected failure for the target "exactly where".
4. The two-body meeting Omega: its one-step terms are (a + c, b - c) for roots c with <a, c> <= -1 and <b, c> >= 1
   (Cartan where a + c or b - c is nought). Predicted: 'pass' is one such term (c = -/+ theta) on every pair it acts
   on; 'fuse' is one (c = b: (a + b, H)) with the hidden partner as a Cartan state; the exchange (b, a) on <a, b> = +1
   is one (c = b - a); the turn (-b, -a) never (weight flipped); 'light' (u2, -u2) from (e, -e) not in one step
   (sigma(e) = 0) but reached by exp. Target "every rule a term of the bracket's meeting": expected failure, by the turn.
5. The step: unitary, weight kept, commutes with the nine lifted reflections and C, real: CPT whole. Spectrum on
   g (x) g: -1 (1), -1/2 (248), -1/5 (3875), 1/30 (27000), -1/4 (30380), from Casimirs 0, 60, 96, 124, 90 (in the
   normalisation (theta|theta) = 2) over 60. Weight-nought multiplicities: I guess 1, 8, 35, 210, 50. Period of
   exp(2 pi i t Omega): lcm(1, 2, 5, 30, 4) = 60 ticks, the plate's clock t mod 60 (a match of counts: a lead).
   The Cartan part of Omega(E_a (x) E_-a) along H_a (x) H_a (rank one). Annihilation with certainty: no (the state
   spreads over the other opposite pairs; expected failure).
6. The central term: m delta_(m+n,0) (x|y) K: -m for (a, m), (-a, -m), odd under exchange: it cannot be shared evenly by
   two lights; it cannot turn 6 into 30. Expected failure.
7. Rings: ring length = lcm of the clocks a root has parts in; 6 rings of five, 4 of ten (from plate.RINGS: 15 x 6,
   5 x 6, 10 x 4, 30 x 2, 6 x 2, 3 x 2, 2 x 1); the screen's five chronons one ring of five; the screen's ten an orbit
   of -w. Edges: E_r moves holon x to x + r cleanly iff <r, x> = -1 (Frenkel-Kac). The Tits lift of the tick: order 60
   (a guess; the lift of an element of order 30 has order 30 or 60), with some rings signed.
8. Holography: the level-1 module's grades 1, 248, 4124, 34752, 213126, 1057504 (Theta_E8/eta^8), c = 248/31 = 8,
   Cardy's growth reached (ratio -> 1). Area law for a ball of holons: fails (volume law). The bracket's tensor is an
   isometry from each leg into the other two (reached); recovery from one leg alone: no; Ryu-Takayanagi on one node:
   no (ad x has a kernel). Three expected failures, three reached.
9. (Added with the coordinator's later items, before computing them.) Rule 22c, the light run's reds: E9's levels
   give lights of every energy? Predicted no: light's day sum is nought, so the spectral parameter leaves it. The
   bracket's fusion holds the proton? Predicted no (its quark roots do not fuse pairwise). The algebra's tick's sign
   on rings: unpredicted; computed. The holon net: kissing number 240 (held by construction); the screen's shown A4
   holons five- and ten-fold, not periodic (predicted held); Penrose's vertex set (predicted not: one decagon
   window, not de Bruijn's four pentagons).

10. (Added with the coordinator's items (iii), (iv) and 7, before computing.) The tick is a symmetry of order 30 of
    E8's lattice (psi(30) = 6 <= 8): predicted held. On the screen a fifth turn, psi(5) = 4 > 2: held by the theorem.
    E8 on a Galois half is Elser and Sloane's two 600-cells in ratio phi: predicted held. Far view: rank-2 and rank-4
    (elastic) tensors kept by the screen's w are the isotropic ones (Hermann): predicted held. Density area(W)/sqrt5,
    same in seven sectors: predicted held.

## Results (computed; tests/machine/test_bracket.py: 32 ok, 10 expected failures, about 20 s)

Red first: the module failed at import (no physics.e8.bracket); each later group (the tick's modes, the levels, the
fusion of hadrons, the kissing number, the screen) failed on its missing function before the code was written.
Package: a new module physics.e8.bracket (math side: reads e8, counts, alphabet, cache). No Setting added or read:
the cocycle's representative is shown to be a gauge, not a put-in. tests/run_all.py runs the new module. The plate's
rules, machine.meetings, machine.photon not edited.

1. The algebra (Kac 1990, Frenkel-Kac 1980): REACHED. Antisymmetric, Jacobi exhaustive (248^3 triples, every ad a
   derivation), dim 248, weights e8.ROOTS, Killing = 2 h^v (.|.) with h^v = 30 = DAY, split signature (128, 120),
   compact form closes and is negative definite. Cocycle: 2^28 representatives, every pair related by the coboundary
   f(a) = (-1)^(a^T U a); E_a -> f(a) E_a carries one algebra onto the other: a gauge.
2. _SIGN from eps: expected failure. a -> eps(a, x) is a character, even in a; _SIGN is odd.
3. The three cases: fuse 13440, annihilate 240, commute 43920. Agreement table (acts / output a one-step term of the
   bracket's two-body meeting Omega):
       rule          fuse case (13440)              annihilate (240)        commute (43920)
       turn (True)   13440 act, 0 terms (-b, -a)    0 act                   13440 act (exchange), all terms
       fuse          1568 act, all terms             0 act                   0 act
       light         0 act                           126 act, 0 one-step     0 act
                                                     (all two-step)
       pass          3024 act, all terms             112 act, all terms      3136 act, all terms
   Target "each rule acts exactly where its case holds": expected failure. Target "every rule a term of the bracket's
   meeting": expected failure, by the turning alone (weight flipped); pass, fuse and the exchange are single terms
   (c = -+theta; c = b with the hidden partner a Cartan state; c = b - a), light a two-step term.
4. The step: unitary, weight kept, commutes with the nine lifted reflections and C, real (complex conjugation
   reverses it): CPT whole, REACHED. Spectrum -1 (1), -1/2 (8), -1/5 (35), 1/30 (120), 0 (140); period 30 ticks, one
   day. Cartan part of Omega(E_a (x) E_-a) along H_a (x) H_a for all 240 (run 2725's K from the bracket). Electron
   pair to the Cartan: at most 0.072 over a period: expected failure (Dirac's certainty).
5. The central term: exact on opposite levels, odd under exchange: expected failure for the 511 keV line.
6. Rings: ring length = lcm of the clocks' periods (all 23 rings); 6 fives, 4 tens; the screen's five chronons one
   five-ring; the screen's ten one orbit of -w. Edges: E_r's zero mode moves e^x to eps(r, x) e^(x+r) iff <r, x> = -1
   (the bracket on grade 1, CRY-1888's triangles). Kissing number 240 (Conway-Sloane): REACHED. The tick lifted to
   the algebra: order 30; signs exactly the electron's and positron's five-rings (w^5 E_e = -E_e): their modes are
   the tenths (2k+1)/10, 1/2 among them; neutral fives k/5; light {0, 1/2}. Forced across lift choices and orders.
   The screen's shown A4 holons: five- and ten-fold, not periodic: REACHED (de Bruijn's quasicrystal); Penrose's
   vertex set: expected failure (nearest distances 0.4595 : 0.7435 : 1.2030 in the golden ratio, as Penrose's thin
   short diagonal, edge, thick long diagonal; but stars of 3 or 4 edges, (0, 3, 6) and (0, 1, 4, 7) in tenths, and
   points with none).
7. Rule 22c. Levels: w(z)^30 E_a = s_a z^(-f(a)) E_a: a frequency continuum f(a) phi / 30 for every root with a
   steady part (bodies), none for light (f(u2) = 0): the levels do not give lights of more energies (the red in
   test_light_lead stays). The electron's frequency with E = h nu: five modes (2k+1)/10, one of them light's 1/2:
   expected failure (one frequency). Fusion: no baryon (p, n, Delta++, Omega- have no fusing pair; Lambda, Sigma+,
   Xi0 one, sum of norm 4); pi+ -> u2 (the W), K0 -> a root at rest. The proton red stays.
8. Holography. Level-1 module grades 1, 248, 4124, 34752, 213126, 1057504, c = 248/31 = 8, Cardy ratio 0.993, 0.995,
   0.996, 0.997 at n = 50, 100, 200, 400: REACHED (Frenkel-Kac, Sugawara, Cardy). Area bound on holon balls n = 1..3
   (S = N log 248 against crossing links / 4): REACHED for these balls (0.121, 0.146, 0.164 of the bound; 0.184 at
   n = 4); area-law scaling: expected failure (grows as n^(1/2); extrapolated crossover near n ~ 70, as CRY-178).
   The bracket's tensor an isometry from each leg into the other two (PYHH's building block): REACHED. Recovery from
   one leg alone (ADH): expected failure. RT on one node: expected failure (S = 4.88 against log 248 = 5.51).

Predictions against the results: 1, 2, 3 HELD except 'fuse on a few hundred pairs' (1568) FAILED. 4: CPT, Cartan
direction, annihilation not certain HELD; the spectrum FAILED in part (the 30380 has Omega = 0, not -1/4; weight-nought
multiplicities 120 and 140, not 210 and 50), and with it the period: 30, not 60. 5 HELD. 6: rings and edges HELD; the
lift's order FAILED (30, not 60); the signed rings being exactly e and e^c not predicted. 7 HELD (levels give light
nothing; no baryon fuses); the exponent's sign (z^(-f)) a slip. 8: Cardy, isometry, ADH, RT HELD; 'the area bound
fails from the smallest balls' FAILED (it holds for n <= 4; the scaling fails).

9. Crystal, quasicrystal, fluid (the reading: a crystal in E8, a quasicrystal in E9, a fluid in the observer's space).
   Crystal: w is an integer matrix keeping the E8 form, order 30, characteristic polynomial Phi_1 Phi_2 Phi_3 Phi_5;
   Hiller's psi(30) = 6 <= 8 (orders allowed in the plane {1, 2, 3, 4, 6}; order 5 from n = 4): REACHED. View: on
   V_(5,1) w is a fifth of a turn, psi(5) = psi(10) = 4 > 2, so no plane lattice: the shown set is the 8D crystal's
   quasicrystal shadow: REACHED. Elser-Sloane: on each Galois half of e8.icosian the 240 roots have norms
   (5 +- sqrt5)/5, 120 each, ratio phi^2, each 120 a 600-cell (cosines 1, phi/2 x12, 1/2 x20, 1/(2 phi) x12, 0 x30,
   and opposites): REACHED by the package's existing icosians (new: the test). Fluid, far view: the screen's w keeps
   one symmetric rank-2 tensor (the unit) and two elastic rank-4 tensors (Lame's lambda, mu), exactly the isotropic
   ones (a quarter turn keeps four): Hermann 1934, Ding et al. 1993 REACHED. Density: rho = area(W)/sqrt5 = 1.3764;
   counts within R = 3, 6, 12: 31, 161, 641 against 38.9, 155.7, 622.7 (relative 0.20, 0.034, 0.029); seven sectors
   0.134 to 0.151 (1/7 = 0.143): REACHED. Not given: flow, viscosity, Lorentz invariance (the next run's targets).

## Slips

1. The first draft of the tests read the pinned agreement table and ring signs from the package (B.AGREEMENT_SEEN);
   guards pin code in the test module, so they moved there after the first computation.
2. pdg.mass('e') is not an id: the PDG's electron is S003.
3. The first ball enumeration (a Python set of sums) took 12 s; vectorised and cached. The first compact-form tensor
   was dense (17 s); built sparse through kron(T, T).
4. '1j' typed four times (test_numbers: write alphabet.i()); replaced.
5. The screen points first came from a coefficient box, which leaves the outer screen incomplete (points with no edge
   neighbour); replaced by a Fincke-Pohst enumeration of A4 by norm.
6. The affine Jacobi's first draft contracted the wrong axis; fixed before the tests ran.
7. Scratch in the scratchpad, not kept (rule 5b).
8. The quarter turn's elastic count was first written 3 (that is 4mm, with mirrors); a quarter turn alone keeps 4.
9. The density and Elser-Sloane tests passed at once: the package already had what they need (no red seen for them;
   the red of their chapter was crystallographic_psi and the tensor counts).

## Limits

The two-body meeting is the split Casimir, the one G-invariant weight-keeping two-body operator built from the
bracket and its Killing form; the step's angle theta is not fixed by the bracket (any theta gives a unitary). Reach
beyond one step is by support (a cancellation of amplitudes is not looked for). Plate rules read on fresh chronons
(the light rule's hidden root at its start; its tick condition taken as met); levels are not in the plate's rules.
Holography on one bracket node and on balls n <= 4 of the holon net; no net of nodes. The Penrose test uses the
screen's own window (machine.holons.window) and A4 only. Labels of reading A. No Lean, no hostile read.
