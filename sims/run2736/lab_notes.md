# Run 2736: the dictionary fixed, in layers, and renamed (CRY-NEW-532)

## Searched first

The brief's search (this repository's registry and the private tree; words: labels dictionary proton composite;
Weinberg angle Higgs doublet spin label): CRY-NEW-531 (run 2735, the audit this run answers), CRY-1885 (the nucleus
picture's dictionary: a place is an e^c root), CRY-1548 (two dictionaries, readings A and B), CRY-1467 (three and a
fourth), CRY-NEW-361 (the Goldstone the W eats: 40 colourless doublet-shaped roots, ten complex doublets), CRY-438 and
CRY-436 (wave 6: tree-level Weinberg angle 3/8 as a reading). Read whole: tests/test_dictionary.py and
sims/run2735/lab_notes.md. New relative to them: the dictionary is built in layers (the algebra's 248, hadrons, nuclei,
atoms), each entry of a layer from entries of the layer below, and the names leave the machine's and the modem's
modules.

## Tested (the targets first, red, then the dictionary)

Layer 1, the algebra (240 roots and 8 Cartan directions):
- the 24 fields by the machine's kind (s, nc, nw): s the sum of the SU(5) weight, nc and nw its colour and weak
  spread; one name a kind (Slansky Table 30).
- colour as 3 against 3bar by triality (Slansky).
- the neutral gauge bosons as Cartan directions: W3 = H_(u2) (the meeting of the W pair, [E_a, E_-a] = H_a), B the
  steady carrier's, the photon A = sin(theta_W) W3 + cos(theta_W) B and the Z orthogonal to it, with
  sin^2 theta_W = Tr T3^2 / Tr Q^2 = 3/8 (Georgi and Glashow 1974); the two neutral gluons SU(3)'s Cartan.
- the photon couples by Q: <h_A, a> proportional to PDG's charge on every root.
- the Higgs doublet: the L-shaped roots off the ring place set aside, (1, 2)_(1/2) (and its conjugate), against the
  textbook Higgs's quantum numbers.
- the lepton doublet: only the L roots whose pair holds the ring place set aside, L = 1 on each.
- B = triality/3 on the roots with a hand; B - L = (4Y - X)/5 on SO(10)'s 16 (Fritzsch and Minkowski 1975); L = B - (B - L).
- CP is the root's negation (every charge negated, the hand reversed); C alone and P alone are violated (Lee and Yang
  1956, Wu 1957): the W meets only doublets, no root carries the C image of the left electron.
- generations, reading A (the ring's places) and reading B (the copies, physics.particles.copies): each generation
  carries the first one's gauge numbers; PDG has three.
- spin: the textbook Lorentz representations (1/2, 0), (0, 1/2) for the families, (1/2, 1/2) for the gauge roots.
Layer 2, hadrons: baryons (three quark entries, colourless by triality, B = 1) and mesons (a quark and an antiquark,
  B = 0), Q and B against pdg_mc; no gauge boson is a hadron (the photon stays layer 1 even met as two opposite roots).
Layer 3, nuclei: Z protons and N neutrons, Q = Z, B = A against IAEA's Z and A.
Layer 4, atoms: a nucleus and Z electrons, Q = 0, L = Z.
One name, one place: no particle name in a module on the machine's or the modem's side; the machine's Particle
  carries its kind, the dictionary the name.

## Predicted (before the tests were run)

1. sin^2 theta_W = 30/80 = 3/8 exactly (the probe of Tr T3^2 = 30, Tr Y^2 = 50, Tr T3 Y = 0 was made first: a slip
   of order; the prediction is informed by it). Green.
2. The machine's light (run 2728: the W pair met, H_(u2)) is W3 alone, not the photon: an expected failure stating
   A = sin(theta_W) W3 + cos(theta_W) B.
3. The Higgs entry fits (1, 2)_(1/2) in charges; its spin is 0 in the textbook and the roots carry a hand: spin stays
   an expected failure.
4. Generations: both readings give four copies, PDG three: both stay expected failures; the gauge numbers of each copy
   are the first's in both (green).
5. Spin: no reading found that gives (1/2, 0) and (0, 1/2) on the families and (1/2, 1/2) on the gauge roots: stays
   an expected failure.
6. Layers 2 to 4 green once the entries are built from the layer below (they are sums).
7. The names leave the machine with no change in any machine output (the kind is the name's key, one to one).

## Results

Red: the 61 targets of run 2735 (43 red) plus 23 new ones (the layers, the Cartan directions, the Higgs, B, L, C, P,
CP, the generations, the readings' entries). The final test file run against the package at HEAD (a scratch worktree,
marks as they stand): 70 FAIL, 7 ok, 7 xfail. After the work: tests/test_dictionary.py 84 tests, 74 ok, 10 expected
failures.

Layer 1, the algebra's 248 (each entry by the invariant that carries it):
- the fourteen field names by the machine's kind (s, nc, nw) = (sum of the SU(5) weight, |w| on colour, |w| on weak):
  (2,1,1) Q, (2,2,0) u^c, (2,0,2) e^c, (-1,1,0) d^c, (-1,0,1) L, their negatives' kinds Qbar, u, e, d, Lbar,
  (0,2,0) gluon, (0,0,2) W, (0,1,1) X, (0,0,0) ring: one name a kind, the same names as before on all 240 roots.
- colour: triality t = sum(w_colour) mod 3 in -1..1: +1 the 3 (Q, u, d), -1 the 3bar (u^c, d^c, Qbar); the row's
  colour now says "3" or "3bar" and check() tests it against t. Green.
- the neutral bosons are Cartan directions h with <h, a> = charge(a) on all 240 roots: W3 = u2/2 (T3), B (Y),
  photon = W3 + B (Q), Z = W3 - sin^2 theta_W Q, the two neutral gluons (T3 and Y of colour). With the trace form,
      sin^2 theta_W = Tr T3^2 / Tr Q^2 = 30/80 = 3/8          (Georgi and Glashow 1974; Tr T3 Y = 0, Tr Y^2 = 50)
  and A = sin(theta_W) W3 + cos(theta_W) B, Z = cos(theta_W) W3 - sin(theta_W) B: <A, Z> = 0, <A, W3>^2/|A|^2|W3|^2 =
  3/8, <A, a> = PDG's charge on u, d, e, nu(e), W+; the Z couples to T3 - (3/8) Q. Green.
- [E_a, E_-a] = H_a: the W pair +-u2 meets in H_(u2), parallel to W3 (green). The machine's light (run 2728: the null
  movers +-u2 met) is therefore W3 alone, not the photon: EXPECTED FAILURE (target A = sin W3 + cos B). Prediction 2 held.
- the Higgs: the Lbar roots on the six pairs of ring places without k0: (1, 2)_(1/2), Q in {1, 0}, L = 0 (green); six
  doublets, the Standard Model's and the PDG's one: EXPECTED FAILURE.
- the lepton doublets: the L roots on the four pairs holding k0, L = 1 on every one (green). The electron, muon, tau
  and their neutrinos (reading A): L = 1 on every root, PDG's charges (green).
- B = t/3 on a root with a hand (structural; invariants.baryon by name until now, equal on all 240 roots);
  B - L = (4Y - X)/5 with X = -1 on the 10, 3 on the 5b (Fritzsch and Minkowski 1975), equal to the old table by
  name on every root and every k0; L = B - (B - L). Green.
- CP is the root's negation (Q, T3, Y, the hand and the triality negated on all 240 roots); P reverses the hand and is
  violated maximally (every family root the W meets is a doublet); C alone is violated (no root carries the left
  electron's C image (Q, T3, Y, hand) = (1, 1/2, 1/2, +1)). Green (Lee and Yang 1956, Wu 1957).
- generations: reading A (the ring places after k0 in the tick's order 1, 2, 3, 4) and reading B (the copies) give
  every family the first one's numbers (green), and FOUR families: both EXPECTED FAILURES against the PDG's three
  (e, mu, tau in pdg_mc, no 17). Prediction 4 held: neither reading wins.
- spin: no reading found; both spin tests stay EXPECTED FAILURES (prediction 5 held).
- the readings (energy, momentum, angular momentum, mass, frequency, polarisation, phase, distance, own time, spin,
  parity, C, B, L, B - L, generation): entries that point at the function of the package that reads them (green).
Layer 2: proton u u d, neutron u d d, their antiparticles, Delta++, Lambda, Sigma+, Xi0, Omega-, pi+, pi0, K+, K0,
  omega, phi: each from layer 1's quark entries, colourless, Q and B its quarks' sums and pdg_mc's, the quark content
  the numbering scheme's (flavourless neutral mesons compared as flavourless). No gauge boson is a hadron. Green.
Layer 3: every nuclide IAEA has seen: Z protons and N neutrons, Q = Z, B = Z + N. Green.
Layer 4: every such atom: neutral, L = Z, B = A. Green.
Wrong entries gone: the single-root PROTON, NEUTRON, DEUTERON_GRAIN, ELECTRON, NEUTRINO labels and check_root_labels.
The nucleus picture's roots are named by their fields (a place is an e^c root, CRY-1885; the slot roots Lbar).

Names out of the machine: physics.particles' Particle has no name field; it carries kind and triality, and
with_kind(kind) replaces of(name) in the machine's and the modem's modules (machine.meetings, two_ticks, reflect;
modem.angular_momentum, families_from_the_side, family_wheel, screening, unification; particles.chain, goldstones,
invariants). modem.Modem.send takes roots: the dictionary's body_roots turns a name into roots (the modem's debt to
nuclei.seesaws is paid). particles.copies, hadrons, kinematics and vertices (the textbook's comparisons) moved to the
application side. The fields' names on the machine's and the modem's side: 133 to 0 (test_the_machine_names_no_field
green). Left: the word 'light' (14 strings in machine.plate, machine.photon, machine.world, modem.screen) for the one
rule's null pair; test_the_machine_names_nothing stays an EXPECTED FAILURE stating it. Particle.name and
particles.of still read the dictionary for the application modules: a debt listed in sides.DEBTS.

One put-in made visible: the ring place k0 the families leave out (0) was hidden in code (default arguments): now
config's ring_place_set_aside, kind put in.

Found on the way: particles.composites builds its hadrons at ring place 0, the place the families set aside; the
dictionary's proton is at the first generation's place. test_the_proton_has_one_entry stays an EXPECTED FAILURE.

## Slips

- ORDER: the 23 new tests were written after the dictionary's new code, not before it (rule 5a broken). Their red was
  seen afterwards, by running the final test file against HEAD's package in a scratch worktree (70 FAIL).
- The trace form (Tr T3^2 = 30, Tr Q^2 = 80) was probed before the prediction of 3/8 was written.
- A first edit of labels.py cut out the ReadingLabel, UnitLabel and CarrierLabel classes with the old slot labels;
  restored from HEAD before any test ran.
- The first hadron test read PDG's charge for -2212 from the table, which lists only the particle: the antiparticle's
  charge is now minus the particle's.

## Limits

- The Higgs is the L-shaped roots by their charges only; its spin 0 against the roots' hand is the open spin question.
- Generations, reading A: which three of the four places are e, mu, tau follows the tick's order from k0, itself a
  put-in.
- 'light' as the machine's word stays; renaming it ('null', the form's word) touches about 35 modules and tests.
- The rename (step 4) is NOT applied in the shared checkout: it rewrites lines in physics/cheatsheet.py (two
  fn: references to modem.dictionary, one to labels.STOREYS), tests/test_cheatsheet.py and tests/test_three_sides.py
  (each imports labels), files the three-sides agent edits now and this run may not touch. The rename is a tested
  script instead (git mv and rewrites of 55 files): labels.py -> dictionary.py, modem/dictionary.py ->
  modem/translation.py, and also spacetime/dictionary.py -> spacetime/modem_links.py (with
  tests/spacetime/test_dictionary.py -> test_modem_links.py: that test file tests spacetime's module, not the modem's,
  and a third module called dictionary would keep test_one_module_is_the_dictionary red). Run on a scratch worktree of
  this run's commit: test_dictionary 75 ok, 9 expected failures (test_one_module_is_the_dictionary turns green, its
  mark removed by the script); test_sides, test_procedure, test_one_text, test_cheatsheet, test_numbers green.
