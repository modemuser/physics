# Run 2735: the dictionary audit, what is missing and what is wrong (CRY-NEW-531)

Tests and a report only: `src/python/physics/tests/test_dictionary.py`. Nothing in `physics/labels.py` is changed
(run 2731 is editing it); the fixes are the next run.

## Searched first

The brief's search (this repository's registry and the private tree, two sets of words): CRY-1548 (two dictionaries
for the roots, readings A and B), CRY-1559 (charges as counts of bits), CRY-1567 and CRY-1580 (one table, two
dictionaries, carried by an element of W(E8)), CRY-1625 (a root's kind by the five), CRY-1885 (a dictionary between the
nucleus picture and the particle names on the same roots), CRY-1940 (E8's 248 against the observed particles),
CRY-NEW-197 (the carriers are the forces). In the package: `physics.labels` (MULTIPLET, the four RootLabels, the
carriers, units, storeys, readings), `physics.particles` (the one label set, `_name`), `physics.particles.invariants`
(baryon and lepton number by name), `physics.particles.composites.HADRONS` (hadrons as quark roots),
`physics.machine.photon` (light by the one rule), `physics.modem.dictionary` (a second module called the dictionary:
own time, redshift, velocity, energy, heat), `physics.modem.x_spin` and `walk_spin` (spin readings),
`tests/test_textbook_labels.py` (the textbook rows against the machine on all 240 roots).

New relative to those: the dictionary is audited as a whole against PDG's list (physics.data.pdg_mc), Slansky's
branching, the textbook's quantum numbers and conserved quantities, and the observer's readings; and the names that
live outside it are listed.

## Tested

1. Completeness: an entry in labels.py for each PDG fundamental (pdg_mc, |MC number| < 100), the antiparticles, the
   hadrons the package names, each quantum number, each conserved quantity, each basic reading.
2. Correctness: charges (PDG's, pdg_mc), Slansky's root counts and hypercharges per name, colour 3 against 3bar,
   B and L of the nucleon roots, C (the conjugate of the electron), spin from the machine's two spin readings.
3. One name, one place: string names of particles in package modules outside labels.py; roots with two names.
4. Uniqueness: two or more invariants that could carry one name (T3, Y, charge, proton, spin), each tested.

## Predicted (written before the test file was run; slip: the machine was probed before this was written, see below)

- Missing: photon (light lives in machine.photon, not in the dictionary), Z, Higgs, muon, tau, their neutrinos,
  s, c, b, t, the antiproton, the two neutral gluons; baryon number, lepton number, spin, parity, C, generation;
  energy, momentum, angular momentum; mass, frequency, polarisation, phase, distance. Present: gluon, W, e, nu(e),
  u, d, the first family's antiparticles, proton, neutron, deuteron, charge, T3, Y, colour, hand, time (durations).
- Wrong: the proton root is an Lbar root (B = 0 by the package's own count, PDG's proton B = 1); the neutron root
  likewise; the deuteron's grain an e^c root (B = 0, not 2); the electron's ten slots include six Higgs-like doublets
  (lepton number 1 on only 4 of 10 slots, for every ring place set aside); the conjugate of the electron root is
  named proton, PDG's is the positron; the dictionary's colour row does not tell 3 from 3bar; spin: no machine
  reading gives fermions (1/2, 0) or (0, 1/2) and gauge roots (1/2, 1/2) (x_spin reads every root (1/2, 1/2)); the
  year amplitude gives spin 1/2 to the X (a gauge boson). Right: charges against PDG, Slansky's counts and
  hypercharges, T3 = <a, u2>/2, Y from the day, the steady carrier and the depth 6Y mod 5.
- Names outside the dictionary: many (particles/__init__ is the source of the names and stands on the machine's side;
  composites.HADRONS; invariants' baryon table; machine.photon's 'light'; plate's meet modes).

## Results

`tests/test_dictionary.py`: 61 tests. Red first (marks off): 43 FAIL, 18 ok (`red` list in the run's scratch, quoted
in the report). With the marks: 18 ok, 43 expected failures. Every prediction above HELD.

Green (the dictionary is right):
- PDG's charges (pdg_mc) on every root of u = u + Q(T3 = 1/2), d = d + Q(-1/2), e = e + L(-1/2), nu(e) = L(1/2),
  W+ = W(T3 = 1), g = gluon, and minus them on the conjugates; proton, neutron, electron, neutrino labels read
  +1, 0, -1, 0 on all ten slots.
- Slansky: roots per name = c w x (5 for a piece of the 10, 10 for a piece of the 5b), the adjoints less their Cartan:
  Q 30, u^c 15, e^c 5, d^c 30, L 20 (conjugates alike), gluon 6, W 2, X 12, ring 20; their Y as Slansky's
  (1/6, -2/3, 1, 1/3, -1/2, X +-5/6).
- Q, T3, Y kept at every root sum a + b = c.
- T3 = (E - O)/30 = <a, u2>/2 = the SU(5) weight's (w4 - w3)/2; T3^2 = |P_2 a|^2/2.
- Y = -(E + O)/6 = the SU(5) weight's Y; |P_1 a|^2 = (6/5) Y^2; depth (modem.layers) = 6Y mod 5.
- Q = -(2E + 3O)/15 = T3 + Y.
- triality sum(colour weight) mod 3: one class on Q, u, d, the other on u^c, d^c, Qbar.
- composites' proton u u d: Q = 1, B = 1 (pdg_mc), colourless; neutron likewise.

Expected failures, missing (29): the eight gluons (6 roots named, 2 Cartan not), photon, Z, Higgs, mu, nu(mu), tau,
nu(tau), s, c, b, t, the antiproton, 11 of 13 hadrons of composites.HADRONS; B, L, B - L, spin, parity, C,
generation; energy, momentum, angular momentum; mass, frequency, polarisation, phase, distance.

Expected failures, wrong (9): the colour row (3 for u and for u^c); B(proton root) = 0 and B(neutron root) = 0 on all
ten slots (Lbar roots); B(deuteron grain) = 0 (e^c), not 2; lepton number 1 on only 4 of 10 electron slots and 4 of 10
neutrino slots, for every k0 in 0..4; electron(k) = -proton(k) (C); x_spin.j_pair = (1/2, 1/2) on all 240 roots;
the year amplitude non-zero on the X (spin 1/2 for a gauge boson).

Expected failures, one name one place (5): 254 particle names in 57 modules outside labels.py; 133 in 20 modules of
the machine and the modem (particles.vertices 53, particles 15, modem.modem 12, particles.kinematics 9,
machine.plate 6, ...); roots with two names proton = Lbar, neutron = Lbar, deuteron = e^c; the proton defined twice
(labels.PROTON, composites.HADRONS['p']); two modules called the dictionary (labels, modem.dictionary).

## Slips

- The machine was probed (B - L, triality, the nucleon roots' names, j_pair) before the predictions were written; the
  predictions are informed by the probes.
- The first scan for names counted one-letter strings everywhere (W 35, X 32, Z 17: units, matrix keys, atomic
  numbers); narrowed to one-letter strings compared with a .name or passed to particles.of. The count went from 300
  in 61 modules to 254 in 57. A grep count is a guide, not a census.
- The first wording of the year-amplitude failure said the W and gluons read j = 0; the test does not assert that,
  so the clause was taken out.

## Limits

- `_entries` collects names from labels.py's labels, tables and Reading; an entry under another spelling is missed
  (each test accepts the PDG name, the English name and the field names).
- Lepton number is the package's (invariants.lepton, B minus the Cartan B - L once a ring place k0 is set aside); the
  failure holds for every k0.
- Spin: only the two readings found (x_spin.j_pair, walk_spin.year_amplitude); walk_spin's rest-sector spin is a
  property of the walk, not of a root.
- labels.py untouched; the fixes are the next run.
