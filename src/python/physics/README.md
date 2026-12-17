# physics: the article as code, in Python

The calculations of the article (`paper/article.tex`) in plain Python: every equation is a function, every number the
article quotes is a test, and every open blank of the papers is a function that raises `NotImplementedError`. Plain Python,
numpy and `fractions.Fraction`; no Lean, no network. It lives in `src/python/` beside the Lean in `src/lean/`; `pip install -r requirements.txt` from the repository's root
installs it, so `import physics` works from any script. (Until 11 Dec it was called `core`, at the root.)

Run the tests (about a second; pytest is not installed, but the names are pytest-compatible):

    .venv/bin/python -m physics.tests.test_paper
    .venv/bin/python -m physics.tests.observer.nuclei.test_chart      # one folder's tests: tests/ mirrors the package

Conventions (also in `e8/__init__.py` and `machine/tick.py`): nodes 1..8 Bourbaki, node 0 the affine node (acts on E8 as
s_theta); words apply the first listed reflection first; default order (4,2,3,5,1,6,7,8,0); bits g_t = <W^t a, theta>,
t = 0..29; particle labels are `particles` (one set, the tick's frame).

The package follows the storeys, from what is counted to what is measured, and then the ladder of scale a physicist
climbs: particles, nuclei, atoms, molecules (13 Dec 2026):

    e8/          Root (a root as a vector: -r its opposite, a + b, a @ b; r.particle, r.charge); the roots,
                 reflections, Weyl orders; lattice (the 120 lines, frames, theta series); series (E_n's numbers);
                 icosian (E8 as the icosians)
    machine/     three labels on E8 (run 2771): tick (w, the nine reflections once each, and its order, the day); chronon
                 (a root carried by w); holon (E8 itself, stepped)
    modem/       readout (a root's thirty bits against theta, the counts E and Q); day_sums (the drift f, the latch's frame);
                 stack/levels; screen/chronons (the chronons' log); modulation (carriers 2, 3, 5); projection (counts to clock, ruler, interval); screen; lens; windows (what a
                 window of ticks shows); screening; numbers; dictionary (counts to measured quantities)
    stack/       frame (a body as four day sums on four links); bodies (a body over several frames)
    observer.py  the observer: depth, shares, the boost plane, frames, the now, the arrow, bodies adding counts, drift
    spacetime/   the complement of E8 in E_n, null links, signature (n - 9, 1); gravity (clock and ruler as a field);
                 dictionary (the modem's links to space-time's); net (Net: the four-link net in a box, its links,
                 hop, the walk's dispersion; green_table, the one Green function)
    quantum/     Bell, Tsirelson, Sorkin (the package); walk; net (Grover walk); spin; exchange; fermions; born; thread
    light/       light as a root with its opposite (the package); exchange (why like charges repel); kernel; coupling
    particles/   the one label set: each root a pair of SU(5) weights with its name, Y, T3, charge, places; vertices
                 (meetings of three); chain; feynman (signed histories); hadrons; masses; copies; invariants
    nuclei/      Nucleus(Z, N): one object, every view of a nucleus; measured (the IAEA bindings); census (the
                 nucleus's objects in one E8); slots (where nucleons sit); seesaws (the particles on the slots, the
                 tower that closes into SU(4)); one_holon; day_split; force/ (exchange: the signs; day_product: the
                 pair's energy and channels); spin_isospin (SpinIsospin(A, Z): Wigner's SU(4) space, ground states,
                 the deuteron crystal); few_body (the light nuclei walking); sweep; chart (every nuclide's binding
                 from helium-4 units)
    atoms/       Atom(Z): one object, every view of an atom; measured (NIST shells with error bars); on_the_net (the
                 atom on the net); targets; hydrogen; recoil (the reduced mass); valence; walkers/ (feynman_kac,
                 signed, cloud: the atom by walking); field/ (grid, self_consistent, hartree_fock, correlation,
                 screened: the atom by its own field)
    molecules/   Molecule(nuclei): one object for a molecule; hydrogen (H2+ and H2); water
    thermo/      information; boltzmann
    labels.py    the names people gave, put on what the machine outputs; TEXTBOOK (the fields as a textbook
                 tabulates them) and check(), which sets each name beside what the machine reads off its root
    pipeline.py  Machine (E8) -> BitStream -> Modem (E9) -> View (E12), CPT flips; in the game loop the Machine is an
                 engine and ModemReader a reader that gives one View a day
    config.py    the one settings table: givens, put-ins, interpretations, numerics, borrowed and found laws
    blanks.py    the work plan: open blanks as functions that raise NotImplementedError
    tests/       mirrors the package folder by folder (tests/nuclei/, tests/atoms/, ...); tests/laws/ is the textbook
                 view: the named laws and the established results; run_all runs them all in the ladder's order

Until 13 Dec nuclei, atoms and molecules were one folder, `matter/` (and the nucleus's census was `light/nucleus.py`);
runs from 2311 to 2410 were moved to the new paths.

Runs before 2311 (`sims/`) imported the flat layout of the package (e.g. `physics.hinge`, `physics.membrane`,
`physics.observer.dictionary`); they ran on the commit their notes name.

    from physics import e8
    from physics.modem import readout, day_sums
    from physics import particles
    from physics.observer import dictionary
    from physics.modem import projection
    from physics.modem.stack import frame
    r = e8.ROOTS[100]
    p = particles.particle(r)
    print(r, dictionary.name(p), p.places, p.charge, p.Y, p.T3)    # name, ring places, charge Q = T3 + Y
    print(readout.bits(r)); E, Q = readout.counts(r); print(E, Q, day_sums.day_sum(r))
    h = projection.from_counts(E, Q) if Q else None
    print(h.u, h.N, h.psi2)                      # clock N = E/Q and ruler (2 omega)^2
    fr = frame.frame(r); print(fr, frame.own_time(fr), frame.kind_of_frame(fr))
    print(frame.on_links(fr))                    # the vector on the four null links, E12 coordinates

Blanks (functions not yet written): see `src/python/physics/observer/blanks.py`, `list_blanks()` gives (id, text). Ids: 0.1; I.1 to I.13; II.1 to II.10;
III.1 to III.37; G.1 to G.7 (the chain to Schwarzschild). Each `blank_<id>()` raises `NotImplementedError("<id>: <text>")`.


## Experiments as tests

A test here is a
check that the package agrees with a published statement or a named law, recomputed from the package (exact where the claim is exact,
a stated tolerance where it is numeric). It is not a proof: the proofs are the Lean theorems each law's docstring cites.

    .venv/bin/python -m physics.tests.run_all             # all three suites, one line per test, then the counts (about 15 s)
    .venv/bin/python -m physics.tests.laws.test_established    # 46 tests, one per established result (registry/established.json)
    .venv/bin/python -m physics.tests.laws.test_laws           # 39 tests, one per proven named law (crystal.jsonl)
    CORE_SLOW=1 .venv/bin/python -m physics.tests.run_all # also tests a module lists in SLOW (none yet)

Counts (7 Dec): established results filled 28 (25 tested), part 20 (14 tested: the filled part), different or not evaded 7 (7 tested as
`test_H_nnn_differs_...`, asserting the difference the registry records); laws whole 35 (35 tested), part 4 (4 tested). Docstrings carry the
established result's name, source and statement as the registry has them, or the law's record id and its Lean theorems ('proved in Lean: ...') and
say what is NOT tested. Everything without a test, and what each partial test leaves out, is in `src/python/physics/tests/NOT_TESTED.md`.
A failing test means the package and the registry disagree (or a port is wrong): it is reported, never adjusted to pass.
