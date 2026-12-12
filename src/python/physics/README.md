# physics: the article as code, in Python

The calculations of the article (`paper/article.tex`) in plain Python: every equation is a function, every number the
article quotes is a test, and every open blank of the papers is a function that raises `NotImplementedError`. Plain Python,
numpy and `fractions.Fraction`; no Lean, no network. It lives in `src/python/` beside the Lean in `src/lean/`; `pip install -r requirements.txt` from the repository's root
installs it, so `import physics` works from any script. (Until 11 Dec it was called `core`, at the root.)

Run the tests (about a second; pytest is not installed, but the names are pytest-compatible):

    .venv/bin/python -m physics.tests.test_paper

Conventions (also in `src/python/physics/e8.py` and `src/python/physics/tick.py`): nodes 1..8 Bourbaki, node 0 the affine node (acts on E8 as s_theta); words apply the
first listed reflection first; default order (4,2,3,5,1,6,7,8,0); bits g_t = <W^t a, theta>, t = 0..29; particle labels are `particles` (one set, the tick's frame).

Modules: `e8` (roots, reflections, Weyl orders) | `tick` (W, b, bits, counts, ring of nine, latch, turns of three and four) |
`particles` (the one label set: each root a pair of SU(5) weights, force and ring, with its name, Y, T3, charge, places) | `labels` (the tick's-frame construction behind `particles`, classes of counts) | `hinge` (counts to u, theta, phi, clock, ruler) | `spacetime` (E_n complement,
null links, 2/9, which storeys carry a step) | `frame` (a body as four day sums on four links) | `gravity` (clock and ruler as a field) |
`dictionary` (redshift, heat, walk, Bell) | `blanks` (the work plan) | `walk` (the tick V* on the four links, the mass tick, the Weyl step, the law F) | `net` (Grover walk on regular graphs: spectrum, light cone, trapping, classical return probability) | `lattice` (the 120 lines, 2025 frames, parity proof, theta series, Coxeter radii, D5 x A3, E10 levels) | `quantum` (rebit CHSH, Tsirelson, Sorkin, Margolus-Levitin, Koide) | `config` (single settings table and `--ledger` for givens, put-ins, interpretations, numerics, borrowed/found laws, gravity base-layer alpha, omega, and electric coupling) | `screen` (tick eigenspaces, Sigma/Lambda/D, nine-cells, two-way Pi5 split/lift, fibres, D4 bound state, 5-fold quasicrystal, Pisano periods, phase-window bits) | `info` (Shannon entropy in bits, heat dE = eps dH, machine stream temperature 1/T_stream = ln N = -2 phi vs observer price eps_loc = eps * omega/alpha, Jaynes max-entropy distributions, electric BitStream charge modes, exchange-rate consistency) | `pipeline` (Machine E8 -> BitStream -> Modem E9 -> View E12, ViewRecognizer atom, CPT flips, Weyl chirality storeys) | `atom` (the electron shells, the mirror of `nucleus`: NIST levels and ionization energies with their error bars, the net atom of run 1933 with kernel/entropic/gravity/electric/coulomb switches, the targets the screen must reach) | `hydrogen` (minimal viable hydrogen built top-down, proton colour-singlet object, 5-layer carry-down break audit, 1-day round-trip, and Lambda/Sigma scale-ratio look-elsewhere test) | `boltzmann` (link-walk construction ensembles, Jaynes max-entropy atom vs uniform/walk measures, discrete modem audit and 4-coset origin bias, 2p constraint candidates) | `fk` (walk Green's function G(x) = pi K(r), Feynman-Kac 1s and branching DMC on four links, Wick rotation check, signed {a, -a} 2p vs u2 flip, two-walker Helium against NIST He I) | `thread` (one complex time U(z) = exp(-zH) on the four links: at angle 0 the machine's count settles on 1s and its decay rate is the energy; the half turn is the sign, inversion from -1 in W(E8), carried at every step it gives 2p; at the quarter turn the observer's stream, tuned to the machine's rate, returns the same states) | `manybody` (discrete signed BCC CT-GFMC walkers for Helium 1s2s/1s2p exchange splittings and Lithium 3-walker shell structure against NIST He I and Li I/II/III) | `spin` (small-m fine-structure sweep via octant momentum-ball Krylov against Dirac's exact formula, plus C4y full-turn R^4 audit on hop8, V_L, and W16).

    from physics import e8, tick, particles, hinge, frame
    r = e8.ROOTS[100]
    p = particles.particle(r)
    print(r, p.name, p.places, p.charge, p.Y, p.T3)    # name, ring places, charge Q = T3 + Y
    print(tick.bits(r)); E, Q = tick.counts(r); print(E, Q, tick.day_sum(r))
    h = hinge.from_counts(E, Q) if Q else None
    print(h.u, h.N, h.psi2)                      # clock N = E/Q and ruler (2 omega)^2
    fr = frame.frame(r); print(fr, frame.own_time(fr), frame.kind_of_frame(fr))
    print(frame.on_links(fr))                    # the vector on the four null links, E12 coordinates

Blanks (functions not yet written): see `src/python/physics/blanks.py`, `list_blanks()` gives (id, text). Ids: 0.1; I.1 to I.13; II.1 to II.10;
III.1 to III.37; G.1 to G.7 (the chain to Schwarzschild). Each `blank_<id>()` raises `NotImplementedError("<id>: <text>")`.


## Experiments as tests

A test here is a
check that the package agrees with a published statement or a named law, recomputed from the package (exact where the claim is exact,
a stated tolerance where it is numeric). It is not a proof: the proofs are the Lean theorems each law's docstring cites.

    .venv/bin/python -m physics.tests.run_all             # all three suites, one line per test, then the counts (about 15 s)
    .venv/bin/python -m physics.tests.test_established    # 46 tests, one per established result (registry/established.json)
    .venv/bin/python -m physics.tests.test_laws           # 39 tests, one per proven named law (crystal.jsonl)
    CORE_SLOW=1 .venv/bin/python -m physics.tests.run_all # also tests a module lists in SLOW (none yet)

Counts (7 Dec): established results filled 28 (25 tested), part 20 (14 tested: the filled part), different or not evaded 7 (7 tested as
`test_H_nnn_differs_...`, asserting the difference the registry records); laws whole 35 (35 tested), part 4 (4 tested). Docstrings carry the
established result's name, source and statement as the registry has them, or the law's record id and its Lean theorems ('proved in Lean: ...') and
say what is NOT tested. Everything without a test, and what each partial test leaves out, is in `src/python/physics/tests/NOT_TESTED.md`.
A failing test means the package and the registry disagree (or a port is wrong): it is reported, never adjusted to pass.
