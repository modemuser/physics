# Physics, Generated

*Effective theories from one symmetry to the standard model, nuclei and atoms, with quanta in spacetime: a Python package that generates the physics, whose tests are the measured world, with Lean proofs beneath it.*

The symmetry is $E_8$; the papers that tell the whole line are *The Exceptional Universe*.

**Particles from $E_8$, spacetime from $E_{12}$, and the modem at $E_9$ between them: from the standard model to nuclei and atoms.**

**The method is test-driven physics:** the published and measured targets are written as tests first and seen red;
the physics is written in the package until they turn green; a target not reached stays in the tests as an expected
failure that states it, never as a pass. See [`METHOD.md`](METHOD.md).

Open source: one structure, written three ways that must agree: as a program (Python), as proofs (Lean) and in words (the papers). Every claim is marked as
proven, computed or put in. Every open question is an issue, and anyone can work on one.

Continue the Dynkin diagram of $E_8$ node by node. Up to eight nodes the form
is positive, and on the 240 roots of $E_8$ one product of reflections counts out the multiplets and charges of the standard model.
At nine nodes, affine $E_8$, the form is degenerate, and one map there turns a ratio of counts into a rapidity. From ten nodes on
the form is Lorentzian, and at twelve what stands perpendicular to $E_8$ is Minkowski space, spanned by four null vectors on which
a quantum walk has the mass shell of Dirac. Read the modem's step as a clock and a ruler and the metric is Schwarzschild's; at the
modem the event of two weighs its outcomes by the squares of sizes, which is Born's rule, and a pair's correlation is $-\,a\cdot b$.

The core is a Python package, `physics` in [`src/python/`](src/python/): it generates the physics, and its tests are the
real world (below). The trunk of the mathematics is proven in Lean 4 with Mathlib (no `sorry`, standard axioms only), and Lean
is where a gap the package leaves is closed. What we put in is never an axiom: it is a setting of the package and a
hypothesis of each theorem that uses it, counted once in a ledger of put-ins. The rest are computations you can run
again, each marked as such. Nothing here has been peer reviewed. It is unreviewed work in progress, published so that it can be
checked. We do not claim that this is the description of our universe; we claim that it is a description of a thing that looks,
and works, remarkably like it.

## The picture

$$\det(E_n) = 9 - n$$

| | form | role | what it gives |
|---|---|---|---|
| $E_8$ | positive | what there is | 240 roots; one tick counts out the multiplets and charges of the standard model |
| $E_9$ | degenerate | the modem | a day's bits are a steady part and three carriers (modulation); two counts become a rapidity, $u = \omega - \alpha = \sin\theta = \tanh\varphi$ (projection); gravity's clock and ruler and Born's rule are read here |
| $E_{12}$ | Lorentzian | where it moves | the complement of $E_8$ is $x^2 + y^2 + z^2 - t^2$ on four null vectors: Dirac's equation at long wavelength, Schwarzschild's metric |

One diagram, three regimes: below nine every turn comes round (a circle); at nine the turn is a translation along one null
direction (a line); above nine it contains a boost (a hyperbola).

The work starts from one distinction, a tick empty or carrying a bit, $0$ or $1$. Below the modem only whole numbers are
counted; the modem turns their ratios into real numbers. We take the distinction as given; we do not derive it.

- **The tick** is the product of the nine simple reflections of affine $E_8$, each once; thirty ticks are a day, $W^{30} = 1$.
  It is not $E_8$'s Coxeter element (its eigenvalues have orders 1, 2, 3 and 5).
- **A bit**: on each tick a root's product with the highest root is $0$ (an empty tick) or not (the tick carries a bit). Over a
  day $E$ ticks are empty and $Q$ carry a bit, $E + Q = 30$; the shares are $\alpha = E/30$ and $\omega = Q/30$, $\alpha + \omega = 1$.
- **The modem** is our name for the two exact equations at $E_9$: the thirty bits of a day are a steady part plus three carriers
  of period 2, 3 and 5, and no other (modulation; read back, demodulation); and the projection of Mercator, $u = \sin\theta = \tanh\varphi$,
  which reads the two counts as a latitude, a rapidity, and a clock rate $N = \alpha/\omega = e^{-2\varphi}$. The identities are
  theorems; reading them as a clock and a ruler is not.
- **The chronon's two squares.** A chronon is a unit quaternion, written by its two shares $\chi = (\sqrt\alpha\,e^{ia}, \sqrt\omega\,e^{ib})$.
  Hopf's square takes it onto a sphere whose latitude is the modem's: $\sin\theta = \omega - \alpha$, $\cos\theta = 2\sqrt{\alpha\omega}$;
  as the transformation of Kustaanheimo and Stiefel the same map turns hydrogen into a four-dimensional oscillator. The plain square,
  the chronon read as a time part and a space part, is Fock's point for hydrogen, with $u$ as its fourth coordinate. The identities are
  standard; the reading of the shares is ours, and which square the atom uses is open.
- **One example.** The right-handed electron carries a bit every fifth tick: $Q = 6$, $E = 24$, $u = -\tfrac35$,
  $\cos\theta = \tfrac45$, a 3, 4, 5 triangle.

## The physics generator

The package does not fit physics; it generates it. It builds $E_8$'s 240 roots, turns them with the tick, reads them
through the modem and walks them on $E_{12}$'s four links; what comes out is checked against what is measured. A test is
an experiment: a measured or established result, written as an assertion about what the package generates. When a test
fails, nothing is adjusted to make it pass; the failure is a result.

```python
from physics import e8, particles as P
from physics.machine import tick
from physics.modem import screen, windows

W = tick.tick_matrix()                      # the tick: nine reflections of affine E8, each once
e8.matrix_order(W)                          # 30: a day, ℸ

e = next(p for p in P.all_particles() if p.name == "e")
e.charge, e.Y, e.T3                         # -1, -1, 0: the right-handed electron, counted from bits on ticks
screen.over_four_frames(e.root)             # a body at rest: through the screen over four frames, ℶ

u = next(p.root for p in P.all_particles() if p.name == "u")
windows.colour_seen(u, tick.HOUR)           # True: a quark's colour shows in a window of an hour, ℷ
windows.colour_seen(u, tick.DAY)            # False: over a day it averages away; hadrons are colourless
```

The package follows the line of the papers, one folder a storey:

| folder | what it generates |
|---|---|
| `e8/` | the roots, the lattice, the $E_n$ series and its forms |
| `machine/` | the tick, the day ℸ = 30 ticks, the hour ℷ, the body ℶ; the stack of frames |
| `particles/` | the names of the 240 roots: multiplets, charges, hadrons, in the tick's frame and in the copies' frame |
| `modem/` | modulation, projection, the observer's angle and depth, the screen, the windows of resolution |
| `spacetime/` | the four null links of $E_{12}$, the dictionary between the copies and the links |
| `light/`, `quantum/` | the walk on the links: light, Dirac, Born's rule, a pair's correlation |
| `matter/` | the nucleon, few bodies, nuclei, hydrogen, atoms and molecules |
| `config.py` | every setting, with its kind (given, put in, found) and its price in numbers |
| `tests/` | the experiments: `python -m physics.tests.run_all` |

Every number quoted in the papers is a test. The functions are named after what they read, so the code can be read as
the physics. Lean proved the trunk on which this stands, and it closes the gaps the package flags as debts.

## Read on

Each layer leads to the next. The web pages are the same text as the PDFs, with live figures where the PDFs have still ones. They
are served at <https://physics.misera.org/>; in a clone the same pages are files at the root of the repository.

1. **The note**, *Gravity, the quantum and the atom from one ratio of counts: the modem of the Exceptional Universe*, five
   pages, a quarter of an hour: [the page](https://physics.misera.org/note.html) or [the PDF](https://github.com/modemuser/physics/releases/latest/download/Exceptional-Universe-Note.pdf).
2. **The letter**, fourteen pages, half an hour: [the page](https://physics.misera.org/letter.html) or
   [the PDF](https://github.com/modemuser/physics/releases/latest/download/Exceptional-Universe-Letter.pdf). The whole line, from a tick's counts through the modem to Dirac, Schwarzschild, Born's
   rule and the nuclear chart.
3. **The article**, *The Exceptional Universe*, about 60 pages, an afternoon or two: [the page](https://physics.misera.org/article.html)
   or [the PDF](https://github.com/modemuser/physics/releases/latest/download/Exceptional-Universe-Article.pdf). The derivations, the numbers, what is put in, and the
   open blanks, each named.
4. **The book**, the same line at full length, one chapter a storey: [the page](https://physics.misera.org/book.html) or
   [the PDF](https://github.com/modemuser/physics/releases/latest/download/Exceptional-Universe-Book.pdf). It is the text we keep writing:
   the article, the letter and the note are amended from it.
5. **The evidence**: the map [`one-map.html`](https://physics.misera.org/one-map.html) (every record, its state and its
   history; `#CRY-531` opens one), the records themselves in [`registry/`](registry/) (schema in
   [`registry/README.md`](registry/README.md)), the Lean libraries in [`src/lean/`](src/lean/) (below), and the runs [`sims/`](sims/), each with lab notes
   written before the run. [`AGENTS.md`](AGENTS.md) is a guide to checking a claim, for people and for programs.

## The numbers

What the construction gives, set against what is measured or established. **Proven**: a Lean theorem. **Computed**: exact or in
digits, by a script. **Put in**: a hypothesis of the theorems that use it, never an axiom, counted once in the ledger. A
*reading* is a naming that no theorem forces.

| | from the construction | measured or established | status |
|---|---|---|---|
| space and time | the complement of $E_8$ in $E_n$ is $U \oplus A_{n-10}$, signature $(n - 9, 1)$; at $E_{12}$, $x^2 + y^2 + z^2 - t^2$ | $3 + 1$ | proven; $n = 12$ is chosen by the observed three directions |
| the gauge groups | five roots with mutual product $+1$ leave exactly $A_2 \times A_1$: $SU(3) \times SU(2)$, six gluons and two W; five is the only such number the tick keeps | the standard model's | proven; the names are readings |
| the multiplets | the 240 roots fall into seven classes of $(E, Q)$, each made of whole multiplets of the standard model, with twelve X and twenty neutral roots beside them | the standard model's kinds | proven; the X are not observed (below) |
| electric charge | $Y = -(S_e + S_o)/6$, $T_3 = (S_e - S_o)/30$, $q = T_3 + Y$: counts of bits on even and odd ticks | Gell-Mann and Nishijima | proven on all 240 roots, in the standard order of the nine |
| one generation | sixteen states, charges $0, \pm\tfrac13, \pm\tfrac23, \pm1$, every anomaly cancels | the same | proven |
| generations | three alike and a fourth apart | three light ($Z$ width: $2.9963 \pm 0.0074$) | proven; the fourth is a problem (below) |
| weak mixing angle | $\sin^2\theta_W = \tfrac38$ at full symmetry | $\tfrac38$ at unification; $0.231$ at the $Z$, not reached | proven; a coupling as a length is a reading |
| mass shell | a quantum walk on the four null links: $\Omega^2 = m^2 + \tfrac14\lvert k\rvert^2$ at long wavelength | $E^2 = m^2 + p^2$ | proven |
| Dirac, spin, Schrödinger | the step's four turns generate $Cl(1,3)$; a full turn is $-1$; Schrödinger's equation at low momentum, with bounds | the same | proven |
| Maxwell | a pair of Weyl walkers: the triplet obeys the curl equations | the same | proven, to first order in the momenta |
| Bell on the walk | $\lvert\mathrm{CHSH}\rvert \le 2\sqrt2$, reached, no signalling | Tsirelson's bound | proven, the pair state given |
| Born's rule | the event of two weighs its outcomes by squares of sizes, and of all powers only squares survive it; on a pair the chance is the square of a size | Born's rule | computed; put in: that a chance is a function of the state, and the continuum |
| a pair's correlation | read through the modem's Hopf square, the singlet of the event of two gives $E(a, b) = -\,a\cdot b$, CHSH $= 2\sqrt2$ on the machine's axes and $A_3$ roots; local rules on the hidden ripples stay at 2 | quantum mechanics' singlet | computed; put in: the rules of a reading, the Hopf image as a direction, one $i$ shared by all, each counted in the ledger |
| Compton | $1/\Omega' - 1/\Omega = (1 - \cos\vartheta)/m$ on the four links | Compton's relation | computed (Minkowski kinematics) |
| hydrogen | a light walker bound to a heavy one: hydrogen's shells and the dipole rule; orbitals graded three ways give hydrogen's, the oscillator's and Madelung's groups, noble gases at $Z = 2, 10, 18, 36, 54, 86, 118$ | the same; Madelung's rule | computed, in a given field; not the energies of an atom |
| gravity | with $u = M/2r$ harmonic, $N$ read as a clock and $\psi^2 = (1+u)^2$ as a ruler: Schwarzschild's metric in isotropic coordinates, light bent by twice Newton's angle, Einstein's perihelion; circular orbits stable only in three directions of space | general relativity | proven given the two readings, which are put in; given them Schwarzschild is forced, not a result of the counts |
| shell closures | the roots carried by $n + 1$ of nine mutually adjacent points of the $E_8$ lattice, $2, 8, 20, 40, \dots$; those at one point only, $2, 6, 14, 28, 50, 82, 126, 184$ | magic numbers $2, 8, 20$ from the first series, $28, 50, 82, 126$ from the second | computed; that counts are closures is a reading |
| nuclear binding | a formula on units of helium-4: mean miss 1.69 MeV on 2540 nuclei; half-lives from it follow the measured in rank with correlation 0.86 | 2.51 MeV and 0.78 for Bethe and Weizsäcker's five terms; 1.91 to 2.01 MeV with a shell term | a fit: two measured bindings, two fitted constants, about fifteen things put in; modern mass models do much better |

The paper's section *The numbers* adds Koide's ratio $\tfrac23$ (proven, given that a mass is the square of an amplitude) and
Zamolodchikov's eight $E_8$ mass ratios from the diagram (computed, applied to no particle).

## Is this the E8 theory that was refuted?

No, and the difference matters. Lisi (2007) placed gravity and the standard model together inside a real form of $E_8$.
Distler and Garibaldi (2009, arXiv:0905.2658) proved that no real form of $E_8$ contains the Lorentz group $SL(2, \mathbb{C})$
together with a commuting compact gauge group such that nothing of higher spin appears and the fermions are chiral. Their
first hypothesis is that the Lorentz group sits inside $E_8$. Here it does not: spacetime is what is perpendicular to $E_8$
in $E_{12}$, so the theorem does not apply. The chirality objection still bites, and we say where: inside $E_8$ every matter
multiplet comes with its mirror, a single left-handed multiplet has no mass term from the bracket, and which closed set of
states is kept (the left-handed one) is **put in**. Spin is not inside $E_8$ beside the charges either; it enters as a product
with the walk's spinor, also put in. The nearest earlier rank-12 construction is Truini, Marrani, Rios and Irwin
(arXiv:2012.10227), who read the complement as momentum.

## What is not obtained

- The strengths of the forces: the fine-structure constant, the strong coupling, their running.
- The masses. From amounts on roots no hierarchy is forced (the up-type quarks come out as $(r, r, 0)$); a fitted construction
  with about thirty choices for seventeen measured values misses ($\chi^2 = 135$) and is not a result. No mixing angle, no
  Higgs sector, no neutrino mass, no overall mass scale.
- Why the left hand; why twelve; which of the shed frames are light; the full Lorentz group (a boost along one axis is shown,
  rotations are not); orbital motion and sizes in nuclei; gravitational waves and many bodies (two bodies move as Einstein's at
  first post-Newtonian order only with the rule of motion put in).
- The two readings behind gravity, a clock $N = \alpha/\omega$ and a ruler $\psi^2 = (2\omega)^2$: one rule, put in, not
  derived.
- For Born's rule: that a chance is a function of the state, and the continuum. Where $\mathbb{Q}(\sqrt2, \sqrt5)$ sits in the
  reals is the observer's choice, put in.

## Where it could be wrong

**Directions nobody has seen.** Counted by the charges, the fourth generation gives four light neutrinos; the $Z$ width
measures three. Nothing observed matches the twelve X roots. The two W have no empty ticks, so no own time, while the
measured W has a width. Each is a problem for the reading, not a prediction.

**The black sphere.** The clock stops ($N = 0$) exactly when every tick carries a bit, at $r = M/2$ in isotropic coordinates.
Counts are never negative, one of the few things we put in, so there is no inside: beyond $r = M/2$ a share would be negative,
and $r \to M^2/4r$ carries the chart's inside onto the outside again. We postulate a black sphere, not a black hole, and a body
turns back strictly outside it (proven). A surface that returns infalling matter is not seen; a shedding of energy in the strong
zone would be needed and is not in the model.

**Short wavelengths.** The walk departs from the Lorentz shell at fourth order, with a hand and by direction, and light's speed
depends on direction. The size scales with the lattice spacing, which is bounded but not fixed; which walk is the model's is
open, and the comparison with photon arrival times is not done.

**Counting in a large structure.** $E_8$ has many counts. Where a count matches a known series (the shell closures, the
lepton phase $2/9$) and no theorem ties it to a mechanism, we call it a reading. Lean proves the mathematics; it does not prove
that a root *is* an electron.

## Check one claim

The complement of $E_8$ in $E_{12}$ is spanned by four null vectors with mutual products $-1$, Gram matrix $1 - J$ and
determinant $-3$: signature $(3, 1)$ (record `CRY-531`).

**In a minute, without Lean.** With Python 3.10 or later:

```sh
git clone https://github.com/modemuser/physics && cd physics
pip install -r requirements.txt
cd sims/run1612 && python3 run.py | grep '^3 '     # about a second; also writes results.json in this folder
```

The line for $d = 3$ (that is $E_{12}$) shows `'det': -3`, `'signature': [3, 1]`, `'gram_is_I_minus_J': True` and
`'num_shortest_null': 8` (the four links and their opposites). This is a computation in exact arithmetic, not a proof.

**The proof, in Lean: a few minutes, or about half an hour.** Every module of `src/lean/Physics/` imports the trunk
`Physics.E8.Basic` (the 240 roots as an explicit list), which is not in Mathlib's cache. From the root of the clone:

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh   # Lean's installer
tools/get-build.sh                                   # Mathlib prebuilt (about 7 GB), and our build of the last release if it has one
lake build Physics.SpaceTime.FourNullLinks           # the file, with the trunk if it was not fetched
lake env lean src/lean/Physics/SpaceTime/FourNullLinks.lean   # no output: every proof in the file checked again
```

The same lines work either way, and `tools/get-build.sh` takes the fast route when it can:

| | Download and disk | Wait | Memory |
|---|---|---|---|
| **Fetch our build** (the release has it attached) | Mathlib's 7 GB, and about 10 GB of ours | a minute or two | about 6 GB |
| **Build it yourself** (no build attached, or another toolchain) | Mathlib's 7 GB only | about half an hour, once | about 11 GB |

Fetched, our build is used as it is, and `lake build` compiles only what changed since the release. Built yourself,
the trunk takes about 22 minutes (measured, with a peak of 10.6 GB), and every file after it about a minute. Build one
module at a time: several heavy modules side by side can exhaust a laptop's memory (`tools/heavy_modules.log` lists the
heavy ones; `python3 tools/claim.py <id>` flags those a claim depends on).

Read the file: `det_G` ($\det G = -3$), `n_orth_E8` (each $n_i$ is perpendicular to $E_8$), `links_gram`
($\langle n_i, n_j\rangle = -1$, $\langle n_i, n_i\rangle = 0$), `w_square` ($\langle w, w\rangle = -12$ for
$w = n_1 + n_2 + n_3 + n_4$). Its header says what it does **not** show. Then `python3 tools/claim.py CRY-531` prints the
record, what rests on it and how to print the axioms of each theorem; on the map,
[`one-map.html#CRY-531`](https://physics.misera.org/one-map.html#CRY-531).

## The state of the claims

<!-- COUNTS:START -->
| | count |
|---|---|
| proven in Lean (no `sorry`, standard axioms only) | 673 records, 1107 files |
| computed, with a script | 1093 |
| assumed (put in or adopted), each counted once | 36 |
| open questions and debts | 135 |
| failed, withdrawn or parked, kept on the map | 93 (7 failed, 1 withdrawn, 85 parked) |
| established results (published or measured, set as targets): reached / not yet / different | 66 (32 filled, 34 in part) / 73 / 7 (of 146) |

*(Generated by `tools/render_readme_counts.py`: `3389` total records — `1844` `bottom-up`, `269` `mixed`, `1276` `top-down`; `103` spine sections, `927` structured claims: `390` Lean, `294` exact, `149` numeric, `94` readings; archived top-down tree has `477` proven, `159` computed, `33` failed, `371` open.)*

| Library | Role | Files | Theorems / Lemmas |
|---|---|---:|---:|
| `Physics` | Bottom-up: derived from $E_8$, its tick, the stack at $E_9$ and the complement at $E_{12}$ | 528 | 13419 |
| `Reached` | Bottom-up: named laws, each stated in the file that proves the objects of `Physics` meet it | 71 | 3253 |
| `TopDown` | Top-down: an earlier formalisation that puts the target in and checks it on the model | 405 | 6131 |
| `Mixed` | Results that use both trees | 101 | 2247 |
| `Laws` | Empty for now (a placeholder): meant for laws in textbook form, with no object of `Physics` | 1 | 0 |
| `Contrib` | Outside contributions awaiting review (a placeholder) | 1 | 0 |
| **Total** | | **1107** | **25050** |
<!-- COUNTS:END -->

The Lean code is in six libraries, in two trees kept apart by the build. **Bottom-up**: `Physics` is derived from $E_8$, its tick,
the stack at $E_9$ and the complement at $E_{12}$, and imports nothing but itself and Mathlib; `Reached` states named laws
(Newton's, Maxwell's, Coulomb's, Schwarzschild's and others) next to the proofs that the objects of `Physics` meet them: a law is stated in
the file that reaches it, not in a library of its own. **Top-down**: `TopDown` is an earlier formalisation that puts the target in and checks it on the
model; it never imports `Physics`. `Mixed` holds results that use both trees. `Laws` is meant for the named laws in textbook form,
with no object of `Physics`; it is empty for now (one placeholder file), and moving the law statements out of `Reached` into it
is work still to do. `Contrib` is for outside contributions not yet reviewed (one placeholder file). `tools/check_imports.py`
checks the rule on every push: the derived tree never imports a result that assumes its target.

## Layout

```
README.md AGENTS.md CONTRIBUTING.md CITATION.cff LICENSE LICENSE-text NOTICE   the front door
lakefile.toml lean-toolchain lake-manifest.json requirements.txt                the build (Lean, Python)
src/        the physics as programs, one folder a language:
  lean/     the Lean libraries Physics, Laws, Reached, Mixed, TopDown, Contrib (srcDir; module names start at the library)
  python/   the package physics, the core: it generates the physics; its tests are the measured world
paper/      the papers' LaTeX sources (note, letter, article, book, questions) and their figures (paper/figures/)
registry/   the records, one a claim (registry/results/*.jsonl), the sections they are filed under (headlines.json), the established results
sims/       the runs, runNNNN/ each with its script and lab notes
scripts/    the generators (map, web papers, the illustrated article) and searches
tools/      the checks, claim lookup, claim pages, tools/build_site.sh
notes/      three notes: the glossary, the established results in full, the two trees
docs/       generated Markdown indexes: MAP.md, MAP-old.md, ESTABLISHED.md, SPINE-INDEX.md; and PREMISES.md
site/       not tracked: every generated page, as GitHub Pages serves it (tools/build_site.sh)
```

## How this was made

I did this in five intense weeks (8 November to 11 December 2026), working with AI agents. The picture and the
questions came from my mind. The machines put my thoughts into mathematics, checked whether the mathematics holds
together, and found the logical flaws quickly. Then they tested whether it tells the story of the measured world, and
refined it, round after round. This is the loop a theoretical physicist works in, and AI made it open to me, someone
with a broad but not a specialist's training.

The work ran in layers: Claude orchestrated subagents, among them a Gemini orchestrator with subagents of its own, all
on one machine. Each agent saw only part of the work and forgot what had happened the day before. I was the one context
that held it all together, chose among the pieces, and steered. Because so much was done by machines, nothing here asks to be trusted: every
claim says how it is checked, and the build checks it.

The longer story, of why and how: [How this was made](HOW-IT-WAS-MADE.md), also
[on the site](https://physics.misera.org/how-it-was-made.html).

## Licences, contributing, citing

- Code, scripts and Lean: Apache License 2.0 ([`LICENSE`](LICENSE)). Text and figures: CC BY 4.0 ([`LICENSE-text`](LICENSE-text)).
- Checks, issues and counter-arguments are welcome: see [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AGENTS.md`](AGENTS.md).
- Contact: physics (at) misera (dot) org. For anything that others may want to read, an issue or a discussion is better.
- To cite (no DOI yet):

```bibtex
@misc{exceptional-universe-2026,
  title        = {The Exceptional Universe: Particles from {$E_8$}, spacetime from {$E_{12}$}, and gravity and the quantum from {$E_9$}, the modem between them},
  year         = {2026},
  howpublished = {GitHub repository \texttt{modemuser/physics}},
  url          = {https://github.com/modemuser/physics}
}
```
