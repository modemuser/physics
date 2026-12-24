<!-- front: written by tools/readme_front.py from paper/title.tex and paper/abstract.tex -->
# A Theory of Physics in Git: From Quarks to Water

*Counts and reflections put Einstein, Dirac, Schrödinger and Bell on one ladder*

> How much of established physics can be reached from whole numbers? We put physics in Git: every established law and measured table is first written down as a target, with its source, and a program then checks whether the physics generated from counts and reflections reaches it. The counts are ticks, each empty or carrying a bit; the reflections are the nine of affine $E_8$, one turn of which is a tick. At the ninth node counting becomes measuring: shares of counts turn into velocity, angle and rapidity, $u=\sin\theta=\tanh\eta$, a step we call the modem. Spacetime stands perpendicular to $E_8$, at twelve nodes, not inside it.
>
> Generated so far, each as the effective theory at its level: the multiplets and charges of the standard model, Schwarzschild's metric and Einstein's equations, Born's rule and Bell's correlation, Dirac's hydrogen. From one phase, $2/9$, come the muon and tau mass ratios within $10^{-4}$; from the measured fine-structure constant and masses, all 66 hydrogen levels of NIST's table within $10^{-5}$; from two measured nuclei and a fitted cluster formula, 2539 nuclear bindings to a median of 0.13%.
>
> What is put in stands once in a ledger, and each entry can be swapped to see what breaks. More than seven hundred targets are not yet reached, each a failing check that states its target. They are the roadmap; every step, wrong ones included, is in the history. We predict nothing new yet: first comes all that is established.

<!-- /front -->

<!-- standing: written by tools/readme_front.py from registry/established.json and paper/counts.tex -->
**Where it stands:** of 209 published observations listed as targets, 48 are reached and 49 in part; 708 targets are not reached, each a failing test that states its target. The live counts, law by law and field by field, are on [the status page](https://physics.misera.org/status/).
<!-- /standing -->

Nothing here has been peer reviewed; it is published so that it can be checked. It was made in six weeks by one
person, not a physicist, working with AI agents: [how it was made](https://physics.misera.org/how-it-was-made.html)
tells that story. Everything below is also on the site, with live figures: <https://physics.misera.org/>.

## What this repository is

The physics, its targets and its papers in one history. Three things are held here and must agree:

- **`physics`**, a Python package in four parts, `math` (the root systems and their reflections), `machine` (the tick,
  the chronon and the holon), `modem` (where counts become measured values) and `observer` (the named laws and the
  measured tables). Its tests are the targets: the published laws and the measured data, each with its source. A
  target not yet reached is a test that fails and says so.
- **Lean 4 proofs** of the exact statements, from the counting below the modem to Schwarzschild's metric and
  Tsirelson's bound, in six libraries under `src/lean/`.
- **One paper at four lengths** (a note, a letter, an article and a book) and a site that renders them with live
  figures. What is claimed, how far it reaches and what is not reached is said only there, each claim marked with the
  record, test or theorem behind it.

The method, physics in Git, is a short essay in [`METHOD.md`](METHOD.md) (generated from
[`procedure/rules.toml`](procedure/rules.toml); on the site, [the method page](https://physics.misera.org/method.html)).
What is put in stands once, in `physics.config`.

## What is new in 0.3: energy and mass

- **Energy, momentum and mass from the ticks.** The sums of a particle's bits are its charges; the sums of their squares
  are an energy and a momentum, fixed by hypercharge, weak isospin and colour, with $E^2 = p^2 + m^2$.
- **One mass formula.** It gives the charged leptons' ratios within $10^{-4}$. The quarks' four ratios miss by two to
  sixteen per cent.
- **Three generations.** If no place in use may be told from another, the anomalies cancel for three generations and
  for no other number. That condition is an ansatz, and [the questions page](https://physics.misera.org/questions.html)
  says what falls without it.
- **The proton from its quarks.** Two up quarks and a down quark add up to the electron turned over.

The short way in is the standalone paper, *From ticks to the standard model*
([source](paper/standalone/ticks-to-the-standard-model/ticks-to-the-standard-model.tex)).

## Use it

With Python 3.12 or later (CI uses 3.12):

```sh
git clone https://github.com/modemuser/physics && cd physics
python3 -m venv .venv && source .venv/bin/activate   # a virtual environment, suggested
pip install -r requirements.txt             # from the clone's root
cd src/python
python -m physics.tests.test_sides          # one module's tests: seconds
python -m physics.tests.run_all             # the whole suite: several minutes
```

Check one claim, with its record, its tests and its Lean theorems, or search the records first:

```sh
python3 tools/claim.py CRY-531
python3 scripts/registry.py find Koide
```

The Lean proofs need [elan](https://github.com/leanprover/elan); `tools/get-build.sh` fetches Mathlib prebuilt (and our
build of the last release, if it has one attached), then `lake build <Module>` builds one module. Build one module at a
time on a laptop: [`CONTRIBUTING.md`](CONTRIBUTING.md) section 7 says how long and how much memory.

## See it work

Three things a theory on paper cannot do, each a few seconds from `src/python`.

**A target reached, and a target not reached.** The mass formula's targets are the measured mass ratios, each with its
source. One module runs them:

```sh
python -m physics.tests.observer.particles.test_day_and_height_ratios
```

```text
ok test_target_the_charged_leptons
xfail test_target_charm_over_up -- c/u: 571.1 against 511.5 +- 11 (+11.6 per cent; ...)
xfail test_target_top_over_charm -- t/c: 265.5 against 271.3 +- 2.8 (-2.2 per cent; ...)
...
```

`ok` is a target reached: the muon and tau mass ratios against the measured ones. `xfail` is a target not reached: it
stays in the suite as a failing test that says what is missing, until the physics reaches it.

**A number followed to where it comes from.** The electron's bits, squared and summed over a frame of thirty ticks, are
an energy and a momentum. They give one phase, and the phase gives the masses:

```python
from physics.observer.particles import one_formula

one_formula.energy_momentum("leptons")             # (27, 9): counts, not electronvolts
one_formula.phase("leptons")                       # 2/9, which is m^2 / 4 E^2 with m^2 = 27^2 - 9^2
one_formula.ratios("leptons")                      # (206.770, 16.818); measured: (206.768, 16.818)
```

**A setting swapped.** What is put in stands once, in the ledger. Swap an entry and see exactly what breaks. The three
generations rest on one sentence, that nothing is told from another that the machine does not tell apart:

```python
from physics import config
from physics.observer.particles import three_places

{len(places) for places, _ in three_places.consistent_and_alike()}        # {3}: three generations
with config.override(nothing_told_apart="a turn round the places only"):  # ask for less
    {len(places) for places, _ in three_places.consistent_and_alike()}    # {3, 4, 5}: four and five would pass too
```

Every entry of [the ledger](https://physics.misera.org/ledger.html) can be swapped this way, the order of the nine
reflections included, and [the dependence page](https://physics.misera.org/dependence.html) shows for each setting
which tests turn red when it is swapped.

## Read it

The lines above are the abstract. Each longer text says the same with more of the detail; the web pages at
<https://physics.misera.org/> are the same text as the PDFs, with live figures.

1. **The note**, the shortest, read on its own; it opens with the summary, the results at a glance:
   [the page](https://physics.misera.org/note.html) or
   [the PDF](https://github.com/modemuser/physics/releases/latest/download/Physics-in-Git-Note.pdf).
2. **The letter**, the whole line in short, with its equations: [the page](https://physics.misera.org/letter.html) or
   [the PDF](https://github.com/modemuser/physics/releases/latest/download/Physics-in-Git-Letter.pdf).
3. **The article**, the full journal paper with its derivations: [the page](https://physics.misera.org/article.html)
   or [the PDF](https://github.com/modemuser/physics/releases/latest/download/Physics-in-Git-Article.pdf). Its
   section 6 and its two appendices list what is put in and every target not reached.
4. **The book**, the same line at full length, the text we keep writing: [the page](https://physics.misera.org/book.html)
   or [the PDF](https://github.com/modemuser/physics/releases/latest/download/Physics-in-Git-Book.pdf).

Beside them:

- **The open problems**, as the list of unsolved problems in physics states them, each with what the framework answers
  today: [answers](https://physics.misera.org/answers.html).
- **The objections** a referee raises first, each answered: [questions](https://physics.misera.org/questions.html).
- **The visuals**, the machine, the modem and spacetime as moving pictures:
  [visuals](https://physics.misera.org/visuals/index.html).
- **The tables**, the numbers at a glance, with the measured comparisons beside them:
  [tables](https://physics.misera.org/tables/index.html).
- **The evidence**: the map [`progress.html`](https://physics.misera.org/progress.html) (every record, its state and its
  history), the records in [`registry/`](registry/) (schema in [`registry/README.md`](registry/README.md)), the Lean
  libraries in [`src/lean/`](src/lean/) and the runs in [`sims/`](sims/).

## Extend it

The map is laid: the whole of physics as far as we can see it, from quarks to water, law by law and measured table
by measured table, each a target with its source. What is reached stands green; the blind spots are visible, each a
failing test that says what is missing. It is ready to be built on.

A new piece of physics starts as a target; the steps are in [`METHOD.md`](METHOD.md#rule-1), section 1.
[`CONTRIBUTING.md`](CONTRIBUTING.md) says how the work is organised: setting
up, the commands, what a run adds, the records and their numbers, the two Lean trees, building on a laptop. Where
things are:

```
README.md METHOD.md CONTRIBUTING.md AGENTS.md HOW-IT-WAS-MADE.md   the front door
CITATION.cff LICENSE LICENSE-text NOTICE                           citing and licences
lakefile.toml lean-toolchain lake-manifest.json requirements.txt   the build (Lean, Python)
pyrightconfig.json                                                 the type checker's settings
.github/    the CI workflows (ci.yml, issues.yml)
procedure/  the method's one source, rules.toml (METHOD.md is generated from it)
src/        the physics as programs, one folder a language:
  python/   the package physics: math, machine, modem, observer, and its tests (physics/tests)
  lean/     the Lean libraries Physics, Reached, Laws, Mixed, TopDown, Contrib
paper/      the papers' LaTeX sources: the title, the abstract, the summary, note, letter, article, book, answers, questions,
            and site-words.tex, every word the site shows
registry/   the records, one a claim (registry/results/*.jsonl), the book's sections, the established results
sims/       the runs, runNNNN/ each with its lab notes
visuals/    the moving pictures of the machine, the modem and spacetime, built from the package
sheets/     the cheat sheets (TeX) and the measured tables the site draws
scripts/    the generators (the map, the web papers) and the searches
tools/      the checks (tools/check.sh), claim lookup, the commit tool, the site build
notes/      the established results in full, working notes that runs cite
docs/       PREMISES.md and the site's navigation rules; the generated indexes (MAP.md, ...) are written here, not tracked
holodeck/   parked: an earlier viewer, kept, not built
site/       not tracked: every generated page (tools/build_site.sh)
```

## Collaborate

- **Contributing**: [`CONTRIBUTING.md`](CONTRIBUTING.md) also has the gates before a pull request and how a change
  lands. Before a pull request, `tools/check.sh` runs the checks CI runs.
- **Reviewing**, for people and for programs: [`AGENTS.md`](AGENTS.md).
- **Licences**: code, scripts and Lean under Apache 2.0 ([`LICENSE`](LICENSE)); text and figures under CC BY 4.0
  ([`LICENSE-text`](LICENSE-text)).
- **Citing**: [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" reads it).
- **Contact**: physics (at) misera (dot) org. For anything others may want to read, an issue or a discussion is better.
