<!-- front: written by tools/readme_front.py from paper/title.tex and paper/abstract.tex -->
# A Theory of Physics in Git: From Quarks to Water

*Counts and reflections put Einstein, Dirac, Schrödinger and Bell on one ladder*

> How much of established physics can be reached from whole numbers? We put physics in Git: every established law and measured table is first written down as a target, with its source, and a program then checks whether the physics generated from counts and reflections reaches it. The counts are ticks, each empty or carrying a bit; the reflections are the nine of affine $E_8$, one turn of which is a tick. At the ninth node counting becomes measuring: shares of counts turn into velocity, angle and rapidity, $u=\sin\theta=\tanh\eta$, a step we call the modem.
>
> Generated so far, each as the effective theory at its level: the multiplets and charges of the standard model, Schwarzschild's metric and Einstein's equations, Born's rule and Bell's correlation, Dirac's hydrogen. From one phase, $2/9$, come the muon and tau mass ratios within $10^{-4}$; from the measured fine-structure constant and masses, all 66 hydrogen levels of NIST's table within $10^{-5}$; from two measured nuclei and a fitted cluster formula, 2539 nuclear bindings to a median of 0.13%.
>
> What is put in stands once in a ledger, and each entry can be swapped to see what breaks. More than five hundred targets are not yet reached, each a failing check that states its target. They are the roadmap, and every step so far, the wrong ones included, is in the history.

<!-- /front -->

Nothing here has been peer reviewed; it is published so that it can be checked.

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
What is put in stands once, in [the ledger](https://physics.misera.org/ledger.html) (`physics.config`).

## Use it

With Python 3.10 or later (CI uses 3.11):

```sh
git clone https://github.com/modemuser/physics && cd physics
python3 -m venv .venv && source .venv/bin/activate   # a virtual environment, suggested
pip install -r requirements.txt             # from the clone's root
cd src/python
python -m physics.tests.test_sides          # one module's tests: seconds
python -m physics.tests.run_all             # the whole suite: several minutes
```

A first look at the package:

```python
from physics.math import e8
from physics.machine import tick, chronon

w = tick.tick_matrix()        # the tick: the nine reflections of affine E8, each once
e8.matrix_order(w)            # its order, the day: 30
chronon.step(e8.ROOTS[0])     # one chronon carried one tick: alpha -> w alpha
```

Check one claim, with its record, its tests and its Lean theorems, or search the records first:

```sh
python3 tools/claim.py CRY-531
python3 scripts/registry.py find Koide
```

The Lean proofs need [elan](https://github.com/leanprover/elan); `tools/get-build.sh` fetches Mathlib prebuilt (and our
build of the last release, if it has one attached), then `lake build <Module>` builds one module. Build one module at a
time on a laptop: [`CONTRIBUTING.md`](CONTRIBUTING.md) section 7 says how long and how much memory.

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
notes/      the glossary, the established results in full, working notes
docs/       generated Markdown indexes (MAP.md, ESTABLISHED.md, SPINE-INDEX.md, ...) and PREMISES.md
holodeck/   parked: an earlier viewer, kept, not built
sandbox/    one standalone page, the layered screen (tools/layers_3d.py); not on the site
site/       not tracked: every generated page (tools/build_site.sh)
```

## Collaborate

- **Contributing**: [`CONTRIBUTING.md`](CONTRIBUTING.md) also has the gates before a pull request and how a change
  lands. Before a pull request, `tools/check.sh` runs the checks CI runs.
- **Reviewing**, for people and for programs: [`AGENTS.md`](AGENTS.md).
- **How it was made**, by one person working with AI agents: [`HOW-IT-WAS-MADE.md`](HOW-IT-WAS-MADE.md), also
  [on the site](https://physics.misera.org/how-it-was-made.html).
- **Licences**: code, scripts and Lean under Apache 2.0 ([`LICENSE`](LICENSE)); text and figures under CC BY 4.0
  ([`LICENSE-text`](LICENSE-text)).
- **Citing**: [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" reads it).
- **Contact**: physics (at) misera (dot) org. For anything others may want to read, an issue or a discussion is better.
