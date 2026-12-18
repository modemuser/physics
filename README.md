# Physics, Generated

*A Python package that generates the effective theories of physics, whose tests are the measured world, with Lean 4
proofs beneath it and one paper at four depths that says what it reaches.*

This repository continues the Dynkin diagram of $E_8$ one node at a time and reads off what each step gives: the
standard model's multiplets and charges from the 240 roots, the modem at nine nodes where whole counts become a
velocity, and spacetime at twelve. It holds three things that must agree:

- **`physics`**, a Python package in four parts, `math` (the root systems and their reflections), `machine` (the tick,
  the chronon and the holon), `modem` (where counts become measured values) and `observer` (the named laws and the
  measured tables). Its tests are the published laws and the measured data, each with its source; a target not yet
  reached is a test that fails and says so.
- **Lean 4 proofs** of the counting below the modem, in six libraries under `src/lean/`.
- **One paper at four depths** (a note, a letter, an article and a book) and a site that renders them with live figures. What is
  claimed, how far it reaches and what is not reached is said only there, each claim marked with the record, test or
  theorem behind it.

Nothing here has been peer reviewed; it is published so that it can be checked. The method, **test-driven physics**,
is a short essay in [`METHOD.md`](METHOD.md) (generated from [`procedure/rules.toml`](procedure/rules.toml); on the
site, [the method page](https://physics.misera.org/method.html)).

## Install and run the tests

With Python 3.10 or later (CI uses 3.11):

```sh
git clone https://github.com/modemuser/physics && cd physics
pip install -r requirements.txt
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

## Read on

The web pages at <https://physics.misera.org/> are the same text as the PDFs, with live figures. The four depths say
one thing at four lengths:

1. **The note**, the shortest, read on its own: [the page](https://physics.misera.org/note.html) or
   [the PDF](https://github.com/modemuser/physics/releases/latest/download/Counts-and-Reflections-Note.pdf).
2. **The letter**, the whole line in short, with its equations: [the page](https://physics.misera.org/letter.html) or
   [the PDF](https://github.com/modemuser/physics/releases/latest/download/Counts-and-Reflections-Letter.pdf).
3. **The article**, the full journal paper with its derivations: [the page](https://physics.misera.org/article.html)
   or [the PDF](https://github.com/modemuser/physics/releases/latest/download/Counts-and-Reflections-Article.pdf). Its
   section 6 and its two appendices list what is put in and every target not reached.
4. **The book**, the same line at full length, the text we keep writing: [the page](https://physics.misera.org/book.html)
   or [the PDF](https://github.com/modemuser/physics/releases/latest/download/Counts-and-Reflections-Book.pdf).

Beside them:

- **The open problems**, as the list of unsolved problems in physics states them, each with what the framework answers
  today: [answers](https://physics.misera.org/answers.html).
- **The objections** a referee raises first, each answered: [questions](https://physics.misera.org/questions.html).
- **The visuals**, the machine, the modem and spacetime as moving pictures:
  [visuals](https://physics.misera.org/visuals/index.html).
- **The tables**, the numbers at a glance, with the measured comparisons beside them:
  [tables](https://physics.misera.org/tables/index.html).
- **The evidence**: the map [`one-map.html`](https://physics.misera.org/one-map.html) (every record, its state and its
  history), the records in [`registry/`](registry/) (schema in [`registry/README.md`](registry/README.md)), the Lean
  libraries in [`src/lean/`](src/lean/) and the runs in [`sims/`](sims/).

## Layout

```
README.md METHOD.md CONTRIBUTING.md AGENTS.md HOW-IT-WAS-MADE.md   the front door
CITATION.cff LICENSE LICENSE-text NOTICE                           citing and licences
lakefile.toml lean-toolchain lake-manifest.json requirements.txt   the build (Lean, Python)
procedure/  the method's one source, rules.toml (METHOD.md is generated from it)
src/        the physics as programs, one folder a language:
  python/   the package physics: math, machine, modem, observer, and its tests (physics/tests)
  lean/     the Lean libraries Physics, Reached, Laws, Mixed, TopDown, Contrib
paper/      the papers' LaTeX sources: the title, the abstract, note, letter, article, book, answers, questions,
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
site/       not tracked: every generated page (tools/build_site.sh)
```

## More

- **How it was made**, by one person working with AI agents: [`HOW-IT-WAS-MADE.md`](HOW-IT-WAS-MADE.md), also
  [on the site](https://physics.misera.org/how-it-was-made.html).
- **Contributing**: [`CONTRIBUTING.md`](CONTRIBUTING.md): setting up, the commands, what a run adds, the two Lean
  trees, building on a laptop, the gates before a pull request and how a change lands. Before a pull request,
  `tools/check.sh` runs the checks CI runs.
  **Reviewing**, for people and for programs: [`AGENTS.md`](AGENTS.md).
- **Licences**: code, scripts and Lean under Apache 2.0 ([`LICENSE`](LICENSE)); text and figures under CC BY 4.0
  ([`LICENSE-text`](LICENSE-text)).
- **Citing**: [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" reads it).
- **Contact**: physics (at) misera (dot) org. For anything others may want to read, an issue or a discussion is better.
