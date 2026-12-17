# Run 2751: the package's root split four ways (math, machine, modem, observer), as a tested move script

Record: CRY-NEW-546 (text in the report; not written into crystal.jsonl by this run).

**TEST-DRIVEN PHYSICS. Every target, every run, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

## The target, red first

`tests/test_sides.py::test_the_package_root_is_split_four_ways` (the owner, 16 Dec): red at b5027780 on 29 entries at the
root outside math, machine, modem, observer (alphabet.py, atoms, blanks.py, cheatsheet.py, counts.py, cube.py,
depth.py, dictionary.py, e8, light, machine_sheet.py, markov.py, molecules, nuclei, observer.py, particles,
pipeline.py, quantum, rotation_sheet.py, scoreboard.py, si.py, spacetime, stack, storeys.py, thermo, units.py,
universe.py, unskew.py, views_sheet.py). The shared root keeps `__init__`, config, bus, cache, sides, data, tests.

## Searched first

registry.py find and seen.py, twice each, in this repository and the private tree ("sides machine modem observer";
"package layout rename move"): the nearest records are CRY-NEW-219 (the split cleaned: every module has its side in
the code; this run turns those sides into folders), CRY-NEW-531/532 (the dictionary audit and its layers: names only
in the dictionary), CRY-NEW-516/521 (the machine holds no state), CRY-1553 (the map at the modem). No earlier record
moves the package. New relative to CRY-NEW-219: the side becomes the folder, and the move is a script that takes any
table. (Searched again at the end, with `find package root split folder`, `seen.py package split folders` and
`seen.py sides machine modem observer folder`: still no record that moves the package.)

## The course of the run (three briefs in one afternoon)

1. The brief: a four-way move, a mapping proposed by the coordinator.
2. The owner is still thinking: an inventory first (every module, what it is in the three sides' terms), and the script
   takes the mapping as a table, one line a module, nested folders allowed.
3. The owner settled the shape: math (E8, lattice, E_n series, bracket, icosians, honeycomb, counts, alphabet, storeys, a
   root's kind); machine = tick, chronon, holon, nothing else; modem in the order a bit passes (modulation,
   demodulation, projection, screen, stack, translation); observer (spacetime, dictionary, particles, nuclei, atoms,
   molecules, matter, cosmos, quantum, light, sheets); at most three levels; meetings all the modem's (splits: run
   2743). The coordinator's refinement: holons.py is the holon net (modem/screen); plate.py is the hop on the four
   null links with a put-in raster (modem/stack or modem/links: chosen modem/stack, beside links.py and the frames,
   because the plate's places ARE positions along the four links' stacks and links.py already sits there by the owner's list);
   signs, reflect, root_reading, trinification, two_ticks, loop, condensate classified (below).

## Predictions (written before the proof runs)

- every module of the package imports after the move (no shim);
- the touched tests and the whole suite: the same outcomes as on the unmoved tree, except (a) the four-way target
  turns green and loses its mark; (b) test_no_machine_module_bears_an_observers_name is reached too (world.py becomes
  machine/chronon.py, photon.py leaves the machine), so its mark goes; (c) test_sides' pin of the core packages' sides
  changes where the table moves a module across sides (the kinds: machine -> math);
- test_sides' debts: the move pays two (e8 -> the kinds, now both math; the holon net -> the screen, now both modem)
  and makes two (the chronon still reads reflect and plate, now the modem's: world.py's meeting and hop, the split of
  run 2743).

## What was built (scratch only; nothing moved in the shared checkout)

Three files, all in the scratchpad's `r2751/` folder (they are not in this repository: the brief allows only these
notes here; copy them in if they are to be kept):

- `draft_table.py <checkout>`: writes the DRAFT table from a checkout, one line a module, `old dotted -> new dotted`,
  the package first, then the tests (they mirror the package: a test goes beside its module by name, else by a
  hand list, else where most of its imports of its own old folder went; at most three folders deep). A test folder
  whose modules all leave goes with them. New modules since the draft land by their folder (run 2745's
  atoms.breit went to observer/atoms, run 2749's thermo.superconductivity to observer/matter/thermo unasked).
- `four_ways.table` (at b5027780) and `four_ways_fresh.table` (at a2fa283e): the draft. Any table the owner settles can
  be applied, nested folders included; a line `old -> old` stays.
- `move_four_ways.py --table <table> [--dry-run]`, run from the checkout's root: only moves and rewrites.
  1. checks the table (every old name a module of this checkout; no new name collides; no new name is an old name
     or under an old module that maps elsewhere, so one pass is enough; a stale table is refused);
  2. `git mv` every file; a new name with modules under it becomes a package (its module goes to `__init__.py`);
     an `__init__.py` with a docstring for each new folder; empty folders and caches removed;
  3. rewrites every tracked text file outside sims/, notes/, site/ and registry/results/: `from`/`import` lines
     (also inside strings), dotted names `physics.x.y`, paths `physics/x/y.py` and `tests/x/test_y.py`,
     package-relative names in quotes, pointers `\fn{x.y(...)}` and `fn:x.y` in the sheets, `__file__` climbs
     (`parents[n]`, `os.path.dirname` chains, `".."` joins), AST checks `n.module == "physics" ... a.name == "leaf"`,
     JSON files keyed by package paths (numbers_baseline.json, sheet_numbers_baseline.json), config's `used_by`
     and `MACHINE_MODULES`; the paper's `.tex` by dotted names only; registry records are history and are not
     rewritten (no test reads a moved name in them);
  4. sides.py: SIDES read off the folders (`physics.math`, `physics.machine`, `physics.modem`, `physics.observer`,
     with the observer's space-time, universe and dictionary kept as their own sides; settings, bus and data as
     they were); ALLOWED unchanged in meaning; DEBTS renamed, the ones the move pays struck and printed, the ones
     the table makes added with their reason and printed;
  5. the guards that read the layout by folder names follow the folders (test_procedure's run_all reader for
     nested packages; test_turn's storey guard scans math and machine; test_dictionary's folder list);
  6. a layout target the move reaches loses its mark (printed); test_sides' pin of the core packages' sides
     follows a module the table moves across sides (printed); procedure/rules.toml changed, so METHOD.md is
     regenerated by `tools/procedure.py --method`;
  7. prints a WARNING where a new folder bears a standard library's name (below).

## The draft mapping (the owner's shape of 16 Dec; the coordinator's refinement: machine = tick, chronon, holon)

204 package modules move (378 files with the tests, 22 folders), at a2fa283e:

- **math/**: alphabet, counts, units, cube, depth, markov; e8/ (bracket, bulk, en, first_numbers, honeycomb,
  icosian, lattice, reach, series); kind/ (today's particles/__init__, a root's kind; goldstones, invariants).
- **machine/**: tick; chronon (today's machine/world.py). Nothing else. The holon (one E8, 240 chronons as one
  grain) is not yet a module of its own: run 2743 extracts it.
- **modem/** (modem.py stays its `__init__`), in the order a bit passes:
  - modulation/ (modulation.py as `__init__`): tick_sides, tick_laws, windows, why_sides, lepton_power;
    machine.two_ticks, machine.loop;
  - demodulation/: durations, two_pairs, numbers; machine.root_reading;
  - projection/ (projection.py as `__init__`): lens, screen_turns;
  - screen/ (screen.py as `__init__`): layers, tick_screen, places, fluid, meeting_fluid, screen_depth;
    machine.holons -> holon_net, machine.meetings, machine.photon, machine.reflect; particles.chain,
    particles.feynman;
  - stack/ (today's top-level stack package): frame, bodies; e12_tick, links, march; machine.plate,
    machine.signs;
  - translation/ (translation.py as `__init__`): momentum, action, angular_momentum, walk_spin, x_spin,
    unification, screening, families_from_the_side, family_wheel; machine.condensate, machine.trinification.
- **observer/** (observer.py as `__init__`, so no attribute use changes): universe, dictionary, pipeline,
  scoreboard, si, blanks, cosmos (from spacetime, its side kept space-time); spacetime/, particles/ (the 24
  application modules and modem.rolling_triangle), nuclei/, atoms/, molecules/, light/, quantum/, sheets/
  (cheatsheet, machine_sheet, rotation_sheet, views_sheet, unskew, storeys), matter/ (thermo/, and nuclei.star,
  nuclei.crust).
- **data/** stays at the root (shared: measured values only from physics.data).

The full table is at the end of these notes.

### Decisions (editorial; each a line of the table, changeable without touching the script)

- Leaf names kept, except world -> chronon and holons -> holon_net (the owner's words).
- plate.py -> modem/stack/, not modem/links/: the plate's places are positions along the four links' stacks, and
  links.py sits in stack/ by the owner's list; a links/ folder would hold two modules split from their frames.
- signs -> modem/stack beside the plate (it picks a root or its opposite for the hop); reflect -> modem/screen (a
  meeting); root_reading -> modem/demodulation (a root's day read back as counts); trinification ->
  modem/translation (the turns of three read with the package's labels); two_ticks -> modem/modulation (the three
  clocks side by side and fused); loop -> modem/modulation (proposal: fold its one step into machine.tick, which
  would make it machine; it reads nothing today); condensate -> modem/translation (the vacuum: a selected
  direction, what a condensed root does not see, read off the bracket).
- particles' `__init__` (a root's kind) -> math/kind: its side changes machine -> math (test_sides' pin follows,
  printed by the script); goldstones (counted on E8's roots, reads only math) and invariants go with it.
- storeys -> observer/sheets/storeys, not math: today it reads the dictionary, the machine, the modem and names
  fields (the storeys sheet's back end). The owner places storeys in math; its math part (what is born at E_n) is split
  out in run 2743.
- cube stays beside units in math (it reads nothing and computes exponent vectors), although it names c, hbar, G and
  k_B; observer/cube is the other place if names decide.
- tests mirror the package; run 2744's and 2748's ring tests sit beside test_condensate.

### Do not fit (inventory column "fits"; wrong-way reads that were debts before and stay debts, renamed)

- `math.e8` reads the machine; `math.e8.icosian` reads the machine and the modem: math should read nothing.
- `math.kind` reads the dictionary (as particles/__init__ did).
- `machine.chronon` reads `modem.screen.reflect` and `modem.stack.plate`: two NEW debts the table makes (world.py's
  meeting and hop), struck by run 2743's split.
- PAID by the move: e8 -> particles (both math now) and holons -> modem (the holon net now on the screen).

## The splits are run 2743 (code work, not moves); the move comes FIRST

After the move, test_the_machine_only_ticks lists exactly run 2743's worklist (5 meetings, all in chronon.py), and the
splits write into their final folders, with no second rewrite of every import. In order:

1. machine/chronon.py (world.py): `meet`, `_meet_found`, `_meet_two`, `meetings` and the import of MeetFrame go to
   modem/screen (meetings.py); the hop on the plate goes to modem/stack; what is left only ticks. Pays the two new
   debts.
2. the holon: a new machine/holon.py (one E8, 240 chronons as one grain), taken from modem/screen/holon_net.py,
   whose net and meetings stay on the screen.
3. machine.photon, machine.plate, machine.reflect, machine.meetings moved whole to the modem; anything in them that
   only ticks comes back to machine/tick or machine/chronon.
4. storeys: its math (what is born at E_n, the shares by storey) to math/storeys.py; the readings stay in
   observer/sheets/storeys.py.
5. math.e8 and math.e8.icosian: their reads of the machine and the modem (old debts) out of math.

### Run 2743 is under way in the shared checkout (seen at the end of this run, read only)

Its uncommitted work there moves machine/meetings.py to modem/meetings.py and adds modem/meeting.py,
holon_meetings.py, world_meetings.py, meeting_plate.py ("read by the modem on the machine's ticking plate"),
meeting_rule.py (run 2728's light rule), and run 2753's modem/reading_point.py. So the splits are landing before the
move, not after; that is fine, because the table is drafted from the checkout as it stands. draft_table.py already
places them: every meeting in modem/screen, the reading point in modem/projection, tests/machine/test_meetings
beside its module (a preview drafted from the shared checkout read only, `four_ways_shared_preview.table`). If 2743
leaves the plate a pure ticking plate, keeping `machine.plate` in machine is one line of the table (today's draft
follows the coordinator: modem/stack).

## The command (for the coordinator, on the shared checkout, after run 2743 is committed)

```
cd <the repository root>
mkdir -p sims/run2751 && cp <scratch>/r2751/{move_four_ways.py,draft_table.py} sims/run2751/
.venv/bin/python sims/run2751/draft_table.py . > sims/run2751/four_ways.table   # the DRAFT; the owner edits here
.venv/bin/python sims/run2751/move_four_ways.py --table sims/run2751/four_ways.table --dry-run
.venv/bin/python sims/run2751/move_four_ways.py --table sims/run2751/four_ways.table
```

The script refuses a tree with uncommitted changes under src/python, tools, scripts, sheets, docs, procedure or
paper (an untracked module would not move; `--allow-dirty` overrides), and refuses a stale table. After it: read its
PAID / NEW DEBT / REACHED / SIDE CHANGED / NOTE / WARNING lines, run the whole suite and targets_watch, strike the two
reached targets from paper/article/B-not-reached.tex and the letter's count, then commit (no signature).

## Results: the proof

All on scratch worktrees of physics-cloud (`git worktree add --detach`); nothing moved in the shared checkout.

At b5027780 (the HEAD the run started from), unmoved tree `wt_before` against moved tree `wt_move`
(`move_four_ways.py --table four_ways.table`, which printed: 371 files move, 22 folders, 510 files rewritten):

| check | before the move | after the move |
|---|---|---|
| every module imports | (n/a) | 492 modules, 0 fail |
| the whole suite (run_all's 217 modules, in parallel) | 2586 tests, 8 FAIL | 2586 tests, 8 FAIL, the same 8 |
| outcomes compared test by test | | same 2586, different 0 |
| test_the_package_root_is_split_four_ways | expected failure (29 entries) | green, its mark removed by the script |
| test_no_machine_module_bears_an_observers_name | expected failure (photon.py, world.py) | green, its mark removed by the script |
| tools/targets_watch.py --fast | 307 targets: ok 307, REACHED 0, ERROR 0 | 305 targets (the two reached are no longer marked): ok 305, REACHED 0, ERROR 0 |
| check.sh's checks (no Lean, no pyright) and tools/test_*.py | (each line) | identical lines |

The 8 failures already there, before and after: test_cheatsheet's `fn:labels.STOREYS`, test_marks, test_numbers'
five-second timer (load), test_numwatch, test_paper's appendices and the letter's count, test_touched (2). Their
messages after the move differ only as they should: names printed at their new paths; the letter's count no longer
lists `sides`, and appendix B's list no longer holds the dictionary's target (both reached; the paper is to be
updated with the commit). The touched set the brief names (test_sides, test_dictionary, test_procedure,
test_numbers, test_config, test_turn, test_alphabet, test_one_text, test_cache, test_cheatsheet, test_paper) is
inside the whole suite and shows the same outcomes.

At 46b37cb9 (the cloud's HEAD when the report was written: run 2750 added nuclei/white_dwarf.py, run 2749 the
superconductivity, run 2747 the screen's depth, ...), fresh worktrees: the table was drafted again
(`draft_table.py`, 8 new modules and 10 new tests placed), and the script applied cleanly (384 files move, 525
rewritten, the same PAID, NEW, REACHED and SIDE lines as at b5027780):

| check | before | after |
|---|---|---|
| every module imports | | 509 modules, 0 fail |
| the touched set, test_targets, test_three_sides, and the 9 modules the full suite caught (22 modules) | 397 tests, 10 FAIL | 397 tests, the same 10 FAIL; same 397, different 0 |
| test_the_package_root_is_split_four_ways | expected failure (29 entries) | green, mark removed |
| test_the_machine_only_ticks (dabb0550) | expected failure: 19 meetings in the machine | expected failure: 5 meetings, all in machine/chronon.py (world.py's meet, _meet_found, _meet_two, meetings, the import of MeetFrame): run 2743's worklist |
| test_no_machine_module_bears_an_observers_name | expected failure | green, mark removed |

At 46b37cb9 the failures already there include run 2750's own (white_dwarf.py's typed 120 and its 35 bare numbers);
after the move test_alphabet reports them at observer/matter/white_dwarf.py, which shows its re-aimed scan still walks
the whole package.

Results against the predictions: every one held (all modules import; the same outcomes test by test; the two layout
targets reached and unmarked; the kinds' pin changes machine -> math; debts paid e8 -> the kinds and holons -> the
screen, made chronon -> reflect and chronon -> plate). What the predictions did not foresee: the touched tests were
not enough to show it; the first full suite found 8 failures (Slips).


## Slips (in the order they happened)

- The first rewrite put a moved name into code held in a string (test_turn's scanner check `alphabet.turn()` became
  `math.alphabet.turn()`, so the scanner's own check failed): single-word relative names in strings are now rewritten
  only as pointers (`\fn{`, `fn:`); two-word ones everywhere.
- An import line inside a string kept its real newline after the rewrite; it now writes `\n` in a string.
- A helper the sheets build (`\fn{{storeys.born(...)}}`, a doubled brace in an f-string) was missed; the pointer test
  now reads the whole file around a string piece.
- Test folders whose modules all left kept their `__init__.py` as a stray module (tests/atoms.py and eight more):
  found on the fresh tree in the diff's added files; draft_table now moves such a folder with its modules. The first
  full run on the moved tree was stopped and run again with the corrected table.
- The touched tests were the same before and after, but the first full suite on the moved tree was not: 8 tests
  failed that passed before. The full suite is the proof; the touched set was not enough. Seven kinds of name the
  rewrite had missed, each now a generic rule of the script:
  (a) a path in string pieces, `os.path.join(root, "src", "python", "physics", "particles", "pdg_views.py")`
      (tools/build_status.py; test_site_status);
  (b) a climb followed by names, `os.path.join(dirname(...), "..", "..", "spacetime")` (test_stretch: the climb was
      re-aimed, the name after it was not);
  (c) a bare module name in a tuple of package-relative names, `('machine.chronon', 'universe')` (photon's ledger of
      light; test_light_lead imports each);
  (d) a climb anchored on a moved module's `__file__`: `Path(e8.__file__).resolve().parents[2]` (test_hidden_choices'
      subprocess path) and `Path(E.__file__).parent` (test_found_meetings scanned the plate's new folder in place of
      the machine);
  (e) test references `particles/test_pdg_views.py::fn` in the generated sheets/pdg.json (JSON outside the package
      was skipped whole);
  (f) a quoted prefix with a trailing dot, `u.startswith("nuclei.chart.")` (tools were kept off the quoted pass);
  (g) test_found_meetings' NAMING_DEBTS listed trinification and two_ticks, machine modules reading a root's name: the
      move takes both off the machine, so the guard finds them stale; struck and printed, as sides.DEBTS.
- A silent one, found only by reading for (d): test_alphabet's `root = os.path.dirname(os.path.abspath(A.__file__))`
  walked the whole package for typed 30s and 120s; after the first move it walked only physics/math and still
  passed. Rule (d) re-aims it at the package. A sweep for any old root folder still used as a path piece found none.
- The fresh table was once drafted from an already moved tree; the script refused it ("not modules of this
  checkout"), as it should.

## Limits

- A WARNING, not fixed: `physics/math/` and `physics/tests/math/` bear the name of Python's standard `math`. A file at
  the root of `physics/` or `physics/tests/` run by path (`python src/python/physics/tests/test_cache.py`) imports the
  package's math in place of the library's and fails (seen: `module 'math' has no attribute 'log'`). `python -m`
  (tools/commit.py, targets_watch, run_all) is unaffected, and so are files run by path deeper down (the docstrings
  that say "Run: python src/python/physics/tests/machine/..." still work). No docstring tells a root file to be run by
  path. Keep the owner's name and run modules with `-m`, or name the folder otherwise (a line of the table).
- The paper's `.tex` gets dotted names only; appendix B still names the two targets the move reaches (the script
  prints which; the letter's count and appendix B are the paper's to update with the commit).
- sims/, notes/, site/ and registry/results/ are history and keep the old names.
- test_numbers' five-second scan timer fails on both trees under this load (load average about 250 to 320).

## The inventory (at 46b37cb9, from `inventory.py`): one line a module, grouped by today's folder

What it computes is the first sentence of its docstring; the storey is what it names or works on; "reads" are the
sides it imports; "fits" says whether the draft place has a wrong-way read.

| module today | side today | storey | what it computes | reads (sides) | draft place | side there | fits |
|---|---|---|---|---|---|---|---|
| **(root files)** | | | | | | | |
| `physics` | application | measured; names E8, E9 | The article as code. | - | `(stays)` | application | ok |
| `alphabet` | math | E8 (the algebra) | The alphabet: the machine's four durations as Hebrew letters, and the shares of a chronon (14 Dec). | - | `math.alphabet` | math | ok |
| `blanks` | application | measured | The blanks of the article (notes/core/BLANKS.md), one function each. | - | `observer.blanks` | application | ok |
| `bus` | bus | bus | The frames that cross between the universe's blocks (the bus, step 1 of the plan after run 2428). | - | `(stays)` | bus | ok |
| `cache` | bus | bus | Immutability helpers for cached values (Batch 20 B.2). | - | `(stays)` | bus | ok |
| `cheatsheet` | application | measured; names E8 | The cheat sheet of holon theory: concepts by layers (run 2452). | - | `observer.sheets.cheatsheet` | application | ok |
| `config` | settings | settings; names E8 | Single settings file for every given quantity, put-in, interpretation, numerics, borrowed law, and found law across `physics`. | application | `(stays)` | settings | ok |
| `counts` | math | E8 (the algebra) | The counts: the whole numbers of the structure, each computed from E8's own objects, never typed (15 Dec). | - | `math.counts` | math | ok |
| `cube` | application | measured | The cube of physics in code (run 2545): constants as exponent vectors, laws at the corners, corner laws by XOR. | - | `math.cube` | math | ok |
| `depth` | application | measured | The depth of the numbers (run 2555): how well a number is approximated by fractions. | - | `math.depth` | math | ok |
| `dictionary` | dictionary | names; names E8 | Labels: the names people gave, put on what the machine outputs (13 Dec). | application, machine, math, modem | `observer.dictionary` | dictionary | ok |
| `machine_sheet` | application | measured; names E0, E1, E8, E9, E10, E16 | The machine sheet (run 2563, after run 2559): the concepts in the order they are built, against the storeys; no units. | application, math | `observer.sheets.machine_sheet` | application | ok |
| `markov` | application | measured | The machine's quadratic irrationals on the Markov ladder (run 2549). | math | `math.markov` | math | ok |
| `observer` | observer | E9 seen | The observer, in one place: depth, shares, counts, angle per tick, and the light mass it sees (runs 2299-2302). | math, modem, space-time | `(stays)` | observer | ok |
| `pipeline` | application | measured; names E8, E9, E12 | Object-oriented pipeline following the three signatures of E_n's form: - Machine (positive, E8 and below): chronons/holons ticking under w; emits BitStream only. | application, machine, math, modem, space-time | `observer.pipeline` | application | ok |
| `rotation_sheet` | application | measured | The rotation sheet (run 2561): the units' frame on one page, and how each textbook quantity rotates from the axes into SI. | application, math, modem, space-time | `observer.sheets.rotation_sheet` | application | ok |
| `scoreboard` | application | measured | The scoreboard: where the package stands against the five measured data sets, every entry of each (15 Dec). | application, machine, modem, space-time | `observer.scoreboard` | application | ok |
| `si` | application | measured | The axes read in the standard view: CODATA's values and the named units (runs 2547, 2548). | application, math | `observer.si` | application | ok |
| `sides` | application | measured; names E8, E9, E12 | Which side of the modem each module stands on, and which sides it may read (run 2426). | - | `(stays)` | application | ok |
| `storeys` | application | measured; names E0, E1, E8 | Storeys E0..E8 below the holon and the six layers (runs 2540, 2542). | dictionary, machine, math, modem | `observer.sheets.storeys` | application | ok |
| `units` | math | E8 (the algebra) | The four axes and the cube of physics, pure (runs 2545 to 2548): the math side, which every side may read. | - | `math.units` | math | ok |
| `universe` | universe | all; names E12 | The universe: a thin thing that connects a machine, one modem and its observers, and holds the game loop (run 2413; on E12's tick since run 2416: machine.world). | dictionary, machine, math, modem, observer | `observer.universe` | universe | ok |
| `unskew` | application | measured | The big sheet in the axes' frame (run 2557): rows on the axes, columns on the storeys and the cube, numbers by birth. | application, math | `observer.sheets.unskew` | application | ok |
| `views_sheet` | application | measured | The views sheet (runs 2560, 2564): Okun's cube of theories with heat added, a tesseract of 2^4 = 16 cells, every axis in the modem's u. | application, space-time | `observer.sheets.views_sheet` | application | ok |
| **atoms** | | | | | | | |
| `atoms` | application | measured | Atoms: the electron shells, measured and built. | application | `observer.atoms` | application | ok |
| `atoms.atom` | application | measured | An atom: Z electrons around a nucleus of charge Z (or an ion), and everything the package computes or measured for it, from one object. | application | `observer.atoms.atom` | application | ok |
| `atoms.breit` | application | measured | Two of the package's Dirac walkers exchanging one light: the two-body Breit-Pauli terms (run 2745). | application, math | `observer.atoms.breit` | application | ok |
| `atoms.correlated` | application | measured | The net's walkers in the limit alpha -> 0, solved: few-electron atoms with explicitly correlated Gaussians (run 2738). | application, math | `observer.atoms.correlated` | application | ok |
| `atoms.coulomb_from_the_net` | application | measured | Coulomb from the net: relativity falls out of the walk, and what the net's core costs at the real alpha (run 2536). | application, math | `observer.atoms.coulomb_from_the_net` | application | ok |
| `atoms.element_views` | application | measured | The elements in holons, waves, projection, lens, statistical and Newtonian views (run 2475). | application, machine, modem | `observer.atoms.element_views` | application | ok |
| `atoms.field` | application | measured | The atom by its own field: each electron in the mean field of the others. | - | `observer.atoms.field` | application | ok |
| `atoms.field.correlation` | application | measured; names E2 | The electrons' correlation at second order on the exact-exchange field (run 2344). | application | `observer.atoms.field.correlation` | application | ok |
| `atoms.field.grid` | application | measured | The radial grid on which an atom's own field is solved: logarithmic in r, from close to the nucleus out to r_max. | - | `observer.atoms.field.grid` | application | ok |
| `atoms.field.hartree_fock` | application | measured | Each atom's own field with exact exchange: the fermion sign, orbital by orbital (Hartree-Fock; run 2340). | application, math | `observer.atoms.field.hartree_fock` | application | ok |
| `atoms.field.screened` | application | measured | The atom's own screened field, and the order its levels fill (run 2336; the computation is run 2199's, CRY-2000). | math | `observer.atoms.field.screened` | application | ok |
| `atoms.field.self_consistent` | application | measured | Each atom's own field, self-consistent, with exchange: the energy engine (run 2338). | application, math | `observer.atoms.field.self_consistent` | application | ok |
| `atoms.hydrogen` | application | measured | Minimal viable atom (top down) and scale-ratio audit [CRY-NEW-22, CRY-NEW-23]. | application, machine, math, modem, space-time | `observer.atoms.hydrogen` | application | ok |
| `atoms.lamb` | application | measured | The Lamb shift: what the lens leaves out of hydrogen's levels (run 2467). | application, math, modem | `observer.atoms.lamb` | application | ok |
| `atoms.lamb_orders` | application | measured | The Lamb shift beyond its first two orders (run 2704): what atoms.lamb leaves out of hydrogen's levels. | application, machine, math | `observer.atoms.lamb_orders` | application | ok |
| `atoms.many_electron` | application | measured | Many-electron atoms from H to Ca: the first ionization energies, the shell closures and the ground terms (run 2738). | application | `observer.atoms.many_electron` | application | ok |
| `atoms.on_the_net` | application | measured | The atom on the net (run 1933, CRY-1569): part 2 of the electron shells (data.nist has the measured shells and the full account; atoms.targets the targets). | application, machine, math, modem, space-time | `observer.atoms.on_the_net` | application | ok |
| `atoms.recoil` | application | measured | The recoil from a coupled two-body walk (run 2325): the reduced mass, found on the net. | application, space-time | `observer.atoms.recoil` | application | ok |
| `atoms.spin_orbit` | application | measured | Spin-orbit coupling from the package's Dirac: the Breit-Pauli terms, Hund's third rule, the fine structure (run 2741). | application, math | `observer.atoms.spin_orbit` | application | ok |
| `atoms.targets` | application | measured | The targets of the electron shells: dimensionless measured numbers, each with its error bar, that the structure must reach (part 3; data.nist has the measured shells, ... | application | `observer.atoms.targets` | application | ok |
| `atoms.transitions` | application | measured | Hydrogen's and deuterium's transition frequencies from the package (run 2708). | application, machine, modem | `observer.atoms.transitions` | application | ok |
| `atoms.valence` | application | measured | What an atom shows close up: its charge reaching out, and its open modes (run 2333). | application | `observer.atoms.valence` | application | ok |
| `atoms.walkers` | application | measured | The atom by walking: the walk's Green function and path integrals. | - | `observer.atoms.walkers` | application | ok |
| `atoms.walkers.cloud` | application | measured | The atom's shape from signed walkers: a cloud of electron positions in 3D. | application | `observer.atoms.walkers.cloud` | application | ok |
| `atoms.walkers.feynman_kac` | application | measured | Feynman-Kac atom on the four null links, Wick rotation, signed 2p states, and two-walker Helium. | application, machine, math, modem, space-time | `observer.atoms.walkers.feynman_kac` | application | ok |
| `atoms.walkers.signed` | application | measured | Many-electron signed walkers on the BCC four-link lattice. | application, math | `observer.atoms.walkers.signed` | application | ok |
| **data** | | | | | | | |
| `data` | application | measured | The data modules: measured values as their sources print them, read from registry/data (procedure, rule 3). | - | `(stays)` | application | ok |
| `data.apr1998` | application | measured | Akmal, Pandharipande and Ravenhall 1998 (PRC 58, 1804): nucleon matter, as data. | - | `(stays)` | application | ok |
| `data.aznabaev2018` | application | measured | Helium's nonrelativistic energy levels (Aznabaev, Bekbaev and Korobov 2018, arXiv:1810.11288), as data. | - | `(stays)` | application | ok |
| `data.bedard2020` | application | measured | The Montreal white-dwarf cooling sequences (Bedard, Bergeron, Brassard and Fontaine 2020, ApJ 901, 93; doi:10.3847/1538-4357/abafbe), as data (run 2748). | - | `(stays)` | application | ok |
| `data.bgs2005` | application | measured | Barnes, Godfrey and Swanson 2005, Higher charmonia (Phys. | - | `(stays)` | application | ok |
| `data.bps1971` | application | measured | Baym, Pethick and Sutherland 1971 (ApJ 170, 299): the ground state of matter at high densities, as data. | - | `(stays)` | application | ok |
| `data.ccfr1998` | application | measured | CCFR 1998, the Gross-Llewellyn Smith integral (J. | - | `(stays)` | application | ok |
| `data.clocks` | application | measured | Optical clocks: the 27Al+ quantum-logic clock of Brewer et al. | - | `(stays)` | application | ok |
| `data.codata` | application | measured | CODATA (NIST), the 2022 adjustment: the recommended values of the fundamental physical constants, as data. | - | `(stays)` | application | ok |
| `data.codata_transitions` | application | measured | Hydrogen's and deuterium's measured transition frequencies: CODATA 2022's input data for the Rydberg constant. | - | `(stays)` | application | ok |
| `data.fields2020_bbn` | application | measured | Fields, Olive, Yeh, Young (JCAP 03 (2020) 010, arXiv:1912.01132, doi:10.1088/1475-7516/2020/03/010): BBN constraints. | - | `(stays)` | application | ok |
| `data.gpb` | space-time | E10-E12 | Gravity Probe B (Everitt et al., Phys. | - | `(stays)` | space-time | ok |
| `data.gw170817` | application | measured | LIGO and Virgo's GW170817: the neutron stars' tidal deformability (Abbott et al. | - | `(stays)` | application | ok |
| `data.gwtc` | space-time | E10-E12 | LIGO/Virgo, GWTC-1 (Phys. | - | `(stays)` | space-time | ok |
| `data.hst` | application | measured | The Hubble Space Telescope's Sirius B (Bond et al. | - | `(stays)` | application | ok |
| `data.iaea` | application | measured | IAEA Nuclear Data Section, LiveChart (ENSDF, AME/NUBASE): the measured nuclei, ground states and levels, as data. | - | `(stays)` | application | ok |
| `data.nanograv` | application | measured | NANOGrav and CHIME radio timing of PSR J0740+6620 (Fonseca et al. | - | `(stays)` | application | ok |
| `data.nicer` | application | measured | NICER (the Neutron star Interior Composition Explorer): a pulsar's mass and radius from its X-ray pulse, as data. | - | `(stays)` | application | ok |
| `data.nist` | application | measured | NIST Atomic Spectra Database: the measured electron shells, levels and ionization energies, as data. | - | `(stays)` | application | ok |
| `data.pdg` | machine | E8 ticking | Particle Data Group, the PDG API (edition 2026) and the Review of Particle Physics (2024): the measured particles. | math | `(stays)` | machine | ok |
| `data.pdg_mc` | application | measured; names E8, E18 | The Particle Data Group's table of masses, widths and Monte Carlo particle numbers (2026 edition), as data. | - | `(stays)` | application | ok |
| `data.pdg_r_ratio` | application | measured | The Particle Data Group's compilation of R = sigma(e+e- -> hadrons) / sigma(e+e- -> mu+mu-), as data. | - | `(stays)` | application | ok |
| `data.planck` | space-time | E10-E12 | Planck Collaboration, Planck 2018 results VI (A&A 641, A6, 2020): the cosmological parameters, as data. | math | `(stays)` | space-time | ok |
| `data.ruester2006` | application | measured | The outer crust of cold non-accreting neutron stars: the published sequences of equilibrium nuclei, as data. | - | `(stays)` | application | ok |
| `data.sgr1806` | application | measured | SGR 1806-20's giant flare of 27 Dec 2004: the quasi-periodic oscillations in its tail, as data. | - | `(stays)` | application | ok |
| `data.superconductor_gaps` | application | measured | The measured energy gaps of superconducting elements (Kittel, Introduction to Solid State Physics, 8th ed., Wiley 2005, ch. | application | `(stays)` | application | ok |
| `data.white_dwarfs` | application | measured | Three nearby white dwarfs in visual binaries, as data (run 2748): Sirius B's luminosity, cooling age and atmosphere (its mass, radius and temperature are in data.hst), ... | - | `(stays)` | application | ok |
| **e8** | | | | | | | |
| `e8` | math | E8 (the algebra) | E8 from its diagram, exact integers. | machine | `math.e8` | math | reads machine |
| `e8.bracket` | math | E8 (the algebra) | E8's and E9's Lie bracket, exact integers (run 2727; Kac 1990 sec. | - | `math.e8.bracket` | math | ok |
| `e8.bulk` | math | E8 (the algebra) | The bulk and its boundary (run 2730, CRY-NEW-526): the storeys' hyperbolic Weyl groups against the regular tessellations of Boyle, Dickens and Flicker (Phys. | - | `math.e8.bulk` | math | ok |
| `e8.en` | math | E8 (the algebra) | E_n in the numbering space-time uses: E8's diagram on nodes 1..8, then the chain 8-9-10-...-n. | - | `math.e8.en` | math | ok |
| `e8.first_numbers` | math | E8 (the algebra) | Where each number is first built, from the bottom (run 2556). | - | `math.e8.first_numbers` | math | ok |
| `e8.honeycomb` | math | E8 (the algebra) | The icosahedral honeycomb {3,5,3} in E10's lattice (run 2734, CRY-NEW-530). | - | `math.e8.honeycomb` | math | ok |
| `e8.icosian` | math | E8 (the algebra) | E8 as the icosians, built from the tick alone (run 2341; CRY-1102, CRY-1127 for the earlier, script-level form). | machine, modem | `math.e8.icosian` | math | reads machine, modem |
| `e8.lattice` | math | E8 (the algebra) | Lattice facts of E8 and E10 that published targets quote: the 120 lines, the 2025 orthogonal frames and the parity proof of the Kochen-Specker theorem, the theta series, ... | - | `math.e8.lattice` | math | ok |
| `e8.reach` | math | E8 (the algebra) | How closely the icosian counts reach a point of SU(2), a phase among them (run 2714). | - | `math.e8.reach` | math | ok |
| `e8.series` | math | E8 (the algebra) | E_n's numbers continued through E9: the diagram T(2, 3, n-3), one formula for every storey. | - | `math.e8.series` | math | ok |
| **light** | | | | | | | |
| `light` | application | measured; names E8 | Light as pairs of a root with its own opposite (run 2275). | math, modem | `observer.light` | application | ok |
| `light.coupling` | application | measured; names E8, E12 | Exploratory candidate meeting rates for alpha from E8 day counts and physics.light (run 2277). | machine, math, modem | `observer.light.coupling` | application | ok |
| `light.exchange` | application | measured; names E12 | Why like charges repel: exchange on E12's four null links (run 2324, CRY-1204 and CRY-1202 put into code). | math, space-time | `observer.light.exchange` | application | ok |
| `light.fock` | application | measured | Hydrogen on Fock's sphere (Fock 1935; runs 2195, 2197, 2238; CRY-1989, CRY-1995, CRY-2077, CRY-2078). | math | `observer.light.fock` | application | ok |
| `light.kernel` | application | measured | Free-walk zero-frequency Green kernel and hydrogen from physics.light charges (run 2276). | application, machine, math, modem, space-time | `observer.light.kernel` | application | ok |
| `light.views` | application | measured | Charge in the relativistic, statistical and Newtonian views (run 2471). | application, machine, math, modem, space-time | `observer.light.views` | application | ok |
| **machine** | | | | | | | |
| `machine` | machine | E8 ticking; names E8 | The machine: E8 and its tick (positive form, E8 and below). | - | `(stays)` | machine | ok |
| `machine.condensate` | machine | E8 ticking; names E8 | What a condensed root does not see (run 2742): the massless directions, and the masses, from the bracket alone. | math | `modem.translation.condensate` | modem | ok |
| `machine.holons` | machine | E8 ticking; names E8 | Many holons on the modem's screen: one E8 at every point of E8's lattice, shown through the screen's own window. | math, modem | `modem.screen.holon_net` | modem | ok |
| `machine.loop` | machine | E8 ticking | The loop: the machine steps one tick at a time, everything at once, and readers look through their windows. | - | `modem.modulation.loop` | modem | ok |
| `machine.meetings` | machine | E8 ticking; names E8 | Meetings from the holon: which meeting of two chronons on one pixel the math gives (run 2724). | math | `modem.screen.meetings` | modem | ok |
| `machine.photon` | machine | E8 ticking | Light and bodies by one rule: how often their chronons meet (run 2728). | math | `modem.screen.photon` | modem | ok |
| `machine.plate` | machine | E8 ticking; names E8 | The plate engine: a plate of E8 pixels, stepped exactly, at three resolutions. | math | `modem.stack.plate` | modem | ok |
| `machine.reflect` | machine | E8 ticking; names E8 | Light reflected off a body: a meeting in the machine (run 2446). | math | `modem.screen.reflect` | modem | ok |
| `machine.root_reading` | machine | E8 ticking | Readings of a root on the machine's side: its day's counts and drift, the counts of a body, the drift as hypercharge (runs 2305, 2306, 2308, 2309). | math | `modem.demodulation.root_reading` | modem | ok |
| `machine.signs` | machine | E8 ticking | Which of a root and its opposite: the signs the math provides (run 2722; tests/machine/test_hidden_choices.py). | math | `modem.stack.signs` | modem | ok |
| `machine.tick` | machine | E8 ticking; names E8, E9, E12 | The machine: the tick w, its bits, its counts, the ring of nine, the latch, the turns of three and four. | math | `(stays)` | machine | ok |
| `machine.trinification` | machine | E8 ticking; names E6, E8 | Trinification in the fused hour (run 2600): the four turns of three of E8's Coxeter element read with the package's labels, what one reflection does to them, three ... | math | `modem.translation.trinification` | modem | ok |
| `machine.two_ticks` | machine | E8 ticking; names E8 | Two forms of the three clocks: the tick w (side by side, with the steady part) and E8's Coxeter element c (fused, multiplied), read with the package's own labels (run ... | math | `modem.modulation.two_ticks` | modem | ok |
| `machine.world` | machine | E8 ticking; names E8, E12 | The world on E12's tick: the machine ticks, the modem passes one bit onto one link, meetings are the only way back (run 2416). | math | `machine.chronon` | machine | reads modem |
| **modem** | | | | | | | |
| `modem` | modem | E9; names E9, E12 | The modem (E9, degenerate form): between what is counted and what is measured. | - | `(stays)` | modem | ok |
| `modem.action` | modem | E9; names E10, E16 | The quantum of action: where a period closes and the action over it is whole (run 2533). | machine, math | `modem.translation.action` | modem | ok |
| `modem.angular_momentum` | modem | E9; names E8 | Angular momentum on the holon and through the modem (run 2571). | machine, math | `modem.translation.angular_momentum` | modem | ok |
| `modem.durations` | modem | E9 | Where the machine's day meets the observer's links: the observer's durations with the day filled in, and which of the machine's clocks each one sees (run 2418; the link ... | machine, math, space-time | `modem.demodulation.durations` | modem | ok |
| `modem.e12_tick` | modem | E9; names E8, E9, E12 | The full tick on E12 = E8 + L4 (CRY-1057 in Lean; CRY-NEW-235): what the tick does to a root and to the links. | machine, math | `modem.stack.e12_tick` | modem | ok |
| `modem.families_from_the_side` | modem | E9; names E8 | The families from the side (run 2602): the two triangles of E8, colour and family, read through the modem. | machine, math | `modem.translation.families_from_the_side` | modem | ok |
| `modem.family_wheel` | modem | E9; names E8 | The family wheel (run 2603): the family triangle of E8 seen from the side, against Koide's wheel. | machine, math | `modem.translation.family_wheel` | modem | ok |
| `modem.fluid` | modem | E9; names E8 | The fluid in observer space: the chronons of the holon net seen from far on the screen (run 2732). | machine, math | `modem.screen.fluid` | modem | ok |
| `modem.layers` | modem | E9; names E8 | The screen's layers (run 2729): the depth of a holon, the classes of A4*, and Penrose's vertices. | math | `modem.screen.layers` | modem | ok |
| `modem.lens` | modem | E9 | The lens: how an observer at depth y combines the modem's carriers (runs 2298, 2299, 2310). | math, space-time | `modem.projection.lens` | modem | ok |
| `modem.lepton_power` | modem | E9 | Why the leptons' power is three times their split: the side sum as charges, colour and the norm (tests/modem/test_lepton_power.py). | machine, math | `modem.modulation.lepton_power` | modem | ok |
| `modem.links` | modem | E9 | Which of the four null links the modem lays tick t's bit on (run 2435): the modem's, not the machine's. | - | `modem.stack.links` | modem | ok |
| `modem.march` | modem | E9 | The march of a body in E_n (run 2307): a body's roots carried up to E_n by its four frames, and its day there. | machine, math, space-time | `modem.stack.march` | modem | ok |
| `modem.meeting_fluid` | modem | E9; names E8, E9 | The chronon gas with meetings: E9's bracket turns the chronons that meet on a holon (run 2733). | machine, math | `modem.screen.meeting_fluid` | modem | ok |
| `modem.modem` | modem | E9; names E12 | The modem as one object, both ways: the only passage between the machine and an observer (run 2413; on E12's tick since run 2416). | machine, math | `(stays)` | modem | ok |
| `modem.modulation` | modem | E9 | Modulation: the modem's carriers as the tick's own parts (run 2297). | machine, math | `(stays)` | modem | ok |
| `modem.momentum` | modem | E9; names E12 | Energy, momentum and mass read through the modem (run 2447): the shape physics gives, pushed onto the tick. | machine, math | `modem.translation.momentum` | modem | ok |
| `modem.numbers` | modem | E9 | The modem's numbers: whole numbers of the structure times the modem's irrationals, and how surprising a hit is (run 2378). | math | `modem.demodulation.numbers` | modem | ok |
| `modem.places` | modem | E9 | Places are the modem's (run 2428): a place moves by the summed bit of what is at it. | machine | `modem.screen.places` | modem | ok |
| `modem.projection` | modem | E9; names E9 | The hinge (E9): two whole counts to clock, ruler and interval. | math | `(stays)` | modem | ok |
| `modem.rolling_triangle` | application | measured | The rolling triangle (run 2608): a triangle rolling inside the pentagon, its corners clicking into place each step. | application, machine, math, modem | `observer.particles.rolling_triangle` | application | ok |
| `modem.screen` | modem | E9; names E8, E12 | The modem's screen: tick eigenspaces, symmetric sums Sigma and Lambda, nine-cells, Pi5/round to E12 links, and the 5-fold quasicrystal. | machine, math, space-time | `(stays)` | modem | ok |
| `modem.screen_depth` | modem | E9; names E8 | One screen, seen by depth (run 2747, CRY-NEW-542): the two planes of the clock of five as each other's Galois conjugates, each depth's share, the whole of E8 on all of ... | math | `modem.screen.screen_depth` | modem | ok |
| `modem.screen_turns` | modem | E9 | The screen's turns (run 2734, CRY-NEW-530): which turns keep the layered screen's module, and Sigma on its plane. | math | `modem.projection.screen_turns` | modem | ok |
| `modem.screening` | modem | E9 | The modem's screening: the charge seen at an energy is the machine's charge screened by charged pairs (run 2374). | machine, math | `modem.translation.screening` | modem | ok |
| `modem.tick_laws` | modem | E9; names E8 | The laws with the ticks: the familiar laws with the machine's durations written in (14 Dec). | machine, math | `modem.modulation.tick_laws` | modem | ok |
| `modem.tick_screen` | modem | E9; names E8, E9 | The tick's own screen: E8 projected on the plane where the day turns, a 30-fold screen (run 2737, CRY-NEW-533). | machine, math | `modem.screen.tick_screen` | modem | ok |
| `modem.tick_sides` | modem | E9; names E8, E9 | The two sides of the tick: E8's Coxeter element and E9's, bits and waves (run 2740, CRY-NEW-536). | machine, math | `modem.modulation.tick_sides` | modem | ok |
| `modem.translation` | modem | E9 | The translation of Part II section 4 and the walk of Part III section 2: machine, map, observer. | math | `(stays)` | modem | ok |
| `modem.two_pairs` | modem | E9 | A root's two pairs of whole counts over a day, and the projection's reading of each (tests/modem/test_two_pairs.py). | machine, math | `modem.demodulation.two_pairs` | modem | ok |
| `modem.unification` | modem | E9; names E8 | Where the three couplings meet: one-loop coefficients counted on E8's roots, run from the hinge (run 2543). | machine, math | `modem.translation.unification` | modem | ok |
| `modem.walk_spin` | modem | E9 | The walk's spin, a root's map to the walk's components, and where the families' spin one half sits (run 2573). | machine, math, space-time | `modem.translation.walk_spin` | modem | ok |
| `modem.why_sides` | modem | E9 | Why the families' phase reads the sides and the observer's angle the ticks (tests/modem/test_why_sides.py). | machine, math | `modem.modulation.why_sides` | modem | ok |
| `modem.windows` | modem | E9 | The windows of resolution: what an observer sees through a window of the machine's own units (run 2407). | machine, math | `modem.modulation.windows` | modem | ok |
| `modem.x_spin` | modem | E9 | The X's spin with both turns of the link quaternion, and its parts (run 2578). | math | `modem.translation.x_spin` | modem | ok |
| **molecules** | | | | | | | |
| `molecules` | application | measured | Molecules: atoms bound on the net. | application | `observer.molecules` | application | ok |
| `molecules.hydrogen` | application | measured | The first molecule on the net: H2+ and H2 (run 2334). | application, math, space-time | `observer.molecules.hydrogen` | application | ok |
| `molecules.molecule` | application | measured | A molecule: nuclei at places of the net and the electrons that hold them, from one object. | application | `observer.molecules.molecule` | application | ok |
| `molecules.molecule_views` | application | measured | Molecule in holons, waves, projection, lens, relativistic and statistical views (run 2476). | application, machine, modem | `observer.molecules.molecule_views` | application | ok |
| `molecules.water` | application | measured | Water on the net (run 2400): ten electrons, an oxygen and two protons, closed-shell Hartree-Fock. | application | `observer.molecules.water` | application | ok |
| `molecules.water_views` | application | measured | Water in holons, waves, projection, screen, lens, relativistic, statistical and Newtonian views (run 2477). | application, machine, modem | `observer.molecules.water_views` | application | ok |
| **nuclei** | | | | | | | |
| `nuclei` | application | measured; names E8 | Nuclei: nucleons as E8's roots, where they sit, what pulls them, and every nuclide's binding. | application | `observer.nuclei` | application | ok |
| `nuclei.census` | application | measured | Light and the nucleus: exact census and closed-four transitions under physics.light (run 2279). | application, machine, math, modem | `observer.nuclei.census` | application | ok |
| `nuclei.chart` | application | measured | The binding of a nucleus from helium-4 units on the raster: the formula of table.html, section 5, written out directly. | application, math | `observer.nuclei.chart` | application | ok |
| `nuclei.chart_shake` | application | measured | The cluster chart shaken (run 2558): each of its numbers taken out in turn, and its two fitted energies put at the day's fractions of the nucleon. | application, math | `observer.nuclei.chart_shake` | application | ok |
| `nuclei.crust` | application | measured | Beta equilibrium in dense matter: the outer crust of a cold star, the neutron drip, and uniform matter past it (run 2716). | application, math | `observer.matter.crust` | application | ok |
| `nuclei.day_split` | application | measured | The bottom of the nucleus (13 Dec, notes/NUCLEUS-BOTTOM.md): a root's day split into its charge part, its neutrino part and the rest; how each part spreads between ... | machine, math, modem | `observer.nuclei.day_split` | application | ok |
| `nuclei.deformation` | application | measured | A deformation from the package's own pieces, and the first 2+ energy of every even-even nuclide (run 2577). | application, math | `observer.nuclei.deformation` | application | ok |
| `nuclei.end_of_table` | application | measured; names E8 | Where the table of nuclei ends, what sticks to the last nucleus, and a ball of them (run 2712). | application, dictionary, math, space-time | `observer.nuclei.end_of_table` | application | ok |
| `nuclei.established` | application | measured | The hollow nuclear established results computed with the package as it is (run 2567): no new setting, no refit. | application, math | `observer.nuclei.established` | application | ok |
| `nuclei.few_body` | application | measured | A few nucleons walking on the raster with twelve neighbours, pulled together on neighbouring holons (13 Dec, run 2363). | application, modem | `observer.nuclei.few_body` | application | ok |
| `nuclei.force` | application | measured | The force between nucleons. | - | `observer.nuclei.force` | application | ok |
| `nuclei.force.day_product` | application | measured | The force between two nucleons: the product of their days, written in slots (runs 2361 to 2369). | application, machine | `observer.nuclei.force.day_product` | application | ok |
| `nuclei.force.exchange` | application | measured; names E8 | What two connected E8s exchange between nucleons: the signs of the nuclear force (run 2329). | application, machine, math, modem | `observer.nuclei.force.exchange` | application | ok |
| `nuclei.force.period_product` | application | measured | The force between two nucleons in the observer's durations: the product of their periods (run 2423). | application, math, modem | `observer.nuclei.force.period_product` | application | ok |
| `nuclei.nucleon_views` | application | measured | Nucleon in the projection, lens, relativistic, quantum, statistical and Newtonian views (run 2473). | application, machine, modem, observer | `observer.nuclei.nucleon_views` | application | ok |
| `nuclei.nucleus` | application | measured | A nucleus: Z protons and N neutrons, and everything the package computes or measured for it, from one object. | application, dictionary | `observer.nuclei.nucleus` | application | ok |
| `nuclei.nucleus_views` | application | measured | Nucleus in the projection, screen, lens, relativistic and Newtonian views (run 2474). | application, machine, modem | `observer.nuclei.nucleus_views` | application | ok |
| `nuclei.one_holon` | application | measured | What one holon holds: nucleon sets and quarks that bracket into one root (run 2356). | application, machine, math | `observer.nuclei.one_holon` | application | ok |
| `nuclei.rotor` | application | measured | E(4+)/E(2+) of the even-even nuclides against the three textbook laws and the chart's closures (run 2572). | application, modem | `observer.nuclei.rotor` | application | ok |
| `nuclei.seesaws` | application | measured; names E8 | The seesaws: a nucleus's particles as E8's roots on the ten slots, each seesaw a root with its opposite (runs 2360 to 2366). | application, dictionary, machine, math | `observer.nuclei.seesaws` | application | ok |
| `nuclei.slots` | application | measured | Slots of the five places and how nucleons fill them (run 2348): the neutrino-layer lead put into code. | application, machine, math | `observer.nuclei.slots` | application | ok |
| `nuclei.spin_isospin` | application | measured | Spin and isospin of A nucleons: Wigner's SU(4) ground states on the slots, and the deuteron crystal (runs 2364 to 2398). | application, machine, math | `observer.nuclei.spin_isospin` | application | ok |
| `nuclei.star` | application | measured | A compact star as a solid of end nuclei squeezed by its own gravity; white dwarfs as the check (run 2713). | application, math, space-time | `observer.matter.star` | application | ok |
| `nuclei.sweep` | application | measured | Pin and sweep (run 2393): the light nuclei from tabulated binding curves, and the allow-list in a window. | machine | `observer.nuclei.sweep` | application | ok |
| `nuclei.weizsaecker` | application | measured | Weizsaecker's semi-empirical mass formula: BORROWED, a yardstick beside the cluster chart, not our physics (15 Dec). | application | `observer.nuclei.weizsaecker` | application | ok |
| `nuclei.white_dwarf` | application | measured | White dwarfs with temperature: nuclei.star's carbon white dwarf given heat, a helium layer and a hydrogen layer (run 2748). | application, math | `observer.matter.white_dwarf` | application | ok |
| **particles** | | | | | | | |
| `particles` | machine | E8 ticking; names E8 | One set of particle labels: each root of E8 as a pair of SU(5) weights, everything else computed from them. | dictionary, math | `math.kind` | math | reads dictionary |
| `particles.angle_guesses` | application | measured | Guesses for the quarks' Koide angle and amplitude from the structure's own numbers, counted (run 2582; guessing mode: a hit is a guide, read with its chance). | application, machine, math | `observer.particles.angle_guesses` | application | ok |
| `particles.anomalous_moment` | application | measured | The anomalous magnetic moment on the signed histories (run 2591): g = 2 from the walk, the loop from the histories. | application, machine, math, modem | `observer.particles.anomalous_moment` | application | ok |
| `particles.chain` | machine | E8 ticking; names E8 | Chains of meetings in E8: how a root becomes another by meeting roots one at a time. | math | `modem.screen.chain` | modem | ok |
| `particles.colour_table` | application | measured | Colour as the quarks' extra motion in Koide's table, and the clock of two (run 2610). | application, machine, math, modem | `observer.particles.colour_table` | application | ok |
| `particles.composites` | application | measured | Composites on the holon's sides: the rule of composition, what X, W and the gluon are made of, and the hadrons (run 2575; exploring: a match is a guide). | application, machine, math | `observer.particles.composites` | application | ok |
| `particles.copies` | application | measured | The copies' frame: the old labels (reading B, CRY-213), brought back as the observer's frame (run 2406). | math | `observer.particles.copies` | application | ok |
| `particles.family_ladder` | application | measured | The family ladder (run 2604): the place set aside and the tick's hand, tested for three family values. | application, machine, math, modem | `observer.particles.family_ladder` | application | ok |
| `particles.feynman` | machine | E8 ticking; names E8 | Signed histories: a line that ticks and meets the standing roots at corners (run 2282). | math | `modem.screen.feynman` | modem | ok |
| `particles.goldstones` | machine | E8 ticking; names E8 | The Goldstone the W eats, counted on E8's roots, and what alpha(0) allows of extra charged states (run 2544). | math | `math.kind.goldstones` | math | ok |
| `particles.hadrons` | application | measured | Hadrons as sums of quark roots, built under the asserts of physics.particles.invariants (run 2319). | machine, math | `observer.particles.hadrons` | application | ok |
| `particles.hand_pairing` | application | measured | The pairing of a family's two hands: a rule fixed on the leptons, applied unchanged to the quarks (run 2576; exploring: a match is a guide). | application, machine, math | `observer.particles.hand_pairing` | application | ok |
| `particles.invariants` | machine | E8 ticking | Laws as asserts: what cannot happen (run 2319). | - | `math.kind.invariants` | math | ok |
| `particles.kinematics` | application | measured | Quark and electron in the relativistic and Newtonian views (run 2472). | machine | `observer.particles.kinematics` | application | ok |
| `particles.koide_table` | application | measured | Koide's wheel as a table with a diagonal (run 2609). | application, machine, math, modem | `observer.particles.koide_table` | application | ok |
| `particles.mass_law_guesses` | application | measured | Guessing the universal mass law for the particles, and the Higgs from it (run 2583; guessing mode: every candidate is a guide, every family of candidates is counted with ... | application, machine, math, modem | `observer.particles.mass_law_guesses` | application | ok |
| `particles.masses` | application | measured | Masses on the ring of five: the day's mass tables in the one label set, sorted by the ring's modes (run 2311). | machine, math, modem | `observer.particles.masses` | application | ok |
| `particles.mixing` | application | measured | The mixing matrices from the package's own Dirac tables (run 2581; exploring: a match is a guide). | application, machine, math | `observer.particles.mixing` | application | ok |
| `particles.mixing_broken` | application | measured | What breaks both the even-tick repetition and the ring's reflection (run 2585; exploring: a match is a guide). | application, machine, math, modem | `observer.particles.mixing_broken` | application | ok |
| `particles.neutrino_table` | application | measured | The neutrinos' table: Koide's table (particles.koide_table) at the neutrinos' own pairs. | application, machine, math, modem | `observer.particles.neutrino_table` | application | ok |
| `particles.pdg_views` | application | measured | The package against the Particle Data Group: the ONE list of comparisons (run 2566), the particles' counterpart of the NIST view of the atoms and the IAEA chart of the ... | application, machine, math, modem | `observer.particles.pdg_views` | application | ok |
| `particles.phase_pairs` | application | measured | The families' phase rule read in each of a root's two pairs of counts (exploring; tests/particles/test_phase_pairs.py). | application, modem | `observer.particles.phase_pairs` | application | ok |
| `particles.pmns_guesses` | application | measured | Guesses for the neutrino mixing from the structure's own angles (run 2584). | application, machine, math | `observer.particles.pmns_guesses` | application | ok |
| `particles.pmns_tick` | application | measured; names E8 | The thirtieth of the neutrino mixing read as one tick of the day, not as a symmetry (run 2590). | application, machine, math | `observer.particles.pmns_tick` | application | ok |
| `particles.pmns_turn` | application | measured | The neutrino mixing guess of run 2584 turned into a construction, one round (run 2586). | application, machine, math | `observer.particles.pmns_turn` | application | ok |
| `particles.quark_angle` | application | measured | Koide's angle for the quarks, against the holon's ladder of u (run 2570; exploring: a candidate that hits is a guide). | machine, math | `observer.particles.quark_angle` | application | ok |
| `particles.quark_colour` | application | measured | The gluons put in, two ways, on the quarks' Koide angle (run 2579; exploring: a crossing at a scale no law names is a guide). | application, machine, math, modem | `observer.particles.quark_colour` | application | ok |
| `particles.r_series` | application | measured | The R ratio's QCD series and the strong coupling's running at more loops (run 2717): two borrowed laws, in their established forms, set beside the package's labels and ... | application, machine, math | `observer.particles.r_series` | application | ok |
| `particles.vertices` | application | measured; names E8 | Meetings of three: the corners of Feynman diagrams in E8 (run 2280). | machine, math | `observer.particles.vertices` | application | ok |
| **quantum** | | | | | | | |
| `quantum` | application | measured | Quantum identities of the walk's pair: the real qubit (rebit) and Bell's value, Tsirelson's bound for symmetric involutions, the Margolus-Levitin saturation, no cloning, ... | math | `observer.quantum` | application | ok |
| `quantum.born` | application | measured; names E8 | The Born rule from E8's own frames (run 2328). | machine, math | `observer.quantum.born` | application | ok |
| `quantum.exchange` | application | measured | Two-walker exchange phase from the hop step (hop8) vs the full step (V_L, W16) (run 2278). | application, math | `observer.quantum.exchange` | application | ok |
| `quantum.fermions` | application | measured | The swap sign of many electrons from the sixteen's fermion modes (run 2323). | math | `observer.quantum.fermions` | application | ok |
| `quantum.gravity_entangles` | application | measured | Gravity entangles two bodies: two possibilities for each body's place, each read in the other's clock (run 2594). | math, space-time | `observer.quantum.gravity_entangles` | application | ok |
| `quantum.net` | application | measured | The tower's net and the Grover walk on regular graphs. | math | `observer.quantum.net` | application | ok |
| `quantum.real_vs_complex` | application | measured | Renou's test of real against complex quantum theory, on the package's pairs (CRY-854, CRY-857; established H-012). | application, math | `observer.quantum.real_vs_complex` | application | ok |
| `quantum.singlet` | application | measured | The singlet's correlation -a.b, read at a meeting through the modem's Hopf square (run 2220, CRY-2037). | math | `observer.quantum.singlet` | application | ok |
| `quantum.spin` | application | measured | Fine structure at small mass angle and the sign of a full turn (Run 2265). | application, math | `observer.quantum.spin` | application | ok |
| `quantum.thread` | application | measured | One complex time: the thread through the machine, the modem and the observer. | application, machine, math, modem | `observer.quantum.thread` | application | ok |
| `quantum.walk` | application | measured | The walk on the four links of a place and its published relatives. | math | `observer.quantum.walk` | application | ok |
| **spacetime** | | | | | | | |
| `spacetime` | space-time | E10-E12; names E8, E12 | Space-time above the hinge: the complement of E8 in E_n. | math | `observer.spacetime` | space-time | ok |
| `spacetime.cosmos` | space-time | E10-E12 | The cosmos as a count (runs 2531, 2532): a flat universe's Hubble sphere is a hole, its mass N proton masses, N = c^3/(2 G H m_p); Dirac's count (1/alpha_G)^2 is the ... | math, modem | `observer.cosmos` | space-time | ok |
| `spacetime.durations` | space-time | E10-E12; names E12 | The observer's durations: what space-time counts its time in, given the day the modem passes it (run 2418; the link order made a parameter in the cleanup of 14 Dec, run ... | modem | `observer.spacetime.durations` | space-time | ok |
| `spacetime.echoes` | space-time | E10-E12 | Echoes from the dark sphere: does the clock's stop send a ringdown back (run 2705)? Chapter: tests/spacetime/test_echoes.py. | math, modem | `observer.spacetime.echoes` | space-time | ok |
| `spacetime.evaporation` | space-time | E10-E12 | Hawking from the crowd, evaporation and the Page curve (runs 2606, 2710). | math, modem | `observer.spacetime.evaporation` | space-time | ok |
| `spacetime.fluid` | space-time | E10-E12; names E9, E12 | The fluid where the observer is: walkers meeting on E12's net (run 2739). | math, modem | `observer.spacetime.fluid` | space-time | ok |
| `spacetime.freeze` | space-time | E10-E12 | A wave sent at the clock's stop, stepped tick by tick on the package's own clock (run 2706). | - | `observer.spacetime.freeze` | space-time | ok |
| `spacetime.gravity` | space-time | E10-E12 | Gravity: the clock and the ruler with a harmonic excess. | math, modem | `observer.spacetime.gravity` | space-time | ok |
| `spacetime.higher` | space-time | E10-E12; names E9, E10, E12, E16 | Higher storeys above E9 (E10..E16, run 2541): d = n - 9 space directions and k = n - 8 null links. | math | `observer.spacetime.higher` | space-time | ok |
| `spacetime.horizons` | space-time | E10-E12 | Horizons as published targets: the cube's corner hbar G k_B (run 2595). | math, modem | `observer.spacetime.horizons` | space-time | ok |
| `spacetime.jacobson` | space-time | E10-E12 | Jacobson 1995, the Einstein equation of state, on the package's clock and ruler (run 2605). | math | `observer.spacetime.jacobson` | space-time | ok |
| `spacetime.kerr_newman` | space-time | E10-E12 | One spinning charge, two g's (runs 2707, 2710). | math, modem | `observer.spacetime.kerr_newman` | space-time | ok |
| `spacetime.kinematics` | space-time | E10-E12 | The eleven kinematical algebras and the axes of the cube as three points (run 2546). | - | `observer.spacetime.kinematics` | space-time | ok |
| `spacetime.modem_links` | space-time | E10-E12; names E12 | The dictionary between the modem's links and spacetime's links (run 1804, CRY-948; in the package from run 2405). | math | `observer.spacetime.modem_links` | space-time | ok |
| `spacetime.net` | space-time | E10-E12; names E12 | The net: E12's four null links as a body-centred cubic net in a periodic box, the one place every walk on links runs. | math | `observer.spacetime.net` | space-time | ok |
| `spacetime.spinning` | space-time | E10-E12 | The spinning dark sphere (run 2706). | math | `observer.spacetime.spinning` | space-time | ok |
| `spacetime.stretch` | space-time | E10-E12; names E8 | Where E_n's turn stretches: its forward and backward directions written on the null links (run 2412). | - | `observer.spacetime.stretch` | space-time | ok |
| `spacetime.two_bodies` | space-time | E10-E12 | Two bodies at first post-Newtonian order: each rides the other's excess, on the plain geodesic (CRY-2066, CRY-1803, CRY-1797; put-ins CRY-2069; runs 2128, 2132, 2236 ... | - | `observer.spacetime.two_bodies` | space-time | ok |
| `spacetime.ways` | space-time | E10-E12; names E12 | The sum over ways with the observer's phases (run 2444): E12's form reads the tick, the stretch is divided out. | math, modem | `observer.spacetime.ways` | space-time | ok |
| **stack** | | | | | | | |
| `stack` | modem | E9; names E9 | The stack of frames (E9): a body read as frames, one frame a day on each of the four links. | - | `modem.stack` | modem | ok |
| `stack.bodies` | modem | E9; names E9 | A body spread over k frames: meetings of the electron's left with its right counted over several frames (run 2274). | machine, math | `modem.stack.bodies` | modem | ok |
| `stack.frame` | modem | E9; names E12 | A body as a frame: four day sums on four links. | machine, math, space-time | `modem.stack.frame` | modem | ok |
| **thermo** | | | | | | | |
| `thermo` | application | measured | Heat and information: counting ways. | - | `observer.matter.thermo` | application | ok |
| `thermo.boltzmann` | application | measured | Boltzmann / Jaynes ensemble of discrete atom constructions seen through the modem [CRY-NEW-24, CRY-NEW-25]. | application, machine, math, modem, space-time | `observer.matter.thermo.boltzmann` | application | ok |
| `thermo.entropy` | application | measured | Entropy in the waves and at the lens (runs 2461, 2465). | application, machine, math, modem, observer | `observer.matter.thermo.entropy` | application | ok |
| `thermo.information` | application | measured | Shannon entropy, Jaynes max-entropy distributions, entropic force, and exchange-rate consistency. | application, machine, math, modem | `observer.matter.thermo.information` | application | ok |
| `thermo.kinematics` | application | measured | Statistical views of momentum, mass and velocity (run 2464). | application, machine, math | `observer.matter.thermo.kinematics` | application | ok |
| `thermo.modem_information` | application | measured; names E8 | Area and information inside the modem's layers (run 2534). | application, machine, math, modem | `observer.matter.thermo.modem_information` | application | ok |
| `thermo.moving` | application | measured | The temperature of a moving body, and the sky's count seen in motion (run 2711). | observer | `observer.matter.thermo.moving` | application | ok |
| `thermo.superconductivity` | application | measured | Superconductivity (run 2749): the pair from a place's two modes, the 2 in h/2e, Cooper's bound state, the gap equation's universal numbers, London's length, and the ... | application, dictionary, math | `observer.matter.thermo.superconductivity` | application | ok |
| `thermo.surface_bits` | application | measured | Area, surface-bit counting against S = A/4, reduced-state quantum information, c = 1 and k_B = 1 (run 2700). | application, machine, math, modem, space-time | `observer.matter.thermo.surface_bits` | application | ok |
| `thermo.temperature` | application | measured | Temperature across the holon, the waves, the screen and the lens (runs 2460, 2465). | machine, math, modem, observer | `observer.matter.thermo.temperature` | application | ok |

## The draft table (at 46b37cb9; `four_ways_fresh.table`)

```
# Run 2751: the package's root split four ways. DRAFT mapping (the owner's shape of 16 Dec), not decided.
# One line a module: old dotted name -> new dotted name. A line old -> old stays. Edit, then run
#   python move_four_ways.py --table <this file> [--dry-run]     (from the checkout's root)
# A new name with modules under it is a package: its module becomes that folder's __init__.py.

# == the package ==
physics -> physics
physics.alphabet -> physics.math.alphabet
physics.atoms -> physics.observer.atoms
physics.atoms.atom -> physics.observer.atoms.atom
physics.atoms.breit -> physics.observer.atoms.breit
physics.atoms.correlated -> physics.observer.atoms.correlated
physics.atoms.coulomb_from_the_net -> physics.observer.atoms.coulomb_from_the_net
physics.atoms.element_views -> physics.observer.atoms.element_views
physics.atoms.field -> physics.observer.atoms.field
physics.atoms.field.correlation -> physics.observer.atoms.field.correlation
physics.atoms.field.grid -> physics.observer.atoms.field.grid
physics.atoms.field.hartree_fock -> physics.observer.atoms.field.hartree_fock
physics.atoms.field.screened -> physics.observer.atoms.field.screened
physics.atoms.field.self_consistent -> physics.observer.atoms.field.self_consistent
physics.atoms.hydrogen -> physics.observer.atoms.hydrogen
physics.atoms.lamb -> physics.observer.atoms.lamb
physics.atoms.lamb_orders -> physics.observer.atoms.lamb_orders
physics.atoms.many_electron -> physics.observer.atoms.many_electron
physics.atoms.on_the_net -> physics.observer.atoms.on_the_net
physics.atoms.recoil -> physics.observer.atoms.recoil
physics.atoms.spin_orbit -> physics.observer.atoms.spin_orbit
physics.atoms.targets -> physics.observer.atoms.targets
physics.atoms.transitions -> physics.observer.atoms.transitions
physics.atoms.valence -> physics.observer.atoms.valence
physics.atoms.walkers -> physics.observer.atoms.walkers
physics.atoms.walkers.cloud -> physics.observer.atoms.walkers.cloud
physics.atoms.walkers.feynman_kac -> physics.observer.atoms.walkers.feynman_kac
physics.atoms.walkers.signed -> physics.observer.atoms.walkers.signed
physics.blanks -> physics.observer.blanks
physics.bus -> physics.bus
physics.cache -> physics.cache
physics.cheatsheet -> physics.observer.sheets.cheatsheet
physics.config -> physics.config
physics.counts -> physics.math.counts
physics.cube -> physics.math.cube
physics.data -> physics.data
physics.data.apr1998 -> physics.data.apr1998
physics.data.aznabaev2018 -> physics.data.aznabaev2018
physics.data.bedard2020 -> physics.data.bedard2020
physics.data.bgs2005 -> physics.data.bgs2005
physics.data.bps1971 -> physics.data.bps1971
physics.data.ccfr1998 -> physics.data.ccfr1998
physics.data.clocks -> physics.data.clocks
physics.data.codata -> physics.data.codata
physics.data.codata_transitions -> physics.data.codata_transitions
physics.data.fields2020_bbn -> physics.data.fields2020_bbn
physics.data.gpb -> physics.data.gpb
physics.data.gw170817 -> physics.data.gw170817
physics.data.gwtc -> physics.data.gwtc
physics.data.hst -> physics.data.hst
physics.data.iaea -> physics.data.iaea
physics.data.nanograv -> physics.data.nanograv
physics.data.nicer -> physics.data.nicer
physics.data.nist -> physics.data.nist
physics.data.pdg -> physics.data.pdg
physics.data.pdg_mc -> physics.data.pdg_mc
physics.data.pdg_r_ratio -> physics.data.pdg_r_ratio
physics.data.planck -> physics.data.planck
physics.data.ruester2006 -> physics.data.ruester2006
physics.data.sgr1806 -> physics.data.sgr1806
physics.data.superconductor_gaps -> physics.data.superconductor_gaps
physics.data.white_dwarfs -> physics.data.white_dwarfs
physics.depth -> physics.math.depth
physics.dictionary -> physics.observer.dictionary
physics.e8 -> physics.math.e8
physics.e8.bracket -> physics.math.e8.bracket
physics.e8.bulk -> physics.math.e8.bulk
physics.e8.en -> physics.math.e8.en
physics.e8.first_numbers -> physics.math.e8.first_numbers
physics.e8.honeycomb -> physics.math.e8.honeycomb
physics.e8.icosian -> physics.math.e8.icosian
physics.e8.lattice -> physics.math.e8.lattice
physics.e8.reach -> physics.math.e8.reach
physics.e8.series -> physics.math.e8.series
physics.light -> physics.observer.light
physics.light.coupling -> physics.observer.light.coupling
physics.light.exchange -> physics.observer.light.exchange
physics.light.fock -> physics.observer.light.fock
physics.light.kernel -> physics.observer.light.kernel
physics.light.views -> physics.observer.light.views
physics.machine -> physics.machine
physics.machine.condensate -> physics.modem.translation.condensate
physics.machine.holons -> physics.modem.screen.holon_net
physics.machine.loop -> physics.modem.modulation.loop
physics.machine.meetings -> physics.modem.screen.meetings
physics.machine.photon -> physics.modem.screen.photon
physics.machine.plate -> physics.modem.stack.plate
physics.machine.reflect -> physics.modem.screen.reflect
physics.machine.root_reading -> physics.modem.demodulation.root_reading
physics.machine.signs -> physics.modem.stack.signs
physics.machine.tick -> physics.machine.tick
physics.machine.trinification -> physics.modem.translation.trinification
physics.machine.two_ticks -> physics.modem.modulation.two_ticks
physics.machine.world -> physics.machine.chronon
physics.machine_sheet -> physics.observer.sheets.machine_sheet
physics.markov -> physics.math.markov
physics.modem -> physics.modem
physics.modem.action -> physics.modem.translation.action
physics.modem.angular_momentum -> physics.modem.translation.angular_momentum
physics.modem.durations -> physics.modem.demodulation.durations
physics.modem.e12_tick -> physics.modem.stack.e12_tick
physics.modem.families_from_the_side -> physics.modem.translation.families_from_the_side
physics.modem.family_wheel -> physics.modem.translation.family_wheel
physics.modem.fluid -> physics.modem.screen.fluid
physics.modem.layers -> physics.modem.screen.layers
physics.modem.lens -> physics.modem.projection.lens
physics.modem.lepton_power -> physics.modem.modulation.lepton_power
physics.modem.links -> physics.modem.stack.links
physics.modem.march -> physics.modem.stack.march
physics.modem.meeting_fluid -> physics.modem.screen.meeting_fluid
physics.modem.modem -> physics.modem.modem
physics.modem.modulation -> physics.modem.modulation
physics.modem.momentum -> physics.modem.translation.momentum
physics.modem.numbers -> physics.modem.demodulation.numbers
physics.modem.places -> physics.modem.screen.places
physics.modem.projection -> physics.modem.projection
physics.modem.rolling_triangle -> physics.observer.particles.rolling_triangle
physics.modem.screen -> physics.modem.screen
physics.modem.screen_depth -> physics.modem.screen.screen_depth
physics.modem.screen_turns -> physics.modem.projection.screen_turns
physics.modem.screening -> physics.modem.translation.screening
physics.modem.tick_laws -> physics.modem.modulation.tick_laws
physics.modem.tick_screen -> physics.modem.screen.tick_screen
physics.modem.tick_sides -> physics.modem.modulation.tick_sides
physics.modem.translation -> physics.modem.translation
physics.modem.two_pairs -> physics.modem.demodulation.two_pairs
physics.modem.unification -> physics.modem.translation.unification
physics.modem.walk_spin -> physics.modem.translation.walk_spin
physics.modem.why_sides -> physics.modem.modulation.why_sides
physics.modem.windows -> physics.modem.modulation.windows
physics.modem.x_spin -> physics.modem.translation.x_spin
physics.molecules -> physics.observer.molecules
physics.molecules.hydrogen -> physics.observer.molecules.hydrogen
physics.molecules.molecule -> physics.observer.molecules.molecule
physics.molecules.molecule_views -> physics.observer.molecules.molecule_views
physics.molecules.water -> physics.observer.molecules.water
physics.molecules.water_views -> physics.observer.molecules.water_views
physics.nuclei -> physics.observer.nuclei
physics.nuclei.census -> physics.observer.nuclei.census
physics.nuclei.chart -> physics.observer.nuclei.chart
physics.nuclei.chart_shake -> physics.observer.nuclei.chart_shake
physics.nuclei.crust -> physics.observer.matter.crust
physics.nuclei.day_split -> physics.observer.nuclei.day_split
physics.nuclei.deformation -> physics.observer.nuclei.deformation
physics.nuclei.end_of_table -> physics.observer.nuclei.end_of_table
physics.nuclei.established -> physics.observer.nuclei.established
physics.nuclei.few_body -> physics.observer.nuclei.few_body
physics.nuclei.force -> physics.observer.nuclei.force
physics.nuclei.force.day_product -> physics.observer.nuclei.force.day_product
physics.nuclei.force.exchange -> physics.observer.nuclei.force.exchange
physics.nuclei.force.period_product -> physics.observer.nuclei.force.period_product
physics.nuclei.nucleon_views -> physics.observer.nuclei.nucleon_views
physics.nuclei.nucleus -> physics.observer.nuclei.nucleus
physics.nuclei.nucleus_views -> physics.observer.nuclei.nucleus_views
physics.nuclei.one_holon -> physics.observer.nuclei.one_holon
physics.nuclei.rotor -> physics.observer.nuclei.rotor
physics.nuclei.seesaws -> physics.observer.nuclei.seesaws
physics.nuclei.slots -> physics.observer.nuclei.slots
physics.nuclei.spin_isospin -> physics.observer.nuclei.spin_isospin
physics.nuclei.star -> physics.observer.matter.star
physics.nuclei.sweep -> physics.observer.nuclei.sweep
physics.nuclei.weizsaecker -> physics.observer.nuclei.weizsaecker
physics.nuclei.white_dwarf -> physics.observer.matter.white_dwarf
physics.observer -> physics.observer
physics.particles -> physics.math.kind
physics.particles.angle_guesses -> physics.observer.particles.angle_guesses
physics.particles.anomalous_moment -> physics.observer.particles.anomalous_moment
physics.particles.chain -> physics.modem.screen.chain
physics.particles.colour_table -> physics.observer.particles.colour_table
physics.particles.composites -> physics.observer.particles.composites
physics.particles.copies -> physics.observer.particles.copies
physics.particles.family_ladder -> physics.observer.particles.family_ladder
physics.particles.feynman -> physics.modem.screen.feynman
physics.particles.goldstones -> physics.math.kind.goldstones
physics.particles.hadrons -> physics.observer.particles.hadrons
physics.particles.hand_pairing -> physics.observer.particles.hand_pairing
physics.particles.invariants -> physics.math.kind.invariants
physics.particles.kinematics -> physics.observer.particles.kinematics
physics.particles.koide_table -> physics.observer.particles.koide_table
physics.particles.mass_law_guesses -> physics.observer.particles.mass_law_guesses
physics.particles.masses -> physics.observer.particles.masses
physics.particles.mixing -> physics.observer.particles.mixing
physics.particles.mixing_broken -> physics.observer.particles.mixing_broken
physics.particles.neutrino_table -> physics.observer.particles.neutrino_table
physics.particles.pdg_views -> physics.observer.particles.pdg_views
physics.particles.phase_pairs -> physics.observer.particles.phase_pairs
physics.particles.pmns_guesses -> physics.observer.particles.pmns_guesses
physics.particles.pmns_tick -> physics.observer.particles.pmns_tick
physics.particles.pmns_turn -> physics.observer.particles.pmns_turn
physics.particles.quark_angle -> physics.observer.particles.quark_angle
physics.particles.quark_colour -> physics.observer.particles.quark_colour
physics.particles.r_series -> physics.observer.particles.r_series
physics.particles.vertices -> physics.observer.particles.vertices
physics.pipeline -> physics.observer.pipeline
physics.quantum -> physics.observer.quantum
physics.quantum.born -> physics.observer.quantum.born
physics.quantum.exchange -> physics.observer.quantum.exchange
physics.quantum.fermions -> physics.observer.quantum.fermions
physics.quantum.gravity_entangles -> physics.observer.quantum.gravity_entangles
physics.quantum.net -> physics.observer.quantum.net
physics.quantum.real_vs_complex -> physics.observer.quantum.real_vs_complex
physics.quantum.singlet -> physics.observer.quantum.singlet
physics.quantum.spin -> physics.observer.quantum.spin
physics.quantum.thread -> physics.observer.quantum.thread
physics.quantum.walk -> physics.observer.quantum.walk
physics.rotation_sheet -> physics.observer.sheets.rotation_sheet
physics.scoreboard -> physics.observer.scoreboard
physics.si -> physics.observer.si
physics.sides -> physics.sides
physics.spacetime -> physics.observer.spacetime
physics.spacetime.cosmos -> physics.observer.cosmos
physics.spacetime.durations -> physics.observer.spacetime.durations
physics.spacetime.echoes -> physics.observer.spacetime.echoes
physics.spacetime.evaporation -> physics.observer.spacetime.evaporation
physics.spacetime.fluid -> physics.observer.spacetime.fluid
physics.spacetime.freeze -> physics.observer.spacetime.freeze
physics.spacetime.gravity -> physics.observer.spacetime.gravity
physics.spacetime.higher -> physics.observer.spacetime.higher
physics.spacetime.horizons -> physics.observer.spacetime.horizons
physics.spacetime.jacobson -> physics.observer.spacetime.jacobson
physics.spacetime.kerr_newman -> physics.observer.spacetime.kerr_newman
physics.spacetime.kinematics -> physics.observer.spacetime.kinematics
physics.spacetime.modem_links -> physics.observer.spacetime.modem_links
physics.spacetime.net -> physics.observer.spacetime.net
physics.spacetime.spinning -> physics.observer.spacetime.spinning
physics.spacetime.stretch -> physics.observer.spacetime.stretch
physics.spacetime.two_bodies -> physics.observer.spacetime.two_bodies
physics.spacetime.ways -> physics.observer.spacetime.ways
physics.stack -> physics.modem.stack
physics.stack.bodies -> physics.modem.stack.bodies
physics.stack.frame -> physics.modem.stack.frame
physics.storeys -> physics.observer.sheets.storeys
physics.thermo -> physics.observer.matter.thermo
physics.thermo.boltzmann -> physics.observer.matter.thermo.boltzmann
physics.thermo.entropy -> physics.observer.matter.thermo.entropy
physics.thermo.information -> physics.observer.matter.thermo.information
physics.thermo.kinematics -> physics.observer.matter.thermo.kinematics
physics.thermo.modem_information -> physics.observer.matter.thermo.modem_information
physics.thermo.moving -> physics.observer.matter.thermo.moving
physics.thermo.superconductivity -> physics.observer.matter.thermo.superconductivity
physics.thermo.surface_bits -> physics.observer.matter.thermo.surface_bits
physics.thermo.temperature -> physics.observer.matter.thermo.temperature
physics.units -> physics.math.units
physics.universe -> physics.observer.universe
physics.unskew -> physics.observer.sheets.unskew
physics.views_sheet -> physics.observer.sheets.views_sheet

# == the tests, mirroring the package ==
physics.tests -> physics.tests
physics.tests.atoms -> physics.tests.observer.atoms
physics.tests.atoms.test_alpha_from_the_hinge -> physics.tests.observer.atoms.test_alpha_from_the_hinge
physics.tests.atoms.test_atom -> physics.tests.observer.atoms.test_atom
physics.tests.atoms.test_binding -> physics.tests.observer.atoms.test_binding
physics.tests.atoms.test_breit -> physics.tests.observer.atoms.test_breit
physics.tests.atoms.test_coulomb_from_the_net -> physics.tests.observer.atoms.test_coulomb_from_the_net
physics.tests.atoms.test_element_views -> physics.tests.observer.atoms.test_element_views
physics.tests.atoms.test_feynman_kac -> physics.tests.observer.atoms.test_feynman_kac
physics.tests.atoms.test_field -> physics.tests.observer.atoms.field.test_field
physics.tests.atoms.test_hydrogen -> physics.tests.observer.atoms.test_hydrogen
physics.tests.atoms.test_many_electron -> physics.tests.observer.atoms.test_many_electron
physics.tests.atoms.test_manybody -> physics.tests.observer.atoms.walkers.test_manybody
physics.tests.atoms.test_outliers -> physics.tests.observer.atoms.test_outliers
physics.tests.atoms.test_recoil -> physics.tests.observer.atoms.test_recoil
physics.tests.atoms.test_spin_orbit -> physics.tests.observer.atoms.test_spin_orbit
physics.tests.atoms.test_transitions -> physics.tests.observer.atoms.test_transitions
physics.tests.atoms.test_valence -> physics.tests.observer.atoms.test_valence
physics.tests.collision -> physics.tests.collision
physics.tests.collision.test_collision_labels -> physics.tests.collision.test_collision_labels
physics.tests.collision.test_collision_targets -> physics.tests.collision.test_collision_targets
physics.tests.collision.test_plate_guards -> physics.tests.collision.test_plate_guards
physics.tests.e8 -> physics.tests.math.e8
physics.tests.e8.test_bulk_boundary -> physics.tests.math.e8.test_bulk_boundary
physics.tests.e8.test_first_numbers -> physics.tests.math.e8.test_first_numbers
physics.tests.e8.test_honeycomb_in_e10 -> physics.tests.math.e8.test_honeycomb_in_e10
physics.tests.e8.test_icosian -> physics.tests.math.e8.test_icosian
physics.tests.e8.test_phase_reach -> physics.tests.math.e8.test_phase_reach
physics.tests.e8.test_series_overview -> physics.tests.math.e8.test_series_overview
physics.tests.established -> physics.tests.established
physics.tests.established.test_est_atomic_nuclear -> physics.tests.established.test_est_atomic_nuclear
physics.tests.established.test_est_cosmology -> physics.tests.established.test_est_cosmology
physics.tests.established.test_est_electromagnetism -> physics.tests.established.test_est_electromagnetism
physics.tests.established.test_est_gauge -> physics.tests.established.test_est_gauge
physics.tests.established.test_est_generations -> physics.tests.established.test_est_generations
physics.tests.established.test_est_gravitation -> physics.tests.established.test_est_gravitation
physics.tests.established.test_est_matter -> physics.tests.established.test_est_matter
physics.tests.established.test_est_particles -> physics.tests.established.test_est_particles
physics.tests.established.test_est_quantum -> physics.tests.established.test_est_quantum
physics.tests.established.test_est_spacetime -> physics.tests.established.test_est_spacetime
physics.tests.established.test_est_thermodynamics -> physics.tests.established.test_est_thermodynamics
physics.tests.laws -> physics.tests.laws
physics.tests.laws.test_edge_cases -> physics.tests.laws.test_edge_cases
physics.tests.laws.test_established -> physics.tests.laws.test_established
physics.tests.laws.test_laws -> physics.tests.laws.test_laws
physics.tests.laws.test_views_of_the_basics -> physics.tests.laws.test_views_of_the_basics
physics.tests.light -> physics.tests.observer.light
physics.tests.light.test_coupling -> physics.tests.observer.light.test_coupling
physics.tests.light.test_fock -> physics.tests.observer.light.test_fock
physics.tests.light.test_kernel -> physics.tests.observer.light.test_kernel
physics.tests.light.test_light -> physics.tests.observer.light.test_light
physics.tests.light.test_views -> physics.tests.observer.light.test_views
physics.tests.machine -> physics.tests.machine
physics.tests.machine.test_arrow -> physics.tests.machine.test_arrow
physics.tests.machine.test_bracket -> physics.tests.machine.test_bracket
physics.tests.machine.test_condensate -> physics.tests.modem.translation.test_condensate
physics.tests.machine.test_conservation -> physics.tests.machine.test_conservation
physics.tests.machine.test_cpt -> physics.tests.machine.test_cpt
physics.tests.machine.test_cpt_findings -> physics.tests.machine.test_cpt_findings
physics.tests.machine.test_cpt_sweep -> physics.tests.machine.test_cpt_sweep
physics.tests.machine.test_found_meetings -> physics.tests.machine.test_found_meetings
physics.tests.machine.test_hidden_choices -> physics.tests.machine.test_hidden_choices
physics.tests.machine.test_light_lead -> physics.tests.machine.test_light_lead
physics.tests.machine.test_loop -> physics.tests.modem.modulation.test_loop
physics.tests.machine.test_meetings -> physics.tests.modem.screen.test_meetings
physics.tests.machine.test_one_arrow -> physics.tests.machine.test_one_arrow
physics.tests.machine.test_photon -> physics.tests.modem.screen.test_photon
physics.tests.machine.test_plate -> physics.tests.modem.stack.test_plate
physics.tests.machine.test_reflect -> physics.tests.modem.screen.test_reflect
physics.tests.machine.test_ring_heavy -> physics.tests.modem.translation.test_ring_heavy
physics.tests.machine.test_ring_scale -> physics.tests.modem.translation.test_ring_scale
physics.tests.machine.test_screen_layers -> physics.tests.machine.test_screen_layers
physics.tests.machine.test_stateless -> physics.tests.machine.test_stateless
physics.tests.machine.test_trinification -> physics.tests.modem.translation.test_trinification
physics.tests.machine.test_two_coxeter_elements -> physics.tests.machine.test_two_coxeter_elements
physics.tests.machine.test_two_ticks -> physics.tests.modem.modulation.test_two_ticks
physics.tests.machine.test_world -> physics.tests.machine.test_world
physics.tests.modem -> physics.tests.modem
physics.tests.modem.test_action -> physics.tests.modem.translation.test_action
physics.tests.modem.test_angular_momentum -> physics.tests.modem.translation.test_angular_momentum
physics.tests.modem.test_e12_tick -> physics.tests.modem.stack.test_e12_tick
physics.tests.modem.test_families_from_the_side -> physics.tests.modem.translation.test_families_from_the_side
physics.tests.modem.test_families_seesaw -> physics.tests.modem.test_families_seesaw
physics.tests.modem.test_family_wheel -> physics.tests.modem.translation.test_family_wheel
physics.tests.modem.test_fluid -> physics.tests.modem.screen.test_fluid
physics.tests.modem.test_forces -> physics.tests.modem.test_forces
physics.tests.modem.test_four_frame_window -> physics.tests.modem.test_four_frame_window
physics.tests.modem.test_lepton_power -> physics.tests.modem.modulation.test_lepton_power
physics.tests.modem.test_light -> physics.tests.modem.test_light
physics.tests.modem.test_meeting_fluid -> physics.tests.modem.screen.test_meeting_fluid
physics.tests.modem.test_modem -> physics.tests.modem.test_modem
physics.tests.modem.test_momentum -> physics.tests.modem.translation.test_momentum
physics.tests.modem.test_momentum_lens -> physics.tests.modem.test_momentum_lens
physics.tests.modem.test_places -> physics.tests.modem.screen.test_places
physics.tests.modem.test_recoil -> physics.tests.modem.test_recoil
physics.tests.modem.test_rolling_triangle -> physics.tests.observer.particles.test_rolling_triangle
physics.tests.modem.test_screen -> physics.tests.modem.screen.test_screen
physics.tests.modem.test_screen_depth -> physics.tests.modem.screen.test_screen_depth
physics.tests.modem.test_seesaw -> physics.tests.modem.test_seesaw
physics.tests.modem.test_spin_law_on_the_roots -> physics.tests.modem.test_spin_law_on_the_roots
physics.tests.modem.test_tick_screen -> physics.tests.modem.screen.test_tick_screen
physics.tests.modem.test_tick_sides -> physics.tests.modem.modulation.test_tick_sides
physics.tests.modem.test_two_pairs -> physics.tests.modem.demodulation.test_two_pairs
physics.tests.modem.test_unification -> physics.tests.modem.translation.test_unification
physics.tests.modem.test_views -> physics.tests.modem.test_views
physics.tests.modem.test_walk_spin -> physics.tests.modem.translation.test_walk_spin
physics.tests.modem.test_why_sides -> physics.tests.modem.modulation.test_why_sides
physics.tests.modem.test_x_spin -> physics.tests.modem.translation.test_x_spin
physics.tests.molecules -> physics.tests.observer.molecules
physics.tests.molecules.test_hydrogen -> physics.tests.observer.molecules.test_hydrogen
physics.tests.molecules.test_molecule_views -> physics.tests.observer.molecules.test_molecule_views
physics.tests.molecules.test_water -> physics.tests.observer.molecules.test_water
physics.tests.molecules.test_water_views -> physics.tests.observer.molecules.test_water_views
physics.tests.nuclei -> physics.tests.observer.nuclei
physics.tests.nuclei.test_census -> physics.tests.observer.nuclei.test_census
physics.tests.nuclei.test_chart -> physics.tests.observer.nuclei.test_chart
physics.tests.nuclei.test_chart_shake -> physics.tests.observer.nuclei.test_chart_shake
physics.tests.nuclei.test_crust -> physics.tests.observer.matter.test_crust
physics.tests.nuclei.test_day_split -> physics.tests.observer.nuclei.test_day_split
physics.tests.nuclei.test_deformation -> physics.tests.observer.nuclei.test_deformation
physics.tests.nuclei.test_end_of_table -> physics.tests.observer.nuclei.test_end_of_table
physics.tests.nuclei.test_established_nuclei -> physics.tests.observer.nuclei.test_established_nuclei
physics.tests.nuclei.test_few_body -> physics.tests.observer.nuclei.test_few_body
physics.tests.nuclei.test_force -> physics.tests.observer.nuclei.force.test_force
physics.tests.nuclei.test_nucleon_views -> physics.tests.observer.nuclei.test_nucleon_views
physics.tests.nuclei.test_nucleus_views -> physics.tests.observer.nuclei.test_nucleus_views
physics.tests.nuclei.test_period_product -> physics.tests.observer.nuclei.test_period_product
physics.tests.nuclei.test_rotor -> physics.tests.observer.nuclei.test_rotor
physics.tests.nuclei.test_seesaws -> physics.tests.observer.nuclei.test_seesaws
physics.tests.nuclei.test_slots -> physics.tests.observer.nuclei.test_slots
physics.tests.nuclei.test_star -> physics.tests.observer.matter.test_star
physics.tests.nuclei.test_sweep -> physics.tests.observer.nuclei.test_sweep
physics.tests.nuclei.test_white_dwarf -> physics.tests.observer.matter.test_white_dwarf
physics.tests.particles -> physics.tests.observer.particles
physics.tests.particles.test_angle_guesses -> physics.tests.observer.particles.test_angle_guesses
physics.tests.particles.test_anomalous_moment -> physics.tests.observer.particles.test_anomalous_moment
physics.tests.particles.test_colour_table -> physics.tests.observer.particles.test_colour_table
physics.tests.particles.test_composites -> physics.tests.observer.particles.test_composites
physics.tests.particles.test_family_ladder -> physics.tests.observer.particles.test_family_ladder
physics.tests.particles.test_goldstones -> physics.tests.math.kind.test_goldstones
physics.tests.particles.test_hand_pairing -> physics.tests.observer.particles.test_hand_pairing
physics.tests.particles.test_higgs -> physics.tests.observer.particles.test_higgs
physics.tests.particles.test_kinematics -> physics.tests.observer.particles.test_kinematics
physics.tests.particles.test_koide_table -> physics.tests.observer.particles.test_koide_table
physics.tests.particles.test_mass_law_guesses -> physics.tests.observer.particles.test_mass_law_guesses
physics.tests.particles.test_masses -> physics.tests.observer.particles.test_masses
physics.tests.particles.test_measured -> physics.tests.observer.particles.test_measured
physics.tests.particles.test_mixing -> physics.tests.observer.particles.test_mixing
physics.tests.particles.test_mixing_broken -> physics.tests.observer.particles.test_mixing_broken
physics.tests.particles.test_neutrino_table -> physics.tests.observer.particles.test_neutrino_table
physics.tests.particles.test_particles -> physics.tests.math.kind.test_particles
physics.tests.particles.test_pdg_views -> physics.tests.observer.particles.test_pdg_views
physics.tests.particles.test_phase_pairs -> physics.tests.observer.particles.test_phase_pairs
physics.tests.particles.test_pmns_guesses -> physics.tests.observer.particles.test_pmns_guesses
physics.tests.particles.test_pmns_tick -> physics.tests.observer.particles.test_pmns_tick
physics.tests.particles.test_pmns_turn -> physics.tests.observer.particles.test_pmns_turn
physics.tests.particles.test_quark_angle -> physics.tests.observer.particles.test_quark_angle
physics.tests.particles.test_quark_colour -> physics.tests.observer.particles.test_quark_colour
physics.tests.particles.test_vertices -> physics.tests.observer.particles.test_vertices
physics.tests.quantum -> physics.tests.observer.quantum
physics.tests.quantum.test_born -> physics.tests.observer.quantum.test_born
physics.tests.quantum.test_exchange -> physics.tests.observer.quantum.test_exchange
physics.tests.quantum.test_fermions -> physics.tests.observer.quantum.test_fermions
physics.tests.quantum.test_gravity_entangles -> physics.tests.observer.quantum.test_gravity_entangles
physics.tests.quantum.test_real_vs_complex -> physics.tests.observer.quantum.test_real_vs_complex
physics.tests.quantum.test_singlet -> physics.tests.observer.quantum.test_singlet
physics.tests.quantum.test_spin -> physics.tests.observer.quantum.test_spin
physics.tests.quantum.test_thread -> physics.tests.observer.quantum.test_thread
physics.tests.registry -> physics.tests.registry
physics.tests.run_all -> physics.tests.run_all
physics.tests.spacetime -> physics.tests.observer.spacetime
physics.tests.spacetime.test_cosmology -> physics.tests.observer.spacetime.test_cosmology
physics.tests.spacetime.test_cosmos -> physics.tests.observer.test_cosmos
physics.tests.spacetime.test_dark_energy -> physics.tests.observer.spacetime.test_dark_energy
physics.tests.spacetime.test_durations -> physics.tests.observer.spacetime.test_durations
physics.tests.spacetime.test_echoes -> physics.tests.observer.spacetime.test_echoes
physics.tests.spacetime.test_evaporation -> physics.tests.observer.spacetime.test_evaporation
physics.tests.spacetime.test_first_cascade -> physics.tests.observer.spacetime.test_first_cascade
physics.tests.spacetime.test_freeze -> physics.tests.observer.spacetime.test_freeze
physics.tests.spacetime.test_freeze_out -> physics.tests.observer.spacetime.test_freeze_out
physics.tests.spacetime.test_gravity -> physics.tests.observer.spacetime.test_gravity
physics.tests.spacetime.test_higher -> physics.tests.observer.spacetime.test_higher
physics.tests.spacetime.test_horizons -> physics.tests.observer.spacetime.test_horizons
physics.tests.spacetime.test_jacobson -> physics.tests.observer.spacetime.test_jacobson
physics.tests.spacetime.test_kerr_newman -> physics.tests.observer.spacetime.test_kerr_newman
physics.tests.spacetime.test_kinematics -> physics.tests.observer.spacetime.test_kinematics
physics.tests.spacetime.test_modem_links -> physics.tests.observer.spacetime.test_modem_links
physics.tests.spacetime.test_spinning -> physics.tests.observer.spacetime.test_spinning
physics.tests.spacetime.test_stretch -> physics.tests.observer.spacetime.test_stretch
physics.tests.spacetime.test_two_bodies -> physics.tests.observer.spacetime.test_two_bodies
physics.tests.spacetime.test_walkers_fluid -> physics.tests.observer.spacetime.test_walkers_fluid
physics.tests.spacetime.test_ways -> physics.tests.observer.spacetime.test_ways
physics.tests.targets -> physics.tests.targets
physics.tests.test_abstract -> physics.tests.test_abstract
physics.tests.test_alphabet -> physics.tests.math.test_alphabet
physics.tests.test_cache -> physics.tests.test_cache
physics.tests.test_cheatsheet -> physics.tests.observer.sheets.test_cheatsheet
physics.tests.test_codata -> physics.tests.test_codata
physics.tests.test_config -> physics.tests.test_config
physics.tests.test_counts -> physics.tests.math.test_counts
physics.tests.test_cube -> physics.tests.math.test_cube
physics.tests.test_depth -> physics.tests.math.test_depth
physics.tests.test_dictionary -> physics.tests.observer.test_dictionary
physics.tests.test_hypercube_page -> physics.tests.test_hypercube_page
physics.tests.test_introductions -> physics.tests.test_introductions
physics.tests.test_labels -> physics.tests.observer.test_labels
physics.tests.test_layers_sheet -> physics.tests.observer.sheets.test_layers_sheet
physics.tests.test_machine_sheet -> physics.tests.observer.sheets.test_machine_sheet
physics.tests.test_markov -> physics.tests.math.test_markov
physics.tests.test_marks -> physics.tests.test_marks
physics.tests.test_numbers -> physics.tests.test_numbers
physics.tests.test_numwatch -> physics.tests.test_numwatch
physics.tests.test_objects -> physics.tests.test_objects
physics.tests.test_observer -> physics.tests.observer.test_observer
physics.tests.test_one_text -> physics.tests.test_one_text
physics.tests.test_paper -> physics.tests.test_paper
physics.tests.test_paper_sheets -> physics.tests.test_paper_sheets
physics.tests.test_pipeline -> physics.tests.observer.test_pipeline
physics.tests.test_procedure -> physics.tests.test_procedure
physics.tests.test_rotation_sheet -> physics.tests.observer.sheets.test_rotation_sheet
physics.tests.test_scoreboard -> physics.tests.observer.test_scoreboard
physics.tests.test_screen_figure -> physics.tests.test_screen_figure
physics.tests.test_si -> physics.tests.observer.test_si
physics.tests.test_sides -> physics.tests.test_sides
physics.tests.test_site_status -> physics.tests.test_site_status
physics.tests.test_storeys_below -> physics.tests.observer.sheets.test_storeys_below
physics.tests.test_targets -> physics.tests.test_targets
physics.tests.test_textbook_labels -> physics.tests.observer.test_textbook_labels
physics.tests.test_three_sides -> physics.tests.test_three_sides
physics.tests.test_touched -> physics.tests.test_touched
physics.tests.test_turn -> physics.tests.math.test_turn
physics.tests.test_universe -> physics.tests.observer.test_universe
physics.tests.test_unskew -> physics.tests.observer.sheets.test_unskew
physics.tests.test_views_sheet -> physics.tests.observer.sheets.test_views_sheet
physics.tests.thermo -> physics.tests.observer.matter.thermo
physics.tests.thermo.test_boltzmann -> physics.tests.observer.matter.thermo.test_boltzmann
physics.tests.thermo.test_entropy -> physics.tests.observer.matter.thermo.test_entropy
physics.tests.thermo.test_information -> physics.tests.observer.matter.thermo.test_information
physics.tests.thermo.test_ions_and_phonons -> physics.tests.observer.matter.thermo.test_ions_and_phonons
physics.tests.thermo.test_kinematics_stat -> physics.tests.observer.matter.thermo.test_kinematics_stat
physics.tests.thermo.test_modem_information -> physics.tests.observer.matter.thermo.test_modem_information
physics.tests.thermo.test_moving -> physics.tests.observer.matter.thermo.test_moving
physics.tests.thermo.test_superconductivity -> physics.tests.observer.matter.thermo.test_superconductivity
physics.tests.thermo.test_surface_bits -> physics.tests.observer.matter.thermo.test_surface_bits
physics.tests.thermo.test_temperature -> physics.tests.observer.matter.thermo.test_temperature
```
