# Method

<!-- generated from procedure/rules.toml by tools/procedure.py --method; do not edit -->

How a claim here is made, checked and shown. Each rule below says what holds it: a check in this repository, which holds even when memory does not, or, where no code can hold it yet, the reason.

## Test-driven physics

The method has a name, test-driven physics. Every result here is made in this order, by people and by agents alike:

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**

**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**

**2. Run it, see it RED. Then write the physics in the package until it turns green.**

**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**

**4. Every brief to an agent opens with these four lines, copied verbatim.**

A prediction that failed stays failed, in its test and its notes: never rewrite a test to match what came out.

*Held by [`test_procedure.py`: `test_the_brief_opens_with_the_four_lines`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_four_lines_are_the_private_lists`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py). Tool: [`tools/brief.py`](https://github.com/modemuser/physics/blob/main/tools/brief.py).*

<a id="rule-1"></a>

## 1. Established physics is the target list: every law and measured table is a test with its source

Every established law and every measured table (PDG, CODATA, IAEA, NIST, Planck, ...) is a test with its source; a law is tested where it is born, its limits by the limit, a table by one test with a figure of merit, never its applications; a target not reached is an expected failure, never a passing test that asserts the miss.

Where no textbook law exists, the tests are the textbook: the published targets plus what earlier proofs showed, each checked against the package's present objects, never re-implemented to pass; the old proofs do not bind the new framework, and a failing one is a result. Expected failures fail fast. An idea of ours is tested through what established physics says about it, and goes into the tests the moment it is said; facts about our own numbers may pass as they are. Where no textbook law exists, the published targets and every earlier proof, checked on the package's present objects, are the textbook. Published and measured results are listed before they are tried (`registry/established.json`). Each measured table has one list of comparisons, read by the tests and by the site alike (`particles/pdg_views.py` for the PDG, `nuclei/chart.py` for the IAEA's nuclear chart); a comparison that misses stays on its list, with its size. A failed prediction stays failed.

*Held by [`test_targets.py`: `test_no_target_miss_is_written_as_a_pass`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_targets.py`: `test_no_miss_is_pinned_in_the_package`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_procedure.py`: `test_the_brief_lists_the_rules_and_keeps_failed_predictions_failed`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py). Not yet held by code: which law or table comes next is chosen when the work is planned; registry/established.json lists each before it is tested.*

<a id="rule-2"></a>

## 2. Search first: search the records twice, with different words, before proposing or briefing a run

Before proposing or briefing a run, search the records with scripts/registry.py find and scripts/seen.py, twice with different words; say what was found and what is new relative to which earlier record, and never rerun what is known.

The brief for a run carries that search, run and shown (`tools/brief.py`). Every report and pull request says what earlier records already hold.

*Held by [`test_procedure.py`: `test_the_brief_carries_its_search`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_brief_search_ranks_all_words_and_newest_first`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py). Tool: [`tools/brief.py`](https://github.com/modemuser/physics/blob/main/tools/brief.py). Not yet held by code: saying what was found happens in talk; the brief's search section is its written trace.*

<a id="rule-3"></a>

## 3. Find structure, never add it: in E8, E9, the tick, the screen; shake the code, as a recomputed value hides one

When a target needs more than the package has, look for the structure already in the mathematics (E8, E9's bracket and levels, the tick's clocks, the screen) and use it; a reading or a label (light riding on the W, E = h nu, a particle's name) is not a put-in but code in the package, tested against the textbook laws it must meet.

Shake the code: rank the tests by time; for each slow one ask whether a loop recomputes what the structure already knows (identical roots, a symmetry, a count, a closed form the test itself asserts). Replace the loop by the structure and keep the loop as a check on small cases: each such dissolution is physics and speed at once (a sum over pairs of nucleons became a count of pairs; a deliberate choice recorded in a docstring, tried once without it, fell away). Pure numerics (a grid, a sampling walker) is not a dissolution: say so and move on. Three sides: the observer names what it sees; the machine runs on the algebra alone and names nothing; the modem translates between them. Names live in one place, `physics/labels.py`, which maps the observer's names onto roots and their relations and is tested against measurement; `physics/sides.py` says which side each module stands on and what it may read. A run is framed in the model's own terms: counts, possibilities, the modem; fields are the far view of counts, and a body is never in two places.

*Held by [`test_sides.py`: `test_every_core_package_has_its_side`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py), [`test_sides.py`: `test_no_side_reads_the_wrong_way_beyond_its_listed_debts`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py). Not yet held by code: where to look, and how a run is framed, are decided when it is planned; the tests then hold what was found.*

<a id="rule-4"></a>

## 4. Put-ins live in config with their price; measured values only from physics.data; a number only from a tested law

A put-in is a free number or a hidden choice (a sign table, an order): it is a setting in physics/config.py, with its kind and its price, until the mathematics provides it; measured values come only from physics.data, one module a source, and are never typed; a number appears only as the output of a tested law.

Every number the code uses is counted on the structure (roots, orders, the shares of a root's two sides), or put in and priced (whole, rational, real), or measured and read from its source: CODATA 2022, the PDG, NIST, the IAEA, Planck 2018, GWTC-1 and Gravity Probe B, each a data module of `physics.data`. A module reads a setting by name. A number appears at the storey that first builds it or where it meets a measurement: formulas, not lists of values. A put-in is never a Lean axiom: it is a hypothesis of each theorem that uses it, counted once in the ledger.

*Held by [`test_config.py`: `test_put_ins_and_constants_live_in_config`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_config.py`: `test_every_put_in_has_its_price`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_scoreboard.py`: `test_each_measured_value_is_the_data_modules`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_scoreboard.py), [`test_numbers.py`: `test_no_new_bare_numbers`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_numbers.py), [`test_numbers.py`: `test_module_code_types_no_named_count`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_numbers.py).*

<a id="rule-5"></a>

## 5. Guards are tests: pin today's code beside the targets; every rule of motion has a CPT test

Quick tests that pin today's code (conservation, round trips, labels against measurement) stand beside the targets, so that a later change that breaks them is caught; every rule of motion has a CPT test, the debugger: where CPT breaks, a rule is wrong or put in; a measured cell is done only when a test compares with it.

Guards are written with a topic's targets, in the same turn. A cell of a cheat sheet and a compared row of the scoreboard each name the test that checks them, and that test reproduces them.

*Held by [`test_cheatsheet.py`: `test_every_cell_points_at_a_test_or_a_function`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_cheatsheet.py), [`test_scoreboard.py`: `test_each_compared_row_names_a_test_that_exists_and_its_call_reproduces_it`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_scoreboard.py). Not yet held by code: which guards a topic needs is decided with its targets; no check yet lists the rules of motion against their CPT tests.*

<a id="rule-6"></a>

## 6. Physics lives in the package; a run folder holds its lab notes; run only the tests a change touches

The physics goes into the package with its tests; a run folder holds its lab notes (searched first, predictions before results, results, slips) and small outputs only; run only the tests a change touches (the sides test when imports move), and the watch on the targets runs after every change to the package.

A run is a module: what it finds becomes small functions of `src/python/physics/`, with tests registered in `physics/tests/run_all.py`. `tools/touched_tests.py` lists the tests a change touches; the whole suite runs only when asked. `tools/commit.py` refuses a run whose lab notes lack a section, and after a commit that changes the package it runs `tools/targets_watch.py`, so that a target the change reached is seen at once.

*Held by [`test_procedure.py`: `test_every_run_has_its_lab_notes`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_a_run_folder_holds_no_script_without_its_reason`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_commit_tool_watches_the_targets_after_a_package_commit`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_every_test_module_is_run_by_run_all`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_touched.py`: `test_leaf_change_selects_direct_and_transitive_tests`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_touched.py), [`test_touched.py`: `test_import_line_change_adds_test_sides`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_touched.py). Tool: [`tools/commit.py`](https://github.com/modemuser/physics/blob/main/tools/commit.py).*

<a id="rule-7"></a>

## 7. Changes reach main only by a reviewed pull request; a commit carries no signature

A change reaches main only by a reviewed pull request; a commit carries no signature and no attribution trailer, whatever a tool suggests, and its author is the author of CITATION.cff with the public address.

A run is committed the moment its touched tests pass; it does not wait for the papers. Commits are made with `tools/commit.py`, which refuses a signature line and takes the author from `CITATION.cff`.

*Held by [`test_procedure.py`: `test_the_commit_tool_refuses_a_signature`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_commit_tool_takes_the_authors_name_from_the_citation`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_no_commit_on_this_branch_carries_a_signature`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py). Tool: [`tools/commit.py`](https://github.com/modemuser/physics/blob/main/tools/commit.py). Not yet held by code: a review is a person's word, which no code hears; the pre-push hook (tools/hooks/pre-push) refuses every branch but main and release tags.*

<a id="rule-8"></a>

## 8. One source of text: claims only in paper/*.tex, the method only in procedure/rules.toml; others link, never copy

Claims live only in paper/*.tex (title, abstract, papers) and the site's own short words only in paper/site-words.tex; the method lives only in procedure/rules.toml, from which METHOD.md and the method page are generated; nothing else holds a copy, and other documents link to them.

The site's own words (menu labels, captions, a page's one-line purpose) live in one file, paper/site-words.tex: each entry short (about 25 words), no typed number, never a retelling of the papers (a test fails on overlap with a paper sentence). The project's working words show in public only as their public words. `tools/check_forbidden.py` guards privacy, attribution and the move to the present framing; a list is revised when a word blocks ordinary language, never written around. The public rules carry the method only, in the order of the working list they are taken from.

*Held by [`test_one_text.py`: `test_no_copy_of_the_abstract_outside_latex`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_one_text.py`: `test_no_copy_of_the_title_outside_latex`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_one_text.py`: `test_side_words_do_not_retell_papers`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_one_text.py`: `test_no_free_prose_in_site_templates_and_builders`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_procedure.py`: `test_method_md_is_generated_from_the_rules`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_front_door_restates_no_rule`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_rules_follow_the_private_list`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_rules_carry_the_method_only`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`check_forbidden.py`: `main`](https://github.com/modemuser/physics/blob/main/tools/check_forbidden.py).*

<a id="rule-9"></a>

## 9. The papers: one abstract and one outline, the book first; each symbol introduced at first use; status by mark

Note, letter, article and book open with one abstract and share one outline, and a new result enters the book first; every symbol and term is introduced at its first use with its name, its value and what it is; a claim's status is said only by its mark, which links to its record, its runs and its tests.

The abstract is paper/abstract.tex, read by all four papers, with no markers in it. A letter that means two things in one paper is a clash: fix it; a new letter is welcome when it helps. Each statement in the papers points to its Lean theorem or its test. Exact statements go to Lean 4: a named law counts as reached when the law, as a textbook states it, is a Lean theorem about the structure's own objects (`lake build`; the axioms only `propext`, `Classical.choice` and `Quot.sound`). Numerical statements stay in Python, with their tolerance written in the test. Every result is one record with a permanent address, `/claims/<ID>.html`. The papers are written as an outsider among friends, never judging physicists as a group.

*Held by [`test_abstract.py`: `test_all_four_levels_open_with_it`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_abstract.py`: `test_no_marker_in_the_abstract`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_introductions.py`: `test_every_symbol_is_introduced_where_it_is_first_used`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_introductions.py), [`test_introductions.py`: `test_the_four_letters_stand_together_where_the_counting_begins`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_introductions.py), [`test_marks.py`: `test_no_standing_typed_in_parentheses`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py), [`test_marks.py`: `test_every_mark_has_a_letter_and_a_record`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py), [`test_marks.py`: `test_mark_links_open_their_records`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py). Not yet held by code: the order of writing, the book first, is not in the tree; a test that every claim of a shorter paper stands in the book could hold it.*

<a id="rule-10"></a>

## 10. Site navigation changes only through the one table of docs/SITE-NAV.md; every page reads in light and dark

Menus, section lines and a page's place change only through the one table of docs/SITE-NAV.md and its check; every page has a light and a dark theme.

The check compares every built page's menu and section line with the table.

*Held by [`check_site_nav.py`: `check_site_nav`](https://github.com/modemuser/physics/blob/main/tools/check_site_nav.py). Not yet held by code: the light and dark themes are kept by the one style sheet; no check reads both yet.*

## The code: a generator with the world as its test suite

The method and the code grew together, and the code is now where the physics lives. The package `physics`
(`src/python/physics`) generates everything: the numbers in the papers, the cheat sheets, the tables on this site. The
measured world enters as tests: CODATA, the PDG, NIST and the IAEA tables are read by data modules, and a law holds
where its test against them passes. Changing a setting in config and rerunning the tests shows at once which laws
still hold and which break.

**The package, by the sides of the modem.** `physics/sides.py` says which side each module stands on and what it may
read; `test_sides` enforces it.

| Side | Modules | What it holds |
|---|---|---|
| math | `e8`, `alphabet`, `units` | the diagrams, roots and lattices; the shares; the four axes and the constants as roots. Reads nothing of physics |
| machine | `machine`, `particles` | E8 and its tick; the names of its roots (one set of particle labels) |
| modem | `modem`, `stack` | E9: modulation and demodulation, the projection, the stack of frames |
| spacetime | `spacetime` | the complement of E8 at E12, signature (3, 1) |
| observer | `observer` | sees the modem's screen only |
| universe | `universe` | holds a machine, its modem and its observers; the step loop |
| application | `atoms`, `nuclei`, `molecules`, `light`, `quantum`, `thermo`, ... | physics computed on top; may read any side, no side reads it |

`config` (the settings and their prices) and `bus` (the frames that cross between the sides) belong to every side.

**The world as data.** `physics/data/`: `codata.py`, `codata_transitions.py`, `pdg.py`, `nist.py`, `iaea.py`,
`planck.py`, `gwtc.py`, `gpb.py`, one module a source; the tables themselves and the scripts that fetched them are in
`registry/data/`.

**Laws as tests.** `physics/tests/` mirrors the package. `tests/laws/` holds the named laws and the established results
as tests, one per result, each docstring carrying the result's source and statement; what is not yet tested is listed
with its reason in `tests/NOT_TESTED.md`. The comparison lists (`particles/pdg_views.py` and its siblings) are read by
both the tests and this site, so a number on a page is the number a test checked.

**Proofs.** Lean 4 in `src/lean/`: `Physics` (the structure's own objects), `Reached` (named laws, each stated where
the objects of `Physics` meet it), `Laws` (textbook statements as targets), `Mixed`, and `Contrib` (outside
contributions awaiting review).

**The record.** `registry/` holds one record per result (`results/*.jsonl`), the established results
(`established.json`) and the book's sections (`headlines.json`); `sims/runNNNN/lab_notes.md` says for each run what was
searched, predicted and found. `sheets/` holds the generated cheat sheets, `tools/` the site and the checks.

**Where to start reading.** `physics/machine_sheet.py` builds the storeys E0 to E16 concept by concept, each from the
functions that compute it; `physics/universe.py` runs a world end to end; `physics/tests/laws/test_established.py`
is the list of what is claimed against the literature.

Run one module's tests:

```
cd src/python && python -m physics.tests.particles.test_pdg_views
```
