# Method

<!-- generated from procedure/rules.toml by tools/procedure.py --method; do not edit -->

This page describes how a claim here is made, checked and shown. It is the list of rules we work by, seen from outside: for each rule, why it exists, what it means in practice, and what holds it, which is either a check in this repository, which holds even when memory does not, or, where no code holds it yet, the reason.

## Test-driven physics

Each result here starts as a test. Before any physics is written for a topic, the published laws and measured tables it must meet are written down as tests, each naming its source. The physics is then written until those tests pass, so that a result is a test turning green, which anyone can rerun. A target not yet reached is neither hidden nor rewritten: it stays on the list as an expected failure that states what it asks for. We call this way of working test-driven physics, after test-driven development in software.

1. The targets come first: each published law and measured table a topic must meet is written as a test that states the target, before any physics is written for it.
2. Each test is run and seen to fail (red) before the physics is written in the package; the physics is then written until the test turns green.
3. A target not reached stays an expected failure (`tests/targets.py`) that states the target, never a passing test that asserts the miss. When the target is reached, the test turns green and its mark goes.

A prediction that failed stays failed, in its test and its notes: a test is never rewritten to match what came out.

*Held by [`test_procedure.py`: `test_the_three_steps_carry_the_private_lists_first_three`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_targets.py`: `test_no_target_miss_is_written_as_a_pass`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py).*

<a id="rule-1"></a>

## 1. Targets first

**Established physics is the target list: each law and each measured table is a test with its source.** We want every claim measured against what is already known, not against what we hoped to find. If the targets were chosen after the physics, it would be easy to test only what works. Writing the known laws and tables down first means a miss cannot be hidden, and the list itself shows how much of established physics is reached so far.

Each established law and each measured table (PDG, CODATA, IAEA, NIST, Planck, ...) is a test that names its source. A law is tested where it is born and its limits by the limit; a table is tested once, with a figure of merit, not through its applications. A target not yet reached is an expected failure, never a passing test that asserts the miss.

Where no textbook law exists, the published targets and what earlier proofs showed serve as the textbook: each is checked against the package's present objects and never re-implemented to pass. The earlier proofs do not bind the present framework, and one that fails is itself a result. Expected failures fail fast. An idea of our own is tested through what established physics says about it, and enters the tests as soon as it is stated; facts about our own numbers may pass as they are. Published and measured results are listed before they are tried (`registry/established.json`). Each measured table has one list of comparisons, read by the tests and by the site alike (`particles/pdg_views.py` for the PDG, `nuclei/chart.py` for the IAEA's nuclear chart); a comparison that misses stays on its list, with its size. A failed prediction stays failed.

*Held by [`test_targets.py`: `test_no_target_miss_is_written_as_a_pass`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_targets.py`: `test_no_miss_is_pinned_in_the_package`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py). Not yet held by code: which law or table comes next is chosen when the work is planned; `registry/established.json` lists each before it is tested.*

<a id="rule-2"></a>

## 2. A search first

**Each run starts from a search of the records, made twice with different words, and says what it found.** Earlier runs and proofs are many and easy to forget, and a forgotten result gets computed again, sometimes with a different answer. Searching first keeps the work cumulative: a new result is stated against the earlier record it extends or corrects, and nothing already known is rerun as if it were new.

Before a run starts, the records are searched with `scripts/registry.py find` and `scripts/seen.py`, twice with different words; the run then says what was found and what is new relative to which earlier record.

A run's lab notes open with that search: the words used and what they found (rule 6). Each report and pull request says what earlier records already hold.

*Held by [`test_procedure.py`: `test_the_record_search_ranks_all_words_and_newest_first`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_every_run_has_its_lab_notes`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py). Tool: [`scripts/registry.py`](https://github.com/modemuser/physics/blob/main/scripts/registry.py). Not yet held by code: what was found is said in the report; the lab notes' searched-first section is its written trace.*

<a id="rule-3"></a>

## 3. Structure is found

**Structure is found in the mathematics, never added: E8, E9, the tick, the screen; slow code often hides some.** Each piece of structure added by hand is a free choice, and free choices are what a theory of this kind must avoid. When a target seems to need something new, the first place we look is the mathematics already present. Slow code is a useful signal: a loop that recomputes what a symmetry already knows usually marks structure not yet used.

When a target needs more than the package has, we look for the structure already in the mathematics (E8, E9's bracket and levels, the tick's clocks, the screen) and use it. A reading or a label (light riding on the W, E = h nu, a particle's name) is not a put-in but code in the package, tested against the textbook laws it must meet.

We call the second half shaking the code. The tests are ranked by time, and for each slow one we ask whether a loop recomputes what the structure already knows (identical roots, a symmetry, a count, a closed form the test itself asserts). The loop is replaced by the structure and kept as a check on small cases: each such dissolution is physics and speed at once (a sum over pairs of nucleons became a count of pairs; a deliberate choice recorded in a docstring, tried once without it, fell away). Pure numerics (a grid, a sampling walker) is not a dissolution, and is said to be so. The code has three sides: the observer names what it sees; the machine runs on the algebra alone and names nothing; the modem translates between them. Names live in one place, `physics/labels.py`, which maps the observer's names onto roots and their relations and is tested against measurement; `physics/sides.py` says which side each module stands on and what it may read. A run is framed in the model's own terms: counts, possibilities, the modem; fields are the far view of counts, and a body is never in two places.

*Held by [`test_sides.py`: `test_every_core_package_has_its_side`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py), [`test_sides.py`: `test_no_side_reads_the_wrong_way_beyond_its_listed_debts`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py). Not yet held by code: where to look, and how a run is framed, are decided when it is planned; the tests then hold what was found.*

<a id="rule-4"></a>

## 4. Put-ins and their price

**Put-ins live in config with their price; measured values come only from physics.data; numbers from tested laws.** A number typed into the code can quietly do the work a theory should do. Keeping each free choice in one place, with its kind and its price, makes the count of what is put in visible and keeps it honest; reading each measured value from its source means a comparison with experiment cannot be tuned by hand.

A put-in is a free number or a hidden choice (a sign table, an order). It is a setting in `physics/config.py`, with its kind and its price, until the mathematics provides it. Measured values come only from `physics.data`, one module a source, and are never typed; a number appears only as the output of a tested law.

Each number the code uses is counted on the structure (roots, orders, the shares of a root's two sides), or put in and priced (whole, rational, real), or measured and read from its source: CODATA 2022, the PDG, NIST, the IAEA, Planck 2018, GWTC-1 and Gravity Probe B, each a data module of `physics.data`. A module reads a setting by name. A number appears at the storey that first builds it or where it meets a measurement: formulas, not lists of values. A put-in is never a Lean axiom: it is a hypothesis of each theorem that uses it, counted once in the ledger.

*Held by [`test_config.py`: `test_put_ins_and_constants_live_in_config`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_config.py`: `test_every_put_in_has_its_price`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_scoreboard.py`: `test_each_measured_value_is_the_data_modules`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/observer/test_scoreboard.py), [`test_numbers.py`: `test_no_new_bare_numbers`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_numbers.py), [`test_numbers.py`: `test_module_code_types_no_named_count`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_numbers.py).*

<a id="rule-5"></a>

## 5. Guards

**Guards stand beside the targets: quick tests pin today's code, and each rule of motion has a CPT test.** Targets say where the work must arrive; guards make sure it loses no ground on the way. A change made for one result can break another without anyone noticing, and a quick test catches that at once. CPT symmetry serves as the debugger: where it breaks, a rule of motion is wrong or was put in.

Quick tests that pin today's code (conservation, round trips, labels against measurement) stand beside the targets, so that a later change that breaks them is caught. Each rule of motion has a CPT test, and a measured cell counts as done only when a test compares with it.

Guards are written with a topic's targets, at the same time. A cell of a cheat sheet and a compared row of the scoreboard each name the test that checks them, and that test reproduces them.

*Held by [`test_cheatsheet.py`: `test_every_cell_points_at_a_test_or_a_function`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/observer/sheets/test_cheatsheet.py), [`test_scoreboard.py`: `test_each_compared_row_names_a_test_that_exists_and_its_call_reproduces_it`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/observer/test_scoreboard.py). Not yet held by code: which guards a topic needs is decided with its targets; no check yet lists the rules of motion against their CPT tests.*

<a id="rule-6"></a>

## 6. Package and run folders

**Physics lives in the package; a run folder holds its lab notes; a change runs the tests it touches.** Results left in scripts beside a run are hard to find, hard to rerun and easy to contradict later. Putting each finding into the package, with its tests, makes it part of everything that follows; the lab notes keep the history of how it was found, including what was predicted before the result came in. Running only the touched tests keeps the loop fast enough to use after each change.

The physics goes into the package with its tests. A run folder holds its lab notes (searched first, predictions before results, results, slips) and small outputs only. A change runs only the tests it touches (the sides test when imports move), and the watch on the targets runs after every change to the package.

A run is a module: what it finds becomes small functions of `src/python/physics/`, with tests registered in `physics/tests/run_all.py`. `tools/touched_tests.py` lists the tests a change touches; the whole suite runs only when asked. `tools/commit.py` refuses a run whose lab notes lack a section, and after a commit that changes the package it runs `tools/targets_watch.py`, so that a target the change reached is seen at once.

*Held by [`test_procedure.py`: `test_every_run_has_its_lab_notes`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_a_run_folder_holds_no_script_without_its_reason`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_commit_tool_watches_the_targets_after_a_package_commit`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_every_test_module_is_run_by_run_all`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_touched.py`: `test_leaf_change_selects_direct_and_transitive_tests`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_touched.py), [`test_touched.py`: `test_import_line_change_adds_test_sides`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_touched.py). Tool: [`tools/commit.py`](https://github.com/modemuser/physics/blob/main/tools/commit.py).*

<a id="rule-7"></a>

## 7. Review before main

**Changes reach main only through a reviewed pull request, and a commit carries no signature.** Review is the one step where a second reader sees a change before it becomes part of the record. The author of each commit is the author named in the citation, so that the history says plainly who is responsible, with no tool's name added to it.

A change reaches main only by a reviewed pull request. A commit carries no signature and no attribution trailer, whatever a tool suggests, and its author is the author of `CITATION.cff`, with the public address.

A run is committed as soon as its touched tests pass; it does not wait for the papers. Commits are made with `tools/commit.py`, which refuses a signature line and takes the author from `CITATION.cff`.

*Held by [`test_procedure.py`: `test_the_commit_tool_refuses_a_signature`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_commit_tool_takes_the_authors_name_from_the_citation`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_no_commit_on_this_branch_carries_a_signature`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py). Tool: [`tools/commit.py`](https://github.com/modemuser/physics/blob/main/tools/commit.py). Not yet held by code: a review is a person's word, which no code hears; the pre-push hook (`tools/hooks/pre-push`) refuses every branch but main and release tags.*

<a id="rule-8"></a>

## 8. One source per text

**Each text has one source: claims in `paper/*.tex`, the method in `procedure/rules.toml`; other files link to them.** Two copies of a sentence drift apart, and then a reader cannot tell which one is meant. With one source for the claims and one for the method, each page that shows them is generated from it or links to it, and a correction made once is made everywhere.

Claims live only in `paper/*.tex` (title, abstract, papers), and the site's own short words only in `paper/site-words.tex`. The method lives only in `procedure/rules.toml`, from which `METHOD.md` and this page are generated. Nothing else holds a copy; other documents link to them.

The site's own words (menu labels, captions, a page's one-line purpose) live in one file, `paper/site-words.tex`: each entry is short (about 25 words), has no typed number, and never retells the papers (a test fails on overlap with a paper sentence). The project's working words show in public only as their public words. `tools/check_forbidden.py` guards privacy, attribution and the move to the present framing; a list is revised when a word blocks ordinary language, never written around. The public rules carry the method only, in the order of the working list they are taken from.

*Held by [`test_one_text.py`: `test_no_copy_of_the_abstract_outside_latex`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_one_text.py`: `test_no_copy_of_the_title_outside_latex`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_one_text.py`: `test_side_words_do_not_retell_papers`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_one_text.py`: `test_no_free_prose_in_site_templates_and_builders`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_procedure.py`: `test_method_md_is_generated_from_the_rules`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_front_door_restates_no_rule`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_rules_follow_the_private_list`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_rules_carry_the_method_only`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`check_forbidden.py`: `main`](https://github.com/modemuser/physics/blob/main/tools/check_forbidden.py).*

<a id="rule-9"></a>

## 9. The papers

**The papers share one abstract and one outline, the book first; symbols are introduced at first use; marks say status.** Four papers of different length can be trusted only if they say the same thing; one abstract and one outline, with the book written first, keep the shorter ones from drifting. A reader meeting a letter should learn at once what it stands for, and should be able to follow any claim to the proof or test behind it rather than take its standing on our word.

The note, the letter, the article and the book open with one abstract and share one outline, and a new result enters the book first. Each symbol and term is introduced at its first use with its name, its value and what it is. A claim's status is said only by its mark, which links to its record, its runs and its tests.

The abstract is `paper/abstract.tex`, read by all four papers, with no markers in it. A letter that means two things in one paper is a clash and is fixed; a new letter is welcome when it helps. Each statement in the papers points to its Lean theorem or its test. Exact statements go to Lean 4: a named law counts as reached when the law, as a textbook states it, is a Lean theorem about the structure's own objects (`lake build`; the axioms only `propext`, `Classical.choice` and `Quot.sound`). Numerical statements stay in Python, with their tolerance written in the test. Each result is one record with a permanent address, `/claims/<ID>.html`. The papers are written as an outsider among friends, never judging physicists as a group.

*Held by [`test_abstract.py`: `test_all_four_levels_open_with_it`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_abstract.py`: `test_no_marker_in_the_abstract`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_introductions.py`: `test_every_symbol_is_introduced_where_it_is_first_used`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_introductions.py), [`test_introductions.py`: `test_the_four_letters_stand_together_where_the_counting_begins`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_introductions.py), [`test_marks.py`: `test_no_standing_typed_in_parentheses`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py), [`test_marks.py`: `test_every_mark_has_a_letter_and_a_record`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py), [`test_marks.py`: `test_mark_links_open_their_records`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py). Not yet held by code: the order of writing, the book first, is not in the tree; a test that every claim of a shorter paper stands in the book could hold it.*

<a id="rule-10"></a>

## 10. Site navigation

**Site navigation changes only through the one table in `docs/SITE-NAV.md`; each page reads in light and dark.** A site that grows page by page soon has menus that disagree. One table, checked against each built page, keeps the navigation the same wherever a reader comes in; two themes keep each page readable whatever the reader's setting.

Menus, section lines and a page's place change only through the one table in `docs/SITE-NAV.md` and its check; every page has a light and a dark theme.

The check compares every built page's menu and section line with the table. Method is how the framework is built and checked, Tools how to use it, and About who made it and why.

*Held by [`check_site_nav.py`: `check_site_nav`](https://github.com/modemuser/physics/blob/main/tools/check_site_nav.py). Not yet held by code: the light and dark themes are kept by the one style sheet; no check reads both yet.*

## The code

**The code: a generator tested against measurement.** The method and the code grew together, and the code is now where the physics lives. The package `physics`
(`src/python/physics`) generates everything: the numbers in the papers, the cheat sheets, the tables on this site.
Measurements enter as tests: CODATA, the PDG, NIST and the IAEA tables are read by data modules, and a law holds where
its test against them passes. Changing a setting in config and rerunning the tests shows at once which laws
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

**Measurements as data.** `physics/data/`: `codata.py`, `codata_transitions.py`, `pdg.py`, `nist.py`, `iaea.py`,
`planck.py`, `gwtc.py`, `gpb.py`, one module a source; the tables themselves and the scripts that fetched them are in
`registry/data/`.

**Laws as tests.** `physics/tests/` mirrors the package. `tests/laws/` holds the named laws and the observations
as tests, one per result, each docstring carrying the result's source and statement; what is not yet tested is listed
with its reason in `tests/NOT_TESTED.md`. The comparison lists (`particles/pdg_views.py` and its siblings) are read by
both the tests and this site, so a number on a page is the number a test checked.

**Proofs.** Lean 4 in `src/lean/`: `Physics` (the structure's own objects), `Reached` (named laws, each stated where
the objects of `Physics` meet it), `Laws` (textbook statements as targets), `Mixed`, and `Contrib` (outside
contributions awaiting review).

**The record.** `registry/` holds one record per result (`results/*.jsonl`), the observations
(`established.json`) and the book's sections (`headlines.json`); `sims/runNNNN/lab_notes.md` says for each run what was
searched, predicted and found. `sheets/` holds the generated cheat sheets, `tools/` the site and the checks.

**Where to start reading.** `physics/observer/sheets/machine_sheet.py` builds the storeys E0 to E16 concept by concept, each from the
functions that compute it; `physics/observer/universe.py` runs a universe end to end; `physics/tests/laws/test_established.py`
is the list of what is claimed against the literature.

One module's tests run with:

```
cd src/python && python -m physics.tests.observer.particles.test_pdg_views
```
