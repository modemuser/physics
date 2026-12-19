# Method: physics in Git

<!-- generated from procedure/rules.toml by tools/procedure.py --method; do not edit -->

We keep a theory of physics the way software is kept: in one repository, under version control, with a program that checks it. That is the method, and its name is physics in Git. The theory is a Python package. What it must reach is written beside it as tests. What it assumes stands in one ledger. The papers are built from the same sources, and every change to any of them is one entry in one history, the wrong turns included.

The work has two halves. The first is mapping: established physics is written down as targets, each published law and each measured table with its source, before anything of our own is tried against it. This half is useful to anyone, whatever theory they hold. The second is building: physics is generated from the counts and the reflections until a target is reached. A target not yet reached stays in the list as a check that fails and says what it wants. The list of those is the roadmap.

Nothing here needs a particular kind of worker. A group of physicists could keep a theory this way, and so can one person with AI agents, which is how this one was made. What the method needs is that keeping a record costs almost nothing, so that everything can have one: each result, each assumption, each number with where it was measured, each citation with how far it was read.

<a id="rule-1"></a>

## 1. Mapping: established physics as tests

**Established physics is an executable test suite, and a target not yet reached is kept as a visible expected failure.** Before any physics of our own is written for a topic, the known physics it must meet is written down as tests. Each published law and each measured table becomes a test that names where it comes from and states the target in its own terms: the particle data of the PDG, the constants of CODATA, the atomic levels of NIST, the nuclear masses of the IAEA. We call this test-driven physics, after test-driven development in software. In software the test list is the specification; here it is the external standard, fixed before the theory is tried, against which the theory is measured.

1. The targets come first: each published law and measured table a topic must meet is written as a test that states the target, before any physics is written for it.
2. Each test is run and seen to fail (red) before the physics is written in the package; the physics is then written until the test turns green.
3. A target not reached stays an expected failure (`tests/targets.py`) that states the target, never a passing test that asserts the miss. When the target is reached, the test turns green and its mark goes.

The third step is where the method departs most from common practice. A theory usually reports what it reaches, and its misses live in the discussion if they live anywhere. Here a miss is a test like any other: counted, listed and run with the rest. The set of expected failures is a measured map of what the theory does not yet do, kept in the same form as what it does. A miss cannot become a pass by rewording, because a check refuses a test whose assertion is the shortfall itself. And a target that is reached cannot go unnoticed, because a marked test that starts to pass raises an error until its mark is removed.

<a id="rule-2"></a>

## 2. Building: structure first, and what is added is counted

**Structure is looked for in the mathematics first; what is added by hand is an entry in the ledger.** The work starts from one mathematical structure and asks how much of physics that structure already holds. When a target needs more than the package has, the first place to look is the structure already present. What cannot be found there is added openly: each piece added by hand is a free choice, and the ledger carries it.

The code is arranged so that this can be checked. It is in three layers. The first computes on the mathematics alone and contains no name of physics. The second translates between what is counted and what is measured. The third names what it sees: the electron, the W boson. Those names live in one dictionary in the third layer, and the first two never read it. A test fails when a layer reads the wrong way. So a name cannot do work in the mathematics without the tests saying so, and the line between what is derived and what is interpreted can be read off the import graph.

A second signal comes from the cost of computing. When a test is slow, we ask whether a loop recomputes what the structure already knows: a symmetry, a count, a closed form. Replacing such a loop by the structure is a finding and a speed-up at once. Slow code is read as physics not yet seen.

<a id="rule-3"></a>

## 3. What is put in: one ledger

**Each assumption is a named setting in one ledger, with its kind, its price and its users, so it can be taken out again.** A theory of this kind puts some things in by hand: a number not yet derived, a choice of sign or of order. The danger is less that such entries exist than that they hide, typed as a constant in one module and forgotten. We keep every one of them in a single module, the ledger, as a named setting with its value, its meaning, its kind and the list of functions that use it. The kinds separate what is given, what is put in, an interpretation, a numerical parameter, a borrowed law, a law since found, and an ansatz. Each put-in also carries a price, the class of number it is: a whole number, a fraction, an algebraic number, or a measured real. The ledger adds up the bill.

Because modules read settings by name, a setting can be changed and the tests rerun. The laws that still hold and those that break are its cascade, and a setting that moves no output is only a label.

Measured values are fenced in from the other side. They enter only through data modules, one for each published source, read from the tables as published and never typed. No new bare number may enter the code. A comparison with experiment then cannot be tuned by hand, because there is nowhere to type the tuning.

<a id="rule-4"></a>

## 4. Code first, then formula, then prose

**The code is the record, a formula transcribes it, and prose is trusted least and asked for least.** The physics is written three times: as code, as formulas and as prose. The three are not equally reliable, and the method ranks them.

The code is the statement of record. It runs, and the tests decide whether it reaches its target.

A formula in a paper is a transcription of the code into mathematical notation. Part of the transcription is automatic: the sheets at the end of each paper are generated from the package, and nothing on them is typed. The formulas in the running text are typed by hand. What a program holds of those is their numbers: every figure a text prints is recomputed from the package by a test and compared. That a typed formula has the same form as its function is still checked by reading, not by a program.

Prose is the least reliable of the three, for the reason comments are the least reliable part of a program: nothing runs it, so it can drift from what it describes. The method therefore asks as little of prose as it can. Whatever in a sentence can be checked is taken out of the writer's hands. A number is read from the package. Whether a claim is proven, computed or open is not said in words but shown by a mark that links to its record and its tests. A target the text calls unreached is checked to be still failing. What remains in prose alone is narration and interpretation, the naming of a mathematical object as a physical one, and each such naming is an entry in the ledger.

The work is reported at four lengths: a note of a few pages, a letter, a journal-length article and a book. Each longer text says what the shorter one says, with more detail, and all four open with one abstract read from one file.

Exact statements can be proven, and part of this work is: the counting on the mathematical structure stands as theorems in Lean 4, checked by Lean's kernel on its three standard axioms. A named law counts as proven only when the law, as a textbook states it, is a theorem about the structure's own objects and not about a neighbour of it. Since the theory became a package, new results have been computed and tested, not proven, and the Lean libraries have not grown with them. The marks keep the two apart: beside each claim stands whether it is a theorem, a computation or a test. Bringing the proofs level with the package is open work.

<a id="rule-5"></a>

## 5. One history

**A repository keeps every step, so the order in which things were known can be read, not claimed.** A paper is a snapshot. A repository is the snapshot and everything before it. Every sentence, every formula, every assumption and every test has its history: when it entered, what it replaced, and the reason given at the time. The wrong turns are in it, and so are the claims that were withdrawn.

This is what lets a reader ask what was known when. The targets were written down before the physics was tried against them, and the history shows the order. A fit cannot survive that question; a derivation can.

<a id="rule-6"></a>

## 6. Held by checks, not by memory

**Each principle is held by a check that runs, not by memory, so that many hands can work on one body without drift.** The rules of the method are kept the same way as the physics. The method began as a list of working rules, and each rule that was remembered and then forgotten was turned into a check. A rule that lives in a reader's memory is applied by some contributors and not by others; a rule that lives in a test is applied to each change, whoever makes it. The table at the end of this page names, for each principle, the tests that hold it, and says where no code holds a part yet.

<a id="rule-7"></a>

## 7. Why it works

**Each safeguard is a property of text that a program checks and a history keeps.** None of this is particular to physics. A claim that a program checks cannot quietly drift from what supports it. An assumption that stands in one place can be swapped, and the checks say what breaks. A miss that is kept as a failing check cannot be reworded into a success. And a reader need not take any of it on trust: the standards on this page can be verified by running them.

<a id="rule-8"></a>

## 8. Tools found on the way

**Kept as code, the theory is measured as a large code base is: each claim's dependence on each assumption is seen.** Once a theory is a package with a ledger and tests, a question can be answered by measurement that a paper leaves to judgment: which result depends on which assumption? Software engineering has methods for this, developed to understand large programs. We tried seven, each with a tool that has tests of its own. They are given in the order of what they taught us; the tables are on the Dependence page.

**Mutation testing** \[[1](#ref-demillo1978)\] changes one thing and counts what notices. Each setting of the ledger is replaced in turn by one of its named alternatives and the tests are rerun. A setting whose change fails some test carries weight; one that fails none is a label, or is not yet looked at by any test. Of the 87 settings that can be changed, 70 carry weight, and 137 of their 176 alternatives were caught. No alternative reached a missing target without breaking a reached one.

**Pairwise covering arrays** \[[2](#ref-cohen1997)\]\[[3](#ref-kuhn2004)\] change two things at once. A covering array is a short list of runs in which every pair of values still occurs: 130 runs cover the 724 pairs of settings that some test reads together. In 60 pairs a second change repaired what the first had broken. Such a test depends on the two settings only through a combination of them, which is a lead toward one setting fewer. Each pair was then followed up on a grid, and two gave exact equations between settings, each now held by a test. This was the most fruitful of the seven.

**A traced read graph** \[[4](#ref-agrawal1990)\] records, while each test runs, which settings it reads. That is the measured dependence of each result: 1127 links from a setting to a test module, two thirds fewer than the imports suggested.

**Test impact analysis** \[[5](#ref-rothermel1997)\] uses that graph to rerun, after a change, only the tests the change can reach. The whole ledger was then mutated afresh in 78 minutes instead of about six hours.

**Coupling metrics** \[[6](#ref-martin2003)\] count, for each part, how many parts depend on it and how many it depends on. What everything rests on should depend on nothing, and the layers keep that order with no crossing.

**The design structure matrix** \[[7](#ref-steward1981)\]\[[8](#ref-eppinger2012)\] sorts the 290 modules so that each uses only those before it. What cannot be sorted is a cycle of modules that use each other. Eight remain, each listed with its reason.

**Temporal coupling** \[[9](#ref-gall1998)\] reads the history for files that change together though neither uses the other. It found 41 such pairs, but the number moves with where large changes are cut off, so they are leads only.

## What holds each principle

The checks run with the package's test suite or with the repository's other checks; where no code holds a part yet, the row says so and what could hold it next.

| Principle | Held by |
|---|---|
| [1. Mapping: established physics as tests](#rule-1) | [`test_procedure.py`: `test_the_three_steps_carry_the_private_lists_first_three`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_targets.py`: `test_no_target_miss_is_written_as_a_pass`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_targets.py`: `test_the_guard_sees_a_miss_said_in_words`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_targets.py`: `test_no_miss_is_pinned_in_the_package`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_targets.py`: `test_one_mark_for_every_target`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_targets.py`: `test_every_target_is_watched`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_targets.py), [`test_scoreboard.py`: `test_each_compared_row_names_a_test_that_exists_and_its_call_reproduces_it`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/observer/test_scoreboard.py), [`test_procedure.py`: `test_the_record_search_ranks_all_words_and_newest_first`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_every_run_has_its_lab_notes`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py); *Not yet held by code: which law or table comes next is chosen when the work is planned; no check yet lists the rules of motion against their CPT tests.* |
| [2. Building: structure first, and what is added is counted](#rule-2) | [`test_sides.py`: `test_every_core_package_has_its_side`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py), [`test_sides.py`: `test_no_side_reads_the_wrong_way_beyond_its_listed_debts`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py), [`test_sides.py`: `test_the_machine_only_ticks`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py), [`test_sides.py`: `test_fractions_are_born_on_the_machine_side`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_sides.py); *Not yet held by code: where to look for structure is judged when a target is first missed; the tests then hold what was found.* |
| [3. What is put in: one ledger](#rule-3) | [`test_config.py`: `test_put_ins_and_constants_live_in_config`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_config.py`: `test_every_put_in_has_its_price`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_config.py`: `test_every_module_using_borrowed_law_lists_it`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_config.py`: `test_every_setting_is_read`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_config.py), [`test_ansatze.py`: `test_every_ansatz_says_its_step_its_target_and_its_pull`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_ansatze.py), [`test_scoreboard.py`: `test_each_measured_value_is_the_data_modules`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/observer/test_scoreboard.py), [`test_numbers.py`: `test_no_new_bare_numbers`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_numbers.py), [`test_numbers.py`: `test_module_code_types_no_named_count`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_numbers.py) |
| [4. Code first, then formula, then prose](#rule-4) | [`test_abstract.py`: `test_all_four_levels_open_with_it`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_abstract.py`: `test_each_number_is_the_packages_output`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_abstract.py`: `test_every_number_in_the_text_has_its_line`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_abstract.py`: `test_what_is_not_yet_reached_is_still_not_reached`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_abstract.py), [`test_one_text.py`: `test_no_copy_of_the_abstract_outside_latex`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_one_text.py`: `test_side_words_do_not_retell_papers`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_one_text.py), [`test_marks.py`: `test_every_mark_has_a_letter_and_a_record`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py), [`test_marks.py`: `test_mark_links_open_their_records`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py), [`test_marks.py`: `test_no_standing_typed_in_parentheses`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_marks.py), [`test_introductions.py`: `test_every_symbol_is_introduced_where_it_is_first_used`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_introductions.py), [`check_axioms.py`: `static_scan`](https://github.com/modemuser/physics/blob/main/tools/check_axioms.py); *Not yet held by code: that a new result enters the book first is an order of writing, not yet in the tree; a test that each claim of a shorter text stands in the book could hold it; that a formula typed by hand has the same form as its function is checked by reading, not yet by a program.* |
| [5. One history](#rule-5) | *Not yet held by code: the history is kept by the version control itself; no check of ours reads it yet.* |
| [6. Held by checks, not by memory](#rule-6) | [`test_procedure.py`: `test_every_check_named_exists`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_every_check_runs_in_run_all_or_check_sh`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_every_test_module_is_run_by_run_all`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_method_md_is_generated_from_the_rules`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_the_front_door_restates_no_principle`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`test_procedure.py`: `test_nothing_on_the_page_is_said_twice`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_procedure.py), [`check_forbidden.py`: `main`](https://github.com/modemuser/physics/blob/main/tools/check_forbidden.py) |
| [7. Why it works](#rule-7) | *Not yet held by code: an argument, not a rule: each of its claims is held in the section it comes from.* |
| [8. Tools found on the way](#rule-8) | [`test_ledger_fuzz.py`: `test_fuzz_table_covers_every_fuzzable_setting`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_ledger_fuzz.py), [`test_se_mutation.py`: `test_surviving_mutant_classification`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_mutation.py), [`test_se_read_graph.py`: `test_every_run2785_red_test_lies_in_read_set_or_explained`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_read_graph.py), [`test_se_impact.py`: `test_incremental_reuse_and_read_graph_pruning`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_impact.py), [`test_se_coupling.py`: `test_side_instability_does_not_cross_its_neighbour`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_coupling.py), [`test_se_dsm.py`: `test_no_unlisted_import_cycles_and_no_stale_cycle_entries`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_dsm.py), [`test_se_covering_array.py`: `test_covering_array_covers_all_connected_pairs_and_skips_disconnected`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_covering_array.py), [`test_se_covering_array.py`: `test_module_abort_does_not_fabricate_rescues`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_covering_array.py), [`test_se_rescue_relations.py`: `test_gravity_halvings_weak_per_day_bare_alpha_g_invariant`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_rescue_relations.py), [`test_se_temporal.py`: `test_temporal_coupling_data_pinned`](https://github.com/modemuser/physics/blob/main/src/python/physics/tests/test_se_temporal.py); *Not yet held by code: the mutation run and the covering array take hours and are repeated as the ledger grows, the read graph and the impact analysis before each repeat; coupling and the matrix are checked at each run of the suite; temporal coupling is run by hand.* |

## References

<a id="ref-demillo1978"></a>[1] R. A. DeMillo, R. J. Lipton and F. G. Sayward, “Hints on test data selection: Help for the practicing programmer,” *Computer* **11** 34–41, (1978), <https://doi.org/10.1109/c-m.1978.218136>.

<a id="ref-cohen1997"></a>[2] D. M. Cohen, S. R. Dalal, M. L. Fredman and G. C. Patton, “The AETG system: An approach to testing based on combinatorial design,” *IEEE Trans. Softw. Eng.* **23** 437–444, (1997), <https://doi.org/10.1109/32.605761>.

<a id="ref-kuhn2004"></a>[3] D. R. Kuhn, D. R. Wallace and A. M. Gallo, “Software fault interactions and implications for software testing,” *IEEE Trans. Softw. Eng.* **30** 418–421, (2004), <https://doi.org/10.1109/tse.2004.24>.

<a id="ref-agrawal1990"></a>[4] H. Agrawal and J. R. Horgan, “Dynamic program slicing,” *Proceedings of the ACM SIGPLAN 1990 conference on programming language design and implementation (PLDI ’90)* 246–256, (1990), <https://doi.org/10.1145/93542.93576>.

<a id="ref-rothermel1997"></a>[5] G. Rothermel and M. J. Harrold, “A safe, efficient regression test selection technique,” *ACM Trans. Softw. Eng. Methodol.* **6** 173–210, (1997), <https://doi.org/10.1145/248233.248262>.

<a id="ref-martin2003"></a>[6] R. C. Martin, “Agile software development: Principles, patterns, and practices,” Prentice Hall, (2003).

<a id="ref-steward1981"></a>[7] D. V. Steward, “The design structure system: A method for managing the design of complex systems,” *IEEE Trans. Eng. Manag.* **EM-28** 71–74, (1981), <https://doi.org/10.1109/tem.1981.6448589>.

<a id="ref-eppinger2012"></a>[8] S. D. Eppinger and T. R. Browning, “Design structure matrix methods and applications,” The MIT Press, (2012), <https://doi.org/10.7551/mitpress/8896.001.0001>.

<a id="ref-gall1998"></a>[9] H. Gall, K. Hajek and M. Jazayeri, “Detection of logical coupling based on product release history,” *Proceedings. International conference on software maintenance (Cat. No. 98CB36272)* 190–198, (1998), <https://doi.org/10.1109/icsm.1998.738508>.
