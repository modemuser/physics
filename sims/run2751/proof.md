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
| tools/targets_watch.py --fast | 307 targets: ok 307, REACHED 0, ERROR 0 | TW_AFTER |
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
