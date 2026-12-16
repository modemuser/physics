# Run 2758: main green again (test_cache, test_cheatsheet, test_paper), then run 2753 landed

No physics record: this run repairs guards and writes the papers' ledger and list of targets not reached up to the
package as runs 2741 to 2752 and the targets of 16 Dec left it.

## Searched first

The coordinator's search (brief: `test_paper appendix ledger`, `test_cache mutable`, both registries): the run 2728
lab notes, where test_cache caught a cached function annotated `dict` (now `Mapping`); the line in the diary that
test_paper failed once before on the letter's count and appendix B. Mine (`scripts/registry.py find letter ledger
switches`: nothing; `scripts/seen.py cached mutable freeze`: the same run 2728 line; `seen.py labels dictionary
cheatsheet`: the dictionary's records, CRY-NEW-532, the rename of labels to dictionary). New here: none of it is
physics; the papers' entries are new for runs 2741 (CRY-NEW-537), 2742 (538), 2744 (539), 2745 (540), 2747 (542),
2748 (543), 2749 (544), 2750 (545), 2751 (546), 2752 (547), and the targets of 16 Dec (dark energy, the first cascade,
freeze-out, ions and phonons, the white dwarf's core and cooling, the screen in E8's algebra, the three sides).

## Predictions (before the fixes)

1. Each of the three fails on HEAD dafb7018: test_cache on run 2745's annotations, test_cheatsheet on the import of
   physics.labels, test_paper on the letter's count, the ledger sentence and appendix A. Held: all three red; and
   test_cache also failed at run time on nuclei.white_dwarf (run 2748), whose `_legendre` and `_splines` return
   writeable arrays, which the brief did not name.
2. Freezing changes no result: breit's three cached functions already pass through `disk_cache`, which freezes;
   only their annotations said `dict`. Held: test_breit and test_spin_orbit give the same numbers as before.
3. test_paper wants appendix B to gain about ninety rows. Held: 92 new expected failures across 18 modules, and three
   rows that left B because their targets were reached since (the order of adding, run 2750; Hund's third rule, run
   2741; one module is the dictionary).

## Results

- test_cache: `atoms/breit.py` annotations `dict` to `Mapping` (`_solve_p_cached`, `_helium_scalars`, `_carbon_parts`);
  `nuclei/white_dwarf.py` `_legendre` and `_splines`' grid frozen with `physics.cache.freeze`. 6 passed.
- test_cheatsheet: `cheatsheet.NAMED` reads `dictionary.STOREYS` (was `labels.STOREYS`); appendix A's `labels` in
  ring_place_set_aside's users is `dictionary` too. All ok.
- test_paper: LETTER_GROUPS gains the 18 modules (three new groups: the three sides, the early universe, solids and
  superconductivity); the letter's ledger 127 = 58 + 21 + 31 + 6 + 7 + 4, prices 21 whole, 10 rational, 8 modem, 22
  switches, 6 measured; 377 not reached, 372 single; appendix A gains place_merge, the white dwarf's two layers and
  the seven borrowed laws of runs 2748 and 2749; appendix B the 92 rows; the article's section 6 and the book's
  ledger (put-ins.tex) in step. 46 passed. Eight references added to refs.bib, each checked at Crossref.
- test_marks' UNREACHED keys must follow the ledger sentence ("22 switches"); that one-line change is not in this
  commit, since test_marks is red on HEAD for other reasons and tools/commit.py refuses a commit that touches it
  (patch kept beside the run's scratch files).

## Slips

- Importing the B script a second time to reuse its rows ran it again; it stopped before writing, nothing changed.
- test_marks fails on HEAD with or without this run (39 marks of paper/answers.tex with no record, nine standings
  typed in parentheses in paper/site-words.tex): not this run's; it blocks any commit that touches test_marks.py.
- The book's negative-results chapter still counts 212 targets not reached and its groups are older than the
  letter's; no test guards it, and it was already behind before this run.

## Second pass (main moved while the first commit was tested)

The first commit (5b4fb78f, on dafb7018) passed its 16 touched tests and the targets watch, but main had moved to
cbd0be9d: runs 2755 and 2756 and the layout targets added seven modules of expected failures (relativity, cosmology,
particle and foundation bounds, BBN, screening, the established list) and one to layout_names, and run 2756 reached
three of screen_algebra's and added one. test_paper went red again (44 passed, 2 failed). Picked onto cbd0be9d and
brought in step:
- LETTER_GROUPS: screening_targets in the couplings, particle_bounds in the strong force, foundation_bounds in
  quantum mechanics, relativity_bounds in Lorentz invariance, cosmology_bounds in the expanding universe,
  bbn_targets in the early universe, established_reached in the data sets (a whole list, like the scoreboard's).
- The letter and the article's section 6: 391 not reached, 385 single, six that ask a whole list; each group's new
  targets in a sentence; the screen's algebra sentence now says what run 2756 reached (CRY-NEW-551) and what is left.
- Appendix B: 17 rows added, the three reached rows of screen_algebra removed, counts and regenerate lines updated.
- Four references added (aver2021, secrest2021, nagel2015, tang2018), each checked at Crossref.
test_paper 46 passed; the letter and the article compile.

HEAD's registry/results/crystal.jsonl has two records on one line (CRY-NEW-546 and CRY-NEW-551, run 2756), so
test_marks stops at a JSON error; with the line split in a scratch copy, test_marks fails only on the nine typed
standings (not this run's) and on paper/answers.tex's marks of CRY-NEW-549, the record run 2753 brings. The split is
not in this commit: the shared checkout holds uncommitted work on crystal.jsonl.

The commit was refused once on test_turn: run 2755's test_relativity_bounds computes the laser's wave number
2 pi/lambda with math.pi, unmarked and not in test_turn's PAPERS_PI. Marked "# the paper's pi" and listed with its
reason (Nagel et al., the measured world's pi). test_turn exit 0.
