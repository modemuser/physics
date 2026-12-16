# Run 2759: the package's names catch up with the words (the four-way move, retired words gone)

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Branch train/move from move/base (e4697299). Tools: run 2751's draft_table.py and move_four_ways.py (copied here),
four_ways.table (drafted fresh at e4697299, then fixed by hand), retire_words.py (the words), probe.py (targets bare).

## Searched first
Run 2751's draft table (sims/run2751), test_layout_names and test_sides (the targets of 14 to 16 Dec), the dictionary;
no other record of the four-way move.

## Predictions
The layout targets red before the move and green after; one retired use left, the cosmology chapter's title and
address (it needs its folder renamed). Held: both.

## Targets, red first (tests/test_layout_names.py)
- test_no_retired_name_in_code_or_text: 'world' added to the retired list (plate, holon net, world); scans code,
  json/toml/md under the package, paper/*.tex, the book, HOW-IT-WAS-MADE.md, docs/SITE-NAV.md (docs/MAP*,
  SPINE-INDEX, ESTABLISHED, PREMISES are generated from the registry: history). Humanity's words kept: world line,
  world average, world-volume; template, plateau. RED: 114 files, 1474 uses.
- test_no_retired_name_in_a_file_name (new): RED on 8 paths.
- test_one_name_for_the_screen: world, world_meetings added to the forbidden names. RED.
- test_sides::test_the_package_root_is_split_four_ways: RED (29 root entries).

## The table's retired names (old -> new)
machine.world -> machine.chronon (class -> Chronons); machine.holons -> modem.screen.lattice (class -> Holons);
machine.plate -> modem.screen.raster (class -> Raster); modem.meeting_plate -> modem.screen.raster_meetings
(BothWaysRaster); modem.world_meetings -> modem.screen.chronon_meetings; modem.holon_meetings ->
modem.screen.lattice_meetings; modem.screen_algebra -> modem.screen.screen_algebra; tests: machine/test_world ->
machine/test_chronon, machine/test_plate -> modem/screen/test_raster, collision/test_plate_guards ->
collision/test_raster_guards. The rest of run 2751's table as drafted (406 files move, 22 folders, 545 rewritten).

## Words
Code: plate -> raster (the screen's raster), holon net -> screen, world -> chronons (config key chronons_meeting);
on the observer's side (sheets, nuclei, cosmos) a measured 'world' -> measured (MeasuredRow, measured_table).
Text: plate -> screen, holon net -> screen, world -> universe (plain English); HOW-IT-WAS-MADE's "running world" ->
"running system". test_dictionary's observer words drop 'world'; test_universe's forbidden word is '.chronons'.

## Results (green)
import check: every module of the package imports, 0 fail. test_layout_names ok 1 xfail 4 (was 0 ok);
test_one_name_for_the_screen reached, its mark removed; test_sides ok 6 (the four-way target green);
test_dictionary ok 76 (test_no_machine_module_bears_an_observers_name reached); smoke: test_chronon 10 ok,
test_raster 27 ok, test_raster_guards 12 ok, test_meeting, test_meetings, test_reflect, test_photon, test_universe,
test_screen_algebra: 0 FAIL. Full suite not run (the train runs it).

## Not moved, and why (expected failures, stated)
- The cosmology chapter's title and public address 'the world as a whole' (paper/book/cosmology-the-world-as-a-whole,
  registry/chapters.json, urls.json, redirects.json, headlines.json): a published URL; renaming needs a redirect.
  test_no_retired_name_in_code_or_text and test_no_retired_name_in_a_file_name stay expected failures naming it.
- The holon alone (machine.holon, start/step/DAY): the ticking Holons class went with the screen's lattice to the
  modem; splitting it out as machine/holon.py is code work (test_the_holon_is_a_thin_wrapper_of_the_algebra,
  test_the_machine_is_three_things stay expected failures).
- registry records, notes/, sims/ and the generated docs keep the old words (history).

## Scripts (16 Dec)
The one-shot scripts of this run (draft_table.py, move_four_ways.py, probe.py, retire_words.py) left the folder: a run
folder holds lab notes, the physics is in the package. They are in commit 12991e69 (git show 12991e69:sims/run2759/<name>).

## Slips (found by the merge train, 16 Dec, fixed by the coordinator)
observer.nuclei.nucleus_views named the chronons `Measured` (the word pass took World for the measured universe);
test_stateless's module alias was shadowed by a helper of the same name; a cheat-sheet cell pointed at a renamed test;
appendix A kept `universe_meeting`; the screen's net of holons was named `lattice` (now `quasicrystal`); the machine
had no `holon` module (now machine.holon).
