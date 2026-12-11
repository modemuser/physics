# Run 1245: the wall is the tape, rebuilt (holon runs 526, 527, 537 to 541)

A rebuild of our holon runs of 9 to 10 Nov from the notebook's words alone, as one local
script (`run.py`, numpy only, one round). It is a rebuild with a stand-in state, not the
original: the original code was never in the repo (see below). Every number is mine; the
notebook's are beside them for comparison, not targets.

## Searched first
 - Code of runs 526 to 546: NOT FOUND anywhere on this machine.
   - a private notebook (runs 526 to 546, lines 2966 to 3201): text and
     tables only, no code blocks. `holon/notes/runs-overview.md` entries 1904 to 1949: same.
   - `holon/ring/src/experiments.rs` (the later ring, 2026-11-19): it has a Bennett-style tape
     around line 4726 (comment quotes run 526) and a forwards/backwards replay of a
     hippocampus tape (lines 5014 to 5030), but it is the ring's own code on bytes and E8, not
     the sandbox runs. `holon/ring/results/chat-needles.json` is about chat needles in a text
     haystack, unrelated. `holon/ring/NOTEBOOK.md` (lines 564, 618): our remark and the ring's waves.
   - A private archive of older conversations: no code of these runs.
   - The record WAL-122 already says the same: "the code of runs 526 to 541 is not in the repo".
 - `.venv/bin/python scripts/registry.py find tape needle glasses`: one record, WAL-122 (adopted
   wall from both sides; found-in-holon-runs note, no Lean for the lens, eraser or read-back).
 - `.venv/bin/python scripts/seen.py tape needle glasses rewind`: MAP.md line 926, `registry/results/wall.jsonl`
   line 122 (WAL-122), notes/BOXES.md line 2730. Nothing else. So this rebuild is new work; no run
   of the model has done it. Free run number: sims/run1245 did not exist (highest was 1244).

## Tested
Whether the notebook's story holds in a stand-in with the same moving parts: every discard goes on
a tape, the run can be undone exactly with it and not without it; the two kinds of entry (readable
bits, alpha; heat, omega) together recover a needle that one kind alone does not; erasing the
needle with that picture works on a clean tape and breaks with noise.

From the notebook's words (runs 526, 527, 537 to 541):
 - a brain-body holon (a code of 32 bits, 216 other numbers), a world with diffusion, a driven
   point the sun resets, an exchange between body and world, writes on about 30% of ticks, 800
   ticks for run 526; needle = the write at tick 191;
 - every step that throws something away puts it on the tape: the world value the sun resets,
   the old word the latch overwrites, what the wall's sign-snap cleans off; the turns are exact
   (14-term series, inverse exact to rounding);
 - alpha eye = readable entries (the word read off the code); omega eye = heat entries (wall
   residues, world resets); lens = linear response of the heat entries to each of the 216 hidden
   directions by small perturbations, inverted by least squares; reading windows of 20, 80, 200,
   400 ticks; erase = rewind to the needle tick, subtract the picture, replay 400 ticks, compare with
   the needle-free history; noise on the heat entries as a fraction of the needle's heat signal.
 - erased tape = the back-run with the entries missing.

Filled in by me because the notebook does not say (all are stand-ins; the E8 holon is not rebuilt):
 - the state: code (32 numbers, bits after the wall), 216 hidden numbers as an 18-layer chain of
   12 in which only layer 1 touches the code (a stand-in for "weak directions show late"), a world
   ring of 16 cells; the fixed turn is one random antisymmetric matrix of spectral size 0.35, coding
   one tick; the world's spreading as reversible neighbour turns on the ring (angle 0.4, even pairs then odd pairs; see Slips for why not a true diffusion); exchange = a turn by 0.1 between one hidden number and one world cell;
   sun = 1 + sin(2 pi t / 400) on cell 0;
 - the sign-snap as: after the tick's turn, code := sign(code), residue to the tape;
 - the write: the hidden numbers turn by a small block-diagonal turn set by the new word (my reading of
   run 536's "writing as physics"), then the old word goes to the tape and the code is overwritten.
   The size of that turn (spectral 0.01 per layer) is put in so that the needle sits almost wholly in the
   code, as run 537 reports; it is therefore not a result that the needle is 99.7% in the code;
 - what "tape erased" does (all entries zero), what "brain-body error" is (size of the difference of
   the 248 numbers to the start), the noise scale (fraction of the rms of the needle's heat signal);
 - the needle's alpha reading: its code displacement is read exactly from the tape (the old word
   and the new word); omega only: the lens fitted with the hidden directions as the only unknowns;
 - the start state (random bits, hidden numbers of size 0.3, empty world), seeds.
Not rebuilt: runs 528 to 536 (not asked), run 546, and "way 1" of 527 (cutting the needle out of the tape).

## Predicted before
Before running, from the notebook (my reading, for this stand-in):
 - Run 526: back to the start with the tape to rounding (notebook 7e-14 brain-body, 8e-15 world);
   expect 1e-13 or better here. Tape erased: errors of order a few to tens (notebook 5.6 and 35.8);
   I expect the same order, not the same numbers.
 - Run 527: the word heals within a few ticks; the hidden difference (heat) stays and spreads; the world
   difference grows slowly from 0.
 - Run 537: at the needle tick almost all in the code; alpha eye error small (notebook 0.056, match 0.9984), omega eye
   alone useless (match 0.019, error 1.00), both better but not exact at 80 ticks (0.042). Smear: heat signal
   in the first 20 ticks is a small fraction (notebook 3%).
 - Run 538: linear lens predicts the tape signal exactly; no sign flips.
 - Run 539: hidden match grows with the window, notebook 0.26, 0.66, 0.963, 1.0000; error 0.055, 0.042, 0.015, 0.
   In this stand-in the chain depth makes the same shape likely; the window at which it reaches 1 may differ.
 - Run 540: with both eyes the needle is gone to the precision of the picture (notebook 2.5e-8), alpha eye alone
   leaves a heat scar (notebook 0.61), nothing leaves 0.09; true needle exact.
 - Run 541: clean at no noise, breaking as noise rises, at 1x the hidden part is lost.
 - Three checks for today's wording: (a) (state, tape) after n steps replays to the start (error near 1e-13);
   (b) the state alone does not (errors of order 1 or more as in 526, and different starts that end alike);
   (c) alpha alone and omega alone do not recover the needle, both do (error near 0 at 400 ticks).

## Results
Run it: `.venv/bin/python sims/run1245/run.py` (about 2 s). Full output in `log.txt`, numbers in `results.json`.
Mine beside the notebook's (notebook in brackets):
 - 526, 800 ticks, 239 writes, with the tape: back to the start, brain-body error 2.6e-13 (7e-14), world 9.8e-15
   (8e-15); worst single place 4.9e-14; also true at every 100 ticks along the way (worst 2.6e-13). Tape erased:
   brain-body 12.0 (5.6), world 0.15 (35.8).
 - 527: needle at tick 191 is 99.99% of its size in the code (put in, see Tested); 14 code bits differ at tick 0 (15), 0 at 5, 50
   and 200 ticks (0); the hidden (heat) difference stays: 0.13 of the needle's size at 5 ticks, 0.081 at 200 (mixing 0.71 to 0.66);
   world difference 0.004, 0.010, 0.005 of the needle's size at 5, 50, 200 ticks (0.010, 0.020, 0.059 in the notebook's units).
 - 538: the lens predicts the needle's tape signal exactly: match 1.000000, size ratio 1.000000, mismatch 4.5e-12;
   no sign flips (same code bits in every lens column). The lens is exact here because the stand-in is affine at fixed bits.
 - 537 (80 ticks): alpha eye alone match 0.9999, error 0.012 (0.9984, 0.056); omega eye alone match -0.0006, error 1.7e9 (0.019, 1.00)
   (plain least squares with the code part unexplained blows up); both eyes match 1.0000, error 0.002, hidden-part match 0.984
   (0.9991, 0.042). Smear: the hidden part's heat signal in the first 20 of 80 ticks is 62% (3%).
 - 539 hidden-part match / whole-needle error: 20 ticks 0.90 / 5.7e-3 (0.26 / 0.055); 80: 0.984 / 2.2e-3 (0.66 / 0.042); 200: 1.0000 / 5.5e-9
   (0.963 / 0.015); 400: 1.0000 / 6.0e-12 (1.0000 / 0.00000). Lens weakest/strongest singular value 3.5e-14, 3.7e-13, 1.0e-7, 3.3e-4
   (notebook 2e-8 at 200, 2e-4 at 400). Rank of the lens 125, 198, 216, 216 of 216 at 20, 80, 200, 400 ticks, so not all 216 directions are
   seen within 80 ticks in this stand-in.
 - 540 erase (in needle sizes): nothing: holon 0.070, world 0.002, 14 readable bits, heat tape 1.00 off (0.09, 0.066); alpha eye only: 0.009, 0.0003,
   0 bits, heat tape 0.063 (0.053, 0.040, 0, 0.61); both eyes: 6.0e-12, 1.1e-15, 0 bits, 2.3e-13 (2.5e-8, 8e-10, 0, 4.5e-9); true needle exactly 0.
   The real rewind by the tape from the end of the day to the needle tick agrees with the recorded state to 2.1e-13.
 - 541 (hidden match / holon off / heat scar): noise 0: 1.000 / 6e-12 / 2e-13; 0.01x: 0.156 / 0.061 / 0.0013 (0.986 / 0.010 / 0.0013);
   0.1x: -0.001 / 0.55 / 0.0125 (0.56 / 0.085 / 0.013); 1x: 0.003 / 3.8 / 0.129 (0.04 / 0.85 / 0.13); 10x: 0.038 / 72 / 1.31 (0.05 / 11 / 1.3).

The three plain checks (today's wording: "the wall is the tape; from outside the wall stores it; you do not see any tape inside"):
 - (a) With the tape, the pair (state, tape) after n = 100, 200, ..., 800 steps determines the start: replay error at most 2.6e-13 in all of them.
   YES.
 - (b) The state alone does not: running the rules back without the tape misses the start by 12.0 (the start has size 7.3) in the brain-body part and 0.15 in the
   world. Also, starts differing by 1 (world), 1 (hidden), 8 (16 code bits) end 0.74, 0.69, 1.24 apart: in this stand-in the end state still carries traces
   (no collapse of different starts into one end state), but there is no way to read them back as a start without the tape; the loss is of the
   rules' inverse, not of a many-to-one end. NO, not recoverable from the state alone by running back.
 - (c) The alpha (readable) entries alone do not recover what was put in, nor do the omega (heat) entries alone; both do. Needle: alpha alone error 0.012 (hidden part
   match 0.00), omega alone error 5.5 (hidden part match -0.06), both 6.0e-12 (hidden part match 1.0000). Back-run to the start: both 2.6e-13, alpha entries only 15.8,
   omega entries only 11.7, neither 12.0 (brain-body error). In the needle case alpha alone gets the needle to 1% because the needle is almost wholly in the code;
   the hidden 1% needs the heat.

## Predictions
 - 526 with the tape: held (2.6e-13 against my "1e-13 or better": the order is right, the bound I wrote was a hair too tight). Erased: brain-body held in order
   (12 against 5.6); world FAILED (0.15 against 35.8): my world is a reversible spreading with the sun resetting one cell, so a missing sun entry costs little; the notebook's
   world held larger values. Likely cause: my choice of world and of what "tape erased" does.
 - 527 healing and a heat scar that stays: held in shape; the world's numbers differ in size and its rise is not monotone (0.004, 0.010, 0.005).
 - 537: alpha nearly all; omega alone useless (held in the sign of the match; the error 1.7e9 against 1.00 is a numerical blow-up of plain least squares);
   both eyes better than alpha: held; "not exact at 80 ticks": only weakly (hidden match 0.984). Smear "small fraction in the first 20 ticks": FAILED (62% against 3%);
   cause: my layer 1 touches the code, so its directions show at once; the notebook's hidden directions seem to have been less direct.
 - 538 exact linearity, no flips: held (but built in: the stand-in is affine at fixed bits).
 - 539 growth with the window and exact at 400 ticks: held in shape; timing FAILED: mine is exact by 200 ticks (notebook 0.963 at 200, 1.0 only at 400).
 - 540: both eyes remove the needle (held); alpha eye alone leaves a smaller scar than the notebook's (0.063 against 0.61); control exact (held).
 - 541: clean without noise, broken with noise (held). It breaks much earlier here: at 0.01x the hidden match is already 0.16 (0.986), my lens being far more ill-conditioned
   at the small singular values; at 1x and 10x the numbers sit closer.
 - The three checks: (a) held, (b) held (as errors; not as a collapse of starts, see above), (c) held.

## Slips
 - First try used a true diffusion on the ring (D = 0.2) with the matrix inverse for the back-run: the inverse multiplies the highest mode by 5 each tick, so 800 ticks of it
   overflowed (NaN, inf). A true diffusion is not undoable; the notebook says the diffusion "runs backwards for free", so the second run (the only change) has the world spread
   by reversible neighbour turns instead. The first try's lens and erase numbers were close to the second's; its log is not kept in the folder.
 - The needle's hidden part is 1.2% of its size and the code 99.99% (notebook 99.7% / 0.3%): put in by the write-turn size, not a result.
 - The first message of this folder's `lab_notes.md` said "diffusion D = 0.2"; edited above to the reversible spreading that was actually run.

## Limits
 - A stand-in, not the original: no E8 holon, a chain of layers I chose, the write's turn I chose. What the rebuild shows is that the story (tape undoes, erased tape does not,
   two kinds of entry, long window, erase works clean and breaks with noise) needs only: exact turns, a few places that throw things away, a tape of what they throw. It does not show the original's numbers.
 - It is exact because it is affine at fixed bits and has no flips; real flips (the noisy case in run 543 onwards) are not tried.
 - The lens is inverted by plain least squares; no truncation. Its weakest directions set the noise tolerance; mine is poorer than the notebook's at small noise.
 - Not rebuilt: 528 to 536, 542 to 546; way 1 of 527; the Born question of 543 to 546.
 - Run 540 here subtracts the picture from the recorded state, as the notebook says (and rewinding by the tape reaches that state to 2e-13). It does edit a record: it sits against "the wall only adds" (WAL-122) and I say so.
 - Nothing here is Lean, and nothing here shows that the tape lives in the wall; the stand-in has the tape as a list outside the state.
