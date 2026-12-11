# Run 1273: the gate's two classes to larger rings, the lead-in counts redone, and exact ranks of the links among χ

Two boxes. Box 1 is BOT-221 (and the redo of run 1270's one-loop counts, BOT-217 `open`). Box 2 is BOT-098.
Probe, one round, exhaustive counts and exact fractions. No Lean. numpy and Python fractions only; no chance in the model.

## Searched first
- `registry.py find`: "free links rank" gives BOT-077, BOT-078, BOT-098 (and BOT-197, 025, 033, 066 by overlap); the
  words "relabel NAND NOR ring", "lead-in chord cycles NOT gates", "free links rank exact", "jacobian meetings lines"
  gave 0 records at half-match. `seen.py` with the same words: 0 lines except "jacobian rank links" (MAP.md, BOXES.md).
- Read: BOT-221, BOT-217 `open` (run 1270, TopDown/Floor/Twist, TopDown/Floor/GateOfThree), notes/twist-second.json (`run_code_issues`:
  run 1270 took the states on cycles after only N + 2 ticks and closed up under F, so on-cycle counts, cycle types and longest
  lead-ins were wrong in 15 of 42 chord cases), second reader's scripts (time-dependent search), run 1193 and 1194
  (random points, floating point, singular values), TopDown/Chi/ManyChi.lean (counts only; free links are computed).

## Tested
Box 1.
1. The map's gate machine (GateOfThree: slots p, q, r; r takes r xor g(p, q); turn p from q, q from r, r from p; shifts
   (-1, 1, -1)) for g = NOR, AND, NAND, OR on rings of N = 7 places (2^21 states) and N = 8 (2^24 states) if it fits:
   exact cycle types, all states.
2. Relabelling search NOR to AND, NAND, OR, NOR (fixed in time: a relabelling is x to x xor s with s one fixed pattern of 3N bits), N = 1 to 4
   (all 2^(3N) patterns); then as far as a filter allows (N = 5, 6).
3. Relabelling changing from tick to tick: y_t = x_t xor s_t, wanted: the NAND step on y at every tick when the NOR step is on x.
   For a given s_t, s_(t+1) is forced (it must not depend on the state), so a pattern chain either breaks or goes on; periods 1, 2, 3
   are covered by any chain of length 3 closing up. Run for N = 1 to 4 over all 2^(3N) starting patterns s_0 (N = 5 if it fits),
   all four targets (NOR to AND is the control: it must work).
4. The lead-in counts, correctly: rings of N = 3 to 9 NOT gates (gate i = NOT gate i - 1), bare and with one chord (gate 0 is the NOR of gate N - 1 and gate a,
   a = 0 .. N - 2). States on cycles = image of F^(2^k) with 2^k at least 2^N (so it is the true set), cycle type on those, longest lead-in, and states
   with no forerunner. Cross-checked against an independent slow script for N = 3 to 7.
Box 2.
5. BOT-098: the exact rank of the link map at a rational witness point (exact derivatives, Fractions, Gaussian elimination):
   (a) n = 4, 5, 6 χ (t; x), x in three directions: links (t_a - t_b)^2 - |x_a - x_b|^2; with one budget for all (t fixed, 3n unknowns) and with budgets of their own (4n unknowns);
   (b) n = 4, 5 lines (also 3 and 6 for context) with rational unit directions: two amounts (f, b) each, chi = (f + b; (f - b) m): rank of the links and of the meetings in the 2n amounts.
   A rank at one point is exactly the count of independent slopes there; it is a lower bound for the generic rank, and when it equals the number of readings
   it proves that the readings are free (the rank can only be as large as the number of readings). When it falls short, a second and a third rational point are given as a check
   (they only bound from below; the shortfall is explained by the known blind directions: motions of the whole picture).

## Predicted before
- B1 (cycle types, N = 7, 8): NOR and AND the same; NAND and OR the same; NOR and NAND different. (The record's own statement holds at the larger size.)
- B2 (fixed relabelling search): NOR to AND exactly one pattern (complement everything), NOR to NAND and NOR to OR none, NOR to NOR only the empty pattern, at N = 4 (and 5, 6 where run).
- B3 (changing in time): NOR to AND: chains exist (constant pattern: the complement, s_t = all ones for all t); NOR to NAND and to OR: none, to N = 4.
- B4 (lead-ins): bare ring: every start on a cycle. One chord: 2^(N-2) starts with no forerunner; longest lead-in as the second reader found
  (3 to 20 over N = 3 to 9; 20 at N = 8 chord from 5); on-cycle counts will differ from results.json in 15 of 42 cases and the second reader's values will be matched.
- B5 (ranks): chi, one budget: 6, 9, 12 of 6, 10, 15 links (4, 5, 6); own budgets 6, 10, 14. Lines: links 6 and 9 of 6 and 10 (4, 5 lines); meetings 6 and 10 of 6 and 10.
  A guess on the point: a fixed rational point is generic enough; if not, a second point.

## Results
`run.py` (58 s, exhaustive; `results.json`, `run.log`) and `ranks.py` (instant; `results_ranks.json`). Computed, exact (integers and fractions).

Box 1 (BOT-221).
- Cycle types, all 2^(3N) states, N = 1 to 8 (N = 7: 2,097,152 states; N = 8: 16,777,216 states, 52 s): NOR = AND and NAND = OR at every N; NOR different from NAND at every N. B1 held.
  N = 7: NOR has 14 cycle lengths (largest 967,932; 4 cycles of 7, 1,164 of 21, one of 693), NAND 10 (largest 1,551,074; one each of 1, 2, 5, 28, 91, 3213, ...).
  N = 8: NOR 24 lengths (largest 122,200), NAND 22 (largest 35,568).
- Fixed relabelling (x to x xor s, one s, all 2^(3N) for N = 1 to 4; all s passing a first filter on the state 0, then every state, N = 5 and 6, so also exhaustive): NOR to AND exactly one (complement everything), NOR to NAND none, NOR to OR none, NOR to NOR exactly one (nothing); also NAND to OR exactly one, NAND to AND none. N = 1 to 6. B2 held (to 6 places, not only 4).
- Relabelling changing from tick to tick (s_t xor on the state at each tick), N = 1 to 5, every starting pattern s_0: NOR to AND: the one chain (all ones at every tick) and nothing else lives forever; NOR to NAND and NOR to OR: 2^N patterns survive the first tick, none survives a third tick (re-run at N = 1 to 4: a chain lasts at most 2 ticks, counts of starting patterns by chain length 0, 1, 2 at N = 4: 4080, 15, 1; N = 3: 504, 7, 1). So no relabelling with a period of 1, 2 or 3 (indeed none that lasts three ticks) takes the NOR form to the NAND or the OR form, to 5 places. B3 held, and the reason is now visible: the search is not only a null, a one-tick fit exists and then breaks.
- Lead-ins redone (the true set on cycles: the image of F^(2^k), 2^k at least 2^N), N = 3 to 9, bare and each chord a = 0 .. N - 2 (63 nets): bare rings lose nothing (every start on a cycle; cycle types e.g. N = 7: one of 2, nine of 14; N = 8: two of 1, one of 2, three of 4, thirty of 8; N = 9: one of 2, one of 6, twenty-eight of 18). With a chord: no forerunner exactly 2^(N-2) in every one of the 56 chord nets (assert), longest lead-in 3 to 20 (20 at N = 8, chord from 5, where only 4 starts are on cycles, cycle type two of 1, one of 2). Cross-check: an independent slow script agrees on all 25 nets N = 3 to 7 (0 mismatches). Run 1270's results.json differs in exactly 15 of the 42 chord nets (the second reader's count): N = 5 chords from 0, 1; N = 6 from 3; N = 7 from 0, 1, 2, 3; N = 8 from 1, 5; N = 9 from 0 to 5. B4 held. The full table is in `results.json`, key `loss_one_loop_nets`.

Box 2 (BOT-098). Exact rank at three rational points each (the seeds 1, 2, 3), all the same:
| n χ | links | rank, one budget for all (3n unknowns) | rank, budgets of their own (4n unknowns) |
|---|---|---|---|
| 4 | 6 | 6 | 6 |
| 5 | 10 | 9 | 10 |
| 6 | 15 | 12 | 14 |
(and 7: 21 links, 15 and 18). Lines (rational unit directions; two amounts each): 4 lines: 8 amounts, 6 links and 6 meetings, rank 6 and 6; 5 lines: 10 amounts, 10 links and 10 meetings, rank 9 (links) and 10 (meetings); 6 lines: 12 amounts, 15 readings, rank 11 and 12. B5 held, and these are the numbers of runs 1193 and 1194 but exact (they used floating point and a singular-value cut).
By hand, an upper bound that meets these numbers: a link is unchanged by moving all χ together (3 translations, 3 rotations: 6 directions, for n at least 3 not on a line; one budget) or all four of (t, x) translations and the 6 Lorentz motions (10 directions; own budgets), so the rank is at most 3n - 6 (one budget) and 4n - 10 (own budgets), and at most the number of links. The exact rank at one point is a lower bound for the generic rank, and it meets the upper bound at every n tried, so the generic rank is exactly: 6, 9, 12 and 6, 10, 14 for n = 4, 5, 6 (the upper bound is by hand, here the point's rank meets it). For lines: a link does not change when the same amount is added to all the f and the same to all the b (one blind direction; Lean `link_blind_to_even_share`), so the rank of the links is at most 2n - 1 (9 at five, 11 at six), met; the meetings have no such blind direction: rank equal to the amounts or to the number of meetings.

## Slips
- Search: the first `registry.py find` words gave 0 hits (the finder wants words in the records); the second set found BOT-077, 078, 098.
- My first print script mixed string and integer keys of cycle types (JSON keys are strings); only a post-run reading, results unaffected.
- A mis-drafted sentence in Results about the blind direction of the links of lines was corrected before saving; the rank counts (2n - 1 met at 5 and 6 lines) are unaffected.

## Limits
- Relabellings are x to x xor s only (renaming of the bits), fixed or from tick to tick; other one-to-one renamings of the states are excluded by the cycle types (different types: no renaming at all), but the cycle types are only counted to N = 8 places. The searches go to 6 (fixed) and 5 (changing in time) places.
- Only the turn p from q, q from r, r from p with shifts (-1, 1, -1) (the machine of TopDown/Floor/GateOfThree), rings of N places.
- Ranks: exact at three rational points per n and at one set of rational directions; the rank equals the symmetry upper bound (by hand), so the generic rank is determined for those n. The directions of the lines are seven fixed rational unit vectors (first n of them).
- Counts, not proofs; the Lean statements remain open.

## What it is and is not
A larger exhaustive count of what BOT-221 states and a corrected table of the one-loop NOR nets, and an exact version of the counts of free links of BOT-077, BOT-078, BOT-098. It is not a proof for every ring, nor an answer whether the flip between the NOR and NAND forms is the horizon, nor what the links are in the model.
