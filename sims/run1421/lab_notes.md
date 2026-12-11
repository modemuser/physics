# Run 1421: what a mark sees of a signed count (BOT-317): a threshold, one wire, one meeting, the grid's heat

Exploration, one round, whole numbers, every start counted, no random numbers, no seeds.

## Searched first
As run 1420 (see there). For this run: BOT-317 (not started), BOT-279 (the sign of the eighth turn's first output is a comparison), WAL-134 (the carry rule), QUA-096 (a mark needs a meeting), WAL-142, WAL-143 (the mark is the gate's heat; the keep), QUA-074, QUA-116, QUA-117 (a race needs clocks that forget), BOT-303 (bits held together obey a triangle rule), BOT-312 (the two-slit count; "what vanishes is agreements minus differences, not a share of ones"). Not found: any count of what a comparator, a single wire or a single meeting shows at the ports of the two-slit net.

## Tested
The two-slit net of `TopDown/Bridge/SignedCounts` and run 1400, rebuilt: source S (n wires), nothing V = W ++ NOT W, paths P1 = S ++ V and P2 = S ++ NOT V, a shut path replaced by S ++ NOT S (as run 1400), ports bright = P1 ++ P2 and dark = P1 ++ NOT P2 (m = 4n wires each). n = 2, 4, 6; every S, every W, shutters none, on 1, on 2, on both (32, 256, 2048 cases). All in NOR gates, evaluated for all cases at once (one whole number a wire, one binary place a case).
Marks counted at each port:
1. a comparator: the port's wires sorted by a network of compare-exchange gates (5 NORs each), which gives every threshold at once; read at balance (noughts > ones);
2. one wire (every wire as the address);
3. one meeting: one XNOR (4 NORs) of the grid of all ordered pairs, self-pairs included (every pair as the address); also pairs of distinct wires;
4. the same address at both ports; the meetings of a wire of one path with a wire of the other only;
5. net agreements: the grid's m² answers sorted by a network of NORs, folded, each place AND NOT its mirror;
6. the heat of the grid: the NORs (four a pair) that hand on a tick.

## Predicted before (written and saved before the first run)
With c the port's signed count (2T and 0 with both open; T and T with one; 0 and 0 with both shut), T the source's count, m = 4n:
1. Comparator at balance: both open, bright fires exactly when T > 0 and dark never, so the share of starts with "bright fires, dark does not" is P(T > 0) = (1 − C(n, n/2)/2^n)/2: 1/4, 5/16, 11/32 for n = 2, 4, 6. Not 1. One path open: the two ports fire in exactly the same starts; "exactly one of the two fires" has share 0. For a single start every threshold gives all or nothing. Neither Born's quarters nor the amounts' halves: a step.
2. One wire: the share of noughts at a port is 1/2 + c/(2m): the amount itself (first power). Over all starts exactly 1/2 at every port.
3. One meeting (ordered, self-pairs in): agreements = (m² + c²)/2, share 1/2 + c²/(2m²): the square, on a background of a half. Over all starts (mean of T² is n): bright 1/2 + 1/(8n) and dark 1/2 with both open; 1/2 + 1/(32n) each with one open; 1/2 with both shut. The excess over a half is 1 and 0, then a quarter and a quarter, in units of the bright port with both open: Born's shape. Pairs of distinct wires, each once: agreements less differences = (c² − m)/2.
4. Same address at both ports: the 2·(2n)² pairs with one wire from each path mark exactly one of the two ports (agree at bright exactly when they differ at dark); the 2·(2n)² pairs inside one path mark both or neither. Counting only the cross pairs: bright's share (1 + t1 t2)/2, t the mean sign of a path: 1/2 + T²/(8n²) with both open (Born would want 1), exactly 1/2 and 1/2 with one shut.
5. Net agreements: exactly c² ones at every port for every start, in the first c² places. So dark is all noughts with both open, for every start; with one open the two ports are equal and a quarter of the both-open bright. With the same address at both ports and one path open both light or neither: not one mark for one source.
6. Heat: 3m² − z² NORs hand on a tick at a port's grid, z = (m + c)/2 the port's noughts: the square of the nought count; it has a first-power part in c, so it is not the square of the amount.

## Results (computed, `run.py`, under a second; `results.json`; `run_first.log` is the first run before the two slips were fixed)
Sizes: n = 2, 4, 6 (32, 256, 2048 cases); 21 089, 330 178 and 1 664 547 NOR gates built in all (comparators 140, 600, 1380 NORs a port; grids 256, 1024, 2304 NORs a port; the sorter of the grid's answers 10 080, 163 200, 828 000 NORs a port).
0. Port counts: bright 2T and dark 0 with both open; with path 2 shut T and T; with path 1 shut T and −T (see Failed predictions); both shut 0 and 0.
1. Comparator at balance (the sorted port is a thermometer of the count, checked at every level). Both open: bright fires in 1/4, 5/16, 11/32 of the starts (= P(T > 0)), dark in none. Path 2 shut: both ports fire in the same 1/4, 5/16, 11/32; exactly one of the two: 0. Path 1 shut: bright fires for T > 0, dark for T < 0: each 1/4, 5/16, 11/32, never both; exactly one of the two: 1/2, 5/8, 11/16.
2. One wire: 2·noughts = m + c for every start; over all starts the nought share is exactly 1/2 at every port and shutter setting.
3. One meeting: 2·agreements = m² + c² for every start. Over all starts: bright 9/16, 17/32, 25/48 and dark 1/2 with both open; 33/64, 65/128, 97/192 at each port with one path shut; 1/2 with both shut: as predicted (1/2 + 1/(8n), 1/2 + 1/(32n)). By source count: agreements less differences are 4T² and 0, then T² and T², for every start. Pairs of distinct wires, each once: (c² − m)/2, as predicted.
4. Same address at both ports: every one of the 32, 128, 288 cross pairs marks exactly one port, every own-path pair marks both or neither, for every start. Cross pairs only: bright's share over all starts 9/16, 17/32, 25/48 with both open, exactly 1/2 with a path shut; for a full source (all noughts) with both open 5/8, not 1.
5. Agreements above balance (after the fix, see Slips): the lower half of the sorted grid answers has exactly c²/2 lit places for every start, the first c²/2 of them (checked at seven places). Dark is all noughts with both open, for every start. With one path open the two ports are equal and a quarter of the both-open bright, for every start. With the same place read at both ports and one path open, both are lit or neither.
6. Heat: the NORs of a port's grid that hand on a tick number 3m² − z² for every start.

## Failed predictions
- Prediction 1, second part: "one path open: the two ports fire in exactly the same starts". True with path 2 shut. With path 1 shut the dark port's count is −T (the open path reaches it through the NOTs), so it fires for sources below nothing and the bright port for sources above: never together. I had taken the dark port's count as T for either shutter. A comparator reads the sign of the amount.
- Prediction 5 as written (see Slips): my fold does not give the net agreements.

## Slips
- Prediction 5's construction was wrong: "each place AND NOT its mirror" of the sorted answers lights (M − c²)/2 places, the differences, not the net agreements (checked: `first_run_fold_lights_(M-c2)/2_places`). The agreements above balance need no fold: they are the lower half of the sorted answers, c²/2 lit places, each standing for two agreements that no difference takes back. Fixed and rerun once.
- The first run's check of the port counts assumed T at the dark port for either shutter; with path 1 shut it is −T. Fixed in the check; the net was right.

## Limits
n = 2, 4, 6. The address (which wire, which meeting, which place of the sorted answers) is counted over, every address once; nothing in the model picks it. "Over all starts" is a plain count over every source and every nothing, not a law of the model. The sorter is a bubble network (about half the square of its wires in compare-exchange gates): the cost of the agreements above balance is of the order of m⁴ NORs a port. Nothing here is in time. The heat is counted in the convention "a NOR that hands on a tick makes heat" (WAL-143 says that convention is not forced).

## What it is and is not
It is: an exact count of what five kinds of mark show at the ports of the worked two-slit net. A threshold on the port's wires is a step in the first power (it reads the sign). One wire shows the first power. One meeting shows the square on a background of a half. A threshold on the sorted meetings, with its level counted over, shows the square with no background: dark exactly dark, a quarter each with one path open: Born's shares in shape, for every start. The heat of the grid is the square of the port's nought count, not of the amount.
It is not: one mark for one source. In every reading above the two ports are marked together or apart by the address, and nothing lets a mark at one port forbid one at the other. And the level, like the address, is put in.
