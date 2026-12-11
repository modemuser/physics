# run 1373: all the clocks of the diagram at once (28 Nov)

## Searched first
`registry.py find` (all clocks; day 24 30; storey turn period; two days) and `seen.py` (least common multiple clocks; day of 24): on the map already: CRY-117 (orders 2,2,6,5,8,12,18,30; 24 once; pure shifts only for the full eight with plus sign), CRY-063 (the 30 is the hub's arms 2,3,5), CRY-053, CRY-056, CRY-214 (two days in the drawing, the box "two days" owed), registry/variables.json (DAY 24 = lcm(FLOOR_CLOCK 6, ROOF_CLOCK 8), GEN_SPACING 8, status tower/sandbox, gates parked). Not on the map: the clocks all together (joint period, composite, odometer, sums of shifts).
Run 1372 (another agent) owns the two turns of 24 and 30 by kind; not repeated here.

## Tested
A clocks side by side; B composite of the turns; C nested (odometer, both directions, full and restricted action); D in the stack (closing mirror, pure shifts, sum of shifts); E every period seen, and every product of node mirrors by node subset.

## Predicted before (saved before the first real run)
- A: joint period lcm = 360; forces (1-4) 30, (1-5) 120, matter (6-8) 180, hub arms 30, the two giving 24 -> 24. Three-pulse pairs (p, 3p) among {2,5,6,8,12,18,24,30}: (2,6), (6,18), (8,24).
- B: T8..T1 and T1..T8 have the same order (conjugate? predicted NOT necessarily the same cycle type: guess same order), not 30. T24 and T30 do NOT commute; they generate the whole Weyl group of E8 (696729600) acting on the 240.
- C: odometer period on the whole 240 divides 6220800 (= product of the eight orders); predicted equal to it for some roots; per-copy periods differ between copies.
- D: only the roof's turn with the closing mirror is a pure shift (plus sign) at 30; the others (8, 12, 18) give no pure shift; the 24 word gives none at 24 (CRY-117). So "both days at once" as a sum of shifts is not available for diagram words; if a shift exists at a multiple, it is reported.
- E: no third storey turn plays the 24/30 role; the candidates come from node subsets.

## Results
See results.json (full) and notes/storeys/all-clocks-at-once.json (hand-back). Highlights, all computed (exact integers, run 1373): joint period 360; T8..T1 order 10, T1..T8 order 12; T24 and T30 do not commute, generate W(E8) (696729600); odometer returns all 240 after 6220800; plain closing*turn is a pure shift only for the roof (30); sign turned: storeys shift at 2,2,6,10,8,12,9,30, the 24 word at 8; sum of 24 (sign turned) and 30 (plain) after 120 has length squared 15840.

## Slips
First run lacked the signed variants and the odometer's full-period map; second run added them. The first-return times of the odometer are state returns, not periods of the process.

## Limits
Labels (copies, carriers, the twenty) are put-in readings from run 1369. The sign turn (-1 on the E8 part = T8^15) is an extra put-in. Shifts checked to k = 720; node subsets to 360. Half-period map of the odometer not computed.

## What it is and is not
A calculator survey, one round. No clock is chosen; no step of the machine is derived; no Lean.
