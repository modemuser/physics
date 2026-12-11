# run 1276: the tower's runs 613 and 614 redone exactly (COS-021, COS-022)

## Searched first
registry find "clock law fan-out", "first NOR counted growth", "Landauer NOR heat share", "BOT-181"; seen "fan-out doubling", "Landauer", "locked clock e-folds".
Found: COS-021, COS-022 (the leads), BOT-181 (both runs in one line), BOT-118 (finite start, adopted), BOT-120 to BOT-124 (run 1257: another model, doubling not forced). No earlier redo of 613 or 614. Folder name sims/run1276 was free.
Sources: notes/tower-big-bang-2026-11-26.md (a, b); a private notebook lines 3494, 3495 (runs 613, 614), line 212 (run 50, Landauer 1.189 bits for NOR).

## Tested
The counting model of 613 and 614, exactly. Nothing random. This is a sandbox model of the tower, not the map's gate graph (fan-out two is put in).

## Predicted before (lead's P1 to P4, plus mine)
P1 613: growth ln 2 a tick (6.9 e-folds at tick 10, 41.6 at tick 60); heat share settles at 0.7456.
P2 614: 0.520 e-folds a tick, clock 0.6825, heat share 0.5944, about 60 e-folds by tick 115.
P3 the two entropy numbers are H(1/4) = 2 - (3/4)log2 3 and 2 - H(1/4) = (3/4)log2 3 for a NOR of two fair bits.
P4 nothing in either rule ends the growth.
Mine: the notebook states 613's rules fully enough, but the heat-share bookkeeping and 614's update order are not stated; I will rebuild them as guesses and test them against the notebook's listed early values (613 shares 0.594, 0.687, 0.719 at ticks 1-3, 0.7454 at 10; 614 clock 1,1,0.91,0.74,0.686 at ticks 1,2,3,5,10; share 0.42,0.52,0.56,0.58,0.594 at the same ticks). If those early values do not come out, the rebuild is wrong and I say so. Expected closed forms: with h = (3/4)log2 3, r = 2-h: 613 share 2h/(h+2); 614 clock r/h, growth ln(2/h), share h/2.

## Results, Slips, Limits: see below (filled after the run)

## Results (computed, run.py; exact symbols with sympy, decimals only for comparison)
Closed forms: h = (3/4)log2 3 = 1.188722 (bits erased by a NOR of two fair bits: input 2 bits, output 1 with chance 1/4, so 2 - H(1/4)); r = H(1/4) = 2 - h = 0.811278. sympy confirms H(1/4) = 2-(3/4)log2 3. P3 HELD only for a NOR of two FAIR, INDEPENDENT bits (by hand and sympy; the NOR table is many to one, so heat = input entropy minus output entropy = 2 - H(1/4) there). With other input shares the numbers differ (see the second read in Limits).
613 (rebuild: N_t = 2^(t-1) firing at tick t; heat = h x all firings so far; readable = r x firing count): e-folds 6.9315 at tick 10, 41.589 at tick 60; share 0.5944, 0.6873, 0.7194 at ticks 1-3, 0.7454 at 10, 0.745579 at 60 = limit 2h/(h+2) = h/(h+r/2). 60 e-folds at tick 86.6 (notebook: 87). P1 HELD, and the notebook's early values come out to the digits it lists (three or four; the notebook gives no more).
614 (rebuild: N nodes, heat H cumulative; clock c = min(1, rN/H), 1 at the start; each tick c N firings, each adds one node, N -> N(1+c), H += h c N; share = H/(H + r N_new)): clock 1, 1, 0.910, 0.736, 0.686 at ticks 1,2,3,5,10 (notebook 1,1,0.91,0.74,0.686); share 0.423, 0.524, 0.560, 0.584, 0.594 (notebook 0.42,0.52,0.56,0.58,0.594); locked clock 0.68248, growth 0.52027, share 0.59436; ln N reaches 60 at tick 115. P2 HELD.
Fixed point (exact): H/N = h; then c = r/h = (2-h)/h, growth ln(1+c) = ln(2/h) = ln(2/((3/4)log2 3)), share h/(h+r) = h/2 = (3/8)log2 3. The share 0.5944 = 1.1887/2 is therefore exact, not a coincidence of four places. Attractor: for x = H/N with c<1, x' = (x + h c)/(1+c), derivative at x = h is h/2 = (3 ln3)/(8 ln2) = 0.594 < 1, so it is locally attracting; from the start the run goes there monotonically (clock never below 0.68248 in 399 ticks; global attraction of x = H/N in this model follows by algebra: for x at or above r, f(x) = (x^2 + h r)/(x + r), f(x) - x = r(h - x)/(x + r), f is increasing, so x climbs or falls monotonically to h; below r the clock is 1 and x' = (x + h)/2 < h; checked by sympy and by hand in the second read).
P4 HELD in this model: c stays at or above r/h > 0 for ever (min over 399 ticks 0.68248), so N grows by a factor 1.6825 or more each tick; nothing in the rule has a term that lowers the fan-out or stops the firing. Reading: the cap, the clock and the fan-out never touch zero because fresh nodes bring readable bits at the same rate as heat grows.
No prediction failed.

## Guesses I had to make (the notebook does not state them)
1. 613 heat share: the notebook gives only the limit formula and ticks 1-3, 10. Bookkeeping guessed: share = H/(H+R), H = h x (all firings so far, 2^t - 1), R = r x (nodes firing that tick, 2^(t-1)). It reproduces the 4 listed values, so it is probably right, but it is fitted to them.
2. 614 uses a different readable count than 613: after the step, on the new node count (613 uses the firing count). Fits the listed 614 values (tick 1 share 0.42 needs the new count; tick 1 share 0.594 in 613 needs the old). Two conventions for one word. The clash is in the notebook's own listed numbers (613 tick-1 share 0.594, 614 tick-1 share 0.42), confirmed in the second read: 614's rule under 613's convention gives 0.594, 0.687, 0.709 at ticks 1-3 and 613's under 614's gives 0.423, 0.524, 0.562, neither of which the notebook lists. Other readings tried in the second read (readable on the fired count; fan-out adding two nodes per firing) do not reproduce the listed values (the latter pins the clock at 1).
3. 614 "each firing adds one node": read as N -> N + (clock) x N, i.e. fan-out two (net one new node) times the firing rate; the notebook does not say whether the capped clock is a fraction of nodes firing or a chance. Fractional firing taken as a deterministic fraction.
4. Clock = readable/heat: readable = r x N (all nodes), heat = H total cumulative, not per node. Not stated; the early values and the 0.6825 lock fit it. Order of update (clock from the state before the firing) guessed; fits.
5. Clock at tick 1: 1 (heat is 0, the cap); the cap is at 1 as stated.
The clock law is stated only as "readable/heat, capped at 1"; its exact form is a reading rebuilt from that line, checked against 9 listed numbers plus the 3 locked ones. No other form was tried (no search over forms). Second read: the listed values are only three digits and five ticks, so a few other forms would also pass; the three variants tried independently (readable counted on old, new or fired nodes) show only the new-node count fits 614's shares. The locked values depend on the clock being H/N against r, and on nothing else of the choice.

## What is counted by the machine and what is put in
Counted: the NOR's table (1 in 4 outputs is 1), hence h and r as exact logs of integers; the doubling is a count of a binary tree; the locked values follow from h by algebra.
Put in: fan-out two (the one assumption, and in 614 "each firing adds one node"); that all nodes fire on a common tick; Landauer's reading of erased bits as heat kept for ever (cumulative, never forgotten) and the readable share r per node; the clock law c = min(1, readable/heat) (tower's two-count clock, not derived here); the inputs being two fair independent bits at every node (uniform input is itself put in: later nodes' inputs are not fair in a real graph). The heat share and clock are our own bookkeeping ratios.

## Slips
None in the run. The convention clash between 613's and 614's readable count was found and reported above.

## Limits
Deterministic counts of a bookkeeping model, 60 ticks (613) and 399 (614). Second read: global attraction of the fixed point is proven by one-line algebra for this bookkeeping model (see Results). Every closed form uses h + r = 2, which holds only for two fair independent input bits; in general the 613 share limit is 2h/(2h+r), the 614 clock is min(1, r/h), the growth ln(1 + r/h) (ln 2 if r >= h), the share h/(h+r). The first firing in the machine has empty input (COS-016, NOR(0,0) = 1), so even tick 1 does not have fair inputs; fair independent inputs at every node is a put-in assumption (COS-026). If each node's two inputs were independent bits with the share its parents give (q -> (1-q)^2), the layers would not settle: q = 1/2, 1/4, 9/16, 0.19, 0.65, ... heads to alternating 1 and 0, heat and readable per firing both tend to zero on a two-layer cycle, and the 613 heat share would wander up to 1 (0.594, 0.554, 0.728, 0.604, 0.794, ... 1.0 by tick 40). Shared parents (fan-out two) make inputs correlated, so that is only an idealisation, not a result. 614's fractional firing has no layers, so it is not defined that way. The doubling itself (fan-out two put in) is untouched. The map's own gate graph (BOT-121 to BOT-123) is a different model where doubling is not forced; this run says nothing about it. No Lean, no comparison with measured values.

## What it is and is not
It redoes the tower's two sandbox counts and gives their locked values as closed forms in h = (3/4)log2 3. It is not a derivation of fan-out two or the clock law.
