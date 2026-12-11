# Run 1307: the tower's start, space grown and the whole (redo of COS-016, 017, 018, 019, 023, 024, 025, BOT-181, BOT-182)

## Searched first
`registry.py find` and `seen.py` with: heat pair growth web; space grown; budget heat death; heat death; fan-out; growth gate graph layer;
Schwarzschild radius Hubble; critical density flat; pair events Schwarzschild exterior; memoryless race.
On the map already:
- COS-021, COS-022 (run 1276, first ticks and clock law; the original code of 613 to 615 is in notes/tower-code), COS-026 to COS-052, run 1291: cited, not redone.
- STA-024 (proven, TopDown/Statics/Rule/PairEvents, MergeFactor): the pair-event route to Schwarzschild on a FIXED lattice with the removal rule. STA-007 (withdrawn 20 Nov): "nodes split on bit-bit meetings at rate A, merged on any-pair meetings at rate B is out of the model". So the growth rule of COS-017 is the withdrawn removal rule.
- BOT-118 (adopted), BOT-121 to BOT-124 (run 1257: growth of gate graphs set by four choices), COS-039 (2 N(t+1) = k N(t) + F(t) for two in, k out, F fed ticks), COS-040 (guess).
- COS-004, BOT-217, MAT-075 (heat death, the horizon as a twist, the mirrors).

Old code found (notes/tower-code/runs, checked against the index and against the chats in the scratchpad export-tower):
- runs 186, 189, 197, 198, 199, 202, 343, 344, 345, 952: code present. 186 is a walker energy shell; 189 a mirror point inside a Schwarzschild horizon;
  197 to 199 are noise exponents on a CUBIC lattice (197: Gaussian noise and its divergence-free part; 198, 199: independent Poisson counts, mean 4) and a Dijkstra fastest path: nothing there is grown from pair events.
- runs 187, 188, 193 to 196: no code file in notes/tower-code, BUT their code blocks are in a private export of earlier conversations  (code_execution next to 'Logged as run 187', '188', '193', '194', '196'; run 188 at MSG 4608) and were not read by this redo (hostile read, 27 Nov). Run 188 writes T = 1 - U/2, H = 1 + U/2 and the rates as squares into a per-cell balance: n*/n0 = H^2 by algebra. Runs 190, 191, 192 also have code in notes/tower-code (horizon temperature, BCC horizon cells, induced Newton constant); none grows a web. Run 960 (the literally grown web): announcement only (index: "announce", confidence none); the prompt and the result paragraph
  are in a private export of earlier conversations , the code is not. 953 to 955: no code.
- (Corrected in the hostile read: run 188's code is in a private export of earlier conversations and is the same rule with the textbook factors written in.) The rule written in the Lean prompt is  l.418): per cell and step, P = pairs of walkers, H = pairs of heat walkers,
  each walker heat with chance theta, e(t+1) = (1 - beta P) e(t) + H/3. Rates "written as squares by hand" (the prompt of run 960). Per cell of a fixed lattice.

## Tested
A. Pair-event growth, my own implementation of the rule as the run 960 prompt states it (nodes on a graph, lazy walkers, split where two heat walkers sit on a node,
   merge by two readings: "two walkers on a node" and "two walkers cross one link"). Several seeds, both merge readings, one varied rate (heat share theta).
   Measured: node count over steps, degree distribution, the ball-volume exponent from graph distances. Plus the older per-cell recursion e(t+1) = (1 - beta P) e + H/3 with its fixed point theta^2/(3 beta).
B. COS-019 from runs 343 to 345: the algebra (r_s = R at critical density, units cancel), the partition sums of runs 344 and 345 over seeds and over density, and an exhaustive count of all set partitions of 8 integers.
C. COS-016: the four inputs of a NOR and what is counted (ones minus zeros) in a few readings.
D. COS-025: run 202 as written (12 qubits, random unitaries) with three seeds; then the same brickwork with random reversible gates on whole bits (a permutation of the 4096 states), where a start is a point.
E. BOT-181: arithmetic of 0.81, 1.19, 0.52 (cited from COS-021/022). BOT-182: the unrolled count of a fixed-width box loop (run 895) against a layer growth.

## Predicted before (saved before the first real run)
(ours) heat-pair growth depends on its seed and rule (put in), no fixed dimension; COS-019 is P1 restated with a sum that cancels by construction; the others are readings.
Mine, in addition:
1. A: the node count does not settle: one merge reading inflates or clumps, the other collapses or freezes; the end state differs by seed by more than the seed noise at one setting; the ball exponent varies with the seed and is neither 2 nor 3.
2. A: degrees are unbounded and broad (max well above 4), so the grown web is not of the "2 in, 2 out" kind at all.
3. A: the older per-cell recursion has the fixed point theta^2/(3 beta) for every seed and for every walker density; the number is set by theta and beta (put in), not by the gates.
4. B: every partition sums to the whole to rounding (exact for integers); whole K+W is 0 only at critical density; for the other density it is proportional to the deviation from critical. Run 345's mean alpha stays 0.70 at Omega = 1.
5. C: NOR(0,0) = 1 only; no conserved "ones minus zeros" over the four inputs of the plain NOR or of the three-wire record.
6. D: the quantum run reproduces (readable difference to ~0.01, backward fidelity 1) for every seed; the whole-bit version does NOT scramble: a start stays a point, the readable difference of one net stays order one and only the mean over wirings goes to 0.
7. E: 0.8113, 1.1887, 0.5203 reproduce. A fixed-width box loop adds a layer of the same size a day: linear growth in days, not the doubling of BOT-118.

## Results (output in out.txt, numbers in results.json; all computed, one round)
Old code, what it computed (plain words):
- 197 to 199: noise exponents of straight sums and fastest paths on a cubic lattice of independent Poisson counts. Nothing is grown from pair events. 186: a spread of energy over directions. 189: a Schwarzschild mirror point. None of them is a web grown by heat pairs.
- The "pair events" rule that can be read (Lean prompt, 63df392a l.418): per cell and step e' = (1 - beta P) e + H/3, P pairs, H heat pairs, heat chance theta. The map has it as STA-024 (proven on a fixed lattice) and STA-007 (the removal rule, withdrawn 20 Nov).
- 960: grows a graph by two meeting rules; announcement only, no code; the result paragraph is in a private export of earlier conversations. Runs 187, 188, 193 to 196, 953 to 955: no code.

A. My own graph growth (24 x 24 torus start, 576 nodes, one lazy walker per node, a walker heat with chance theta, split where two heat walkers sit on a node, 1200 steps, 5 seeds):
- merge when two walkers sit on a node (my reading, every such node merges with a random neighbour each step): collapses to the floor (9 to 11 nodes) within 13 to 125 steps at theta 0.5 and 0.25, and for 0.1, 0.25, 0.5 walkers a node. It does not clump (the tower's word); the tower's merge rate is unknown to me.
- merge when two walkers cross one link in a step: theta 0.5: inflates, N after 1200 steps 986, 3353, 4459, 1352, 4484 (1.7 to 7.8 times the start; the tower says about 16, longer runs and 4000 steps give 895, 1494, 7238). theta 0.25: settles by about step 800 at 104, 138, 163, 136, 149 nodes (4000 steps: 103, 142, 166); theta 0.3: 148 to 247; 0.35: 237 to 393. So a settled count exists for this reading below theta about 0.4, differs by seed up to 1.6 times, and is set by theta.
- Does the settled count follow the region or the walkers? Link reading, theta 0.3, 3000 steps, start 12, 24, 36 squared with a walker per start node: 53 to 73, 150 to 246, 448 to 471 nodes: 0.35 to 0.5 nodes per WALKER. The count follows the walker number put in at the start, as the tower's own explanation says (the balance fixes walkers per node, not nodes per region).
- Degrees: mean 1.98 to 2.13 in every link run, max 7 to 26: broad. Ball exponent (graph distance): 1.0 to 1.7 at theta 0.25 to 0.35 (grows with the start size: 1.0, 1.4, 1.6 for 12, 24, 36), 1.5 to 2.5 at theta 0.5 (seeds 1.6, 2.45, 2.53, 2.05, 2.52). No fixed dimension. The unmerged torus start reads 1.61 on the same fit (slip below).
- Controls: split only: 5700 to 6500 nodes after 600 steps (inflates for ever). Either merge alone: collapses to the floor. Neither alone is a web.
- Per-cell recursion (idealised independent Poisson walkers each step): e* = theta^2/(3 beta) to three digits for every seed and for walker means 1.5 and 3 (4.17 and 4.17; 8.33; 1.04; 2.08). The value is set by theta and beta, which are put in.

B. COS-019:
- r_s / R at critical density = 1 symbolically (sympy, G, c, H0 free): the identity needs no measured number; the old code's measured constants only decorate it.
- Runs 344/345 redone, 2500 masses, seeds 5, 6, 7: whole K + W = -0.008, +0.007, +0.005 at Omega 1 (finite number; textbook 0), -0.30 at 0.5, +0.60 at 2 (= 0.6 (Omega - 1)). Parts of any partition (shells, octants, 20 random cells) add to the whole to 1e-16. Exhaustive: all 4140 set partitions of 8 places with integer deviations: 0 partitions whose parts do not add to the whole.
- Run 345 redone: mean alpha = 1 - U/2 is 0.699 at Omega = 1 (notebook 0.70, same failure), 0.85, 0.40, and 0 at Omega 3.33. U mean = 0.6 Omega (by hand: mean of 1/r over pairs in a uniform ball is 6/5; U = Omega/2 times that).
C. COS-016: NOR(0,0) = 1 and NOR of an empty list is 1. Ones minus zeros over (a, b, NOR) is -1, -1, -1, +1: not conserved over the four inputs; of inputs alone -2, 0, 0, +2. Plain NORs fed copies from the first 1 give layers 1, 0, 1, 0 ...: a yes and then a no, a pair across two layers, not at one gate (BOT-122).
D. COS-025: run 202 as written reproduces for seeds 21, 22, 23: readable left-right difference 2.000 -> about 0.01 by layer 10 to 40, backward fidelity 1.0000000000. The amplitudes (Haar unitaries) are put in. With whole bits (400 random reversible wirings, a start is a point): the backward run returns the start in 400 of 400 nets; one net's gradient after layer 2 stays order one (rms 0.57, the value of a random 12-bit string, 1/sqrt(3)); only the MEAN over wirings is 0 and the entropy of one site over wirings is 0.998 bits. (Hostile read: one net's difference falls as 2/sqrt(n), 0.58, 0.29, 0.14, 0.07 at n = 12, 48, 192, 768, and its mean over ticks is near 0; so the loss shows for any coarse readout, over sites, ticks or wirings, never site by site.) Runs 679 and 680 (the NAND valve): code is in notes/tower-code/runs, not rerun here.
E. BOT-181 arithmetic: r = 0.8113, h = 1.1887, ln(2/h) = 0.5203, clock 0.6825, heat share 0.5944: reproduce COS-021/022, cited. Width of a day's wires for two in, k out with no fed ticks: k = 2: constant; k = 3: x1.5; k = 4: x2 (COS-039, BOT-121).
F. COS-024 a bubble computed: layered nets from one NOR, two in and k out (k = 3 for 20 layers, k = 4 for 13), odd wire carried, pairing of wires put in.
- far pairing (random): one late gate's past cone holds 3% of the layer 4 back, 90% (k = 3) or 99.6% (k = 4) of the layer 8 back, all of 12 back: every late gate has heard of the whole early net, and paths from the first NOR reach the last wires evenly (spread std/mean 0.01 and 0.00).
- local pairing (consecutive wires): the cone stays thin: 1.8% of the layer 8 back (k = 3), 12 back 8% (k = 3) and 50% (k = 4); paths from the first NOR are uneven (k = 3: spread 0.17, max/min 36).
So "the sky is even because the cone grows from one node's descendants" holds with the far pairing and fails with the local one: the wiring is put in. (Hostile read: this recounts COS-027, COS-028, COS-029, runs 1277 and 1278; the percentages are shares of one layer; whole early layers are 12 of 21 for k = 3 and 6 of 14 for k = 4, at COS-027's bound s* = T/(1 + log2 g). A fresh random matching each layer is not a group wiring (COS-051) and is a hidden source of chance that sees the whole layer.) Also in the far pairing the beginning is inside every late observer's bubble.

## Slips
- The torus start reads a ball exponent 1.61 on my fit (radii 1 up to a quarter of the nodes), not 2: the fit is biased low by about 0.4 at these sizes. Compare exponents inside this run only.
- The node-merge reading collapses where the tower says "clumps": my rate (every doubly occupied node merges every step) is my choice; not the tower's.
- A2: beta P > 1 happened in 4 cells of 2.4 million at beta 0.02, and in 1267 at beta 0.04 (negative e clipped to 0); the fixed point still came out.
- Stopped runs: a run ends at fewer than 12 nodes or over 30000.

## Limits
- Run 960's own rules (merge rate, split details, 3D check, the light front and the 84 percent) are not on disk; my web is a reading of the prompt. The light was not redone.
- Runs 187, 188 (Schwarzschild from pair events) have no code; STA-024 is the map's proven version on a fixed lattice.
- 2D start only; the ball exponent is a graph-distance measure from 30 starts. No test of "clumping" (no background to count against).
- COS-019: no relativistic version; finite 2500 masses with a softening 1e-3.
- Runs 679, 680 not rerun.

## What it is and is not
It is a rerun of what could be read, plus one varied thing for each. It is not a derivation of space from heat; every shape and number above is carried by a named setting (see put_in in the hand-back). Nothing here forms an angle or a share from gates: theta, beta, the pairing and the independent coins are put in; e* = theta^2/(3 beta), the mean alpha and the heat shares are the reader's arithmetic on counts over cells, particles or assumed fair inputs.
