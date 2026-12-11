# Run 1301: ties and the bend of Born (QUA-112), and a look at QUA-113 to 115

## Searched first
registry find (born ties carry; tie break race tick; killing state ad pure mixed) and seen.py (born ties counter; mutual NOR decider blink).
On the map: QUA-023/024 (TopDown/Quantum/BornRace, RaceManyOutcomes: ties discarded gives odds o=q/(1-q) exactly, P_i=o_i/sum o, tends to Born as T grows; PROVEN, textbook race), QUA-074 (RACE is put in), WAL-134 (carry rule), BOT-139/146, QUA-101.
Old code: notes/tower-code/runs/run936.py (tie rules uniform vs redraw, Sorkin test, not run), run937.py (mutual NOR loop by Monte Carlo, not run), run938.py (neutrino numbers: pointer only, measured values, not compared). No code for 939, 940, 557, 558, 932.
Index lines for 936-940 are absent from runs-index.md grep (only the code files); placing of 936/937 matches the content (race probabilities and a mutual NOR loop).

## Tested
1. The mutual NOR loop of run 937, as an EXACT absorbing chain (Fractions, no random numbers).
2. The exact law of the bend, for three tie rules (redraw / uniform split / lowest index wins) and two per-tick firing laws (q = 1-exp(-w/T) as in the tower, q = w/T, rational).
3. Exact first-order coefficient by series (sympy), checked exhaustively on all weight vectors with denominator 6, N=2,3,4.
4. ONE thing varied: remove chance. The clocks are carry streams (WAL-134) with all starts counted exactly; ties thrown away.

## Predicted before (saved before the first real run)
- Caller: the bend is exact and order 1/T with a constant set by the tie rule; with ties split evenly it vanishes at that order; QUA-113 to 115 readings, no run.
- Mine: (a) the loop gives exactly o/sum(o) for every q (redraw); (b) redraw with exp clock: P_i = w_i + (w_i^2 - w_i S2)/(2T) + O(1/T^2), S2 = sum w^2, favours the rich; with q = w/T the constant is 1, not 1/2; (c) uniform split with exp clock: first order cancels (bend is O(1/T^2)); with q = w/T uniform split does NOT cancel; (d) carry clocks with all starts counted: winners follow Born only up to granularity, not by the 1/T law: unsure, report.

## Results (all in results.json; run.py is exact: Fractions, sympy, mpmath 60 digits; no random numbers)
1. COMPUTED, exact: the mutual NOR loop of run 937, built as a state chain from its update rule (new_i = NOR of the other nodes and the other detectors' fires), 12 cases (3 weight vectors x T in 2,3,7,24, start phase half all-0, half all-1), gives P_i = o_i / sum o, o = q/(1-q), EXACTLY (Fraction equality), for the tick-by-tick loop. Mechanism, by hand: from all-0 one fire gives a one-hot (decided), two or more fires give all-0 again (the tie is thrown away and the loop tries again), no fire gives all-1 (the blink) then all-0. So the winner is the first tick with exactly one fire: ties thrown away = redraw. This is QUA-024's win_eq_odds, now with the NOR loop as the device (the map had the odds only at the level of the step law).
2. COMPUTED (symbolic, N=3, all weights) and checked on all 25 weight vectors with denominator 6 (N=2,3,4) at T = 10^9 (exact fractions), and at finite T 10..10^4:
   - redraw, q = 1 - exp(-w/T): P_i = w_i + (w_i^2 - w_i S2)/(2T) + O(1/T^2), S2 = sum w_j^2 (weights sum to one). Exact first-order constant 1/2. Favours outcomes with w_i > S2 and takes from the rest; the deviations sum to zero.
   - redraw, q = w/T: same with constant 1 (twice as large). So the constant depends on the per-tick firing law, not only on the tie rule.
   - uniform split of ties (each tied firer equally likely), q = 1 - exp(-w/T): the first-order term is exactly ZERO (symbolic); the bend is O(1/T^2) (mp60: max dev * T^2 = 0.00926 = 1/108 over all vectors, constant from T=10 to 1000).
   - uniform split, q = w/T: constant 1/2, does not vanish.
   - lowest-index-wins: order 1/T with a bigger constant (max T*dev 0.1667 on the denominator-6 vectors), and it depends on the labels (not label-blind).
   Maximum of T*|bend| on the denominator-6 vectors: redraw q=w/T 1/9; redraw exp 1/18 (0.0556); uniform q=w/T 1/18.
   So: "about one over the ticks a mark takes" holds for ties thrown away, with constant 1/2 for the tower's exp clock; it is a tie-rule effect (a fair split removes it for the exp clock) AND a firing-law effect. Which is natural in whole ticks is open: a per-tick fire chance w/T (linear, what a bit count would give) never has the exp, so with it the bend is order 1/T under both tie rules.
3. VARIED ONE THING (chance removed): clocks as carry streams (WAL-134), all start counters counted exactly (integer counters, start grid finer than a step), ties thrown away. Result: NOT Born and NOT converging with T: for rates 2:1 the first mark goes to the faster clock 7/9, 55/72, 109/144 at T = 6, 12, 24 (fine grid; = 3/4 + 1/(6T) exactly by hand), tending to 3/4, not Born's 2/3; for 1/2,1/3,1/6 about 0.58 (limit 31/54 by hand; 0.5 is Born). The departure from the limit falls like 1/T; the limit's gap from Born (1/12 for 2:1) does not. (Second read: the numbers 0.786, 0.771, 0.771 first written here were the coarse grid's artefacts.) Reason, by hand: periodic clocks with uniformly spread phases are not memoryless: the first fire is the minimum of uniforms (N=2: P_fast = 1 - w_slow/(2 w_fast) = 3/4 for 2:1). Born by a race needs the memoryless clocks (QUA-074 RACE; BOT-146 forgets in the mean); carry clocks alone do not supply it.
4. QUA-113: nothing was computed in the tower; here by hand and by one small sympy check on sl3: rho = 1/d + ad h with h in the Cartan has trace 1 (roots come in +/- pairs), eigenvalues 1/d (on the Cartan) and 1/d + alpha(h); positive semidefinite iff every |alpha(h)| <= 1/d (strictly positive iff every |alpha(h)| < 1/d); purity tr rho^2 = 1/d + sum alpha(h)^2. For E8: purity <= 1/248 + 240/248^2 = 61/7688 = 0.0079, against 1 for a pure state: all such states are heavily mixed (by hand, from the count 240). Second read: the bound is not reached (two roots at 1/d whose sum is a root would put that root at 2/d); the maximum, at the polytope's vertices (fundamental coweights over their marks), is 1/248 + 60/248^2 = 77/15376 = 0.0050 (computed on the 240 roots). "alpha(h)" is the root value on the Cartan element; nothing says which h a holon has. Not Lean (see below).
5. QUA-114, QUA-115: readings; no run. What a run could test: QUA-114's four-outcome tetrahedron reading of a qubit (a finite Lean/exact check, SIC points for d=2, textbook) and its counts 2, 4, 16, 248^2 are counts of simplices, not machine facts; QUA-115's reduced state 1/248 + i ad X on SU(3) needs the definition of "cannot be told apart" first. A gate-level test: a sea of NANDs with its heat tape discarded vs a single NOR: a NOR and a NAND are twins by De Morgan (relabel 0/1), which is a label swap, proven textbook; nothing machine-specific yet.

## Slips and failed predictions
- Slip: first run wrote results.json into the repo root (cwd); moved into this folder, run.py now writes next to itself.
- Slip: first carry-clock grid was coarser than one step, so its numbers (0.786 etc.) were grain artefacts; redone with integer counters on a finer grid (section 3). The qualitative result (constant deviation, not 1/T) is the same.
- My prediction (d) "unsure" resolved: carry clocks give a T-independent departure, not Born. Predictions (a), (b), (c) held. The caller's "constant set by the tie rule" is only half right: the firing law also sets it (1/2 for exp, 1 for linear q).
- The tower's claim "a race over ticks like 1/T" holds; its form "exp(w/T) - 1" is the redraw law with the exp clock, exact. The tower's "tree of fair bits like 2^-T" was not run: by hand it is the grain of T fair bits (outcome weights are multiples of 2^-T), a rounding, not a race.

## Limits
- Weights tested exhaustively only with denominator 6 (N=2,3,4) plus symbolic N=3; N=2,4 symbolic not done; general N first-order formula is by the N=3 symbolic result plus numerics, not a proof.
- The firing laws are put in (exp from continuous time, or linear): the model has no chance; a per-tick fire chance is the RACE premise (QUA-074).
- T values 24, 72, 300, 4560 are the tower's: the bend at those T is T*dev <= 1/18: 0.0023 at T=24, never compared with measurements.
- Carry-clock race: only 2 and 3 clocks, a few T, finite start grids.
- No Lean: the series expansion needs analysis; the exact redraw law is already TopDown/Quantum/RaceManyOutcomes.win_eq_odds. A short exact Lean statement that would be small: for N=2, the uniform split gives win_1 = q1(1-q2/2)/(q1+q2-q1 q2)-like closed form; not written.

## What it is and is not
It redoes QUA-112 as exact algebra and an exact chain. It does not tie T down, does not derive the firing law, and does not show the race is in the machine.
