# run1376: lining up through the slabs (exact Python, no Lean)

## Searched first
`registry.py find lining slabs aligned` (CRY-223 holds it, open); `find projector hub aim` (CRY-021, CRY-020 beside it);
`find clocks 360 day` (CRY-218: side by side the storeys' turns come round in 360; 120 for all but storey 7).
`seen.py line through slabs`, `seen.py chain storeys sharp`: nothing that tests lining up. Read CRY-223, 021, 117, 218, 214.
Our picture (primary source, CRY-223).
Every form below is a GUESS at our picture, not our words.

## Tested
A: roots whose cut-offs (c1..cn,0..0) are all roots (strict: all eight; weak: every cut-off from the first node on, nought allowed before).
B: chains r1..r8, r_n in slab n, with r_(n+1) - r_n a root; variants (sum a root, either, in storey n, step root using node n+1).
C: pointers p_n in storey n turned by T_n^t; lined up when p_n(t) = cut-off at n of p_(n+1)(t) for all n (the storeys' parts fit into one root of the roof); ticks 0..359.
D: a literal straight line: collinear, evenly spaced, partial sums; the values of the hub's direction h and the day's shift beta per slab.

## Predicted before (saved before the first real run)
1. B (difference a root): ZERO full chains, because nodes 1 and 2 are not joined (roots of slab 1 and slab 2 are orthogonal, so their difference and sum have square 4, not 2). Same for sum / either.
2. A: a small family (some tens of the 240), mostly low slabs and the top slab; matter roots mostly absent from the strict form. Not one of each kind.
3. C: lined up at t = 0 and 360 only for most starts; the set of sharp ticks differs from start to start; a clean common period (30, 120) is NOT expected, except that the beat 0, 120, 240 may show for lower-slab-only lining (storeys 1 to 5 come round in 120).
4. D: no three distinct roots are collinear (a line meets a sphere in at most 2 points), so evenly spaced / collinear is impossible for more than two; the partial-sums form needs parallel roots, impossible across slabs. h and beta values per slab are not an even run.
5. Overall: no form gives his picture cleanly; the most likely to give anything is Form A with C.

## Results (computed, exact; results.json, results_extra.json, results_extra2.json)
Turn orders on all 240: 2,2,6,5,8,12,18,30 (as CRY-117). T_n keeps storey n in itself (all 8); it does not keep slab n from slab 3 on (leaks 0,0,2,6,12,20,32,54).
A: strict 14, weak 68 of 240 (by slab 2,2,4,8,10,12,14,16; 36 matter: u,d,e^c,nu^c of copies 1,0,0; 1,1,0; 1,1,1 and mirrors; no coltrip, no weakpair, no e, nu, u^c, d^c). All 68 are straight strings of the diagram with coefficients 1 (72 such strings; 4 cut by the node order).
B: slab 1 to 8, step a root (or a sum, or either): 0 chains (slab 1 to 2 and 2 to 3 all orthogonal). From slab 3: 221184 (difference), 221184 (sum), 7077888 (either); roof roots reached 112 of 114 (not +/-theta).
C: 68 starts, 6 sharp sets; 48 only tick 0; 6 at 0 and 180; 4 at 0,1; 4 at 0,359; 4 every 45; 2 every 15. None outside the family is ever lined up (0 of 172). 3000 random pointer sets: never.
C2: 221184 chains, 3185 sharp sets, 127962 only tick 0; ticks 60 and 180 never; 120 and 240 never together; tick 1 for 27716.
D: no three collinear; no even run over all eight slabs for h or beta; longest h run 6 slabs, beta 7; hub staircase 648 choices, 288 as chains, ending on six quarks of one copy.

## Slips
beta range in D first -2..2 (rerun with -6..6); two failed sed edits (macOS); a pkill ended two of my own monitors; run_extra.py and run_extra2.py were written after seeing D and C2 (not predicted).

## Limits
Pointers are in storeys (slabs are not kept by the turns); lining is the cut-off form only (C) or pair = 1 (C2). The nine mirrors and the frame count were not used. Failed predictions: A mostly high slabs and matter present (predicted otherwise); B's chains exist from slab 3; the 120 beat does not appear.

## What it is and is not
Exploring: four guesses at our picture, not our words. Nothing adopted, nothing proven in Lean, no name falls out. Leads, not results: whole-at-every-floor = straight strings of the diagram; the hub staircase ending on six quarks of one copy; leak counts equal the previous slab's size for n = 5 to 8.
