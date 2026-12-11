# Run 1319: check of the heat per firing h(p) = 2 H2(p) - H2((1-p)^2) (box of run 1318)

## Searched first
registry find / run1318 notes, records WAL-142, BOT-181, COS-021, COS-026, BOT-126, BOT-282, STA-020; Lean TopDown/Horizon/GateHeat (no entropy definitions there), TopDown/Horizon/BinomialEntropy, Mathlib binEntropy. Name `HeatPerBit` and run1319 were free.

## Tested
Exact (sympy): h(2/3) = 4/3; h(1/2) = (3/4) log2 3; h'(2/3) = 0 from the closed form
h'(p)/2 ln2 = (2p-1) ln(1-p) - p ln p + (1-p) ln(2-p) = g(p); sign of g on a fine rational grid; second derivative of g negative.

## Predicted before
h(2/3) = 4/3 exactly; h'(2/3) = 0 exactly; g > 0 on (0, 2/3), g < 0 on (2/3, 1), at every grid point; g'' < 0 everywhere (g concave); no other stationary point.

## Results (check.py, sympy 1.14 and mpmath 40 digits; out.txt)
h(2/3) = 4/3 exact (sympy); h(1/2) = 3 ln3/(4 ln2) = 1.18872...; h'(2/3) = 0 exact; h' ln2 / 2 = g confirmed to 1e-165 at seven rationals; g'' = (3p - 4) / (p (p^4 - 6p^3 + 13p^2 - 12p + 4)), negative on (0,1) (the quartic is (1-p)^2 (p^2... ) positive, checked on the grid); g > 0 on all grid points below 2/3 and g < 0 above, N = 2000, no violation; grid max of h is 1.33333316 at 1333/2000.
All predictions held. Slips: none in the numbers. (My first Lean plan used 1/2 and 2/3 as the two anchors; concavity alone cannot give g > 0 left of 1/2 that way, so the left end point p = 0, where g = ln 2, was used instead.)
Limit: the grid is a check only; the proof is in Lean (TopDown/Horizon/HeatPerBit.lean, for all real p).
