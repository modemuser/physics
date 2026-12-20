# Run 2288: the lens array: weigh the screen's ladder smoothly instead of by a sharp window
Searched: registry "lenticular", "lens array", "lens", "magnification", "golden nesting" (nothing on a lens array;
CRY-1887 the smeared holons; WAL-127 "the lens" is a different object); runs 2272 (sharp window, cutoff), 2285 (two
Higgs families two golden layers apart), 2287.
Tested: each mass corner's Higgs root has a hidden length; weigh it by a lens profile of r = s |hidden| / R
(R = 1.0233 the decagon's circumradius, s = phi^-n the layer): fish-eye w = 4 / (1 + r^2)^2 (stereographic) and
Mercator w = sech^2 r; both, no choice. Old labels: the Higgs roots of each copy pair; tick frame: the two families.
Then the mass matrices weighed, singular values per layer.
Predictions: tick frame: levels stay close (each level uses both families). Old labels: if copy pairs' Higgs roots have
different hidden lengths, the lens gives a geometric ladder between generations; if all equal, no hierarchy.

## Results (`out.txt`, ~2 min)
- Old labels: each pair of copies is joined by one neutral Higgs root, on a golden ladder of depths in the hidden plane
  (units of R): 2-4: 0 (on the screen), 1-2: 1/phi^2, 1-4, 2-3, 3-4: 1/phi, 1-3: 1 (the window's edge).
- One-day first-order links by end level: the 2-4 link is one level and coherent (amplitude 5 one way, 3 the other);
  every other link is +-1 on one to three levels.
- Weighed by the lens (r = depth x phi^-n), the 4 x 4 mass matrix of the copies has two heavy and two light states:
  the heavy pair mixes copies 2 and 4 through the on-screen Higgs (weight never suppressed: singular values -> 5 w(0)
  and 3 w(0), ratio 5 : 3); the light pair (copies 1 and 3) reaches the others only through deeper Higgs roots and falls
  with the layer: fish-eye phi^4 per layer (a geometric ladder: 2.46e-3 -> 5.4e-5 over two layers = phi^8);
  Mercator faster than any power (sech^2 cliff).
  Fish-eye, marked over levels: n = 0: 52 : 33 : 3.7 : 1; n = -1: 216 : 134 : 5.3 : 1; n = -2: 1280 : 771 : 6.3 : 1;
  deeper: the light pair becomes degenerate.
- Prediction HELD: the copies' Higgs roots sit at different depths, and the lens turns that into a hierarchy.
## Standing
First mechanism in this series that makes large mass ratios without a number put in for them: the lens weighs the
screen's golden ladder (fish-eye: phi^4 a layer). Put in: the lens profile (two shown, fish-eye gives the ladder,
Mercator a cliff) and the layer n at which it is read (a dial until something fixes it). The pattern (two heavy at
5 : 3, two light) is not the leptons' (tau : mu : e = 3477 : 207 : 1). One golden layer, phi^4 = 6.85, is close to
lambda_12^8 = 6.40 (a guide only).

## SLIP (found in run 2294, 12 Dec)
The old-label links were keyed by the pair of copies, so where several Higgs roots join the same pair only the last was
kept: 12 terms instead of 26 (links 1-4, 2-3, 3-2, 3-4, 4-1, 4-3 have three roots each, 2-4 and 4-2 two, all at one
depth). Corrected numbers in sims/run2294/out_slip_check.txt and run 2294's notes. The tick-frame runs (2292, 2293) are
not affected.
