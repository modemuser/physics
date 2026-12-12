# Run 2289: the observer sees the average of the lens's layers
Searched: run 2288 (lens weights per golden layer; the layer a dial). Rule followed: take either the obvious choice or all of them: the average.
Tested: the copies' 4 x 4 mass matrix (run 2288's one-day links, marked over levels) with each link weighed by the lens
averaged over layers: (a) uniform over the layers n = 0 .. -N, N = 1 .. 300; (b) scale-free, int_1^inf w(d s) ds/s,
closed form for the fish-eye 2[ln((1 + d^2)/d^2) - 1/(1 + d^2)], the on-screen link (d = 0) cut at N layers.
Fish-eye and Mercator.
Prediction: averaging turns the geometric ladder into a linear one: the heavy pair (on-screen link) grows like N, the
light pair stays finite; ratios ~ N, not phi^(4N).

## Results (`out.txt`; first pass had a slip: the on-screen link's depth was a 1e-17 rounding, which phi^120 blew up;
## redone with depth exactly 0)
- Prediction HELD: the average over layers turns the geometric ladder into a linear one. The heavy pair stays 5 w : 3 w
  (copies 2-4), the light pair (copies 1, 3) falls like 1/N and turns degenerate; heavy/light ~ c N with
  c -> 10.4 (fish-eye, uniform), 6.15 (Mercator, uniform), 17.8 (fish-eye, scale-free, closed form).
  E.g. fish-eye uniform: N = 30: 358 : 215 : 1.13 : 1; N = 60: 662 : 397 : 1.06 : 1; N = 240: 2500 : 1500 : 1.01 : 1.
- Scale-free fish-eye weights by depth: phi^-2: 2.377, phi^-1: 1.125, 1: 0.386 (and log-infinite at 0).
## Verdict
Seen as an average, the lens gives a hierarchy linear in the number of layers, not exponential: it cannot make 10^22
(that would need ~10^21 layers), and its pattern (two heavy at 5 : 3, two light and degenerate) is not the leptons'.
The overall scale still rests on lambda_12^-(240 - 18); what the lens adds is the split between copies.

## SLIP (found in run 2294, 12 Dec)
The old-label links were keyed by the pair of copies, so where several Higgs roots join the same pair only the last was
kept: 12 terms instead of 26 (links 1-4, 2-3, 3-2, 3-4, 4-1, 4-3 have three roots each, 2-4 and 4-2 two, all at one
depth). Corrected numbers in sims/run2294/out_slip_check.txt and run 2294's notes. The tick-frame runs (2292, 2293) are
not affected.
