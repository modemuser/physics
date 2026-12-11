# Run 1756: can a 1 stay a 1? The window over which a place counts

(Coordinator, 2 Dec. Folder checked free by `ls`. Not Lean. Exact sums, no Monte Carlo.)

## Why

If no 1 is ever unwritten, a field can only fade by being outnumbered: the share is a mean, and the question is over how many ticks.

## Searched first
`registry.py find` "dark hole", "window mean share memory"; `seen.py` "places removed after a day", "never black horizon not reached"; a pattern search of all records for window / forget / after a day.
Found: run 1686 (CRY-662) already has the static half: places born at BB events (rate w^2) and removed on a share-independent clock (a fixed window W, or a constant hazard) number W w^2, relative (2w)^2 exactly; death tied to the shares gives other laws. The same run gives the exact finite-W wait per place 1/(2 a w E[1/max(L,1)]), L ~ Bin(W, w^2), with relative correction (1 - w^2)/(W w^2).
BOT-145/146: "the stream forgets in the mean" is a named assumption of the old map (gates; parked).
Not found: any test of a moving source, of the whole history as the window, or of the day of 30 as the window.

## Tested
A. Whole history against a fixed window when a source sits for t0 ticks and leaves: the excess of places left behind.
B. The exact finite-W redshift: the series in u of the per-place wait relative to empty space at the same W, for W = 24, 30, 720, 900 and large W. Limit (1+u)/(1-u) = 1 + 2u + 2u^2.
C. The lag: a fixed window follows its source W/2 ticks late.

## Predictions (before running)
P1. Whole history: the excess left behind is (4w^2 - 1) t0/t, falling as 1/t and never gone; a fixed window: gone exactly W ticks after the source leaves. No 1 becomes a 0 in either.
P2. First-order coefficient c1(W) = 2 + 8/W + O(1/W^2) (from the Jensen bias, d/du of (1/w^2 - 1)/W at w = 1/2 is -8/W, entering inverted). So the day of 30 taken as the window in ticks gives c1 about 2.27: a redshift 13 percent too large. I expect the day of 30 in ticks to FAIL as the window, and any window to need many places.
P3. No tension between B and C: B wants W large in ticks, C wants W small against the times bodies move in; both hold for any W between about 1e5 ticks and far below a second (a guide from measured redshift, not a result).

## Results (run.py, exact binomial sums, 60 digits)
A. As predicted: history leaves (4w^2 - 1) t0/t (0.69, 0.345, 0.069, 6.9e-4, 6.9e-7 at t = 1e3 ... 1e9 for w = 0.65, t0 = 1000); a window of 30 or 900 is at 0 once t - t0 >= W. No rule unwrites a one in either.
B. c1(W), c2(W): 8: 1.456, 3.178; 24: 2.527, 2.641; 30: 2.427, 2.183; 64: 2.151, 2.043; 240: 2.035, 2.016; 720: 2.0113, 2.0055; 900: 2.0090, 2.0044; 4096: 2.0020, 2.0010; 20000: 2.0004, 2.0002. W (c1 - 2) -> 8. Link time's first coefficient: 4.427 at W = 30, 4.009 at 900 (limit 4).
C. By hand: a window's count is the mean of the last W ticks, so it trails a changing source by W/2 ticks.

## Failed predictions, slips, limits
- P2 half failed: the leading term 8/W gives 2.27 at W = 30; the exact value is 2.427 (21 percent above 2, not 13), and at W = 8 the coefficient falls below 2 (max(L, 1): the floor of one place).
- P1, P3 held.
- Limits: one place's count only; the spreading of the field from a moving source was not run. The shares are put in, the window is share-independent (CRY-662). The bound 'above about 1e5 ticks' uses a measured redshift as a guide.
- Reading: the tower's premises already say a one is never unwritten; this run shows the working process needs no such step, needs a window, and that the window is not the day of 30 in ticks.

## Windows up the tower (2 Dec; windows.py)
c1: 30: 2.4272 (21.4% off); 120: 2.0730 (3.65%); 900: 2.0090 (0.45%); 1800: about 2.0045 (0.22%, from 8/W); 3600: 2.0022; 27000: 2.0003. Lead CRY-768.
