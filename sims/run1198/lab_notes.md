# Run 1198: the pull per line, from scattering under a field at rest

24 Nov 2026.

## Set-up
Two fields scatter by R1 on the lattice's eight links from the halves of run 1197: bits om and
ticks al = 1 - om, both the mean of their neighbours. One cell inside a block of 30^3, 8 ticks.
Per line: ticking = sum of the two halves, direction = their difference.

## Predictions
 P1 direction gains (behind - ahead)/2 per tick; over the ticking: minus the slope of ln V.
 P2 the cell's direction gains -(n/3) grad V (links of length 1); ticking kept.
 P3 ticks' gain of speed less bits' = minus the slope of ln N along the line, N = al/om.
 P4 a straight line, no tanh.     P5 no whole tick with direction nothing.

## Results: all HELD
 P5 direction at ticks 0..3: 1, 3, 5, 7 quarters of the difference.
 P1 gain exact (6e-16); speed gain against -slope of ln om to 2e-4 .. 7e-3 (second slopes).
 P2 [-0.0152 0.0108 -0.0088] both ways; ticking gain 0.
 P3 e.g. line 0: 1.425629e-02 against 1.425491e-02 (1 in 10^4), drifting to 1.428e-02 by tick 8.
 P4 0.0071, 0.0214, 0.0356, ... 0.1213: equal steps.

## Limits
Bits and ticks each going both ways on a line is not the adopted picture. Low speed only.
