# Run 1162: does the matter's chi swell like every cell?

Adopt size = k; "keep digging ... pulling ropes". Open from the last turn: why is the
matter's pair not boosted with the rest?

## By hand, before the run
It may be that it IS boosted with the rest and I had it backwards. The swelling rule (every tick
marked with chance h, every thing brings one new tick with chance h) boosts a pair of counts.
Apply it to the matter's own pair as to every cell's. Then the product of the two pairs,
tau m_tau - eta m_eta, does not change (both boosted alike), and the forced heat is that product
over the budget of the cell. Nothing special is asked of matter: no frame, no B0, no memory of
the ticks that were there. The matter's pair starts as (k, 0) and gains bits.
Read in words: the heat is meetings of the matter's ticks with the cell's ticks, less meetings
of its bits with the cell's bits, for each thing in the cell.

## Set-up
Run 1158's lattice (32^3, one matter cell with k = 0.5, handshake hop, boost h = 0.005 a step,
400 steps). The matter's pair (m_tau, m_eta) starts at (k, 0). Each step:
  heat = (a_tau m_tau - a_eta m_eta) / (tau + eta)     a = what arrives, tau + eta the cell's budget
  then the cell's counts and the matter's pair are both boosted by h.
Against it: the matter's pair left at (k, 0).

## Predictions
 X1  Matter's pair boosted with the rest: eta^2 - tau^2 kept to 1e-12 of its largest in every
     inner cell, clock on (N0 + v)/(1 + v N0) to 1e-12, bits made at one rate to 1e-10.
 X2  Matter's pair left at (k, 0): fails; eta^2 - tau^2 near the matter changes by more than 10%.
 X3  In X1 the matter's pair ends as k (cosh phi, sinh phi) with phi = 2: bits over ticks
     tanh 2 = 0.9640, and its size stays k to rounding.

## Results
 X1  HELD. eta^2 - tau^2 kept to 9.5e-14; clock to 2.0e-15; rate of making bits to 2.3e-13.
 X2  HELD. Pair left at (k, 0): eta^2 - tau^2 near the matter x 2.54; clock off by 0.21.
 X3  HELD. Bits over ticks 0.964028 = tanh 2; size 0.5 to 12 figures.
So "why is the matter's pair not boosted with the rest" was the wrong question: it is.
Open: why meetings of bits with bits take heat away. Limits: one lattice, one body, boosted world.
