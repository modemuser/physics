# Run 1197: the halves from scattering; is a fixed recombination of the ten Einstein's ten?

24 Nov 2026.

## By hand, before
Link rule A(t+1) = V(y) - B(t), B(t+1) = V(x) - A(t). For V kept: A(t) = (V_x+V_y)/4 + (t/2)(V_y-V_x).

## Predictions
 H1  at t = 0 the halves are the mean of the link's ends: run 1196's reading with half the slope.
 H2  the cells' field stays, the links change each tick.
 R1  stress of the two tables: from the tickings yes, from whole chi no (lattice term).
 R2  1 - u+u-: yes.   R3  clock, ruler from whole chi: no.   R4  from halves one by one: ruler yes.

## Results
 H1, H2 HELD: field kept and links on the formula to 1e-16 over 8 ticks (scatter1197.py; block of
     28^3, inside the part the edge has not reached). My third printed check there is wrong (for
     one field the difference of the halves grows with the slope, not the sum).
 R1  HELD: tickings 2e-5 left, whole chi 52% left.  R2 HELD (2e-6).
 R3  HELD: 20% left.   R4 HELD: ruler and u+ + u- to 2e-9 from the halves; clock 4%, squares 2-6%
     left (not linear in meetings).
 First fit (a = 0.05, bodies as near as 1): 5% left where it should be exact; bodies kept 3..6
 away and a = 0.02 in the second.

## Limits
Fits are least squares over random cells; "there" means to the cell-size terms. Bits and ticks
are each taken to scatter by R1.
