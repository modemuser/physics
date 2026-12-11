# Run 1166: membranes are not real; they nest



## By hand, before the run
What this could settle: the share k, which the membrane still had as a number put in.
 - If a membrane can be drawn anywhere, a matter cell with k < 1 is a membrane drawn LARGER
   than the wall inside it: a cell of our lattice round a wall that reads everything but is
   b times smaller than the cell.
 - Paper one: round one matter cell the strength is Q = 2/(G0 + 1/k - 1), G0 the expected
   number of visits to the start (U = Q G, and alpha on the matter cell). For a wall that reads
   everything Q1 = 2/G0. The far field is the strength times the size of the cell. The same body
   drawn in cells b times larger has to show the strength Q1/b. So
          1/k - 1 = G0 (b - 1),        k = 1/(1 + G0 (b - 1)).
   The share k is a ratio of two sizes: the cell we drew over the wall inside it.
 - Drawing again, c times larger: 1/k' - 1 = c (1/k - 1) + G0 (c - 1). Two drawings in a row
   are one drawing by the product. Matter looks weaker cell by cell the coarser it is drawn;
   its far field does not change.
 - That the wall is one-way is not a new thing put in: a cell that marks every tick shows all
   bits whatever arrives, and that is "a mark is not undone".

## Set-up
Run 1158's lattice (32^3, far level held at the edge), statics, one matter cell.
 A  Measure the heat with k = 1; G0 = 1/heat (heat = Q/2). Then k from the formula for
    b = 2, 3, 5, 10: heat against the heat at k = 1.
 B  Draw twice: from k for b = 2, draw 3 times larger with the second formula: heat against
    the heat at k = 1 should be 1/6.
 C  A membrane drawn in plain space: two matter cells with k = 0.5, four cells apart. Hold the
    cells of the shell 5 < r <= 7 at what they show, take the matter out, settle again: the
    outside is as before. (This must hold: a held shell two cells thick cannot be crossed.)

## Predictions
 R1  A: heat ratios 1/2, 1/3, 1/5, 1/10 to 1e-8.
 R2  B: 1/6 to 1e-8.
 R3  C: outside unchanged to 1e-10; inside, with the matter out, the field is flat between the
     shell's values (no source), differing from before by more than 10% of the field there.

## Results
 R1  FAILED as stated. Heat ratios 0.3333333333, 0.2000000000, 0.1111111111, 0.0526315789:
     1/3, 1/5, 1/9, 1/19, that is 1/(2b - 1), not 1/b. My G0 was wrong by a factor 2: I took
     G0 = 1/heat, but the law is 1/heat = 2/k + const, so the number in the formula is 1/(2 h1).
     Corrected: 1/k - 1 = (b - 1)/(2 h1). The run's shares are then those for b = 3, 5, 9, 19 and
     their heats are h1/b to ten figures. Proven (Membrane.share_is_scale); not rerun.
 R2  FAILED as stated, same slip: 0.0909090909 = 1/11. With the corrected law the two drawings
     are 3 then 11/3, product 11: consistent.
 R3  HELD. Outside change exactly 0; inside changes by 0.53 where the field was up to 0.59.
h1 = 0.3693971826 on this lattice (held edge at 14 cells), so 1/(2 h1) = 1.3536.
Limits: far field only; one lattice; the law uses paper one's two statements about a matter cell.
