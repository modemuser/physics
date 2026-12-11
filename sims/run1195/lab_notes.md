# Run 1195: two tables on n lines; the cross meetings

24 Nov 2026. With two tables a line carries two chi (one a table),
so a cell of n lines has 2n chi and 4n amounts. Things of one table do not meet (adopted), so
the readings are the cross meetings M[k,l]: plus on line k with minus on line l; n^2 of them.

## By hand, before the run
n^2 = 4n only at n = 4: sixteen and sixteen; four lines are the lattice's eight links. A table
of n by n meetings has a part even under swapping the tables (n(n+1)/2) and an odd part
(n(n-1)/2): for four lines ten and six.

## Predictions
 B1  Lines in general directions: every cross meeting free up to four lines, sixteen at four,
     4n after.
 B2  The lattice's four lines: sixteen of sixteen.
 B3  At four lines the even part has ten free entries, the odd part six.

## Set-up
Random directions and amounts; slopes of the readings in the 4n amounts by differences; rank.
Also with budget one for every chi (2n amounts).

## Results
 B1  FAILED from four lines on: free 1, 4, 9, 14, 18, 22, 26 for n = 1..7: all up to three,
     then 4n - 2. At four lines fourteen of sixteen.
 B2  FAILED the same way: fourteen of sixteen.
 B3  HELD: even ten of ten, odd six of six, each on its own (general lines and the lattice's).
 Reason for the two missing, found by hand afterwards and now in Lean (`blind_rescalings`): the
 cross meetings do not change when one table's tickings are scaled up and the other's down, nor
 when the same is done to the direction parts. So two relations tie the even and odd parts.
 With budget one for every chi: free 2n - 1.

## What it says
The count of chi in a cell is lines times tables. Two tables on four lines: sixteen cross
meetings, ten even and six odd, fourteen free together. Limits: ranks at random points.
