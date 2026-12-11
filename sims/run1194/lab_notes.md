# Run 1194: chi that sit on lines; how many readings are free

23 Nov 2026. Adopted today: what is on a link is a chi of
determinant nothing; a chi of the cell is two of them on one line (forward f, back b; chi =
(f + b; (f - b) m), m the line's direction). So a chi on a line has two numbers, not four.

## By hand, before the run
n lines carry 2n amounts and have n(n-1)/2 links (and as many meetings) among their chi. The two
counts are equal only at n = 5: ten and ten.

## Prediction
 A1  Lines in general directions: every link among the lines' chi is free up to five lines, ten
     at five; at six only twelve of fifteen.
 A2  The lattice's four lines: six of six.

## Set-up
Random unit directions, random amounts between 0.3 and 1; slopes of all links (det of the
difference) and of all meetings (t_a t_b - x_a.x_b) in the 2n amounts by differences; rank.
Named nets: the lattice's four lines; three axes; six face diagonals; the fourteen links' seven.

## Results
 A1  HELD for the meetings: free 1, 3, 6, 10, 12, 14, 16 for n = 2..8: all up to five, 2n after.
     FAILED for the links: free 1, 3, 6, 9, 11, 13, 15: at five only nine, and from five on one
     fewer than the amounts. Reason found by hand afterwards: a link is a difference and does not
     change when the same amount is added to every link (Lean: `link_blind_to_even_share`).
 A2  HELD: six links and six meetings free of eight amounts.
 Six face diagonals: 12 meetings free of 15. The fourteen links' seven lines: 14 of 21.

## What it says
For chi on lines the readings to use are the meetings. Up to five lines every meeting is free;
at five the ten meetings and the ten amounts are as many as each other (slopes of full rank at a
random point). Limits: rank at random points, not a proof; "fix each other" only nearby.
