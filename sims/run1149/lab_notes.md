# Run 1149: why a cell's six numbers do not care about the link rule

Run 1148: single gaps differ by 58% between link rules, the cell's six numbers
T^ab = - sum_d eps_d d^a d^b / l_d do not.

## The reason, by hand, before the run
A cell of the cubic lattice cut into solids has seven kinds of link. A ruler (a table h_ab in three directions)
has six entries and sets the seven squared lengths by sigma_d = h_ab d^a d^b. So of the seven numbers six are a
ruler and ONE is not: the body diagonal against the rest,
   m = sigma_111 - (sigma_110 + sigma_011 + sigma_101) + (sigma_100 + sigma_010 + sigma_001),
which is zero for every ruler. (The cube's own "last link that can disagree".)
The gaps are the slopes of S = sum(gap x length) in the lengths: dS/d sigma_d = eps_d / (2 l_d). How the gaps
answer a change of the lengths is therefore a table of second slopes, H, and it is symmetric.
A uniform change of ruler leaves flat space flat: H sends the six ruler directions to zero.
A symmetric table that sends six directions to zero can only produce things with no part along those six.
So ANY change of the link lengths, alike from cell to cell, changes eps_d / l_d only in the seventh direction,
and sum_d (eps_d / l_d) d^a d^b, the cell's six numbers, is untouched. A link rule's error is such a change, to
leading order. That is the cancellation.

## Predictions (uniform changes of the seven squared lengths on the flat lattice, by finite differences)
V1. The 7 x 7 table H = d(eps_d / 2 l_d) / d sigma_d' is symmetric (to 1e-6 of its largest entry).
V2. It sends each of the six ruler directions d^a d^b to zero (to 1e-6).
V3. It has rank one: one number that is not zero, in the direction m.
V4. So for a change in the seventh direction the gaps are not zero, but sum eps_d d^a d^b / l_d and
    sum eps_d l_d both are (to 1e-6 of the gaps' size).

## Results (why1149.py; CellReading.lean)
V1. Held: H symmetric to 1.6e-10 of its largest entry (0.5).
V2. Held: H on the six ruler directions: 2.7e-10.
V3. Held: singular values (1, 0, 0, 0, 0, 0, 0): rank one; the one direction is m (to 1.4e-11).
V4. Held: a change of 1e-3 along m gives gaps of 7e-3 to 1.2e-2 of either sign, while the cell's six numbers and
    the sum of gap x length are 1e-3 of that size (second order in the change; zero at first).
Lean: cube_diagonal (the seventh number: body diagonal against the six), symmetric_kills_kernel.

## What it means
A cell's seven kinds of link are a ruler (six) and one number that no ruler has. Errors of a link rule go, to
leading order, into the gaps only through that seventh number, and the cell's six numbers are exactly the part
that does not contain it. The reason is that the gaps are slopes of one quantity, so their answer to a change
is a symmetric table, and that table gives nothing for a change of ruler.
Limits: shown for changes alike from cell to cell on the flat lattice (leading order). That H is symmetric and
kills ruler directions is computed, not Lean; the Lean part is the algebra.
