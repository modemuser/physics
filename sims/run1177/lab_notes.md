# Run 1177: two tables per cell, charge from the bottom

Task: test the bottom-up model of charge on the lattice. Every cell carries two tables, plus
(tau+, eta+) and minus (tau-, eta-); each is settled ON ITS OWN with the static rule
(a = avg tau; tau = (1-k) a; eta = avg eta + k a), the minus table with k-, the plus with k+.
Nothing passes between them.

## Set-up
Run 1175's lattice: n = 32, cells are the points with all three coordinates of one parity,
the cube's edge (two outermost layers) held at ticks = bits = 0.5 for each table, 10000 steps.
Source: ONE matter cell at the centre with chances k+ and k-.
 (i) neutral k+ = k- = 0.1   (ii) charged k+ = 0.15, k- = 0.05
 (iii) balanced k+ = 0.2, k- = 0 (minus table flat)   (iv) opposite k+ = 0.05, k- = 0.15
 plus one neutral table with k = 0.15 for C1.
All tables are stepped together as one stacked array; each sees only its own k.
Each table's field outside: eta - tau = A/r + B, least squares over the inner cells with
4 <= r <= 10 (the task names 4..10; run 1175 itself fitted 5..10 for its ball r <= 3).
M = A+ + A-, Q = A+ - A-  (u+- = A+-/r = (M +- Q)/2r).
Readings at a cell: ruler (2w+)(2w-), clock (N+ + N-)/2, potential (N- - N+)/2.
Pull per table (run 1175): pull = vec(tau)/avg(tau) - vec(eta)/avg(eta);
a test body (m, q) is pulled by ((m-q)/2) pull+ + ((m+q)/2) pull-, read per unit mass.
Read along the axis (step (2,0,0)), the face diagonal (1,1,0), the body diagonal (1,1,1), 5 <= r <= 10.

## By hand, before the run
The budget tau + eta obeys the plain average rule with edge 1, so it stays 1 everywhere.
Away from the centre both tau and eta are averages of their neighbours; at the centre tau loses
g = k avg tau(centre) and eta gains the same g. So tau = 0.5 - g G, eta = 0.5 + g G with ONE
shape G (the cube's lattice Green's function) for every k; only the amount g depends on k:
   g = 0.5 k / (1 + k avgG(centre)),  avgG(centre) ~ 0.393 (open lattice; the cube lowers it a bit).
In the open lattice G ~ 2/(pi r), so A = 4 g / pi (run 1167/1175: whole heat = pi A/4).
Estimates: A(0.05) ~ 0.0312, A(0.10) ~ 0.0613, A(0.15) ~ 0.0902, A(0.20) ~ 0.1181.
A grows slower than k: a charged body with the same mean k is slightly lighter than a neutral one.
Since the shape is shared, pull+- = -4 g+- vecG / (1 - 4 g+-^2 avgG^2) and A+- is proportional
to g+- (the fit is linear), so pull-(1-ubar-^2) / (pull+(1-ubar+^2)) = A-/A+ exactly, where
ubar = avg(eta) - avg(tau) at the cell. u is below about 0.02 at r >= 5, so the (1-u^2) is ~1e-4.

## Predictions
 C1  A+ of case (ii) equals A of the neutral k = 0.15 table to rounding (|diff| < 1e-14):
     the tables do not see each other and the arithmetic is the same. Likewise case (iv) is
     case (ii) with the tables swapped (A's equal to rounding). A(k) within 5% of the estimates
     above; A-/A+ in case (ii) = 0.346 +- 0.005 (not 1/3); M(ii)/M(i) = 0.991 +- 0.002.
 C2  ruler = (1+u+)(1+u-), clock = (1-u+u-)/((1+u+)(1+u-)), potential = (u+ - u-)/L with
     u+- = (eta-tau) of the cell: identities in the shares when each budget is one. Expect
     max deviation < 1e-12 over all cells 5 <= r <= 10. Not a test of the physics.
     Informative side reading: the same with u+- = A+-/r + B+- from the fit; deviation set by
     the fit's residual, expected below 1e-3 in the ruler.
 C3  Case (ii), at every read cell (8 cells: axis r = 6, 8, 10; face 5.66, 8.49; body 5.20, 6.93, 8.66):
     (a) neutral test body: radial pull r^2 / M = 1 within 8% (run 1175 saw +-7% from the lattice's shape);
     (b) pull(q=+m)/pull(q=-m) = A-/A+ within 0.5%, and with the (1-ubar^2) factors to < 1e-10;
         q=+m weaker than neutral, q=-m stronger at every cell;
     (c) Coulomb's part [pull(q=-m) - pull(q=+m)] r^2 / (2Q) = 1 within 8% (same lattice shape as (a));
         the across-radius part below 1e-10 of the radial (symmetric lines).
 C4  Case (iii): pull on q=+m below 1e-10 of the neutral pull (in fact exactly 0: the flat table's
     vec is a sum of +-0.5 that cancels exactly). Pull on q=-m / neutral pull = 2 to < 1e-12.
 C5  Case (iv): at every read cell pull(q=+m) > pull(neutral) > pull(q=-m) > 0.

## Results
One run, 88 s, log.txt. Budget tau + eta = 1 to 4e-16 in every table.
 C1  HELD. A+ of (ii) minus A of the neutral k = 0.15 table: 0 exactly (the two tables are equal
     cell by cell); (iv) is (ii) with the tables swapped, exactly. A(0.05, 0.10, 0.15, 0.20) =
     0.031230, 0.061393, 0.090544, 0.118732: 1.0004 to 1.0058 of the estimates (5% allowed).
     Whole heat = pi A/4 to 0.15%. A-/A+ in (ii) = 0.34491 (0.346 +- 0.005; not 1/3).
     M(ii)/M(i) = 0.99175 (0.991 +- 0.002): with the same mean k the charged body is 0.8% lighter.
     M(i) = 0.122787; M(ii) = 0.121774, Q(ii) = +0.059314; M(iii) = Q(iii) = 0.118732.
 C2  HELD as identities: ruler, clock and potential agree with the charged solution in u+- = (eta-tau)
     of the cell to 6e-16 at all 930 cells 5 <= r <= 10, in every case. Side reading with u+- from the
     fit A/r + B: ruler 4.0e-4, clock 3.9e-4, potential 1.8e-4 (3.7e-4 in (iii)) max deviation (< 1e-3).
 C3a FAILED its tolerance at one of 8 cells. Neutral pull r^2/M in case (ii): axis 0.928, 0.981, 1.057;
     face 1.041, 1.005; body 1.118 (r = 5.20), 1.052, 1.012. Mean 1.014; the body-diagonal cell at
     r = 5.20 is 11.8% off (8% allowed), the rest within 7.2%. The same numbers to four figures
     appear in every case: they are the lattice's own shape G (one cell, cube edge), not the charge.
 C3b HELD. pull(q=+m)/pull(q=-m) = 0.34487 to 0.34491 against A-/A+ = 0.34491 (within 0.01%);
     with the (1 - ubar^2) factors the difference is below 1.5e-13 at every cell. q=+m is pulled
     0.513 of neutral, q=-m 1.487 of neutral, at every cell.
 C3c FAILED at the same cell, for the same reason: [pull(-m) - pull(+m)] r^2/(2Q) = 0.928 to 1.118,
     equal to the neutral reading to 1e-4 (Coulomb's part has the same 1/r^2 shape as Newton's).
     Across the radius: below 7e-14 of the radial (held; by the symmetry of these lines).
 C4  HELD. Case (iii): pull on q=+m is 0 exactly at every cell; on q=-m it is 2 x neutral exactly
     (6.123736e-3 against 3.061868e-3 at r = 6).
 C5  HELD. Case (iv): pull(q=+m) = 1.487 x neutral, pull(q=-m) = 0.513 x neutral, at every cell;
     the ordering +m > neutral > -m > 0 holds everywhere.
What is identity and what is measured: C1, C2, C3b, C4, C5 follow from the rule's linearity
(one shape G for every k, only the amount g(k) differs) and are exact up to rounding. The one
measured law is that the shape's pull goes as 1/r^2 at r = 5..10, within 12% (C3a, C3c).

## Limits
 - One lattice, n = 32, the cube's edge held at 14 cells from the centre; the 1/r^2 reading carries
   the edge and the lattice's direction dependence (+-12% at r near 5, as in run 1175's +-7%).
 - One matter cell as source; a point test body read at single cells on three lines only.
 - Settled fields only; nothing in time; the test body's pull is a reading, not a body run forward.
 - The rule for combining the two tables' pulls with weights (m -+ q)/2 is the model's, not derived here.
