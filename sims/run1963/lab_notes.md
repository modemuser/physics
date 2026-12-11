# Run 1963: amounts on all ten neutral lepton-doublet roots at once: the whole table of masses

Files: `run.py`, `out.txt`. Exact: integers, Fractions, sympy. Tick's-frame labels, the standard order. Two hands (CRY-1186).
Preamble, sign cocycle and the way states are taken out are run 1959's; the ten roots and Petersen's relation are run 1962's.
No record written, nothing committed.

## Searched first
`registry.py find Higgs neutrino amounts ten roots` (125 records at half; nearest CRY-846: amounts on Higgs-shaped roots of the family
triangle and quark mixing, old map's hop weighting, not the bracket's tables), `registry.py find Koide circulant generations split`,
`seen.py Schur left-over mover second order`, `seen.py hypercharge lift 5/6`. On file and used: CRY-1622 (places, the join rule, the
left-overs and the mover 4 to X), CRY-1624, CRY-1625 (five chi; kind = number met), CRY-1626 (up type: antisymmetric at every order,
(r, r, 0), y lifts with 5/6), CRY-1627 (ten roots, one kind, Petersen), CRY-1186 (one multiplet: nothing; two hands), CRY-1114,
CRY-1168 (rank at most 2 on a triple), CRY-1575, CRY-1578 (day counts), CRY-1576 (the Z's count 3 + 6 + 1), CRY-1573.
Not found on file: the lepton and down-type tables with more than one amount; a relation between the up-type and the down-type
tables; the neutral table. Name `sims/run1963` was free.

## Predicted (written before the run)
The brief's:
P1. Amount on {4, X} only: three charged leptons of equal mass, three down type of equal mass, up type zero.
P2. Amounts a, b, c on {2,3}, {1,3}, {1,2} do not enter the lepton or down table of the three generations at first order; they enter
the up-type table and joins between a generation state and a left-over; a splitting of the three only at second order, of the form
(amount)^2 v / M, different for the three.
P3. Equal amounts on all ten: nothing singles out three; give the spectrum.
P4. v on {4, X} and w on {1, 2} both large: say what is light and how many neutral doublet members stay light.
Mine, by hand from the join rule (ten at k, five-bar on {i, j}, amount on the remaining pair), before any code:
Q1. P2 will FAIL in both halves. The amount a on {2,3} joins the ten at 1 with the five-bar on {4, X}, which the mover 4 to X does
not pair (it has product 0 with it). So a, b, c enter at first order through that one column, and the left-overs made heavy by M are
joined only among themselves: the correction through M is exactly nought. Expected masses of the three: (v, v, sqrt(v^2 + a^2 + b^2 + c^2)),
the heavier one being the ten (a, b, c)/r; without the column on {4, X}: (v, v, v) at every order.
Q2. For any ten amounts, written as an antisymmetric 5 x 5 table A over the places, the lepton and the down-type table E (5 tens by
10 five-bars) obeys E E^T = S - A A^T with S the sum of the ten squared amounts; so with s1 >= s2 the two skew values of A the five
tens have masses sqrt(s1^2 + s2^2), s1, s1, s2, s2, and with the opposite roots carrying the same amounts the up type has s1, s1, s2, s2, 0
on the SAME tens in the other order: (up)^2 + (down)^2 = S ten by ten.
Q3. P3: with equal sizes the spectrum depends on the signs of the amounts (only S = 10 is fixed); a sign pattern in which the five
places are alike gives s1/s2 = 2 + sqrt5.
Q4. P4: {4,X} and {1,2} are disjoint, so the table is already in its normal form: ten at 3 gets sqrt(v^2 + w^2), tens at 1, 2 get v,
tens at 4, X get w. Neutral side: guess 3 + 1 light with v alone and M (the three on the triangle and the root itself).
Q5. An amount on b alone ties every root to its own opposite with |f|/6 = the number of the five it meets over six (the chi: 6);
it is not by itself a term of Q_k with u^c_k.

## Tested
0 the sectors (lepton 15 x 15, down 15 x 15 a colour, up 10 x 10 a colour, neutral 40 x 40). 1 the complete tables with 40 symbols
(h on each of the ten, k on each opposite, m on each mover); the 5 x 10 table E and the 5 x 5 up-type table. 2 P1. 3 P2 with the
left-overs taken out exactly (Schur complement), and the same with the twelve movers between places 1, 2, 3 and 4, X. 4 P3, all 1024
patterns of signs. 5 P4; two amounts on pairs sharing a place. 6 the neutral table in twelve cases. 7 the five chi; an amount y on b.
8 natural choices against Koide's form (a GUIDE). 9 hostile check. Run time 67 s.

## Results (out.txt). All computed exactly; nothing in Lean.
STRUCTURE
- The 40 neutral colourless roots (the ten, their opposites, the 20 movers) are the roots of a D5 on the five places: rank 5, closed,
  12 partners each. The ten amounts are an antisymmetric 5 x 5 table A over the places; the movers turn the places.
- Complete tables: lepton and down 140 entries each (30 on h, 30 on k, 80 on movers; each h or k in 3 entries, each mover in 4), rank
  15; up 80 entries (each amount twice), rank 10; neutral 480 entries (each amount 12 times), antisymmetric, rank 38 of 40. No entry
  L0 x L0: there is no direct Majorana-type term for a doublet member.
- Q2 HELD. For any ten amounts E E^T = S - A A^T up to signs of rows (lepton and down alike), S = sum of the ten squared amounts.
  mass^2: up type x (x^2 - S x + P)^2, lepton and down (x - S)(x^2 - S x + P)^2, P = sum over the five places of the squared
  Pfaffian of the other four. With s1^2 + s2^2 = S, s1 s2 = sqrt P: up (s1, s1, s2, s2, 0), lepton and down
  (sqrt(s1^2 + s2^2), s1, s1, s2, s2), on the same five tens: (up)^2 + (down)^2 = S ten by ten (with k_P = h_P up to the sign of
  the rephasing). The ten that the up type leaves without mass is the heaviest of the down type and the leptons.
- P1 HELD: v on {4,X} only: three leptons at v, three down at v (per colour), no up-type entry on the generations.
- P2 FAILED in both halves, Q1 HELD. a, b, c enter the lepton and down tables at first order through the five-bar on {4,X}
  (product 0 with the mover 4>X, so not paired by it): the light table is 3 x 4, [v 1 | (a, b, c)], masses
  v, v, sqrt(v^2 + a^2 + b^2 + c^2), the heavier ten being (a, b, c)/r. The heavy block (det M^4 Mbar^4) has no entry with the
  light states: the Schur complement equals the direct block, at every order; there is no (amount)^2 v / M term. Lepton and down
  split alike. Up type (opposites): (r, r, 0) as CRY-1626.
  With the twelve movers between 1, 2, 3 and 4, X: they enter neither the light nor the heavy block, so the correction is exactly
  of second order in them: delta_kl = (neutrino amount) x m m' / (M Mbar), e.g. delta_11 = (b (m14 m3X - m1X m34) - c (m14 m2X + m1X m24))/(M Mbar);
  the same movers tie each generation ten to the OPPOSITE tens with (M m_k4 m_Xl -+ Mbar m_kX m_4l)/(M Mbar), with no amount on the ten needed.
  Not circulant for general movers. Numbers for sizes only: v = 1, (a, b, c) = (1/2, 1/3, 1/5), M = 100, movers 1: 1.18395, 1.00066, 1.00035.
- P3: nothing singles out three (HELD); the spectrum is NOT fixed by equal sizes: S = 10, and P = 5 (384 patterns of signs) or 21
  (640). P = 5: s^2 = 5 +- 2 sqrt5, s1/s2 = 2 + sqrt5 (the golden ratio cubed); P = 21: s^2 = 7, 3. Lepton and down (sqrt10, s1, s1, s2, s2),
  up (s1, s1, s2, s2, 0). The five places are alike only for P = 5. Which class the 'all plus' pattern falls in depends on the
  choice of the bracket's sign (9 times 5, 7 times 21 over 16 choices): only the pair of classes is a statement.
- P4: {4,X} and {1,2} are disjoint, so A is in its normal form: ten at 3: sqrt(v^2 + w^2); tens at 1, 2: v; tens at 4, X: w; the
  five-bars on {1,2} and {4,X} mix by tan = w/v (the heavy one's partner is v L{12} + w L{4X}); up (opposites): w at 1, 2; v at 4, X;
  nothing at 3. Light neutral doublet members: only the two that carry the amounts; no neutrino stays light (Q4's guess was for one
  amount; for two disjoint ones the count is 0 + 2).
  Two amounts on pairs that share a place (v on {4,X}, u on {1,4}) are ONE amount turned by a mover: three tens at sqrt(v^2 + u^2),
  nothing else; neutral rank as for one root.
- Neutral table. One amount (v, vbar on {4,X}): the six doublet members on {k,4}, {k,X} get a mass with a mover each
  (block [[M, vbar], [v, Mbar]]: product of the two masses |M Mbar - v vbar|); without mass: the three on {2,3}, {1,3}, {1,2} and
  the root on {4,X} itself, their opposites, the six movers inside 1, 2, 3 and the mover 4>X with its opposite: 3 + 1 doublet members.
  The rule: L0 on P gets an entry from the opposite's amount on P' exactly when P and P' share one place; disjoint (the Higgs
  relation) gives none. So the three a root serves as Higgs are exactly the three it leaves without mass.
  See-saw form: with Mbar only (not M) the six have x^2 - (Mbar^2 + v^2 + vbar^2) x + v^2 vbar^2 = 0: light one v vbar / Mbar.
  Amounts abar, bbar, cbar on the opposites of the three: neutrino k pairs with two movers inside 1, 2, 3:
  m(nu_1)^2 = bbar^2 + cbar^2, m(nu_2)^2 = abar^2 + cbar^2, m(nu_3)^2 = abar^2 + bbar^2: the same amounts that give the up type (rbar, rbar, 0).
  Generic amounts everywhere: 2 of 40 without mass. Large amounts on the six movers inside 1, 2, 3: no small values appeared (1.414, 2.83).
- Item 5. (E E^T)_kk = sum of h_P^2 over the roots that meet chi_k; off the diagonal +- sum_m h_km h_lm (two roots sharing a place).
  A ten at k joins the five-bar on {i,j} through the root on {l,m} iff chi_k is the one chi both meet. y on b alone ties every root
  to its own opposite with (the number of the five it meets) y: Q 1, d^c 2, L 3, u^c 4, e^c 6. With v: generation block
  [[6y, v], [0, 3y]] (lepton), [[y, v], [0, 2y]] (down): product of the two masses 18 y^2, 2 y^2. First order in y of the
  generation's own term after the left-overs are out: up 5 vbar (M m_k4^2 + Mbar m_kX^2)/(M Mbar - v vbar)^2 (CRY-1626's 5/6 in
  units of b; 5 = 1 + 4: Q_k meets chi_k, u^c_k the four others); down 0; lepton 0.
- Item 3 (GUIDE, nothing fitted): (v, v, sqrt(v^2 + r^2)) has two equal masses: in Koide's form delta = 0, Q = 2/3 only at
  sqrt(1 + r^2/v^2) = 34 + 24 sqrt2; one of each size (s2, s1, sqrt(s1^2 + s2^2)): Q < 1/2 always; the tick's 5 + 5 with two values
  p, q: eight classes of P, two of them 5 (p^2 -+ p q - q^2)^2; day counts on the triangle: still two equal. 2/9 does not appear.

## Failed predictions
P2 (the brief's): the amounts on the neutrino roots DO enter the lepton and down tables at first order, and there is no second-order
term through M at all. P2's 'different for the three': two stay equal. Q4's guess of 3 + 1 holds for one amount only; P4 itself has 0 + 2.
The coordinator's guess (item 5) in its direct form: y on b is not a term of Q_k with u^c_k by itself; it ties roots to their own
opposites; the generation's own up-type term needs vbar, M and the movers, and then carries the 5.

## Hostile check
16 choices of the bracket's sign (8 orders of the simple roots; 4 more with rephasings even under a to -a; 4 with any rephasing):
E E^T = S - A A^T, A antisymmetric, both factorisations, P2's blocks, the neutral ranks (24; generic 38), the two classes at equal
sizes: all identical. The old dictionary renames the states (the ten are its four neutrinos, on {k,X} and {4,X}, and six Higgs-type
roots): the tables are about roots, so nothing changes. No tick enters any table (only the labels, and 8 (c)). Hands: two throughout
(CRY-1186); the neutral table is antisymmetric, so with one hand it vanishes identically. Gauge roots counted as states: the W root
joins the lepton table and the X root the down table through the amounts (the unpaired column on {4,X} then has the W root as partner
through vbar): the blocks become 4 x 4 with constant term v^6 vbar^2; the statements above are for matter roots only.

## Slips
Three first runs were killed for speed (sympy's rank and factor on tables with many symbols); ranks are now by Fractions at prime
amounts, long polynomials not factored. The first check of the neutral table's antisymmetry compared the wrong columns (printed False);
corrected (True). An unused factorisation was removed. The see-saw probe with six large movers is not a clean test (they also turn
the places).

## Limits
Amounts are symbols: no size is derived; 'heavy' is about sizes. k_P = h_P (opposite carries the same amount) is assumed for the
sum rule; the sign is the rephasing's. Tree level; states taken out exactly. The eight directions that are not roots (the Z's, the
photon's) are not states in the neutral table. Measured values used nowhere except the Koide numbers from memory, as a guide.
What makes one root carry the amount is not derived. Not in Lean.

## New relative to CRY-1626 and CRY-1627
CRY-1626 has the up-type table antisymmetric with (r, r, 0) and the 5/6. CRY-1627 has the ten as one kind and Petersen's relation.
New here: (1) E E^T = S - A A^T: the lepton and down table is the complement of the up-type one, with the sum rule and the spectrum
(sqrt S, s1, s1, s2, s2); (2) the neutrino amounts enter leptons and down at first order through the five-bar on {4,X}, and M never;
(3) disjoint amounts are two separate amounts, amounts sharing a place are one amount turned; (4) the neutral table: the three a root
serves as Higgs are the three it leaves without mass; any amount on a second, disjoint root removes them; neutrino masses
sqrt(rbar^2 - abar_k^2) from the amounts that make the up type; (5) the neutral roots are a D5; (6) y on b: meetings 1, 2, 3, 4, 6 on
the diagonal, and 0 at first order for down and lepton.
