# Run 1959: the up-type join (ten, ten, five) on the five places

Files: `run.py` (about 50 s), `out.txt`, `results.json`. Exact: integers, Fractions, sympy symbols. Tick's-frame labels, the standard
order, unless said. Setup reused from run 1956; `src/python/physics/e8.py`, `src/python/physics/tick.py`, `src/python/physics/labels.py`. No record written, nothing committed.

new: (against CRY-1622, CRY-1114, CRY-1182, CRY-1186, CRY-1168, CRY-1578)
(1) the root that joins Q_i with u^c_j (i, j in 1, 2, 3) is the opposite of the neutrino of the third generation k, one root for both
orders and all colours; the up-type state left without a mass sits on the generations with shares a^2 : b^2 : c^2, the squared amounts
on those three roots; (2) the second-order chain to a diagonal term exists as roots (one relation a generation and colour, two orders
of the steps) and the two orders cancel exactly; (3) the whole up-type sector of a colour, tens and their opposite roots on all five
places, with any amounts on the 20 neutral doublet roots and the 20 movers, is ONE antisymmetric 10 x 10 table up to signs of rows and
columns: so no diagonal term at any order from amounts on roots; (4) with the root on {4, X} and the movers the three generations get
the off-diagonal table v (m m' +- m' m)/(M Mbar), again (r, r, 0); (5) exploration: an amount along hypercharge (not on a root) lifts
the zero, with the coefficient 5/6 = Y(Q) - Y(u^c); (6) the up type's day counts beside e and d; (7) the old dictionary agrees.
on file already, reproduced here: no join of a ten with a ten at the same place (CRY-1114 (2), CRY-1578 (2)); the cycle invariant -1
(CRY-1114 (3), Lean CRY-1182); (r, r, 0) on the triangle (CRY-1114 (4), CRY-1156, CRY-1186); rank at most 2 on a triple (CRY-1168).

## Searched first
`registry.py find up-type join ten five Higgs` (107 records at half; full hits CRY-853, CRY-841, CRY-1114, CRY-1622),
`registry.py find sign cocycle mass triple`, `registry.py find up-type off-diagonal zero diagonal generations` (CRY-1114, CRY-1162,
CRY-1182, CRY-1168, CRY-647), `seen.py up-type mass off-diagonal zero diagonal`, `seen.py cocycle sign bracket antisymmetric up-type`
(HL-40 in MAP-old.md and MAP.md; CRY-1156, CRY-1186, CRY-1084). Found, and told before any run: the answer to P3's question is on
file. CRY-1114 (3): with the bracket's signs M_pq M_qr M_rp / (M_pr M_rq M_qp) = -1 on all ten triples of places, antisymmetric up to
rephasing; CRY-1182 has it in Lean; CRY-1114 (4): the triangle gives (sqrt3, sqrt3, 0) signed and (2, 1, 1) unsigned, unequal amounts
(r, r, 0); CRY-1186: for ONE left-handed multiplet in the 248 every mass term from the bracket vanishes, with two hands the table is
skew; CRY-1168: rungs of mass terms (root paths, no signs): with movers as free steps every term is at rung 1; up-type never rank 3
on a triple at first order; CRY-841, CRY-853: in the old labels up-type members join two copies through the root on that pair.
Name `sims/run1959` was free.

## Tested
A (P1) all joins Q + u^c + h = 0. B (P2) the joining root for each pair of places: charges, day sum, counts, bits. C (item 5) the
table places x places. D (P3) a Frenkel-Kac sign from the ordered bilinear form on the simple roots,
eps(a, b) = (-1)^(sum_i a_i b_i + sum over joined nodes i before j of a_i b_j); the cycle invariant; the 3 x 3 table with amounts
a, b, c. E (P4) the chain, and the up-type sector of one colour as a 10 x 10 table (rows Q_p, ubar_p; columns u^c_p, Qbar_p) with an
independent symbol on every root and on its opposite; the heavy states at 4 and X taken out exactly (Schur complement). F (item 6)
all 1023 sets of pairs; the old labels. G (item 7) day counts. H the hostile check.

## Predicted (the brief's, written before the run)
P1. No diagonal up-type join: a ten at k never joins a ten at k.
P2. For i, j in {1, 2, 3} the joining five is the opposite of the five-bar of the third generation k: its neutral member is the
opposite of generation k's neutrino (or its Higgs-type partner).
P3. The 3 x 3 table is zero on the diagonal with amounts a, b, c; to decide: symmetric, antisymmetric or two independent entries.
For a symmetric table m_3 = m_1 + m_2, equal amounts (2, 1, 1), a >> b, c two heavy and one of size 2bc/a.
P4. A second-order route to a diagonal term through the left-overs exists; a see-saw-like form; whether the mover 4 to X enters.
Mine, added after the search and before the run: P3 will come out antisymmetric (it is on file), so (r, r, 0) and not the symmetric
values; P4's chain will exist as roots but its two orders will cancel, because the Higgs-type amounts are antisymmetric in the places
and the movers turn Q and u^c alike.

## Results
P1 HELD. 60 joins Q(2/3) + u^c + h = 0 and 60 with Q(-1/3) (h the charged member); none with both tens at one place; <Q_k, u^c_k> is
0 or 1, never -1. Table (item 5): 3 joins (the colours) for every ordered pair of different places, 0 on the diagonal; per joining
root 6 = 2 orders x 3 colours.
P2 HELD, the first alternative. The joining root is the OPPOSITE of the neutral L on {i, j}: kind Lbar, colourless, T3 = -1/2,
Y = +1/2, charge 0, day sum f = -3, counts (E, Q) = (15, 15). For the three generations:
 {2,3}: (-2,-3,-4,-6,-5,-4,-2,-1), bits `-+..-..+-.-+..-..+-.-+..-..+-.` = opposite of the neutrino of generation 1 (neighbours)
 {1,3}: (-1,-3,-3,-5,-4,-3,-2,-1), bits `-+-+-.....-+-+-.....-+-+-.....` = opposite of the neutrino of generation 2 (not neighbours)
 {1,2}: (-1,-2,-2,-4,-3,-3,-2,-1), bits `-..+-.-+..-..+-.-+..-..+-.-+..` = opposite of the neutrino of generation 3 (neighbours)
One root for Q_i u^c_j and Q_j u^c_i and for the three colours. Through the older dictionary these three (and those on {k, 4}) are
Higgs-shaped roots; those on {k, X} are the opposite neutrinos of copies k, the one on {4, X} of copy 4. The neutral L themselves
join no Q with u^c (they join the opposite roots, 120). Charged leptons and the down type use the neutral L; the up type its opposite.
P3: the symmetric case FAILED; antisymmetric HELD. The sign obeys eps(a,b) eps(b,a) = (-1)^<a,b>, eps(a,a) = -1, and on all 13440
ordered closed triples eps(a,b) = eps(b,c) = eps(c,a) = -eps(b,a); Jacobi 0 failures. The raw tables are neither symmetric nor
antisymmetric (they depend on the choice of sign); the cycle invariant is -1 on all ten triples of places, all three colours. With
a on {2,3}, b on {1,3}, c on {1,2}: M = [[0, -c, b], [c, 0, a], [-b, -a, 0]], det M = 0, characteristic polynomial of M M^T:
x (x - (a^2 + b^2 + c^2))^2. Singular values (r, r, 0), r^2 = a^2 + b^2 + c^2. The state without a mass: (-a, b, c) on both sides:
shares a^2, b^2, c^2 over r^2. Five places, ten amounts: rank 4, x times a perfect square. For comparison only: the symmetric table
has x^3 - (a^2 + b^2 + c^2) x - 2abc, values (2, 1, 1) at equal amounts, and (100.01, 99.99, 0.02) at a = 100, b = c = 1.
P4: the chain HELD as roots; the diagonal term FAILED (it is exactly zero). Q_k + u^c_k + (k>4) + (k>X) + Lbar{4,X} = 0: one
relation per generation and colour (9); 2 of the 6 orders of the steps pass through roots (Q at 4 then ubar at X; Q at X then ubar at
4). Heavy block (Q_4, Q_X, ubar_4, ubar_X against u^c_4, u^c_X, Qbar_4, Qbar_X): det (v vbar - M Mbar)^2. After taking it out:
the block (Q_k, u^c_l) is
 [0, -v (m_14 m_2X + m_1X m_24)/D, -v (m_14 m_3X - m_1X m_34)/D; + ..., 0, v (m_24 m_3X + m_2X m_34)/D; ..., ..., 0], D = v vbar - M Mbar:
diagonal zero, |(k,l)| = |(l,k)|, cycle invariant -1, det 0. The two orders of the chain: -+ m_k4 m_kX v/(M Mbar) and the opposite:
sum 0. The form is a product of amounts over the product of the two heavy amounts (v m m'/(M Mbar)), not a see-saw with the heavy
mass on top; the mover 4 to X and its opposite both enter, below. E2: the whole sector with 40 symbols: entries (i, j) and (j, i)
carry the same root's amount, signs exist making the 10 x 10 table antisymmetric, 80 nonzero entries, diagonal zero. Also: the movers
tie Q_k to the OPPOSITE roots Qbar_l at v = 0, order m m'/M: a larger term than the up-type one.
E3 (exploration, a guide to where to look, not a result): with an amount y along hypercharge the term of Q_k with u^c_k is
-270 v y (M m_k4^2 + Mbar m_kX^2)/((9 M Mbar + 4 y^2)(36 M Mbar + y^2)), to first order -(5/6) v y (M m_k4^2 + Mbar m_kX^2)/(M Mbar)^2;
5/6 = Y(Q) - Y(u^c). The same y ties Q_k to its own opposite root at first order (-y/6).
Item 6. No single root, and no root with its opposite: e and d use L{4,X}, the up type at 1, 2, 3 needs opposites of L on pairs
inside {1,2,3}. Smallest set with a join for every kind: 2 roots (L{4,X} and one opposite on the triangle: two of the three up-type
tens); every up-type ten joined: 3 roots; all four: still rank 2. Over all 1023 sets of pairs the rank on generations 1, 2, 3 is 0 or
2, never 3. The turn of three fixes {4,X} and carries the triangle's three roots round ({1,2} to {2,3} to {1,3}): its invariant set
is {4,X} with the whole triangle at equal amounts, values (sqrt3, sqrt3, 0) a. The tick keeps only the five neighbour pairs or the
five others. Old labels (read directly): up, down, charged lepton, neutrino: joins between every two different copies (3 colours or
1), ZERO diagonal joins for every kind (<left, right> in one copy is 0 or 1); joiner Higgs_10_6, the same root for (j, k) and (k, j);
cycle invariant -1 on the four triples of copies, three colours. The two dictionaries agree on this.
Item 7. Up type: meetings M = -1, 0, +1 on (8, 18, 4) ticks for all 60; blind sum S1 = 6 for all; signed sum S2 = -2 or +4:
rows Q at 1..X, columns u^c at 1..X: 1: (-, -2, -2, +4, +4); 2: (-2, -, +4, +4, -2); 3: (+4, -2, -, +4, -2); 4: (-2, -2, -2, -, -2);
X: (-2, +4, -2, +4, -). Not symmetric in the order ((1,3) -2, (3,1) +4; (2,3) +4, (3,2) -2; (1,2) and (2,1) both -2); +4 on 8 of the 20
ordered pairs, on neighbour pairs and on others alike (a first note here said 'only on neighbours': wrong, a slip of the printout). Beside: e 9, 9, 9 signed (-3, -3, +3); d 7, 7, 7 signed (5, -1, -1).
Hostile check. Signs: 8 orders of the simple roots, each plain and with random signs on the 240 root vectors (16 cocycles): the raw
symmetric/antisymmetric look changes, the cycle invariant -1, the polynomial x (x - r^2)^2, the vanishing diagonal and the
cancelling of the two orders do not; Jacobi 0. Order of the tick: the triples, places, signs, singular values use no tick. The day
counts do: with the labels carried along with the tick and the highest root kept (256 orders, each W_o = g W g^-1 checked), S1 = 6
always, S2 in {-2, +4} or {-4, +2}, 8 profiles over the triangle (55, 55, 34, 34, 32, 32, 7, 7). With the labels left where they are
and another order of the tick the counts are scattered (the labels are then not that tick's frame): no meaning.

## Failed predictions
P3's symmetric table (m_3 = m_1 + m_2; (2, 1, 1)): the bracket gives the antisymmetric one, (r, r, 0). P4's diagonal term: exists as a
root relation, vanishes with the signs. P2's second alternative (a Higgs-type partner other than the opposite neutrino): not so.

## Slips
First Jacobi check counted triples holding a root and its opposite (17 'failures' from the part that is not a root); such triples are
now left out: 0. The first chain walk used the movers in the wrong direction (0 paths); a ten carries -1 at its place, so the mover
is k>4 in run 1956's naming: 2 paths. The order list first counted the standard order twice (257). The first E3 printout took a limit
at the wrong order in y (infinite); replaced by the exact expression. A guide line computed with a float comparison failed once.

## Limits
Amounts are symbols: no size is derived, and 'heavy' is a statement about sizes. The reading 'separate hands' is used: for ONE
left-handed multiplet in the 248 the bracket gives no mass at all (CRY-1186). The opposite roots of the three generations are in the
sector and the movers tie the generations to them at lower order than any up-type term: not resolved here. E3's amount is not on a
root. The table is tree level (states taken out exactly, no loops). Measured u, c, t were used only as a guide: (r, r, 0) is two
equal and one without mass, not one heavy and two light. No Lean.
