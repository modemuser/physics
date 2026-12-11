# run2179: predictions, closed before run.py was written (9 Dec 2026)

'summing up doesn't work ... you can sum up inside an E8, but across E8s, you need to do something
different, like, I don't know, a product.' Tested: the antisymmetric product of the members of a cluster, the Gram
determinant V(C) = det[<a_i, a_j>] = |a_1 ^ .. ^ a_A|^2, and its relatives. Labels: the tick's frame (CRY-1885),
standard order, five places (20 nucleon roots); the eight places at the end. Exact integers and Fractions.

## Searched first
`registry.py find` / `seen.py`: 'Gram determinant' (9 records: MAT-141, CRY-695 mass as a volume on the islands,
CRY-1223: none on a cluster of nucleon roots), 'volume of a cluster' 0, 'Hadamard' (25, the gate; none on this), 'wedge'
(12, Rindler), 'exterior power' 0, 'Slater' (CRY-666, CRY-1809: antisymmetry put in for walkers), 'det chi' (CRY-676,
BOT-153, the chi ladder), 'determinant nucleus' 0, 'product across' 0, 'sl(6)' 0 (one by-hand line in DECK-PLAN),
'A5 A1 A2' 0, 'linearly independent nucleon roots' 0, 'permanent' (none on this), 'Fischer inequality' 0, 'rank six' 0,
'Lambda^3(6)' 0, 'Fano' (CRY-899, E16's links; not this). On file and used: CRY-1899, CRY-1900, CRY-1910, CRY-1925 to
CRY-1935. Not on file: any determinant, volume or rank of a set of nucleon roots.

## By hand before the run (to be asserted in run.py)
With y = s5/10, t = c/2 and w_S the part in the places' four (CRY-1933):  P_S = y + t + w_S,  N_S = y - t + w_S,
|y|^2 = 3/10, |t|^2 = 1/2, |w_S|^2 = 6/5, <w_S, w_T> = 1/5 (one place shared), -4/5 (disjoint). No colour part.
So all 20 nucleon roots lie in SIX dimensions (Y + T3 + the places' four); the places too (Y + four).

## Predictions
P1. rank of any set of nucleon roots <= 6: V = 0 for EVERY set with A >= 7 (so every Li-7, Be-7, He-8, Li-8, B-8,
    Be-8 set is 'collapsed'), with or without places adjoined. Protons alone: rank <= 5.
P2. Closed four V = 16 = 2^4, the only orbit with 16 at (2,2). Deuteron: orthogonal pair 4 (60 sets), linked 3,
    one-slot 3. Triton max 8 (the 60 orthogonal). A linked pair or a closed four with ITS place adjoined: V = 0.
P3. A = 5: a closed four and a fifth: V = 16 (2 - k/2), k the fifth's non-zero products: 16 (k = 2) or 0 (k = 4:
    one link and three exchange pairs: the fifth lies in the four's span). Max V over all five-sets: I expect 16 to
    20, < 32. A = 6: max V I do not know; < 64; guess 16 to 32.
P4. (Fischer's inequality, a theorem) V(C1 u C2) <= V(C1) V(C2), equality iff the spans are orthogonal. So
    R = V/prod V(units) <= 1 for every set and every partition: with 'large volume = bound' NOTHING is bound against
    break-up, strictly, and ties are exactly R12 (mutually orthogonal). The ratio is prod sin^2 of the principal
    angles between the spans (the brief wrote cos^2; it is sin^2).
P5. The permanent of the same Gram: per(C1 u C2) >= per(C1) per(C2) (Lieb's inequality for positive matrices): the
    symmetric product binds everything, the dineutron and A = 5 and Be-8 included.
P6. The tick's overlap B = G_Y + 15 G_T3 + 6 G_places on nucleon roots: det B = sum over blocks of 1^a 15^b 6^c V_abc
    (Cauchy-Binet); still Fischer: no gain. For A = 6: det B = 15 x 6^4 x V.
P7. 2(b): G_places has rank 4, so every 5 x 5 determinant there is 0. But I predict the CLOSED FOUR's own 4 x 4
    determinant in the places' block is 0 as well (its slots 12, 34, 13, 24 are a four-cycle: w12 + w34 = w13 + w24):
    so the stop at four is NOT the rank of the places' block. Fours whose slots hold a triangle or a path: non-zero.
P8. 2(d): a closed four with a triton or He-3 in one E8: always 0 (seven in six dimensions). With a deuteron:
    ratio values 0 and some between 0 and 1; none equal to 1 (I expect no deuteron orthogonal to a four: CRY-1926's
    exchange - links >= 0 does not decide it; guess: none).
P9. 2(c): log of the number of sets, log2 C(10,Z) C(10,N), rises smoothly to Z = N = 5: no odd-even stagger; the
    rank correlation of its step with the measured separation energy over A <= 16 is weak (|rho| < 0.4).
P10. Item 4: the 20 nucleon and 20 lepton roots are (20, 2) under an A5 x A1: A5 = the 20 movers and +-5 places (rank
    5 = Y + four), A1 = the changer; nucleon roots = weights of Lambda^3(6), six = the five places and the origin.
    Ranks: 1 (T3) + 5 (Y + places) + 2 (colour) = 8; nucleon roots use 6. On eight places the roots with three
    products 1 and five 0 are 56 (Lambda^3 of eight), rank 8; the largest mutually orthogonal set among them I guess
    is 7 (a Fano plane of triples). Closures 2, 8, 20 as ranks: I do not expect them (ranks stop at 8); 20 can only
    be a dimension (Lambda^3(6)), not a rank.

## Criteria (parameter-free; fixed here; bound / unbound; A = 1 counted bound by all)
K1 'Hadamard': bound iff some set has V = 2^A (max V reaches the product of free nucleons). Expected = R12: 20 of 27.
K2 'fits': bound iff some set has V > 0 (the members independent). Expected: all A <= 6 with Z, N <= 5 bound
    (dineutron, A = 5 included), A = 7, 8 unbound: about 12 of 27.
K3 'volume gain, strict': bound iff max V(C) > max over partitions into units (alpha, d, t, He-3, n, p) of
    prod max V(unit). Expected: nothing (Fischer): the baseline, 16.
K4 'most linked': bound iff a set with V > 0 exists and min non-zero V(C) < min over partitions into units of
    prod (min non-zero V(unit)). Expected: bound for most A <= 6, A = 5 bound; 10 to 14.
K5 'permanent gain': bound iff max per(C) > max over partitions of prod max per(unit). Expected: everything: 13.
K6 'beside a four' (A >= 5 only; A <= 4 as K1): bound iff a closed four and the rest can be placed with the union
    independent (V > 0). Expected: A = 5 and 6 bound, A = 7, 8 not: about 16.
K7 'det of the tick's overlap', as K4 with B in place of the Gram. Expected as K4.
Baselines: 'nothing bound' (16), run 2174's R12 (20).
The one question: lithium bound, A = 5 and Be-8 unbound. Expected answer: NO for every criterion; the rank gives
Li-6 as the last that fits and Li-7 not, and it lets A = 5 fit.
Where I do not know: max V at A = 5, 6; whether a deuteron can be orthogonal to a four (I guess not); the largest
orthogonal set on eight places.
