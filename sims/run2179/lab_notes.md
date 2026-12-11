# run2179: a product in place of a sum: the volume (Gram determinant, wedge) of a cluster of nucleon roots (9 Dec 2026)

A subagent's run to a brief (9 Dec: 'summing up doesn't work ... you can sum up inside an E8, but across E8s,
you need to do something different, like, I don't know, a product'). `predictions.md` (closed before `run.py` was
written), `run.py` (12 s; `PYTHONPATH=. .venv/bin/python sims/run2179/run.py > sims/run2179/out.txt`), `out.txt`
(274 lines), `results.json`, `err.txt` (empty), `draft_record.json` (a list of two drafts). Nothing outside
`sims/run2179/` touched; nothing filed; no git; nothing fetched. 23 checks, none failing in the final script.
Run 2174's first three sections (objects, group, orbits, the measured loader) are executed unchanged from its file.
Labels: the tick's frame (CRY-1885), standard order, five places (20 nucleon roots); eight places in section 6. Exact
integers and Fractions; floats only for logs and rank correlations in the guide.

    V(C) = det[<a_i, a_j>] = |a_1 ^ .. ^ a_A|^2        (squared volume; 0 iff the members are dependent; <= 2^A, Hadamard)
    P_S = y + t + w_S,   N_S = y - t + w_S,   |y|^2 = 3/10 (Y),  |t|^2 = 1/2 (T3),  |w_S|^2 = 6/5 (the places' four)

## Searched first
`registry.py find` / `seen.py`: 'Gram determinant' (MAT-141, CRY-695 mass as a volume on the islands, CRY-1223: none
on clusters), 'volume of a cluster' 0, 'Hadamard' (the gate only), 'wedge' (Rindler), 'exterior power' 0, 'Slater'
(CRY-666, CRY-1809), 'det chi' (CRY-676), 'determinant nucleus' 0, 'product across' 0, 'sl(6)' 0 (one by-hand line in
DECK-PLAN: 'a nucleon root is a triangle of three places'), 'A5 A1 A2' 0, 'linearly independent nucleon roots' 0,
'permanent' (none on this), 'Fischer inequality' 0, 'rank six' 0, 'Lambda^3(6)' 0, 'Fano' (CRY-899: E16's links).
Not on file: any determinant, volume, rank or independence statement about sets of nucleon roots.

## STRUCTURE (every line asserted or printed by run.py)

**0. Six dimensions.** <w_S, w_T> = 6/5, 1/5 (one place shared), -4/5 (disjoint), the same for both kinds; no colour
part. Ranks: one slot (p and n) 2; one kind 5; all 20 nucleon roots **6**; with places, movers, changer still 6
(the 72 colourless roots, E6); the places' block 4.

**1. Volumes** (all orbits, A <= 8).
- **Every set of seven or more nucleon roots has V = 0** (all 857 orbits of A = 7, 8; a theorem from the rank). Six
  neutrons: 0 as well (one kind has rank 5).
- d: orthogonal pair 4 (60 sets), linked p + n = h 3 (30), one slot 3 (10). t: 8 (the 60 orthogonal), 6, 4 (two links).
  He-4: values 0, 4, 5, 8, 9, 12, 16; **16 = 2^4 only on the closed four** (30 sets). Under 'largest volume' the
  deuteron is the orthogonal pair, not the linked one; under 'smallest' the linked pair ties with the one-slot pair.
- max V and max V / 2^A: nn 4, 1; 3n 6, 3/4; (1,3) 12, 3/4; 4n 8, 1/2; He-5 **18, 9/16**; (1,4) 10, 5/16; 5n 4, 1/8;
  Li-6 **27, 27/64**; He-6 12, 3/16; (1,5) 3, 3/64. Smallest V > 0: 3 (A = 2), 4 (A = 3, 4, 5), 3 (A = 6).
- A = 5: a closed four with a fifth has V = 16 (2 - k/2) = 16 (two non-zero products) or 0 (one link and three
  exchange pairs: the fifth is in the four's span); the best five is NOT a four plus one: 18 = 3 x 3 x 2, two pairs
  with product +-1 and a single, all at right angles. 18 < 32.
- A = 6: **an independent six has V = 3 k^2, k = 1, 2, 3** (index k in E6's root lattice, determinant 3): 102, 9, 1
  orbits. The one orbit with 27 (30 sets, Li-6) is three pairs at right angles, {P45 P35} x {P12 N34} x {N25 N15},
  each with product +-1 (three A2 in E6); it holds no closed four. A six that holds a closed four has V = 12 or 0.
- A place adjoined: linked d 0 (its own place) or 4; closed four 0 (its own place) or 16: never 2 V (no place is at
  right angles to a four).

**2. The gain is one-sided (Fischer's inequality, asserted on 11,346 splits).**

    V(C1 u C2) <= V(C1) V(C2),   equality iff every product between the parts is 0;   ratio = prod sin^2(principal angles)

(the brief wrote cos^2; it is sin^2). R_max = max V / best product of units = 1 for d, t, He-3, He-4, and
n-4 1/2, H-4 3/4, He-5 9/16, He-6 3/16, Li-6 27/64, Be-6 3/16, H-6 3/64, **0 for every A >= 7**. With the opposite
convention R_min = least V>0 / least product: d 3/4, t 2/3, He-4 1/2, He-5 1/2, Li-6 1/4, He-6 3/16, none for A >= 7.
Both in `out.txt`, section 2. The determinant can only lose against its parts; the amounts fall steadily with A.

**3. Other products.**
- (a) Permanent of the Gram (the symmetric product): max per / best product of units is > 1 for EVERY nuclide (Lieb's
  inequality): d 5/4, t 8/5, He-4 3/2, He-5 23/12, Li-6 7/2, Li-7 49/12, Be-8 293/48, n-6 14. The tick's overlap
  B = G_Y + 15 G_T3 + 6 G_places (CRY-1910; checked against the days): det B is the same polynomial at (1, 15, 6):
  for every independent six det B = 15 x 6^4 x V; never above its parts.
- (b) By blocks, det(x G_Y + z G_T3 + u G_places) = sum V_abc x^a z^b u^c: closed four 32 u^3 z/5 + 48 u^2 x z/5;
  linked d 4u^2/5 + 6ux/5 + 2uz/5 + 3xz/5; best six 27 u^4 x z. V is not a product over blocks.
  **The places' block does not give the stop at four**: its rank is 4, so every 5 x 5 determinant there is 0, but
  the closed four's own 4 x 4 determinant there is 0 too (rank 3: its slots are a ring 12, 24, 43, 31 and
  w12 + w34 = w13 + w24). Four slots as edges on the five places: det 9/5 (a star, 5), 4/5 (triangle with a tail, 60),
  1/5 (paths and forks, 120), 0 (four-rings 15, triangle + separate edge 10).
- (c) Counts: sets C(10,Z) C(10,N), orbits, independent sets in section 4 of `out.txt`.
- (d) Two units in ONE E8, ratio V(C1 u C2)/(V(C1) V(C2)): closed four + n: 1/2 (6 placements), 0 (2); four + d:
  **1/4 (8, linked), 3/16 (16, orthogonal), 0 (40); never 1**; four + nn: 1/4, 3/16, 0; four + t, He-3, or a second
  four: **always 0**. d + d: 0 to 1 (1 on 360 ordered placements); d + t up to 1; t + t at most 1/2; t + He-3 at
  most 3/4. In two orthogonal E8s the ratio is 1 by definition: log V adds and nothing
  interacts.

**4. Where four and six come from (item 4).**
- The 72 colourless roots (E6) = 30 + 2 + 40: **the 20 movers and +-5 places are an A5** (closed, connected, rank 5 =
  Y and the places' four), at right angles to the changer (A1). The 20 colourless roots with T3 = +1/2 (proton roots
  and minus neutron roots) are the 20 weights of Lambda^3(6), six = the origin and the five places (h_k = e_k - e_0):
  a proton root is a triple of places, minus a neutron root a pair of places with the origin. Nucleon and lepton
  roots are (20, 2) of A5 x A1; with colour, A5 x A1 x A2 has rank 5 + 1 + 2 = 8.
- Largest sets of mutually orthogonal roots (exact search): nucleon roots **4**; nucleon roots and places 4; the A5
  3; **all 72 colourless roots 4**; E8 8. So V = 2^A stops at A = 4 because the colourless E6 holds no five roots
  at right angles (textbook: 4 A1 in E6, 7 in E7, 8 in E8).
- Eight places: the roots with three products 1 and five 0 are 56 (triples of the eight; one eight holds the 10
  proton roots, the other the 10 neutron roots, with 15 Q, 30 d^c, 1 W), rank 8, 7 at right angles to the sum; the
  largest orthogonal set is **7**, a Fano plane of triples on seven of the eight places. The 20 nucleon roots
  themselves are the same roots (rank 6); on an eight they split by grade 1 and 2.
- Chains: orthogonal sets 4 (nucleon roots, E6), 7 (triples of eight places), 8 (E8); ranks 2 (one slot), 5 (one
  kind), 6 (nucleon roots), 8. **No chain 2, 8, 20 as ranks**: ranks stop at 8, and twenty is dim Lambda^3(6), a
  count of weights. (2 and 8 occur, as the rank of one slot and of E8: a comparison, no mechanism.)

## GUIDE: the criteria against the measured table (run 2174's loader; nothing fitted; bound / unbound)

| criterion (fixed in predictions.md) | A <= 8, 27 | of 13 bound | A <= 16, 73 | misses, A <= 8 |
|---|---|---|---|---|
| K1 some set with V = 2^A (Hadamard) | **20** | 6 | 36 | He-6, Li-6, Li-7, Be-7, He-8, Li-8, B-8 called unbound |
| K2 some set with V > 0 (fits) | 14 | 8 | 30 | n-4, H-4, Li-4, H-5, He-5, Li-5, H-6, Be-6 called bound; Li-7, Be-7, He-8, Li-8, B-8 unbound |
| K3 max V beats every product of units | 16 | 2 | 32 | every bound nucleus above A = 1 (= baseline) |
| K4 least V>0 below every product of units | 14 | 8 | 30 | as K2 |
| K5 permanent beats every product of units | 13 | 13 | not done | all 14 unbound ones called bound |
| K6 independent beside a closed four (A >= 5) | 19 | 8 | 35 | He-5, Li-5, Be-6 bound; Li-7, Be-7, He-8, Li-8, B-8 unbound |
| K7 K4 with the tick's overlap B | 14 | 8 | 30 | as K2 |
| R12 run 2174: one orthogonal block | 20 | 6 | 36 | as K1 (K1 IS R12: Hadamard) |
| baseline: nothing bound | 16 | 2 | 32 | |

**The one question** (lithium bound, A = 5 and Be-8 unbound): **no, for every criterion.** The rank gives 'Li-6 fits,
Be-8 does not' (and Be-8 as two fours is always collapsed in one E8), but it lets A = 5 fit and shuts out Li-7, Be-7,
He-8, Li-8, B-8, which are bound. For A = 9..16 every determinant criterion says unbound (V = 0).
Counts (guide): the fitted formula's kind bits log2 C(A, A/2) - log2 C(A, Z) against the same shortfall on sets of
roots, max over isobars of log2 [C(10,Z) C(10,N)] minus its own: rank correlation 0.94 over 71 nuclides (both are logs
of binomials; the sets' one is up to 4.8 times larger, and 0 for odd A next to the middle, where the formula's is not). The step of log2(sets) against the measured
separation energy: 0.35 (neutron, 63), 0.48 (proton, 61); the step always falls with N, the measured one falls in 26
of 53 neighbouring isotope steps: the log count has no odd-even stagger. Not monotone.

## READING (kept apart)
- A product across units that is antisymmetric (the wedge) is one-sided by a theorem: it can never exceed the product
  of its parts. In two E8s at right angles it is exactly neutral (log V adds, the units do not know of each other);
  inside one E8 it only loses. The symmetric product (permanent) only gains. So neither sign of 'a product' singles
  out five and eight by itself; what a product does give that no pair sum gave is a HARD STOP: independence.
- One E8 (five places) holds at most four nucleon roots at right angles and at most six independent ones. Four is
  helium-4; six is lithium-6. Seven nucleons do not fit in one E8 as independent members: our 'you can't fit a
  whole atom in one E8' as a rank. Shape (the agent's): 4 and 6 are the right kind of numbers for 'where a second
  E8 must start', but the measured stops are at 4 (nothing at 5) and 8, not 6.
- The best six by volume is three pairs, not a four and a pair: under volume lithium-6 is 'three deuterons', not
  'alpha + d'.

## Predictions: held and FAILED
Held: P1 (rank 6; V = 0 from A = 7; one kind 5); P2; P3 (four + fifth 16 or 0; max V(5) = 18 in the guessed 16 to 20);
P4 Fischer; P5 Lieb; P6; P7 (the closed four's determinant in the places' block is 0); P8 (four + t always 0; no
deuteron at right angles to a four); P10 (A5 x A1, Lambda^3(6), Fano 7; no 2, 8, 20 as ranks); K1 = R12 = 20; K3 = 16;
K4 14; K5 13; the answer to the one question: no.
**FAILED**: (1) 'max V(6) 16 to 32': held for Li-6 (27) but He-6 is 12. (2) P9 '|rho| < 0.4' for the log count
against separation energies: proton 0.48. (3) K2 'about 12': 14. (4) K6 'about 16': 19 (it gets He-6 and Li-6 right).
Not predicted: V = 3 k^2 on sixes and the best six as three A2; that the best five holds no closed four; the 0.94
between kind bits and the sets' shortfall; that E6's four orthogonal roots is the reason for the stop at four.

## Slips
- Two crashes before the first full pass (a name from run 2174's later section, a missing rank-correlation helper);
  no number changed. Section 1b (blocks of the best five and six, V = 3k^2) was added after seeing 27 = 3^3 in the
  first full output; no criterion was changed or added after the scores.
- The brief's 'prod cos^2 of principal angles' is prod sin^2.

## Limits
- Five places, standard order, members distinct roots at one level, as runs 2172 to 2176. Eight places only for
  ranks and orthogonal sets (the 56 triples), not for volumes of clusters.
- Partitions into units use each unit at its own extremum (alpha, d, t, He-3, n, p); K5 not carried above A = 8.
- Fischer's and Lieb's inequalities are cited; Fischer is asserted on every split of every orbit with A <= 6.
- Immanants between determinant and permanent (mixed symmetry: the natural product if kinds or slots are told apart)
  not tried. Pseudo-determinants (volume of the span when V = 0) not tried. No hostile read.

## New relative to which record
CRY-1899 had 'the largest sets with no exchange pair are four'; CRY-1926 R12 scored 20. New: the volume of every
orbit; the rank 6 and V = 0 from seven on; V = 3k^2 and the best six as three A2; Fischer and Lieb as the reason a
determinant only loses and a permanent only gains; the closed four degenerate in the places' block; the wedge ratios
of a four with d, t; A5 x A1 with nucleon roots as Lambda^3(6) (CRY-1925 had S_5 x Z_2, run 2172 Lambda^3(5) of the
movers' sl(5): the sixth point is the origin and the places are roots of the same A5); E6 holds four orthogonal roots
and no more, the 56 triples of eight places seven (a Fano plane). CRY-1933's four P_k: their block is rank 4 and a
closed four uses only 3 of it.

Next computation: the same volume with the second E8 NOT at right angles: two holons sharing the A5 (or only the
places' four) and differing in the rest, so that a seventh and eighth member gain new directions while the ratio
between the units stays below 1: does the count of new independent directions stop lithium-7 and beryllium-8 apart?
