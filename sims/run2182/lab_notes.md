# run2182: where a seventh nucleon direction can come from; sums inside a unit, a product across units (9 Dec 2026)

A subagent's run to a brief (9 Dec: 'you can sum up inside an E8, but across E8s, you need to do something
different, like a product'). `predictions.md` (closed before `run.py` was written), `run.py` (24 s;
`PYTHONPATH=. .venv/bin/python sims/run2182/run.py > sims/run2182/out.txt`), `out.txt` (311 lines), `results.json`,
`err.txt` (empty), `draft_record.json` (a list of two drafts). Nothing outside `sims/run2182/` touched; nothing filed;
no git; nothing fetched. 12 checks, none failing. Run 2174's first three sections (objects, group, measured loader)
are executed unchanged from its file.
Labels: first E8 in the tick's frame (CRY-1885), standard order, five places. For E_(n-9): the older labels on ITS
nodes (colour 1 and 3, changer 2; CRY-213) and every other placement of an A2 with an A1 at right angles (the tick's
frame cannot be used below E8: none of its six gluons lies in E3..E6, two in E7). For (d): the tick's frame carried to
the nine links by run 2168's isometry phi, all 72 placements against the two links that t singles out.

    V(C) = det[<a_i, a_j>];   nucleon-type roots of a system with colour A2 and changer c at right angles:
    { a : <a, g> = 0 for the A2,  <a, c> = +-1 }       (in E8: the 20 nucleon roots and their opposites; asserted)

## Searched first
`registry.py find` / `seen.py`: 'second E6', 'E6 x E6', 'not orthogonal E8', 'overlapping E8', 'rank of nucleon roots'
0 hits each; 'E6 + A2' CRY-557, CRY-558, CRY-1082 (one E8; the family SU(3)); 'shared directions' CRY-957 (another
cut); 'principal angles' CRY-1937 only; 'capacity' heat capacities only. Not on file: a capacity by storey; nucleon-type
roots of E4..E7; a volume across E17's two E8s on the links.

## STRUCTURE (asserted or printed by run.py)

**1a. One E8.** rank(20 nucleon roots + one root r) = 7 iff r is coloured: the 168 = 240 - 72 roots outside the
colourless E6; rank 8 needs two coloured roots with independent colour parts. A seventh independent member in one E8 is
therefore a quark-type root, in the tick's labels (kind, colour, T3, Y, Q):
Q 3 (+-1/2, 1/6; 30), Qbar (30), d^c 3b (0, 1/3, 1/3; 30), dbar (30), u^c 3b (0, -2/3; 15), ubar (15), X (12), gluon (6).
Eight places: of the 56 triples, 10 are nucleon roots (one kind per eight), 15 Q, 30 d^c, 1 W; rank 8, but only through
the 45 coloured ones (the W adds none). The three added places are X roots, colour 3b, Y = 5/6.

**1b. Pixels.** A member at pixel x is the same root; the Gram matrix, V and the rank 6 are unchanged: a second pixel
adds no direction (the reason CRY-1927 found nothing). If the step between two adjacent pixels is itself counted as a
vector: +1 direction for the 168 coloured edges, 0 for the 72 colourless ones; the 32 joining roots of CRY-1927 are
colourless.

**1c. The second holon storey by storey** (E_n > E8 + E_(n-9) + line, run 2170; the part is at right angles to the
first E8, so V multiplies and ranks add).

| storey n | beside the first E8 | colourless roots | nucleon-type roots | new independent | capacity 6 + . | new at right angles | largest orthogonal set |
|---|---|---|---|---|---|---|---|
| 12 | A2 + A1 | 2 | 0 | 0 | 6 | 0 | 4 |
| 13 | A4 | 2 | 0 | 0 | 6 | 0 | 4 |
| 14 | D5 | 4 | 0 | 0 | 6 | 0 | 4 |
| 15 | E6 | 12 (A2 + A2) | 4 = +-(one slot: a, a - c) | 2 | **8** | 1 | 5 |
| 16 | E7 | 30 (A5) | 16 = +-(four slots) | 5 | **11** | 2 | 6 |
| 17 | E8 | 72 (E6) | 40 = +-(ten slots) | 6 | **12** | 4 | 8 |

The numbers are the same for EVERY placement of an A2 with an A1 at right angles in each E_k (1, 10, 80, 720, 5040,
40320 placements): no choice of labels enters. On run 2170's chain (n = 9j + r): capacity 6j + (0, .., 0, 2, 5, 6 at
r = 6, 7, 8), at right angles 4j + (1, 2, 4): 18 at n = 26, 24 at 35 (r = 9, a stack, not computed).

**1d. E17's two E8s on the nine links** (E8'' = N-perp, E8' = r E8'', r the mirror in d_0 = (-2,-2,1^7), CRY-1907).

    r(a) = a + lambda(a) d_0,   lambda(a) = a_i + a_j,      <a, r b> = <a, b> - 3 lambda(a) lambda(b)

- So span(S) + span(r S) is inside span(S) + Q d_0 for any S: **a mirrored E8 gives at most ONE new direction**.
  Rank of the 20 nucleon vectors with their 20 images: 7 in all 72 placements. Every union with A >= 8 has V = 0.
- One non-trivial 'angle' between the six nucleon dimensions and their image: cos = 1 - 14p/3, p = the share of
  tau_0 inside them. p = 4/7 (42 placements: one of the two links is an added, coloured place) or p = 1 (30: both
  among the five places and the origin): cos = -5/3 or -11/3 (= -cosh eta of CRY-1907). |cos| > 1: the form on the
  seven dimensions is LORENTZIAN (6 - 14p = -2 or -8). Fischer's inequality does not hold across this pair.
- Closed four in E8'' with k mirrored members (all k-sets with V > 0, all 30 fours, ten classes of placement):
  k = 1 (A = 5): never 0; 40 to 80 % between 0 and 1 (1/18, 2/9, 5/9, 13/18), the rest negative (-5/18 .. -107/18).
  k = 2 (A = 6): 16 to 18 % zero; positive 0 to 24 % (up to 4/9); the rest negative.
  k = 3 (A = 7): **never positive**: about half 0, half negative (a seven that spans the seven dimensions has the
  sign of the form). k = 4 (A = 8, two fours): **always 0**. No ratio is 1 and none above 1.
  In one E8 (CRY-1937) the same pairs give 1/2 or 0 (k = 1), 1/4, 3/16 or 0 (k = 2), 0 (k = 3, 4).

**3. Capacity, for the paper.** One holon has six independent nucleon directions (hypercharge, T3 and the places'
four: the colourless E6) and four at right angles. A second part at right angles adds 0, 0, 0, 2, 5, 6 at storeys
12 to 17 (4, 16, 40 nucleon-type roots from E6 on), whatever labels it is given; a mirrored copy of the same holon
(E17's links) adds one, and that one is time-like.

## GUIDE: against the measured table (run 2174's loader; nothing fitted; a unit = a set at right angles = (z, n), z, n <= 2)

| completion (fixed in predictions.md) | A <= 8, 27 | of 13 bound | A <= 16, 73 | misses, A <= 8 |
|---|---|---|---|---|
| baseline: nothing bound | 16 | 2 | 32 | |
| Q0 one unit (= R12) | **20** | 6 | 36 | He-6, Li-6, Li-7, Be-7, He-8, Li-8, B-8 called unbound |
| QA two units, E8s at right angles | 16 | 10 | 32 | n-4, H-4, Li-4, H-5, He-5, Li-5, Be-6, Be-8 bound; He-8, Li-8, B-8 unbound |
| QF two units in one E8, V > 0 | 15 | 8 | 31 | the seven light ones bound; Li-7, Be-7, He-8, Li-8, B-8 unbound |
| QC mirrored pair, V != 0 (all ten classes alike) | 17 | 10 | 33 | n-4, H-4, Li-4, H-5, He-5, Li-5, Be-6 bound; He-8, Li-8, B-8 unbound |
| QD mirrored pair, 0 < ratio < 1 | 15 (classes c4, c5: 14) | 8 (6) | 31 (30) | as QC and Li-7, Be-7 unbound (c4, c5: He-6, Li-6 too, Be-6 right) |
| QN mirrored pair, ratio not 0, not 1 | 17 | 10 | 33 | as QC |
| Qcap A <= 12 | | | 34 | |
| any number of units at right angles | | | 43 (calls all 73 bound) | |

**The one question** (Li-6, Li-7 bound; He-5, Li-5, Be-8 not): **no, for every completion.** QC and QN get four of the
five (Li-6, Li-7 bound, Be-8 unbound) and fail on A = 5 only; nothing here removes A = 5: a four with one more member
is never degenerate across the mirror. No completion beats one unit alone (20/27); every one calls n-4, H-4, Li-4,
H-5 bound, because two units put no cost on an uneven split of kinds.
Capacity against first existence: bound nuclides exist at every A <= 16 except 5; the capacity says nothing at 5
(5 <= 6) and puts the first need for more than one holon at A = 7, where nothing is seen. Closures 2, 8, 20, 28, 50,
82, 126: 8 appears (capacity at storey 15; two fours at 17), 20 is the count of nucleon roots; no other; 4j at right
angles is the alpha nuclei's count and includes the unbound Be-8. No mechanism; a comparison only.

## READING (kept apart)
- New directions for nucleons have exactly three sources: colour (inside one E8: the seventh member is a quark-type
  root), a second system at right angles that is at least an E6 (storey 15), or the one direction between two time
  axes (the mirror). Pixels give none.
- The second holon is empty for nucleons until it is an E6: at A4 and D5 the colourless part is the changer alone.
  It then opens by one slot, four slots, ten slots.
- Across the mirror the volume has a sign. A four with a triton or He-3 (lithium-7, beryllium-7) is never space-like:
  its volume is 0 or negative, i.e. the seven includes the time-like direction; two fours are always 0. If the sign is
  read as 'the union holds a clock of its own', seven is where it starts. The agent's remark, not a result.
- Shape: 'Be-8 collapses, Li-7 does not' comes out of the mirrored pair by rank (7); 'A = 5 does not exist' comes out
  of nothing tried so far (runs 2174, 2176, 2179, this one).

## Predictions: held and FAILED
Held: (a) the seventh member is coloured, Q / d^c type; (b); (c) the whole table (0, 0, 0, 2, 5, 6; orthogonal 0, 0,
0, 1, 2, 4), independence of the placement; (d) at most one new direction, k = 4 always 0, ratios negative for
p > 3/7, A = 5 not removed; Q0 = 20; units are exactly z, n <= 2; the one question: no, failing at A = 5.
**FAILED**: (1) 'ratio can be above 1': never (largest 13/18). (2) QA 'about 14': 16. (3) QF 'about 17': 15.
(4) QC '18 to 21 in its best class': 17 in every class (He-6, Li-6, Li-7, Be-7 right, as predicted, but seven light
unbound ones called bound, not three). (5) 'scores depend on the placement': QC and QN do not; only QD does.
Not predicted: p takes only the values 4/7 and 1, so the seven dimensions are Lorentzian in every placement; k = 3
never positive; no ratio equals 1; the three added places are X roots.

## Slips
- A check's text said 'D5 has two classes'; by the counts it has one; text corrected, no number changed. The sign
  check (k = 3 never positive, k = 1 never 0) was added after the first pass, from its printed values; no completion
  was added or changed after the scores.
- 'Classes' of placements are by signature (p and the values of lambda on proton and neutron roots), one
  representative each for the ratios and scores; not shown to be orbits of a group.

## Limits
- (c) uses only the sum E8 + E_(n-9) + line; norm-2 vectors of E_n that lie in neither part, and the other
  splittings (7, n-8), (4, n-5) of run 2170, not looked at. Whether the second part's own labels mean anything
  physical is a reading; its roots carry no charge of the first E8.
- (d) is one pair (E8', E8'') on the links; the first E8 of E17 (at right angles to both) is setting (c). Members
  restricted to nucleon vectors and their images; two units only, so nothing above A = 8 (7 for the mirror).
- A <= 16 scores are near the baseline by construction (two units). No hostile read.

## New relative to which record
CRY-1936 had the rank 6 and V = 0 from seven on in one E8; CRY-1937 the neutral wedge between E8s at right angles and
ratios in one E8; CRY-1927 that a second pixel does not help; CRY-1907 the mirror r and cosh eta = 11/3; run 2170 the
parts E_(n-9). New: which roots give the seventh direction (coloured ones only); why pixels cannot; the capacity by
storey 6, 6, 6, 8, 11, 12 with nucleon-type roots 0, 0, 0, 4, 16, 40 independent of labels; the mirrored pair adds
exactly one direction and it is time-like (p = 4/7 or 1); the sign rule by k (A = 5 never 0, A = 7 never positive,
A = 8 always 0); the scores of the combined rule.

Next computation: the same union with the kinds counted (a cost for n-4, H-4, Li-4, H-5: the uneven splits), i.e. the
product across units taken on the T3 block alone against the places' block, to see whether A = 5 separates there.
