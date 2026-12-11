# run2157: the eight places inside E8 and the closure series (notes/NUCLEUS.md, sections 4 and 5), with the source check (9 Dec 2026)

One exploratory run to a brief (a subagent's run). The discussion's write-up `notes/NUCLEUS.md` has counts on E8's
roots (section 4) and a series of closures read off the measured table (section 5) with no run folder and no
record. Here they are recomputed in one script with assertions, the choice of the five places is tested for
uniqueness, the "+ m - 1" of the series is looked for once, and the sources the write-up asks for are opened.

Files: `predictions.md` (closed before `run.py` existed), `run.py` (4.7 s; `PYTHONPATH=. .venv/bin/python
sims/run2157/run.py > sims/run2157/out.txt`), `out.txt`, `results.json`, `err.txt` (exit code), `draft_record.json`.
Nothing outside `sims/run2157/` was edited; no record filed; nothing committed. Run 2156 (section 3, five places) is
another agent's and is not repeated: of five places only what sections 4 and 5 need is rebuilt (the places, the
twenty nucleon roots and their kinds).

Words (the discussion's): a **place** is one of a set of roots with product +1 two by two; a **mover** is the
difference of two places; a root **fills k** places if its product is +1 with k of them and 0 with the rest, and is
**against k** if -1. Chronon = a root with its opposite. f = the day sum (frames a day), sigma = <a, u2> with u2 the
root the tick reverses. Kinds of statement: **[exact]** integers, every case enumerated and asserted in `run.py`;
**[by hand]**; **[reading]**; **[source]** read on a page that was opened (which page is said).
Labels: none of core's particle labels are used. "Proton root", "neutron root" are the discussion's names, rebuilt
exactly as its probe `rates.py` defines them (the twenty roots that fill three of the five places, split by their
bits on even and odd ticks); they are a naming.

## Searched first
`scripts/registry.py find` and `scripts/seen.py` with: "eight places", "grading", "magic numbers", "closure",
"three-filler", "56 28 8", "three-forms", "sl(9)", "SU(9)", "nucleus", "eight orthogonal", "A7 subalgebra"; the
block "One E8 at every place" of `SPINE-INDEX.md`; records CRY-1834, CRY-1835, CRY-1836 read whole; run 2153's lab
notes read.
- **CRY-1834 (run 2153) already holds** the growth 6, 3, 1 (six of nine sevens), 0; two sets of eight; no nine; in
  all of E8 483,840 fives (the number is also in CRY-1677) and 17,280 eights; the six joiners as one ring of the
  tick (neighbours 0, others +1); the two eights exchanged by the tick; the sorting 56 + 56 + 56 + 28 + 28 + 8 + 8;
  the A8 picture by hand (h_i = e_i - e_9); sum of the eight = -(3/2)(b +- u2), grade = -(f +- sigma)/2; no ninth
  place in E9 ("the frame is the ninth place" refuted); +-u2 is the three-filler of the three added places. Its
  title and statement do not carry: the three-filler counts by number of places, what brackets reach, the frames a
  day of the joiners as a statement (f = -5 is in run 2153's lab notes), the kinds as levels (lab notes only). The
  grading is "from memory; source not opened" there.
- CRY-1835, CRY-1836: the eight places appear as the grade vectors and the A7 of movers as the grade-0 layer;
  nothing on closures.
- "magic numbers", "closure" as shell closure: only CRY-158 / CRY-491 (an older lattice Green-function nucleus on
  the old line, not this) and the parked outline MAT-088. The series 2, 6, 14, 28, 50, 82, 126, 184 is only in
  `notes/NUCLEUS.md` and `notes/DECK-PLAN.md` (lines 3179 to 3197).
- "three-filler", "56 28 8", "three-forms", "sl(9)": nothing in the registry.

## Tested
1. Everything in section 4 of the write-up, for every set grown from the five (not one chain).
2. Whether the five places are a choice: all fives of E8 under its Weyl group; another order of the nine reflections.
3. The series: what C(m, 3) counts; one look for the "+ m - 1".
4. Sources: the grading; the series; what the shell model expects after 126.

## Results: STRUCTURE [exact unless marked]

**0. The harness.** `src/python/physics/engine.py`'s `WPERM`, `BIT` and root order are core's (asserted). The five places are
the one ring of five of the tick with product +1 and day sum -6 (the other is their opposites). The twenty roots
that fill three of the five split 10 + 10 by their bits; the split is the sign of sigma: proton roots sigma = +1,
neutron roots sigma = -1, both f = -3. The 30 closed fours have the five places as half sums, six each.
The changer is the root the tick reverses:

    c = p - n (same slot) = +u2,     <c, p> = +1 for all ten proton roots,   <c, n> = -1 for all ten neutron roots.

**1. Joining.** 6 roots can join the five; 3 join each of the 6 sixes; of the 9 sevens, 6 take one more and 3 take
none; 2 sets of eight; none takes a ninth. As the write-up and CRY-1834.

**2. Three-fillers and the sorting.** Roots that fill exactly three places, none against:

    5 places: 20 (= 2 C(5,3))      6 places: 20 = C(6,3) on all six sixes
    7 places: 35 = C(7,3) on the six sevens that lie in an eight;  0 on the three sevens that take no eighth
    8 places: 56 = C(8,3) on both

The three sevens with no eighth add two joiners opposite on the ring of six (their difference is +-u2); on them
the roots fill 2, 4 or 6 places (42, 35, 14) and none fills three. On both sets of eight all 240 roots sort

    8 + 28 + 56 + 56 + 56 + 28 + 8      grade(a) = (1/3) sum_k <a, h_k> = 3, 2, 1, 0, -1, -2, -3,

places, fill six, fill three, movers, against three, against six, opposites. The 56 at grade 0 are exactly the
movers h_i - h_j. With the rank's 8 at grade 0: 8 + 28 + 56 + 64 + 56 + 28 + 8 = 248. Which grading it is:

    w = (1/3) sum_k h_k is a lattice vector, <w, w> = 8, and a Weyl image of the fundamental weight of node 2

(Bourbaki's numbering, core's: the node off the chain; removing it leaves A7; its mark in the highest root is 3).
Two three-fillers with product -1 add to a six-filler (280 pairs). Three three-fillers add to a root in 840
unordered triples (products -1, -1, 0), always a place.

**3. Brackets from the three-fillers** (sum at product -1, difference at +1, opposites):

    5 places: 72 = all roots orthogonal to an A2 (an E6);   6 places: 72, an E6 again, a different 72 for each six
    7 places (in an eight): 126 = all roots orthogonal to one root (an E7); that root is the eighth place
    7 places (no eighth): nothing (there are no three-fillers);   8 places: 240

On five places the 72 are the 5 places, 20 nucleon roots, their opposites, the 20 movers and +-u2.

**4. The tick.** The six joiners are one ring of six: product 0 with the next, +1 with the next but one and with
the opposite one; sigma alternates -1, +1 round the ring. The two eights are the five with every second joiner; one
tick sends each to the other; two ticks keep it and turn its three added places in a ring of three. Frames a day:

    f(h) = -6 for the five places,     f = -5 for the six joiners.

CRY-1834's identity rechecked: sum of the eight = -(3/2)(b +- u2), grade = -(f +- sigma)/2.

**5. The kinds as levels.** On the eight whose added places have sigma = -1: proton roots fill three, neutron roots
fill six, electron roots (opposites of proton roots) are against three, neutrino roots against six. On the other
eight the kinds are exchanged. A proton root and a neutron root with product -1 add to a place, in 6 ways a place.
Which set is "the one" is a convention: one tick exchanges them.

**6. Uniqueness.**

    483,840 fives in E8 = one orbit of the Weyl group,   696,729,600 / 483,840 = 1440 = 5! x 12
    (8 roots are orthogonal to a five: A2 + A1, Weyl order 12);   17,280 eights = |W| / 8!;   no nine.

Every five has exactly 6 joiners and lies in exactly 2 eights (checked on all 483,840). So 1, 2, 3 above hold for
every five, the same numbers (rechecked on one other five). What depends on the five: the tick keeps exactly 2 of
the 483,840 as sets (the places and their opposites; CRY-1685 has this in Lean), so 4 and 5 (ring of six, the
eights exchanged, -6 and -5, the kinds) are statements about the tick's five only; for another five the joiners
are not a ring of the tick and its members have day sums -5 .. -1. For the opposite five everything is mirrored
(joiners the opposites, f = +6, +5). With the other order of the nine reflections in core (`LITERAL_ORDER`): another
five (as roots), the same statements: day sums -6 and -5, joiners one ring of six with the same products, 6, 9, 2,
0 sets, the eights exchanged.

**7. The series: what is counted.**

    2 [C(m,3) + m - 1] (m = 2..9) = n (n^2 + 5)/3 = 2 [C(n,1) + C(n,2) + C(n,3)] (n = m - 1 = 1..8)
                                  = 2, 6, 14, 28, 50, 82, 126, 184;     next 258.

(a) As the write-up reads it (m places, C(m,3) three-fillers): C(m,3) is the count of three-fillers for m = 6, 8,
and for m = 7 on six of the nine sevens; at m = 5 the three-fillers are 2 C(5,3) (ten of each kind); for m = 2, 3, 4
C(m,3) = 0, 1, 4 counts the neutron (or proton) roots whose three filled places lie in m of the five; at m = 9
there is no set of places and C(9,3) = 84 counts no three-fillers.

(b) Found (predicted by hand before the run, prediction 12): on a set of eight every root that is not a mover is
named by one, two or three places, and each such name belongs to exactly one root and its opposite:

    h_i (8)        +-(h_i + h_j - s/3) (28: the six-filler that leaves i, j empty)
    +-(h_i + h_j + h_k - s/3) (56: the three-filler of i, j, k),        s = sum of the eight places.

So the roots whose names lie in a chosen n of the eight places number, for every choice of the n,

    2 [C(n,1) + C(n,2) + C(n,3)] = 2, 6, 14, 28, 50, 82, 126, 184     (n = 1..8),      184 = 240 - 56.

That is the whole series as an exact count inside E8, with nothing left over: the "+ m - 1" is C(n,1), the places
themselves, once C(m,3) = C(n,3) + C(n,2) is split (Pascal) into triples and pairs on one place fewer. At n = 5
with the tick's five: 50 = 5 places + 10 proton + 10 neutron roots, with opposites (electron, neutrino roots). The
steps 2, 4, 8, 14, 22, 32, 44, 58 are 2 [1 + (n-1) + C(n-1,2)]: the names that contain the n-th place.
Honest weight: given the sorting (CRY-1834) this count is automatic (it IS the sorting, cut by subsets). It is new
only as the observation that the write-up's series equals it term by term, one place earlier than the write-up
reads it, and ends at 184 = every root off the movers, with 258 > 240.

(c) The 126 reached by brackets on seven places (the E7 orthogonal to the eighth place) is not the 126 named by
seven places: they share 70 roots (the three-fillers and their opposites); the E7 has 42 movers and 14 six-fillers
where the named set has 14 places and 42 pair roots. On the six sevens in an eight the roots that fill one, two or
three of the seven are 7, 21, 35 (a third set of 2 x 63 = 126); not so at 5, 6 or 8 places (30, 30, 20; 18, 30, 20;
0, 0, 56).

(d) Candidates for "m - 1" on m places, m = 5..8 (looked for m - 1 and 2 (m - 1)), all in `out.txt`: every class
size by (fills, against); ranks of the movers, the places, the three-fillers; joiners left (6, 3, 1, 0); rings of
the tick met by places, three-fillers, movers; distinct day sums and sigma of the three-fillers and movers; sums of
f over places (-30, -35, -40, -45) and three-fillers; three-fillers by f and by sigma; three-fillers kept by one
tick; ring-of-six members that are places or stand at product 0 with one; places stepping a frame on a tick.
**Only the rank of the movers (the system A_(m-1)) holds m - 1 at every m**; that is trivial and is a dimension,
not a class of roots. No class of roots has m - 1 or 2 (m - 1) members at every m (at m = 5 the 8 roots orthogonal
to all five places equal 2 (m - 1) once; at m = 6 the three-fillers split 10 + 10 by f; neither carries on). Not
tried: counts on the raster (several pixels), closed fours with multiplicity (the write-up's own failed test),
anything with the modem's carriers, E12.

## READING (kept apart)
- "The sorting is the textbook grading": yes, see sources; it is a published decomposition, a target reached, not
  ours.
- "Closures of a kind are the series": the series is the textbook's, see sources: it is the shell model's own
  count with spin-orbit, known as Haxel's guess. So matching 28 .. 126 is matching the textbook formula; the table
  has 8 and 20 where the series has 6 and 14.
- Two readings of the series on places now stand, both readings, neither forced:
  (A) the write-up's: m places, three-fillers C(m,3) plus an uncounted m - 1; 126 at eight places; 184 would need a
  ninth place; our prediction "no closure at 184".
  (B) this run's: n places, every root named by up to three of them; 126 at seven places, **184 at eight, the last
  count there is (all 184 roots off the movers); the first term with no count is 258**. On (B) E8 would say "184 is
  the last closure, none at 258", not "none at 184".
  What speaks for (B): every term is an exact count and nothing is left over. What speaks against: at five places
  (B) gives 50, while the discussion's own counted closure on five places is 28 (fourteen fours, a raster count,
  section 3, run 2156's subject); (B) needs "one place" for the closure 2, and has no reason why a closure should
  be "all names within n places". What speaks for (A): the five-place count 28 and our picture; against: the
  m - 1 has no count on m places (d), m = 7 has three-fillers on only six of nine sevens, and m = 2, 3, 4 need
  subsets of the five. Neither reading derives a closure as an energy gap.
- "The kinds are levels": the kind is the sign of sigma, and the two eights are the two signs; that the three-level
  and six-level are neutron and proton is the discussion's naming.

## Sources (opened 9 Dec 2026; what was actually read is said for each)
**The grading.**
- F. Riccioni, P. West, "The E11 origin of all maximal supergravities", arXiv:0705.0752 (2007) (JHEP 0707:063 per
  the reference list of the next paper's PDF text; not checked on the journal page). Read: the HTML rendering of the
  arXiv paper, section 4, D = 3, eq. (4.45): the one-forms are in the SL(8,R) representations 8bar, 28, 56bar,
  63 + 1, 56, 28bar, 8, giving the 248 of E8 (eq. 4.48).
- H. Godazgar, M. Godazgar, M. J. Perry, "E8 duality and dual gravity", arXiv:1303.2035 (2013), DOI
  10.1007/JHEP06(2013)044. Read: abstract page and the HTML rendering: E8 "usually written in terms of an SL(9)
  decomposition" with generators M, V^(abc), V_(abc) (9 indices), then cut to SL(8): K^a_b, R^(abc), R_(abc),
  R^(a1..a6), R_(a1..a6), R^(a1..a8,b), R_(a1..a8,b) (eqs. 7, 8, 50 to 56), and the sentence giving 248 = 8 + 28 +
  56 + 63 + 1 + 56 + 28 + 8 under SL(8) for the generalised coordinates.
- M. Borovoi, W. A. de Graaf, H. V. Le, "Real graded Lie algebras, Galois cohomology, and classification of
  trivectors in R^9", arXiv:2106.00246 (2021). Read: the abstract only: SL(9,C) on trivectors of C^9 is the
  theta-representation of a Z/3Z-grading of E8, and the complex classification is Vinberg and Elashvili's of 1978.
  Vinberg and Elashvili's paper itself was NOT opened.
- So precisely: our seven levels are **the Z-grading of e8 by the node whose removal leaves A7** (grade = the
  coefficient of that simple root; g_0 = gl(8), g_(+-1) = three-forms and their duals (56), g_(+-2) = six-forms (28),
  g_(+-3) = 8), which the supergravity literature writes as the GL(8) or SL(8) decomposition of E8 in three
  dimensions; it is the cut, by one marked index, of the Z/3 grading e8 = sl(9) + trivectors + dual trivectors
  (80 + 84 + 84). The identification of OUR grade with that node is computed here (section 2 above), not read.
  Not found on a page: the dimension list written as a grading with the levels -3..3 in a mathematics text
  (Wikipedia's E8 article, first 100,000 characters read, has neither SU(9) nor this grading). A textbook citation
  (a table of Z-gradings) is still owed if the paper wants one.

**The series.**
- OEIS A033547, "Otto Haxel's guess for magic numbers of nuclear shells": 0, 2, 6, 14, 28, 50, 82, 126, 184, 258,
  350, 462; a(n) = n (n^2 + 5)/3; comment: Haxel gave a construction procedure, the formulas are due to Wolfdieter
  Lang; it equals 2 x A004006. Links listed there (NOT opened): O. Haxel, Physikalische Blaetter 50 (1994) 339;
  O. Haxel et al., "On the 'Magic Numbers' in Nuclear Structure", Phys. Rev. 75 (1949) 1766. Read: the OEIS page.
- OEIS A004006: a(n) = C(n,1) + C(n,2) + C(n,3) = n (n^2 + 5)/6: 0, 1, 3, 7, 14, 25, 41, 63, 92, 129. Read: the page.
  No comment there on E8 or on nuclei beyond the cross-reference.
- Wikipedia, "Magic number (physics)" (read 9 Dec 2026): the higher numbers "are generated by" 2 (C(n,1) + C(n,2) +
  C(n,3)), giving 184, 258, 350, 462 as earlier predictions, and the page says the sequence cannot be extended in
  this way; further predicted numbers quoted there: protons 114, 122, 124, 164; neutrons 184, 196, 236, 318.
- Wikipedia, "Nuclear shell model" (read 9 Dec 2026): oscillator closures 2, 8, 20, 40, 70, 112 (twice the
  tetrahedral numbers); with spin-orbit the shell sizes 2, 6, 12, 8, 22, 32, 44, 58 summing to 184; "the numbers of
  states after the 4th shell are doubled triangular numbers plus two"; "the upper magic numbers are 126 and,
  speculatively, 184 for neutrons, but only 114 for protons".
- [by hand] So the series is the textbook's: with spin-orbit a shell is an oscillator shell N (N + 1) less its
  highest orbital (2N states) plus the lowered orbital of the shell above (2N + 2), N (N + 1) + 2 states; the sums
  are n (n^2 + 5)/3. The "+ m - 1" is, in the textbook, one pair gained a shell. The series' 6 and 14 are the
  spin-orbit subshell closures; the measured 8 and 20 are the oscillator's.
- D. T. Tran et al., "Evidence for Z=6 'magic number' in neutron-rich carbon isotopes", arXiv:1709.03355, DOI
  10.1038/s41467-018-04024-y. Read: abstract only: "the smallest SO-originated magic number (subshell closure) at
  the proton number 6". (So 6 has measured support in carbon; 14 was not looked up.)
- E8 and magic numbers: one hit, I. R. C. Buckley, "Nuclear Magic Numbers and Exceptional Lie Algebras", Zenodo
  working paper, 1 May 2026, DOI 10.5281/zenodo.19960386. Read: the record page only (not the PDF): a catalogue of
  coincidences presented as open questions, magic numbers "may admit an interpretation as closure counts of
  sub-geometries in Bruhat-Tits buildings"; E8 only as a keyword; no gl(8) grading, no places, 184 not mentioned on
  the page. Nothing peer-reviewed found that derives shell closures from E8. Two web searches; not a full review.

**After 126.**
- M. Bender, K. Rutz, P.-G. Reinhard, J. A. Maruhn, W. Greiner, "Shell structure of superheavy nuclei in
  self-consistent mean-field models", arXiv:nucl-th/9906030 (Phys. Rev. C 60, 034304 per citing lists; journal page
  not opened). Read: HTML rendering, first 100,000 characters: spherical doubly magic superheavy nuclei at
  Z/N/A = 114/184/298, 120/172/292 or 126/184/310 depending on the parametrization; Z = 114 only for forces that
  overestimate the proton spin-orbit splitting; 114/184 is the traditional macroscopic-microscopic prediction.
- M. Bhuyan, S. K. Patra, "Magic nuclei in superheavy valley", arXiv:1111.6487, Mod. Phys. Lett. A 27 (2012)
  1250173. Read: abstract: Z = 120 the next proton number; N = 172, 182/184, 208, 258 the next neutron numbers.
- So the statement our prediction stands against: **N = 184 is the expected next neutron closure in the
  traditional models and in most self-consistent ones (some relativistic ones put it at 172 as well or instead);
  for protons the models disagree: 114, 120 or 126. Nothing past N = 126 is measured as a closure; the heaviest
  nuclei made have 177 neutrons (the write-up's figure, not checked here).**

## Predictions: which held, which FAILED
1, 3, 5, 6: held (on file). 2: **FAILED in part**: "35 for every seven" is wrong; the three sevens with no eighth
have no three-fillers. 4: held; the E7 and E6 identifications held; the question "the same 72 on five and six" has
the answer no. 7: held (kind = sign of sigma). 8: held (840; the probe's 529 is its loop order: reproduced). 9: held.
10: held. 11: held, with the same correction at seven. 12: held. 13: held (only the trivial rank). 14: held in
substance; the sources found are Riccioni and West and Godazgar, Godazgar and Perry, not the ones I named; Vinberg
and Elashvili confirmed only through a later abstract. 15: held. 16: held.

## Slips and corrections
- First run stopped on my assertion "35 three-fillers on every seven" (prediction 2); the assertion now states
  what is found.
- The write-up (section 2 and DECK-PLAN line 3071) has "c.p = -1, c.n = +1" for the changer c = p - n; computed:
  <c, p> = +1, <c, n> = -1 for all ten of each (c = +u2). A sign in the write-up, or its c is n - p.
- Run 2153's lab notes quote "529 triples" of three-fillers adding to a place; the unordered count is 840.
- The write-up's "35 on seven" and "126 on seven" hold for six of the nine sevens.
- `err.txt` holds only the exit code of the last run.

## Limits
- Computed, not proven; finite counts, good candidates for Lean (the sorting on eight, the names, the orbit count).
- Nothing here touches energies: no binding, no gap. The series against the table is the textbook's own match.
- The source check: pages named above; Haxel's papers, Vinberg and Elashvili, the journal pages and any textbook
  table of gradings were not opened. The search for E8 and magic numbers was two queries.
- The candidates in (d) are a list, not a proof that nothing counts m - 1.
- Not read by a hostile referee.

## New relative to which record
- Relative to **CRY-1834**: the three-filler counts by number of places and their failure on three of the nine
  sevens; what brackets reach, identified (E6 orthogonal to an A2, E7 orthogonal to the eighth place, E8); the
  grade vector as the fundamental weight of node 2 (so which published grading this is); the kinds as levels with
  the kind as the sign of sigma and the changer as +u2; all fives one Weyl orbit with 6 joiners and 2 eights each
  (CRY-1834 has the numbers 483,840 and 17,280, not the orbit); the second order of the reflections; the source
  for the grading opened.
- Relative to **CRY-1676 to CRY-1678, CRY-1685**: nothing new on the five themselves.
- Relative to `notes/NUCLEUS.md` section 5 (no record): the series is OEIS A033547 and the textbook's spin-orbit
  count; it is an exact count of named roots on n = 1..8 places ending at 184 = 240 - 56; the candidates tried for
  m - 1; the two readings and what each says about 184.

## The one computation I would do next
Test reading (B) against reading (A) where they differ and something is measured: (B) says the closure at 28 is
"four places" and 50 "five places", (A) says 28 is five places. Run 2156's raster count gives 28 on five places
(fourteen fours). Count, on the raster with the exact search of section 3, how many fours fit on four, six and
seven of the eight places with the kinds as levels: if the raster gives 14, 28, 50 (or 28, 50, 82) of a kind the
series has a count with the same origin as nickel-56; if not, the heavier closures are not raster counts under
either reading.
