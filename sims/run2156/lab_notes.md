# run2156: section 3 of notes/NUCLEUS.md ("What is exact on five places") recomputed (9 Dec)

One run, one file: `run.py` (src/python/physics/ and src/python/physics/engine.py only; scipy milp for the integer programme; ~40 s). `out.txt`,
`results.json` (every asserted statement with its detail), `predictions.md` (written before running), `draft_record.json`
(four draft records). Nothing outside this folder touched; no record filed; no git.

## Searched first
`registry.py find` / `seen.py`: "deuteron", "closed three", "five places", "helium", "nucleon root", "changer", "kind changer",
"magic number", "nickel", "five roots product", "helium-4". On file: CRY-1834 (run 2153: the five places = the five chi of CRY-1676 to
1678, growth to eight, 20 movers, and in its run the 20 nucleon roots in rings of ten, the 30 closed fours and their half-sums = the five),
CRY-1835, CRY-1836, CRY-1812, CRY-1829, CRY-975. Not on file at all: closed threes of the small nuclei, kinds, changer, slots, capacity,
frames of a closed four, the summed-root formula, pair products (0 records for 'helium-4', 'deuteron root', 'changer', 'nickel'). The
SPINE-INDEX block 'One E8 at every place' holds the plate records; nothing for a nucleus (rung 'no section yet: the nucleus from E8 units').

## Predictions (predictions.md) against results
Held: P1 to P7 (all counts), Q1 (slots are two rings of five, not a ring of ten), Q3 (the choice of five is a symmetry), Q4 (exactly two of
the four alternating labellings work), Q5, and the main suspicion Q2 (the "15th does not fit" is about the beam's pile). Failed: none of the
predictions. Slips in my first version of the checks: I expected `c.p = -1` for c = p - n (it is +1: the write-up has the signs reversed),
and expected the stepping pair of an alpha to be neutrons on some ticks and protons on the rest (it is the neutrons of that tick every
time; the kinds swap each tick so "five ticks on, the other two" is the same sentence). Both are recorded as checks with the true values.
Wasted time: a wrong belief that the run was hung (the clock in this environment made waits unreliable); the capacity search is 40 s.

## What reproduced (all by exact integers; 74 statements asserted, on both five-sets)
STRUCTURE unless marked READING.
- A. E8 has 483,840 fives of product +1 (CRY-1834 had the number); Weyl group transitive on them (BFS); the tick keeps exactly two, a set and
  its opposite (5-cycles, day sums -6 / +6). Everything below holds on both, with frame signs reversed (B1).
- Closed threes (bracket closure of the roots, count of unordered chronon triples a+b+c=0): k places give 1, 4, 10, 20 = C(k,2)+C(k,3) for EVERY
  subset of k places; two places: exactly one closed three (h, -h', h-h'); three places add one.
- Five places, W h_i = h_(i+1), 20 movers; 20 nucleon roots (product +1 with three places, 0 with two), every orbit 10; ten slots, two roots each
  (product +1), the twin five ticks on; 30 closed fours (2 + 2 roots, product 0 two by two), six at each place, summed root = 2h.
- Clocks: a place steps one frame on one tick in five, 6 a day (down for day sum -6); nucleon root orbit 10 alternating kind, -3 frames a day, at
  ticks 10, 20, 30 it is itself at frames -1, -2, -3 (the "three holders at frames 0, -1, -2" are the three recurrences); 30 closed fours are three
  rounds of ten, each visiting each place twice; the four five ticks on is at the same place (4 joins, 12 apart); 60 = 20 x 3 = 15 x 4.
- Electron/neutrino: opposites of proton/neutron roots; they are exactly the roots of E8 with bit sums (9,-6) and (-6,9) (ten each).
- Summed root: s_p + s_n = 2 sum h, s_p - s_n = 10 c; |sum h|^2 = 30, c.sum h = 0, |c|^2 = 2; the formula (3/10)A^2 + (1/2)(N-Z)^2 is an identity.
- Pair products: like kind +1 on 30 of 45, 0 on 15 (both kinds); proton-neutron -1 on 30, +1 on 10 (the twins), 0 on 60.
- Alpha in the frames: 162 / 378 / 360 of 900; on the 180 place-step ticks exactly two nucleons step (always the neutrons of that tick); after ten
  ticks a four is itself, one frame down.
- Capacity, counting: at most 2 a root gives 10 fours (two a place), 3 gives 15 (three a place), both attained also with distinct fours.

## What did not reproduce as written, or needs a qualifier (what the second read adds)
1. "Fourteen fit on the raster and the fifteenth does not (nickel-56)". The integer programme part is exact and reproduced (ten fours: only
   (2,2,2,2,2) at cap 2; fifteen: only (3,3,3,3,3) at cap 3), and the beam piles give the discussion's numbers (cap 3 up to 14, cap 4 at 15 and 16;
   the beam's 15-pile has most even colouring (4,4,3,2,2)). But the colouring there was a heuristic and the piles the beam's. I redid it exactly:
   every connected 15-pile around an inside four (cuboctahedral 13-cluster + 2 sites; 1,089 piles, not reduced by symmetry): 765 have a proper
   5-colouring with classes (3,3,3,3,3), and the densest 15-pile (44 pairs, 40 triangles) is one of them; the beam's (43, 39) is not the densest.
   So the stop at 14 is a property of the beam pile. Piles without an inside four are no obstacle at all (a line fits). What was NOT done: the
   exact max-contact piles at 15 without inside four, and any rule choosing the pile. Could I redo the discussion's search? The integer
   programme yes, identically; its pile no: it is a beam, not a theorem.
2. "Deuteron, triton, helium-4 make 1, 4, 16 closed threes": these are the MAXIMA over slot choices. Deuteron: (2 chi, 0) in 60 of 100,
   (3, 1) in 40. Triton: 0 / 1 / 4 in 60 / 150 / 240. Helium-4 over 2025: 0, 1, 2, 4, 10, 16 (in 30, 240, 30, 405, 840, 480); 16 only for 480
   choices (one place + four movers: 360; three places + six movers: 120). The 30 closed fours close to 4 chronons with NO closed three. So the
   helium-4 of "section 3" is the richest slot choice, not the closed four that carries the rest of the section (the alpha).
3. "The ten slots of a kind are a ring under the tick": no. The 20 nucleon roots are two rings of ten; the ten slots are two rings of FIVE
   (pentagon edges and pentagram edges of the five places), each slot twice in a ring of ten.
4. "c = proton root - neutron root, c.p = -1, c.n = +1": with that c the products are c.p = +1 (ten of ten), c.n = -1; the signs hold for n - p.
5. "|sum|^2 = (3/10)A^2 + (1/2)(N-Z)^2 for an evenly filled nucleus": it is the length of the sum with weights Z/10, N/10 on the roots (mean root).
   For actual distinct roots it is exact only for full kinds ((10,10): 120; (10,0): 80); (1,1): formula 1.2, actual 2 to 6, mean 3.6; (2,2): 4.8
   against 6 to 16, mean 9.07.
6. "The 30 closed fours are three rounds of ten": true, but the rounds are not alike: one uses each nucleon root twice; the other two use ten roots
   once and ten three times (a mirror pair). "30 = 5 x 2 x 3" is the place clock, the kind clock and the round, and the three rounds are not
   a clock of three on equal terms.
7. Alpha: "exactly two of its nucleons step down" on the place-step tick: right; incomplete: on the other 720 ticks two nucleons step one up and one
   down (-1, 0, 0, +1), so the four's frames are not still between place steps.

## What depends on a choice
- Which five roots: not a free choice. 483,840 fives, one Weyl orbit; the tick keeps two (a set and its opposite), related by negation, which
  commutes with the tick; every statement holds on both (frame signs reversed). Which tick is not tested: W is core's STANDARD_ORDER.
- Which kind is proton: four labellings alternate along the rings; two give the statements (a swap of each other: proton <-> neutron names),
  two give no closed four and two changers. The kind is the day's bit sum on even against odd ticks (EO): STRUCTURE; the names READING. The
  colourless condition of the discussion's probes is not needed.
- Which pile: the capacity stop depends on it (item 1). The raster itself (sites x+y+z even, twelve face-diagonal neighbours, neighbours at
  different places) is the discussion's put-in, not checked against the plate (CRY-1812) here.
- Cap 3 is not a free number: a root fills three places; cap 2 (ten fours) is the other count with a measured echo (reading only).

## STRUCTURE or READING, statement by statement
STRUCTURE: everything above that is a count. READING: calling the roots proton, neutron, electron, neutrino; a place a deuteron; a slot a seat; a
closed four helium-4/an alpha; the changer a beta-decay step; 10 fours calcium-40, 14 nickel-56, 60 states a day; the pile as a nucleus.

## Limits
Raster and piles as above (beam reproduced; exhaustive only for inside-four piles of 13 to 15 sites; sizes 16+ not redone). Capacity feasibility
by scipy milp (HiGHS), none timed out; infeasibility is the solver's word, not a certificate (the cap-3 and cap-2 vectors are small and could be
checked by hand or DFS). Closed threes over 2025 helium-4 choices all computed, none sampled. Closure is under the bracket within E8's roots.
Frame sign conventions follow physics.tick (BIT = <a, theta> of the root just hopped to). No measurement used. Not read by a hostile referee.

## New relative to which record
On file already (CRY-1834): five places and their uniqueness among tick rings, 20 movers, 20 nucleon roots in rings of ten, 30 closed fours with
half-sums the five. New: Weyl transitivity on fives; closed-three counts for every subset and the slot-choice distributions; kind from EO and the
two failing labellings; changer and its signs; slots as two rings of five; e/nu as the roots with opposite bit sums; summed-root formula and its
range; pair products; capacity (counting, place-count vectors, exact colourings; the correction of the 15th); clocks of closed fours; the alpha
in the frames (spread 162/378/360 and the 720 quiet-place ticks). Not new: 162/378/360 etc. as numbers (they are the discussion's); here they are
asserted from physics.

Next computation: the densest 15- and 16-piles without the beam (exact max-contact search in the raster), and the same capacity test with
the plate's own hop (CRY-1812/1835) in place of the face-diagonal raster.
