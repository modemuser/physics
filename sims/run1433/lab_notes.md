# Run 1433: do NOTs come in pairs? Three candidate reasons tested exactly (28 Nov)

Brief from the integrator, after the eight-wires explorer (runs 1430 to 1432) said "the map has no
reason for NOTs in pairs" and.

Three candidate reasons, the integrator's guesses, not results, not adopted:
A. the bridge's own construction (copies plus a row of NOTs; a link holds a wire and its NOT);
B. the tower's own pairs (the piano's slot k with slot k+4; "we double it");
C. the map's own twist (one irremovable flip; the two E8s of our remembered image).

## Searched first

- `registry.py find NOT pairs parity`, `find twist flip relabel`, `find pair parities sixteen`,
  `find half spin odd`; `seen.py nots in pairs`, `seen.py two E8 film`.
- Found and read: BOT-217 (lead: the horizon is a twist), BOT-218 (ring of one-wire gates:
  relabelling keeps only the parity of the flips; proven), BOT-221 (NOR/AND against NAND/OR: one
  flip on the written wire apart; proven), BOT-222, BOT-240 (lead: chord parity as the Z2 grading
  D8 + half-spin), BOT-247 (our image of two E8s), BOT-059, BOT-310, BOT-311, BOT-314, BOT-318,
  BOT-326, BOT-327, BOT-329, MAT-046, MAT-094, MAT-133, MAT-134, MAT-135, BOT-228.
- Lean read: Mixed/Bridge/EightWires (whole), TopDown/Bridge/SignedCounts (whole), headers of
  TopDown/Bridge/DifferenceTwoLayers, TopDown/Bridge/DifferenceParity, TopDown/Floor/Twist (definitions),
  TopDown/Rule/TickAsRounds (definitions of round1..3, scatter8, mirror8, par, norSign, nandSign).
- `seen.py nots in pairs` finds only runs 1431 and 1432 (the explorer). Nothing on the map reads
  the odd sign patterns as a second copy of E8, and nothing ties NOR against NAND at a place of
  eight links to a count of NOTs on wires.
- Name check: sims/run1433 and Mixed/Bridge/NotsInPairs.lean were free.

## Tested

Coordinates as in EightWires (doubled: pairs have entries ±2, sign patterns ±1). E8 = 112 pairs
and 128 sign patterns with an even number of minus signs; "the odd copy" E8' = the same 112 and
the 128 patterns with an odd number.

A. For every bundle the map's nets hand on, and every single bit of the source, how many wires of
   the bundle flip when that one bit flips (for every state of the rest where the net is not
   linear). Nets: the two-slit net of SignedCounts (S, V, the two paths, the two ports, the pair
   grids, the event of two done twice); a row of NORs read as BOT-326's link (old layer with new
   layer), on a ring where every wire is read twice, and on the doubling wirings a1, a2, a4 of run
   1401; whole layers of plain NOR nets one, two and three layers deep (BOT-327's setting),
   wirings a1, a2, a4; the three-NOR difference bundle of DifferenceParity.diff_at_odd_lag; an even
   ring of NOTs read over one lap and over two laps at one gate, and at one tick across all gates
   (BOT-329).
B. The pairing (k, k+4) in wire coordinates: sign changes that keep the four pair parities; which
   of the 128 and 112 respect the pairing; the stabilizer of the pairing in E8's symmetries (as a
   monomial group, and as the stabilizer of the frame of eight root lines e_k ± e_(k+4)); roots
   per storey and their split into pairs and patterns; where the count doubles exactly.
C. (i) E8' as a root system (closed under its own mirrors; whole inner products); E8 ∩ E8',
   E8 ∪ E8' against the vectors of squared length 2 in the dual of D8; inner products between the
   two copies. (ii) scatter8 and mirror8 on E8'; the rule with one NOT before, after, both.
   NOR against NAND as a pattern of NOTs. (iii) a tick with one NOT: does it alternate copies;
   whether the two copies' mirrors together close.

## Predicted before (saved before the first real run)

My predictions (the agent's), with the integrator's where given:
- A: FAILS as a general reason. Odd cases on: each path S ++ V of the two-slit net (one copy of
  each source bit); BOT-326's two-layer link (flipping one old wire flips itself and those NORs
  whose other input is a nought: parity depends on the state); whole NOR layers (state
  dependent); the ring of NOTs over one lap (each start bit once). Even on: the two ports and
  anything after the second event of two (each bit 2^(k-1) times, k events). So A holds exactly
  only in the copies-and-NOTs construction from the second event on. Side prediction: at n = 2
  the ports are bundles of 8 wires whose number of ones is always even: they always lie on E8's
  128, never on the odd 128.
- B: keeping the four pair parities means the set of NOTs is a union of whole pairs: 16 sets of
  the 128 even ones; strictly stronger than "even". The 128 even patterns are exactly those whose
  four pair parities have an even number of minus: 8 of the 16 parity classes, 16 patterns each.
  Pairs inside one tower pair: 4 x 4 = 16 of the 112. Monomial stabilizer of the pairing:
  384 x 128 = 49152. Frame stabilizer: 696729600 / 2025 = 344064 if E8's symmetries move all 2025
  frames into one another (I expect yes). Roots per storey double exactly at storeys 1 to 2, 2 to
  3, 4 to 5 only; the sign patterns per storey are 2, 2, 4, 8, 16, 32, 64, 128, doubling at every
  step from storey 2 on. So "the patterns double" is exact where the roots do not; whether that
  is what we meant is a reading.
- C: (i) E8' is a root system isomorphic to E8 by a NOT on one wire (textbook: the two half-spin
  classes of D8); intersection 112; union 368 = all vectors of squared length 2 in D8's dual; the
  union is not a root system: inner products between even and odd patterns are halves.
  (ii) scatter8 and mirror8 keep E8 and do NOT keep E8': they carry odd patterns to quarter
  entries. The rule with one NOT before and after keeps E8' and not E8. NOR against NAND is
  mirror8 = minus (NOTs on four links) scatter8 (NOTs on four links): an even number of NOTs, so
  NOR against NAND is NOT the passage between the copies. (iii) a tick with one NOT does not
  alternate: E8 goes to E8', and the next tick carries E8' off both. The mirrors of the two copies
  together do not close (a product of order infinite: trace 6 + 1/4 not whole).
- Overall: "NOTs in pairs" is not forced by A, B or C. B gives a stronger pairing that implies it
  where it is put in; C gives the exact meaning of a single NOT (the passage to the other copy),
  but the map's rule does not take it.

## Results

All computed exactly (integers and fractions), every case of the listed sizes; `results.json`.
Items marked Lean are in `Mixed/Bridge/NotsInPairs.lean` (checked with
`lake env lean -DautoImplicit=false`; see Slips for the outcome).

### A. The bridge's nets: how many of a bundle's wires one source bit flips

| Net, bundle | wires flipped by one source bit | parity |
|---|---|---|
| two-slit (n = 2, 4), S, either path S ++ V, S ++ NOT V | 1, every case | odd |
| two-slit, the two ports (second event of two) | 2, every case | even |
| two-slit, the third event's two bundles | 4 | even |
| two-slit, pair grid of a port | 24 (n = 2), 56 (n = 4) | even |
| BOT-326's link (old layer ++ new layer), ring read twice, sizes 2 to 10 | 1, 2 or 3 (9220 of 18432 cases odd) | mixed |
| BOT-326's link on a1, a2 (sizes 2 to 10), a4 (2, 4, 8) | 1, 3 or 5, every case | odd always |
| whole layers 1, 2, 3 and layers k−1 ++ k (k ≥ 2), a1, a2 (sizes 2 to 5), a4 (2, 4) | even, every case | even |
| the three-NOR difference bundle (DifferenceParity.diff_at_odd_lag) | 1 | odd |
| ring of NOTs (N = 2 to 9): one gate over one lap; all gates at one tick | 1 | odd |
| ring of NOTs: one gate over two laps | 2 | even |

Why, exactly (Lean `flips_parity`, `flips_odd`, for every bundle of every length): when one
source bit changes a bundle's signed count by 2c, the number of wires that flip has the parity of
c. So every bundle that holds a first-order sum or difference s_i ± s_j with coefficient one
(the paths, the BOT-326 link with its −T, the three-NOR difference, the lap) flips an odd number
of wires: one NOT. From the second event of two on, every bit enters twice (2^(k−1) after k events)
and the flips are even. The whole doubling layers are even for a plainer reason: in a1, a2, a4
every gate's pair of inputs occurs twice (checked a1 sizes 2 to 12, a2 3 to 12, a4 2 to 16), so
every new wire is made twice.

Side result (Lean `dark_port_ones`, `bright_port_ones`, `ones_even_iff`): the ports' number of
ones is |S| + 2·(ones of V) and 2·(ones of S) + |V|: its parity never depends on the source.
With two wires each, the ports are 8 wires and lie on E8's 128 in every state (8 distinct
patterns each, all even; computed).

### B. The tower's pairs

- Sets of NOTs that keep the four pair parities (k with k+4): 16 (the unions of whole pairs), all
  even; even sets: 128. Keeping the pair parities is strictly stronger than "NOTs in pairs" (Lean
  `pairing_keepers`).
- The 256 patterns fall into 16 classes of 16 by their pair parities; E8's 128 are exactly the 8
  classes with an even number of minus pair parities. 16 patterns have all four pair parities
  plus.
- Of the 112 pairs, 16 lie inside one tower pair, 96 across two.
- Symmetries of E8 that are wire swaps and NOTs and keep the pairing: 49152 (384 swaps of the
  pairing times 128 even NOT sets). Those that keep each of the four pair parities: 256.
- The frame of eight root lines e_k ± e_(k+4) has 2025 frames in its orbit (all frames of E8):
  stabilizer 696729600 / 2025 = 344064 (the order 696729600 from run 1431).
- Roots per storey 2, 4, 8, 20, 40, 72, 126, 240: ratios 2, 2, 5/2, 2, 9/5, 7/4, 40/21; exact
  doublings at storeys 1 to 2, 2 to 3, 4 to 5 only.
- Sign patterns per storey 2, 2, 4, 8, 16, 32, 64, 128: exact doubling at every step from storey 2
  to storey 8 (six doublings). Pairs per storey 0, 2, 4, 12, 24, 40, 62, 112 (D_(n−1)'s count
  2(n−1)(n−2) for n = 3 to 6 only).
- Storey n's sign patterns are exactly plus or minus node 1's pattern with NOTs on an even number
  of the first n − 1 wires (computed for n = 1 to 8; Lean `storey_patterns`,
  `storey_pattern_count`). So each storey up lets NOTs in pairs act on one more wire, and that is
  the doubling.

### C. The twist and the two copies

- One NOT carries E8 onto E8odd = the 112 pairs and the 128 odd patterns (Lean `odd_kinds`).
  E8odd has whole inner products and is closed under its own mirrors: a root system, isomorphic to
  E8 by the NOT. Textbook (D8's two half-spin classes).
- E8 ∩ E8odd = 112; E8 ∪ E8odd = 368 = every vector of squared length 2 in D8's dual (checked by
  listing). Not a root system: between even and odd patterns the inner products are ±1/2 (14336
  ordered pairs) and ±3/2 (2048).
- scatter8 and mirror8 keep E8. On E8odd each sends 56 pairs to pairs, 56 pairs to even patterns,
  and all 128 odd patterns off whole numbers (Lean `scatter_odd_off`).
- NOT, rule, NOT keeps E8odd (Lean `twisted_scatter_keeps_odd`) and sends E8's 128 off.
  Rule then one NOT: E8 onto E8odd exactly (Lean `scatter_then_not`). One NOT then the rule: off.
- NOR against NAND: mirror8 = −D·scatter8·D with D the NOTs on the four links of odd sign (Lean
  `mirror_is_nots_scatter`, `par_four_minus`): four NOTs and a minus; even; stays in E8. Not the
  passage between the copies.
- Between the rounds: the NOR rule has 7 minus signs, the NAND rule 1, differing at 6 (Lean). A
  single NOT between the rounds keeps E8 at every one of the 8 places (computed): in the rounds' frame single NOTs are symmetries.
- A tick with one NOT (rule, then NOT on wire 1) from E8: E8odd, then off. No alternation.
- Mirrors of the two copies together: refl(all plus) times refl(odd pattern) has trace 17/4 (112
  cases) or 25/4 (16 cases), not whole, so no finite order: the two copies' rules together never
  close (computed; by hand the rational-trace argument).

## Slips

- Lean: the first check ran past 25 minutes (matrix products and a set of sets decided in the
  kernel, on a loaded machine); rewritten with lists and `notsL`, the single NOT between the rounds
  left as computed; two name clashes (sgn, flip) fixed. Final `lake env lean -DautoImplicit=false`
  passes in about 7 minutes, no sorry, one linter warning.

- First script had a dead loop over 9^8 vectors (`norm2`) that I removed before the first real
  run; and a muddled check for storey patterns, replaced by a plain count.
- Two checks were added after the first output (stated here): that the doubling wirings make
  every wire twice (to explain the even layers) and the structure of the storey patterns (to say
  exactly what doubles). Neither chases a remainder; both explain a result already in hand.

## Failed predictions

- A: I predicted whole NOR layers would be mixed (state dependent). They are even in every case
  on a1, a2, a4: the doubling wirings make every wire twice. On a ring read once (ring2) the
  two-layer link is mixed, as predicted for that case. And I predicted BOT-326's link mixed on
  a1, a2, a4: it is odd in every case.
- B: I predicted the doubling of patterns from storey 2 on: right; I had not foreseen that it is
  exactly NOTs in pairs on one more wire per storey.
- C: all as predicted.

## Limits

- Sizes as listed; nothing for every size except the Lean statements on bundles.
- The eight wires of a bundle taken as the eight coordinates of E8 is put in (EightWires' reading).
- The pairing (k, k+4) is the piano's (MAT-094, MAT-135), put in there.
- The twist on a loop of places (a relabelling that cannot be undone round a loop of eight-link
  places) was not tested: only one place.

## What it is and is not

- A is not a reason for NOTs in pairs on the map: the bundles that carry a difference, which
  BOT-318 says the event of two needs, are exactly the ones with one flip a bit. It holds on the
  bundles after the second event of two and on the doubling layers.
- B is E8's own evenness read storey by storey: in the tower's order, each storey frees one wire
  for NOTs in pairs, and that is an exact doubling. It is a fact of E8, not a reason from the
  machine.
- C gives the exact meaning of a single NOT: the passage to the second copy that shares the 112.
  The map's rule does not take it (NOR against NAND is four NOTs), and a NOT carried along with
  the rule is a relabelling of the whole machine. That this NOT is the horizon is a reading.
