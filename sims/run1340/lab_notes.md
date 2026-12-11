# Run 1340: does a growth rule fix a hand? (box of 28 Nov, hunch BOT-368)

## Searched first
`registry.py find` (growth rule hand; mirror graph handed; port order orientation; arrow of time hand): no record
holds them. `seen.py` (growth handed mirror; arrow hand ports): BOT-368 (our hunch as a lead), BOT-118, BOT-124,
BOT-158, BOT-217 and BOT-218 only. Read: BOT-118, COS-040, COS-054 to COS-056, COS-058, BOT-348, BOT-183, BOT-184,
BOT-164, BOT-354, notes/nuts/three-mirrors-2026-11-28.md and its second read (next box 1: "does BOT-118's growth
fix the side a new gate reads"). The map's growth (TopDown/Cosmos/GrowthByGateOfThree, HistoryTower) is a COUNT of
layers only (2N' = kN + F); it says nothing of which wire a new gate reads. So the box cannot be read off the map;
it needs a wiring rule to be stated and enumerated.

## Tested
A rule class. A gate has n ins and n outs (n = 2: the NOR with fan-out 2; n = 3: the gate of three), each port
ORDERED or UNORDERED. Growth from one gate whose ins are fed (blank) wires: every gate has n children, one rule
for all. "The same local rule" = each child's n in-slots are filled from sources named by the PARENT'S OWN ports
only: O_j (the parent's out wire j), I_j (the parent's own in wire j, read again), F (a fresh fed wire). A child
must read at least one O (it is a child) and every O_j is read by someone. Classes for n = 2: ALL (136 multisets of
2 child patterns, before the output filter), NOSKIP (no I), STRICT (each wire read once: BOT-348's k = 2, two fed
reads a gate). n = 3: STRICT only (27 slot maps), with an optional shift d_j in {-1,+1} on each out wire (27 x 8).
Unordered ports: the rule may not tell ports apart: patterns are multisets and the rule must be invariant under
every relabelling of those ports.
Relabellings: swap or permute in-ports, out-ports, negate shifts (space mirror). A rule is HANDED when no
orientation-reversing relabelling (planar mirror: reverse the in order and the out order together; n = 3: both
odd; with shifts also the space mirror, shown both ways) maps it to itself. Also checked: graph isomorphism of the
labelled grown graph to its mirror's at depth 4 (own colour-refinement + backtracking; no networkx here).
Rings: (a) a ring of three after identifying layers t and t+3 = any 3 edges in a row; its lateral drift
D = sum(s - k) over the three edges (n = 3: each term taken in {-1,0,1} mod 3), a reading as a helix on a
cylinder; (b) triangles (a to b to c, a to c) in the grown graph itself for rules that read the parent's in wires:
sense = side of the source port (and of the sink slot).
Also by hand: reversing the arrow (edges reversed, in and out swapped) takes D to -D.

## Predicted before (saved before the first run)
Mine: unordered inputs: no rule handed (a NOR has no hand; if the outputs are ordered a hand could live only in an
asymmetric reading of out 0 against out 1, so I expect a few asymmetric rules there: this part is a guess).
Ordered both: about half the strict rules handed (2 of 4: the constant-slot rules), and in the handed ones the
rings do NOT all turn one way: rings with D = 0 exist and nonzero ones have one sign (weak same-way). Expect the
abstract unlabelled DAG to be trivially its own mirror: the hand is exactly the port labelling. Gate of three:
handed rules are those whose slot map is not odd-mirror-symmetric, about 1/2 to 2/3; shifts add more.
Our/the brief's prediction ("about half handed, every ring turns the same way") I expect to be right on the
half and wrong on "every ring".
Result expectation for the box: the arrow does not fix a hand; port order, if it matters, is put in.

## Results (run.py, one round, 0.6 s; results.json)
Rules counted (deduplicated): n = 2: STRICT 4, NOSKIP 24, ALL 80. n = 3: STRICT 27 (729 with a shift in {-1,0,1}
on each out wire). Handed = no planar mirror (reverse in order and out order together) maps the rule to itself.

| n = 2 | STRICT | NOSKIP | ALL |
|---|---|---|---|
| ordered in, ordered out | 2 of 4 handed | 18 of 24 | 70 of 80 |
| unordered in, ordered out | 0 of 1 | 6 of 9 | 6 of 9 |
| ordered in, unordered out | 2 of 2 | 2 of 4 | 6 of 8 |
| unordered both | 0 of 1 | 0 of 3 | 0 of 3 |

Where a hand lives when ports are unordered: (unordered in, ordered out) only in reading out 0 differently from
out 1 (one output read twice, or read by a child together with the other); strict reads cannot. (ordered in,
unordered out) only in WHICH in-slot the outputs are read in (strict: both always in slot 0 or both always in
slot 1: a left-hand or right-hand reader). Both unordered: no rule is handed, in every class.
Graph level (depth 4, own isomorphism test): no handed rule has a grown graph isomorphic to its mirror's, and
every unhanded one is (0 disagreements; n = 3 depth 3 also 0). The graph with ALL labels dropped is isomorphic
to its mirror for all 107 rules (n = 2 ALL, n = 3 strict): the abstract DAG has no hand; the hand is exactly the
port labelling.
Rings of three (layers t and t+3 identified; D = lateral drift over three edges; a helix reading):
n = 2 strict: the 2 handed rules have rings of one sense plus straight ones (7 and 1 of 8 edge triples), none the
other way; of the 2 unhanded, one is all straight, one has both senses equally (4 and 4).
n = 2 NOSKIP: handed 18 = 8 one-sensed (+ straight), 2 all straight, 8 both senses. ALL: handed 70 = 32 one-sensed,
12 all straight, 26 both senses.
n = 3 strict (aligned mirror: the same reflection on in and out): 20 handed, 7 not; handed = 14 one-sensed (2 of
them with no straight ring) and 6 both senses; unhanded = 1 all straight, 6 both senses. (With independent
reflections of in and out, 18 of 27 are handed: they differ by sliding the ins against the outs, which is the turn
c, itself a hand-like choice.) Turn rules s_k = k + 1 and s_k = k - 1 (the gate of three's two three-cycle turns)
are mirror images, every ring winds the same way (D = +3 or -3), not carried to each other by any relabelling
that keeps the alignment.
Triangles (a to b to c and a to c in the grown graph, rules reading the parent's in wires): 50 of 80 rules have
them; in none do both senses occur: 16 rules (all handed) have one sense, 34 have none (equal ports); 8 rules
have source side and sink side disagree.
Shifts (n = 3 strict, 729 rules): handed by the aligned planar mirror 654; handed by the space mirror (reflection
plus shifts negated) 704; with all shifts zero 7 rules are unhanded (as without shifts), so every shift pattern that is not symmetric under the mirror adds a hand: 25 of the 729 are unhanded by the space mirror, 636 are handed by both mirrors.
With unordered in and out: 0 of the 1 rule handed; unordered in, ordered out and shifts: 6 handed by the planar
mirror, 20 of 27 by the space mirror.
By hand: reversing every edge (in and out swap roles) takes the edge value s - k to k - s, so D to -D: reversing the
arrow acts on a ring's drift exactly as the mirror does; the arrow alone leaves D's sign free, the port order
fixes it. (A hand relative to the arrow is the pair arrow and ports, not the arrow.)

## Predicted vs found
- unordered inputs, no rule handed: WRONG when outputs are ordered (6 of 9 in NOSKIP and ALL). Right for strict
  growth and when both are unordered.
- ordered ports, about half handed: right for strict (2 of 4); wider classes 18 of 24 and 70 of 80, n = 3 strict
  20 of 27. More than half.
- in handed rules every ring turns the same way: WRONG. True for the strict n = 2 handed rules (and straight
  rings are there too); false for 8 of 18 (NOSKIP), 26 of 70 (ALL), 6 of 20 (n = 3).
- abstract DAG is its own mirror: right, 107 of 107.

## Slips
First n = 3 graph check compared with one fixed transposition and reported 6 false disagreements; the mirror of
n = 3 is any of the odd pairs, fixed (0 disagreements). First n = 3 ring table used independent reflections for
in and out, which made D ill-defined (a rule with every ring negative counted as achiral); fixed with the
aligned mirror and both counts given. First shift set was {-1,+1} (never symmetric by counting); changed to
{-1,0,1}.

## Limits
The class is mine: wires read from the parent's own ports (O, I, F), n children one per out port. Not tried:
rules reading a sibling, a grandparent's other child, or the layer's neighbours (non-local to the parent);
n = 3 beyond strict; depth beyond 4. A DAG grown with fed wires is not yet closed into loops by the map's own
seam; the ring of three is made by identifying layers t and t + 3, which is put in (BOT-247, COS-058). D is a
reading (a helix on a cylinder), not an invariant of gates. Not shown: that the machine's gates have ordered ports.

## What it is and is not
A count, no Lean. Settles: the arrow does not fix a hand on gate graphs; given ordered ports a growth rule can be
handed, and the handedness is the ports' order (what is put in). It does not show the machine has ordered ports.
