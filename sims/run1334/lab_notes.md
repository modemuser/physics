# Run 1334: tags between a bag and an order (second job of the corrected path, second read of the top-down explorer)

## Searched first
`registry.py find tag round bag order`, `find hand cyclic order thirds`; `seen.py origin tag wires`, `seen.py rotor cyclic`.
Nothing tests an origin tag. Read: second-read-top-down-bridge.json (path_corrected, job 2), run 1450 (B), run 1328, BOT-339,
TopDown/Bridge/RoundsParity (counts are blind to the order of the rounds). The tag is NEW (not on the map).

## Tested
A wire carries a tag; a link is a bag within each tag class (a share depends on the count in each class, and on nothing else).
Tag updates at each event of two (A = the plus link's bundle, B = the minus link's; outputs A++B and A++NOT B):
bag (no tag), path (full history of sides = run 1450 B's order), last1 (side at the last event only), last2, roundB (round of the
last arrival as B, 0 if none), rotor (that round mod 3), parB2 / parB3 (number of B sides mod 2 / 3), weightB (that number).
Part 1: exact rank of the kept-share rules (event keeps the sum of shares, share nought where the total count is nought),
levels W0, 2 W0, ... (K events), W0 = 1, 2, 3, K = 2 to 4 (to 5 for rotor and parB2), no random numbers.
Part 2: eight links, three rounds (and six), all six orders, tagged signed counts per (link, tag, source); compare orders by
equality (names exact), after turning the three axes cyclically, tag names free; plus a control tag naming the axis.

## Predicted before (predicted.md, saved before the first run)
Square unique below the top for every tag but extra weights at the top; every tag that sees more than the last round keeps more than
the square below the top; last1 blind to the hand; roundB sees the hand; the rotor sees the cyclic order and keeps MORE than the square.

## Results (computed)
1. Check: path reproduces run 1450 B: W0 = 1, K = 3: 79 kept, 3 below the top; bag 1.
2. last1: below the top 1, total 7 (K=3), 29 (K=4): the extra weights are at the top level only. At W0 = 3 below the top 2.
   last2, K=4: 233 kept, 3 below the top. roundB: 17 (K=3), 193 (K=4) kept, 1 below the top. weightB: 5 (K=3).
   parB3: 3 (W0=1, K=3 and 4), 1 at W0 = 2, K = 3.
3. ROTOR (round mod 3) and parB2 (number of B sides mod 2): at K = 3 and more the square is the ONLY kept share:
   rotor 1 (W0=1, K=3, 4, 5), 1 (W0=2, K=3, 4), 1 (W0=3, K=3); parB2 1 (W0=1, K=3, 4, 5; W0=2, K=2, 3). At K = 2 the rotor keeps 3
   (W0=1) and 13 (W0=2): uniqueness starts at the third event, when the rotor has gone round and round 3 is named 0 again.
4. Part 2: untagged counts of the six orders are identical (known). Tagged, names exact, orders distinct:
   bag 1; last1 3 (last axis only); parB2, parB3, weightB 1 (blind); last2, roundB, rotor, path 6.
   After turning the axes cyclically (a hand = two classes, the two cyclic orders): last1 1, parity and weight 1 (no hand);
   last2, roundB, rotor, path 2. With tag names FREE (any relabelling of tag values): roundB and rotor still 2 (rotor 6 before the
   turn), last2 and path fall to 1. Same at six rounds. Control tag naming the axis: 6 (trivial).
5. So at one tick of three rounds the three-valued rotor tag keeps only the square (Part 1) and sees the cyclic order, with a hand
   that survives relabelling its values (Part 2). parB2 keeps only the square but is blind to the order.

## Failed predictions and slips
- WRONG: the rotor (and parB2) keep only the square from the third event on; I predicted more than the square.
- WRONG: roundB is 1 below the top, not more; last1 at W0 = 3 is 2 below the top (not 1).
- First run piped through tail hid its progress (killed and restarted unpiped; same script). Extension ext.py (rotor at 5, parB2 at 5,
  W0 = 2, 3 cases) added after seeing the first output, same round. rotor K=6 and the cases rotor W0=3 K=4, parB3 K=5 were capped or
  not finished (stopped by me); no remainder chased.

## Limits
Finite: K up to 4 (5 for rotor and parB2), W0 up to 3; 'nothing' is total count nought. Tags are put in by hand: the update rules
are my choices; whether the machine can make a tag like the rotor is NOT shown. The rotor's round names (the clock) are put in.
Uniqueness for the rotor needs K >= 3 and rests on the names colliding at the wrap (round 3 = never); not shown for any K by a proof.
Part 2 has no NOT row (six rounds without it give 8 times the identity); not the body's turn; counts of tagged links only.

## What it is and is not
A computed answer to the tension: a reading between bag and order that keeps only the square and sees the cyclic order exists in
this class (the rotor tag). It is not a derivation of the tag, not Lean, and not a statement on real amounts.
