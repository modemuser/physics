# run 1390: the day as three shifts (28 Nov 2026)

## Searched first
`registry.py find day shift charge colour rung`, `find "frames a day" at rest`; `seen.py day shift`, `seen.py "at rest" copies`: many records on days (CRY-020, 223, 224, 227, 228, 230, 239, 244, 246 read; CRY-216, 231 for the carriers and the 104). No record lays the day out as three separate shifts, nor tabulates which sums of the parts leave which roots at rest, nor who travels with whom across copies. Code and vectors COPIED from sims/run1389/run.py (setup, the two fives' wires, the out-from-the-hub order, T = (3,6,8,15,10,6,3,1)); tower/standard_model.py for names.

## Namings used (put in, not derived)
Slots 0,1,2 colour, 3,4 weak; the room's places numbered by arrival; the four copies LAB = (1,0,0),(1,1,0),(1,1,1),(-3,-2,-1) as copies 1..4; charge 3Q; the order out from the hub; frames = pairing with T (run 1387's sign).

## Predicted before
1. C = -(charge direction), K, R are each a whole vector of E8 (all pairings with roots are integers); the charge direction alone is not whole, its smallest whole multiple is 3.
2. The 28 at rest under the day are a pair, a triangle and a five (run 1389). Class sizes 5,6,15,20,30,30,28,30,30,20,15,6,5.
3. Under R alone copy j sits (2-j) frames per step: gaps of one frame, member for member; the carrier between copies a,b taken at frame 1 sends (m_a, n) to (m_b, n+1) for every member and every pair including the fourth copy; so (m_a, n+1) and (m_b, n) differ by the E9 root (carrier, -1).
4. Across copies, a member of own number n in copy 1 travels (under the day) with the member of copy 2 of own number n+1, copy 3 of n+2, copy 4 of n+3; no plain rule by name alone because the own numbers differ by kind (they are -3Q + colour + 2x).
5. The roots at rest or in step are not the 68 and not the 104.

## Tested
run.py (copied setup from run1389, then): the three parts C, K, R as vectors; per root C, K, R, day frames (pairings); at rest sets; all coefficient triples in -3..3; classes of the day; the 64 matter roots of the four copies across copies; carrier hops in the stack; the 68 (straight strings) and 104 (node 6 once or first three storeys) recomputed.

## Results (see notes/storeys/day-as-three-shifts.md for the full list)
- C = n1 + 2 n3 + 3 n4 (node coefficients 1,0,2,3,0,0,0,0), square 12; K = -2 (n1 + n3), square 8; R = (4,6,8,12,10,6,3,1), square 10; pairwise at right angles; all whole. The pure charge direction (pairing Q) is not whole: smallest whole multiple is 3 (that is C).
- At rest: C alone 46, K alone 126, R alone 60, the day 28 (pieces 1+1, 6, 20 when roots are joined by differences that are roots at rest; the pair is a root and its opposite). The 13 sign sums: 28, 28, 28 for (1,+-1,+-1) (four different 28-sets), 42 for several, 46, 60, 126.
- Day frames across copies, member for member: copy k is exactly k-1 frames behind copy 1 (C and K parts identical, R differs by k-1); carriers between copies are pure R (C = K = 0).
- Travelling together across copies: copy k member with own number n+k-1 goes with copy 1 member of own number n (own number = day frames minus copy rung); no rule by name.
- Stack: (m_a, n+1) and (m_b, n) differ by the E9 root (carrier, -1); one mirror of the stack carries one to the other, every member, every ordered pair of copies (including the fourth).
- The 28, and every in-step set: none equals the 68 or the 104.

## Slips
- Run 1: IndexError on a room label of kind 'zero' (empty); fixed in the rule check. No other.
- The brief's "R alone moves copy k by its place's rung" is only true up to a 2x term that belongs to place 0 and is the same in all copies (R = copy rung + 2x: x = 0 for u, d, u^c, e^c; +1 for d^c, e, nu; -1 for nu^c): so R alone moves copy 2 members exactly one frame behind copy 1's same-named members, but a copy's members are not all moved by one number.

## Limits
One round, not read hostile. Frames sign convention as run 1389 (everything flips under the other forward). Out-from-the-hub order only (the "obvious" half). Names are the atlas's.

## What it is and is not
A laying-out of run 1389's decomposition as three named shifts with tables; computed. "At rest = rendered sharp" is our picture being tried, not a result.
