# Run 1481: predicted before (saved before the first run, 28 Nov)

Tested: for each of the 16 gates G of two inputs and one output, every feed-forward box of k = 2, 3, 4 copies of G (each gate input is a box input or an earlier gate's output, copies of wires allowed, no constants, every gate on a route to the box's one output): is the box G again, or G with ones and noughts renamed (the dual: NOT G(NOT a, NOT b))?

P1. Smallest box that is G again: k = 2 for the ten gates const0, const1, a, b, AND, OR, a AND NOT b, b AND NOT a, a OR NOT b, b OR NOT a; k = 3 for the six gates NOR, NAND, XOR, XNOR, NOT a, NOT b. The six are those with a NOT that cannot be drawn away.
P2. NOR again: 3 NORs, depth 3 (NOR, NOT, NOT), no box of 2. NAND from NORs: 4 NORs, depth 3, strictly layered (all routes 3 gates); none with 3. So a box of four NORs is the NOR with ones and noughts renamed; a box of four of those is NOR again (16 NORs, depth 9).
P3. No strictly layered box of NORs of even depth is a NOR or a NAND (TopDown/Bridge/LayerParity).
P4. Hand: a box of two NORs can be b AND NOT a (ordered ports from a gate with unordered ports). Whenever the wiring has the mirror that swaps a and b, the function is symmetric (by hand); the converse fails (some unsymmetric wirings give symmetric functions).
P5. Least NORs: NOT 1, OR 2, AND 3, NAND 4, XNOR 4, XOR 5 (textbook).

(The part above was saved before the first run.)

## Searched first
As run 1480. Textbook: NOT, OR, AND, NAND, XNOR, XOR from 1, 2, 3, 4, 4, 5 NORs.

## Tested
For each of the 16 gates of two inputs: every feed-forward box of exactly k = 2, 3, 4 copies (inputs of a gate: box inputs a, b or earlier gates; copies allowed; no constants; every gate on a route to the last gate, which is the output). "Strictly layered" = every route from a box input to the output passes the same number of gates.

## Results (computed, exact)
- P1 held for 14 gates, FAILED for two: NOT a and NOT b are themselves again at k = 2, not 3 (the second copy hangs its idle port on the first; not strictly layered). k = 2: the ten predicted and these two. k = 3: NOR, NAND, XOR, XNOR only.
- P2 held: NOR again needs 3 NORs (38 boxes, depth 3, strictly layered ones exist: NOR, NOT, NOT). NAND from NORs: 4 gates, depth 3, strictly layered (12 boxes), none with 3. By the mirror, NOR from 4 NANDs. No other gate reaches its renamed partner within 4 copies except the self-dual ones (a, b, NOT a, NOT b).
- P3 held: no strictly layered box of NORs of even depth (k up to 4) is a NOR or a NAND.
- P4 held: boxes of NORs with a mirror wiring always have a symmetric function (0 exceptions in 2 + 2 + 18 + 134 mirror wirings, k = 1 to 4); wirings without the mirror give a symmetric function 4, 52, 784 times (k = 2, 3, 4). Two NORs make a AND NOT b: ordered ports from a gate with unordered ones.
- P5 held: least NORs NOT 1, OR 2, AND 3, NAND 4, XNOR 4, XOR 5 (with copies, no constants; the bare wire 2, constants 2 and 3).

## Slips
None found beyond the failed part of P1.

## Limits
k up to 4 (5 for the least-NOR table); two inputs, one output; no constants fed in.

## What it is and is not
"A NOR built from NORs" in its smallest form is NOR, NOT, NOT: a period, nothing more. The one non-trivial count: four NORs, three deep, are the NOR with ones and noughts renamed. The three deep and the four are a match of counts with the map's three thirds and four links; no mechanism was looked for here: an open lead.
