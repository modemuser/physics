# Run 1385: composites in the web (our picture CRY-237)

On 28 Nov we quoted exactly (CRY-237): "Charge 2 lives in the web means that atoms must live in the web, because these are composites with a history. And interaction."
Reading these as atoms is our picture being tried; everything else below is computed.

## Searched first
registry.py find composite atom proton (MAT-109: composites are slab matter bound by a storey; no web placement of composites);
find web roots sum (CRY-233, 235, 236, 237 are the ones this run builds on). seen.py proton, seen.py composite web: nothing places proton-shaped
sums in the web. Read: notes/storeys/shifts-and-above.md, notes/nuts/the-tilted-line.md, tower/stack.py (nrm_formula, level, frame10, xpart), tower/standard_model.py.

## Namings used (assumed, as the atlas gives them)
Names of single roots from tower/standard_model.py rows (u, d, u^c, d^c, e, e^c, nu, nu^c; sixteen against mirror; colour words first/second/third;
copies = the tower's four triples). "Antiquark of the same copy" is read as the conjugate member of the same sixteen (u^c, d^c, anticolour), which is
not the opposite root (the opposite lies in the mirror copy). Charge = weak + hypercharge reading A. Colourless = colour weight (0,0).

## Facts used (from the note)
Web vector = (x, l, n): x a whole vector of E8, level l, frame n; length |x|^2 - 2 l n = 2 for a root; pairing <x,x'> - l n' - l' n.
So a lattice vector x of square s sits in the web exactly at the (l,n) with l n = (s-2)/2 (one web root each).
Speed squared of n ticks taking roots in turn (CRY-236): |sum of the roots|^2 / (2 n^2).

## Predicted before (written before the first real run)
1. Square 4: 7 ways (14 roots r with <r,x> = 2); the 7 ways do NOT in general share their copy content (only the labels add alike).
2. The three quarks of three colours of one copy (uud) are mutually orthogonal (no two of a copy meet), so the sum has square 6 and 45 three-root splits;
   it also has exactly 1 two-root split (square 6 = two roots at pairing 1), and I expect that one to contain a positron-shaped root. uud and udd are
   different vectors (12 each in one copy), at least not the same vector as any single root (square 6).
3. Charge two at square 4: sums of two orthogonal charge-one roots, colourless, mostly in two different copies or copy+weak-pair; I expect no vector
   with all 7 ways inside copies.
4. The shortest chain of mirrors from frame nought to a web root depends only on (level, frame), so it is the same for all composites at one placement
   but differs between squares.
5. proton-electron pairing at level one (formula <x,y> - 2) takes one or two values over copies.

## Tested
run.py (about 4 minutes; writes results.json): dictionary of squares 4, 6, 8; named families; charge two; free-E8 0-1 search to cost 4 and a plain ten-mirror search capped at 1.5M vectors; interaction; table. run_extra.py (extras.json): proton minus neutron, copies used, hydrogen split, uuu/ddd.

## Results (all computed; full text in notes/storeys/composites-in-the-web.md and .json)
Square 4: 2160 vectors, 7 two-root splits, 308 three-root; square 6: 6720, 1 two-root, 101 three-root. The 3 colours of the odd quark give one vector: proton-shaped 4 vectors, square 8, pairings (1,0,0), 28 three-root splits, no two-root split. Three copies make a single root (e~ or nu~ of the missing copy). Quark pair = lepton pair of a copy. Charge two at square 4: 10 + 10, two charge-one roots each, 4+4+1+1 kinds. Cost from frame 0 with E8 mirrors free: 3 for squares 4 and 6, 4 for square 8 (non-double) and 12. Interaction at equal level: 2 - |x-y|^2/2. Speeds as in the table.

## Slips
First free-E8 search (one representative per class) was wrong and was replaced. Prediction 2 (orthogonal, square 6, one two-root split) failed; prediction 4 held only with E8's mirrors free.

## Limits
Search to cost 4; fewest-root splits to 6; unordered splits with repeats allowed; colourless by weight (0,0); only the sixteens' quarks (copies 1 to 4); neutrino, Higgs-shaped, carriers as constituents not tried; histories by meetings not tried.

## What it is and is not
Shapes of sums of roots in the web, with names assumed. Not a mass, not a binding, not a comparison with measurement; reading them as atoms is our picture CRY-237 being tried.
