# Run 1388: where the 2/9 comes out among composites (an observer is made of atoms)

Exploring, 28 Nov 2026. Brief: the atlas wave (ATLAS_RUN.md). Exact, integers and fractions; no Lean. Our picture, CRY-230. Reading a speed or a share product as an observer's angle is our picture being tried; a match with no mechanism is an open lead.

## Searched first
registry.py find "speed squared roots tick" (124 records; BOT-119, CRY-230, CRY-235, CRY-236 among them); find "two ninths angle observer"; seen.py "two ninths", seen.py "composite speed". Found: the rule (CRY-235, notes/nuts/the-tilted-line.md): n ticks with roots r1..rn: speed squared = |sum|^2/(2 n^2), share product (1 - speed^2)/4; run 1384 (CRY-236: turns and partnerships, 1/9 at n = 3 for rings 0 and 4 etc.; copied form: speeds of sums); run 1385 (CRY-243: composites as lattice vectors, copied lib.py and the named families). Nothing on the record gives the speed of named composites at larger n, nor the limit of large equal mixes.

## Code copied
sims/run1388/lib.py is a copy of sims/run1385/lib.py (named rows, helpers, pairings). The speed rule is the form of run 1384 (u2 = s.s / (2 n^2)).

## Namings used (assumed, from tower/standard_model.py as in run 1385)
Member names (u, d, u^c, d^c, nu, e, e^c, nu^c), sixteen against mirror, colour words, the tower's four copies (copy 1 to 4 = (1,0,0), (1,1,0), (1,1,1), (-3,-2,-1); "the hub's side" copies 1 to 3 are read as the three that are alike in hub level +1 for the quarks; copy 4 is the odd one). Colourless = colour weight (0,0); charge as in run 1385.

## Predicted before (written before the first real run)
1. Norm table: for n = 3 the sum can have every even square from 0 to 18 except 16 (16 would need 2a+b-like sums beyond 14). Squares needed for a share product 2/9: n = 3: 2, n = 6: 8, n = 9: 18; all reachable (a sum of n roots reaches every even norm up to a high point); speed squared 2/9 needs n = 3: 4, n = 6: 16, n = 9: 36, reachable.
2. Triples of roots adding to a single root are plentiful; among matter triples, up, up, down of three different copies add to the mirror electron of the fourth (CRY-243); I expect also down, down, up of three copies adding to a mirror neutrino-type root, and the quark-pair-plus-lepton triples; I expect every such triple to be colourless in total only when it has one root of each colour.
3. Natural composites: the proton-shaped triple of one copy is 4/9 (square 8), no hit; the two-copy triple is 2/9 (a hit as speed squared); with electron 3/8. Share product 2/9 (speed squared 1/9) will not come out for any of the plain one-copy composites (proton, neutron, +electron, p+n, helium shapes). For composites mixed over copies some hit at n = 6 or 12 may occur but I expect no clean pattern.
4. Limit: for equal numbers of a fixed set the speed squared is constant in the multiplier (the sum scales with the number, so the square grows as N^2 and the speed squared stays the unit composite's own); drawn at random it tends to |mean|^2/2. I expect values far from 1/9 and 2/9 for the copy units (the sum of seven roots u,u,u,d,d,d,e of one copy has square around 14 or more because same-copy quarks have pairings 0 or 1) and a smaller value for all copies together.

## Tested
run.py (18 s; results.json), extra.py (extras.json, means.json: matter triples by sixteen/mirror and kinds; weighted means), check6.py (are the 6-root hits twice a root: no). Exact, integers and fractions. Reachable squares of sums of n roots by walking E8-symmetry classes (n up to 14, repeats allowed); distinct-root counts for n = 2, 3; all triples that add to a root or to a square-4 vector; the colour triples of quarks over copies; named composites (3, 4, 6, 7 roots; 12 and 14 by pair sums with a disjointness mask); unit mixes and their Gram form; a scan of charge-nought mixes.

## Results (computed; numbers in notes/storeys/two-ninths-among-composites.md and .json)
See the hand-back. Headlines: share product 2/9 (speed squared 1/9) needs a sum of square 2n^2/9 and it is reachable at n = 3, 6, 9, 12; a quark of each colour (uud or udd) over three different copies adds to a root (the mirror electron, respectively the mirror neutrino, of the missing copy): 72 + 72 triples, speed a third; speed squared 2/9 itself: uud, udd over two copies (108 each). The one-copy proton, neutron, hydrogen, helium shapes never give 1/9 or 2/9; mixed over copies they do at 3, 6 and 12 roots (not at 4, 7, 14). Large equal mixes keep the unit's speed squared (19/49 one copy, 8/147 copies 1-3, 5/392 copies 1-4).

## Slips and failed predictions
- Prediction 4 (the seven-root unit's square about 14 or more) failed: it is 38 (speed squared 19/49), larger.
- Prediction 2 said colourless only with one root of each colour: wrong; colourless triples that add to a root also come from colour plus anticolour pairs with a lepton (960 of the 3840 sixteen-only triples), against 144 colour triples.
- Right: n = 3 squares are the even numbers 0 to 18 without 16; uud over three copies is a mirror electron.

## Limits
Repeats allowed in the reachable-square table (distinct roots only checked for n = 2, 3); squares for sums, not the ordering of ticks; colourless = colour weight (0,0); neutrinos, carriers and mirror roots as constituents not tried at n >= 4; electrons as the only leptons in composites; "histories by meetings" not tried; random drawing not simulated (limit taken as the mean's square over 2).

## What it is and is not
A table of squares of sums of roots and the speed and share product they give, with the atlas's names assumed. Not a derivation of 2/9, no mass, no comparison with measurement. Reading a speed or a share product as an observer's angle is our picture CRY-230 being tried.
