# run 1382: is there a rule of rendering, made of scaffolding distinctions, that picks the standard model out of the 240?

Exploring (28 Nov): a rule that fits is a LEAD for "what is rendered", not a result. Exact Python only (integers, fractions, whole-number counts); no Lean.

## Searched first
`registry.py find` with "rendered projector lines up" (53 hits, CRY-129, CRY-223, CRY-228, CRY-229 the nearest), "hub level range three copies" (29 hits; CRY-214, CRY-216 give hub 0 to 3 for the three copies, minus 6 to minus 3 for the fourth), "fourth copy heavy"; `seen.py` "whole every floor straight string" (run 1376 / CRY-228: 68 roots whole at every floor). Read in full: CRY-229, CRY-223, CRY-213, CRY-228. Nothing on the map yet scores simple predicates against the standard model's list.

## Namings used (assumed as the atlas gives them)
Colour = nodes 1, 3; weak = node 2; hypercharge reading A; the four copies (1,0,0), (1,1,0), (1,1,1), (-3,-2,-1) are called the sixteen's copies and their negatives the mirrors; the two fives' labels as tower/standard_model.py gives them. Targets are defined from these namings; the PREDICATES use only scaffolding distinctions (storey, hub, day, pairings, blocks, place sets, whole-at-every-floor, lines with carriers, cycles of turns, chain symmetries, neighbours' counts, coefficients, census class).

## Tested
Thirteen disjoint classes of the 240 (three copies' members and mirrors without and with the neutrino's conjugate, the fourth copy and its mirror, colour's 6, weak's 2, slab 4's 12, slab 5's 20, the 24 Higgs-shaped, the 36 triplet roots, the 12 copy-to-copy carriers). Every predicate on one root (integer features: all thresholds, equalities, |f| bounds, intervals; booleans and their negations; categories), alone, and every pair by and / or / and-not. Scored by how many wanted and unwanted roots it renders, for eight target variants. Then the six rules (a) to (f) of the brief exactly as asked.

## Predicted before (saved before the first real run)
1. |hub level| at most 3 renders all 96 roots of the three copies and mirrors and lets in a few of the fourth copy (its levels run minus 6 to minus 3, so at most its two members at minus 3 and the mirror's two at plus 3) and also every Higgs-shaped root (all at hub plus or minus 3), the twenty, many carriers and triplet roots. It does not give T1 exactly.
2. No single predicate gives T1 exactly (96 or 90). 
3. Some pair gives T1 exactly only if it uses the census class "a sixteen" (a copy) together with a bound that drops the fourth copy (hub range, or "the room's places stay among 0 to 3"). Without the census class no pair gives T1 exactly.
4. Nothing gives T1 with T2 (carriers) exactly in a pair except by listing the carriers' own distinctions (storey 1 to 3 with hub 0).
5. (c) coefficient bound at most 1 lets in about a third of the 240 and drops the top root's neighbours; (e) lets in most of the 240; (f) a cycle of the turn of 24 that keeps names renders mostly the copies and the Higgs-shaped, not the carriers.
6. Whole at every floor (68): renders 36 matter, no electron or neutrino; it is not T1.
7. Nothing in the scaffolding separates a neutrino of the three copies from the neutral member of a Higgs-shaped pair except what sees place 0 (the room's place set): hub, charge-free pairings, day mod frames cannot.
8. The cheapest honest rule for "three copies not the fourth" is a hub-level range 0..3 (with mirrors, |hub| at most 3 plus not the 2+2 stragglers) but it lets in other things at those levels: this will be counted.

(Results and slips follow below once the run is done.)

## Results (run once, `.venv/bin/python sims/run1382/run.py`; whole numbers; 1151 distinct predicates from 120 features; every single and every and / or / and-not pair scored for nine target variants; full tables in results.json)
Classes: three copies' members 45 + nu^c 3, mirrors 45 + 3, fourth copy 16 and mirror 16, colour 6, weak 2, slab 4 twelve 12, slab 5 twenty 20, Higgs-shaped 24 (12 doublets), triplet roots 36, copy-to-copy carriers 12.
- ONE predicate gives T1 (three copies and mirrors, with nu^c, 96 roots) exactly: the coefficient on node 6 is one in size, |c6| = 1. Nothing else has |c6| = 1. The coefficient on node 6 over all 240: 0 for 46, plus or minus 1 for 96 (the three copies), plus or minus 2 for 60 (the 24 Higgs-shaped and the 36 triplet roots), plus or minus 3 for 32 (the fourth copy and mirror), plus or minus 4 for 6 of the 12 copy-to-copy carriers.
- Exactly T1 with the carriers (T1+T2, 104): (storey <= 3) or (|c6| = 1), the only pair that does it. Without nu^c (98): no pair; a triple does: ((|c6| = 1) and not fixed by the first four storeys' turn) or (storey <= 3).
- |c6| <= 1 is T1+T2 plus exactly slab 4's twelve, slab 5's twenty and six copy-to-copy carriers (38 extras).
- (a) |hub| <= 3: all 96 and 92 more: the fourth copy's e and nu and their mirrors (4), all 24 Higgs-shaped, 18 triplet roots, 12 slab-4, 20 slab-5, 6 copy-to-copy carriers, and the 8 carriers. |hub| <= 2 drops the e and nu of the three copies (12 roots) and still lets in 64 others. With the census class "a sixteen" added: 100 roots, 4 extras (the fourth's e and nu and mirrors).
- (b) |frames a day| bounds: none works (<= 3 misses 20, adds 112; <= 5 misses 2; <= 6 is all 240).
- (c) coefficients at most 1: 88 roots (48 of the 96 matter); at most 2: 148 (misses 12); at most 3: 188, same set as |hub| <= 3.
- (d) place sets: as stated they are not symmetric under the opposite (a mirror's set is the complement); either-member versions: contains place 0 or single place 1 to 3 gives 208 (all 128 copies' roots including the fourth, plus 80 others); single place 1 to 3 gives only 60 (ten members of three copies and mirrors, no nu, e, d^c, nu^c).
- (e) right angles to the top root: 126 (misses 32 of the 96, adds 62 other roots); pairing at most 1: 238.
- (f) cycle of the turn of 24 keeps names all round: only the 12 copy-to-copy carriers; name kept by 8 steps: all 240 (no information); by 3 steps: 14. Cycle LENGTH is more telling: 24 for the three copies (with nu^c), mirrors, 12 of the 24 Higgs-shaped and all 36 triplets; 8 for the fourth copy, carriers, slab 4 and 5; 6 for the other 12 Higgs-shaped; 3 for the 12 copy-to-copy carriers. "Length 24" = 144 roots (96 matter, 12 Higgs-shaped, 36 triplets).
- Whole at every floor (68): 36 matter (u, d, e^c, nu^c; no e, no nu), 8 carriers, 8 of slab 4, 10 of slab 5, 6 copy-to-copy carriers; it misses 60 of the 96. It is NOT all the straight paths of the diagram: of the 72 paths with all coefficients one, 4 are not whole (the strings 1-3-4-2 and 2-4-3 with sign, whose cut-off at storey 2 or 3 is not a root); correcting CRY-228's wording.
- A Higgs-shaped doublet: no single predicate picks exactly one doublet (or one with its conjugate); 25 and-pairs do, all using the hub level plus a bound on the arrival numbers of the places; the six pairs of places are alike under the room's mirrors, so which doublet is a numbering choice, not forced.
- nu of the three copies against the neutral Higgs-shaped member: 16 predicates separate them; none uses the hub, the storey, the day, or the coefficients on nodes 1 to 4, 7, 8 (107 features take the same values on both). The separators are |c6| (1 against 2), the pairing with node 5's root (0 against plus or minus 1), the block (2 against 0), the census class (a sixteen against a ten) and neighbour counts.

## Failed predictions
- 2: wrong. One predicate (|c6| = 1) gives T1 exactly.
- 3: half wrong. The only non-trivial pair for T1 with nu^c is (sum of |coefficients| <= 13) and (census copy); for T1 without nu^c, (|c6| = 1) and not fixed by T4, which does not use the census class.
- 5 (f): wrong in form: "keeps names" is true for all 240 at 8 steps and for 12 round the cycle; the useful split is by cycle length.
- 7: wrong as stated: separators exist (above); they are the ones that see the room's places through node 6's direction (my reading; not tested).
- 1, 4, 6, 8: as predicted.

## Slips
- First (d) was not symmetric under the opposite: fixed by the either-member and both-members versions.
- My first "straight string" check used a path rule and did not match the 68; the comparison is stated above.

## Limits
Predicates are one root at a time (no rule on a set of roots, no stack, no frames of the nine mirrors, no our tilted line); depth two only (one triple by hand); a rule that fits is a lead. Targets use the atlas's namings: the three copies are (1,0,0), (1,1,0), (1,1,1). |c6| = 1 is therefore the census label of those copies: it restates which copies were called the three; what it adds is that the same one number rules out everything else in one stroke.

## What it is and is not
A computed list of descriptions, not a derivation of any rule of rendering; no mass, no measurement.
