# run 1379: the 1120 lines by the two addresses; what the leftover sets join; the second forty's lines; the Higgs-shaped pairs and the clocks (28 Nov 2026)

## Searched first
`registry.py find` ("lines address", "1120 lines kinds", "carrier joins copies Higgs", "higgs clocks") and `seen.py` ("second forty", "synchronizes clocks", "room forces five lines", "meetings-as-vertices"). Found: CRY-212 (1120 lines sorted by standard-model kind; its code is run 1370), CRY-221 (Higgs-shaped pair = lepton pair between two copies), CRY-227 (chargeless roots join within one charge level; neutrino family as connectors), CRY-226 (the atlas). No record sorts the lines by the two addresses, no record tables what each leftover set joins by address, none counts the lines inside the second forty, none tabulates the day's frame difference across the lines through a Higgs-shaped root.

## Namings used (assumed as the atlas gives them)
Colour = slots 0,1,2 of the forces' five, weak = slots 3,4 (slot 3 carries charge); the room's places numbered by arrival (0 at slab 5; 1,2,3 the three copies; 4 the fourth copy); the sixteen's member names; the second forty (atlas 2.3) as a working label. Labels from tower/standard_model.py. Line code (the 1120 lines as a+b+c=0, one line = a triple and its negative; kinds carrier/matter/other) COPIED from sims/run1370/run.py (line construction and `lineid`; kind by label as there).

## Predictions (written before the first real run)
1. Shapes up to permuting the five slots and the five places independently (a symmetry of E8: S5 x S5) are few (under 40). Every line's slot-sets add up in a fixed way: in traceless coordinates the three labels sum to nought, so the (set-size) classes of a line obey: sizes add to a multiple of 5 counted with pairs as nought and sets of size k as k.
2. Table symmetric under the exchange of the two fives up to the grade twist (a set of k places on one side corresponds to a set of 5-k or k slots on the other): I predict the joint table is exactly symmetric once one of the two components is negated (the exchange of 2.4 has all-plus or all-minus sign pattern), and NOT symmetric if the cell names are swapped literally.
3. The second forty holds more than 0 lines inside itself; storey 5 and the second forty hold the same number (exchange carries one onto the other). Guess: 40 per 40, each root meets 12 others, so lines inside = 40*12/(2*... ) about 40*12/6 = 80 lines? (each line inside has 3 roots, each pair meeting counted)  I predict 80 or fewer.
4. Higgs-shaped roots join a weak-a-half member of copy j to a weak-nought member of copy k (CRY-212's table) so the day's frame difference between the two joined members is NOT constant (several values) but its set is small (under 10 values).
5. Slab 4's twelve join a colour slot to slot 3 or 4; slab 5's twenty are the storey 5 and join pairs inside the forces' five; the 36 colour-triplet roots join a Higgs-shaped root to a root of slab 4 or 5.

## Tested
(see results; run.py, results.json)

## Results (all computed, exact; full text notes/storeys/lines-by-address.md, hand-back notes/storeys/lines-by-address.json, raw results.json)
- 1120 lines; labels add to nought on both fives on every line. 8 shapes up to S5 x S5 and negation: 300, 300, 150, 150, 100, 100, 10, 10. Forces-only and room-only tables each have 8 shapes and are equal; the joint table is invariant under the swap of the two fives only with the sets complemented on exactly one side (shape pairs 1-2, 3-4, 5-6, 7-8). 28800 address-swapping signed permutations are root permutations (run 1371's count), 72 match the atlas's class map and carry storey 5 onto the second forty; the named table (144 shapes) is symmetric under the class exchange (one side complemented).
- Leftover sets: tables in the json (pooled and full). Slab 4's twelve and slab 5's twenty join members of one copy; triplet and Higgs-shaped roots join matter of their pair's own copies and the complementary copies (96 + 96 lines for the Higgs-shaped); carriers join the same member of copy j and the turned-over one of copy k; nu^c of copy k joins a Higgs-shaped root with e or nu of another copy.
- Second forty: 40 inner lines (storey 5: 40); each root on 6.
- Higgs pairs and clocks: copies arrive at slabs 6,7,8,8; the pair's roots sit where both are present for 5 of 6 pairs, {3,4} one storey lower (7 against 8). Day frame of a member = base(name, colour) + place in all four copies; across 192 lines through a Higgs-shaped root the frame difference is (place j - place k) + a name-fixed amount; 19 values, zero on 8 lines. The turn of 24 carries pairs round in rings of 3 with the members' copies; equal periods on half the lines; names change after 3 steps; the frame difference changes after 8 steps on 160 of 192.

## Failed predictions
- Prediction 4 (under 10 values of the frame difference): 19 values. Prediction 5 (slab 5's twenty join pairs in the forces' five; triplets join Higgs-shaped to slab 4/5): wrong for slab 5 (they join members of one copy and complementary place pairs), and only 72 of the triplets' 504 lines join a Higgs-shaped root to slab 4 or 5. Prediction 3's guess of about 80 inner lines: 40 (compatible with 'or fewer').

## Slips
- First version of the leftover tables counted lines through only one of r, -r (0 lines for half the roots); found by the check that each root lies on 28 lines; fixed (both readings) before any result was used. Earlier json dump failed on tuple keys; fixed.

## Limits
One round, no second read, no Lean. Names assumed. Counting of a 'turned-over' member and of the Higgs tags relative to the set's own places is a bookkeeping convention (full tables in the json). The 72-vs-28800 choice of exchange is not forced. The clocks are the storeys' turn orders (nodes 1..n, node 1 first); no claim that they are 'clocks of anything'. Reading the Higgs table as synchronizing is our picture, tried, not concluded.
