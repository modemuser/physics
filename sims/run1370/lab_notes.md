# Run 1370: the 1120 meetings (lines of three) sorted by what meets what

## Searched first
`registry.py find` (meetings lines of three; standard model labels hypercharge; mass pairing half blocks): nothing on the new map sorts the lines by label. `seen.py meetings`, `seen.py higgs`: old map only (MAT-085 Higgs open outline; MAT-091 hand-set Higgs bit). On the new map: CRY-062 (ChiMeetings: 1120 lines), CRY-040 (meeting = pairing minus one), CRY-014 and CRY-195 (mass pairing; half blocks; no two roots of a copy meet; differences between half blocks are eight roots of storey 5), CRY-061 (24+24+192), CRY-054 (eight copies), CRY-012/125/013/193 (labels), CRY-019 (the room of 20).
Labels are computed from tower/charges.py and tower/sixteen.py, put in (CRY-027, CRY-028, CRY-205: left-handed convention, names from the tower's table).

## Predicted before (saved before the first run)
1. Every label (colour pair, T3, Y first reading, Q) adds to nought on every signed triple: 2240 of 2240.
2. Triples with all three members in storey 5 (the D5 carriers): 40 lines (D5: 40 roots, each meets 12; 40*12/6 = 80 root triples = 40 lines).
3. Two members of one copy never meet (CRY-195), so matter-in matter-out with one carrier always has the matter in a copy and the antimatter (the negative) in a copy: roots a, -a'; counted as M+ M- carrier.
4. The third root of a meeting between the two half blocks of one copy lies in the eight roots of storey 5 (CRY-195); I predict they are all colourless and carry weak charge plus hypercharge of a doublet (Higgs-like, T3 = +-1/2, Y = +-1/2 up to sign).
5. v - massPair(v) has length-squared 4: neither a root nor twice a root; so the mass pairing is not itself a meeting.
6. A quark changing colour by a gluon, an up-kind becoming a down-kind by the weak carrier (quarks and leptons) are found; hypercharge and the electric charge are directions, not roots, so no triple.
7. Matter turning into another copy needs a third root outside storey 5; a quark meeting a quark to make a lepton-like thing exists only across different copies, through a root of storey 5 (leptoquark-type).
8. The first line with matter comes at storey 6; the first line at all at storey 3 (one line).

## Tested
All 2240 signed triples (1120 lines) a+b+c=0 of E8's 240 roots, from the diagram only; labels per tower/charges.py and tower/sixteen.py (put in). Copies, blocks (F, S, B0, B1, B2), half blocks (B1, B2 inside a copy) copied from run 1365/1368 set-up. Run: `.venv/bin/python sims/run1370/run.py`, exact, one round. First pass named carriers too coarsely (X for all non-colour/weak ones); after reading the label table the second pass split them by label (gluon, W, W2, X, Y, Dq) and the 72 outside roots (H2, T3, S1). This is a naming step, not a rerun of a result.

## Results
See results.json and notes/storeys/meetings-as-vertices.md. 1120 = 40 carrier-only + 320 carrier-matter-matter + 576 matter-matter-other + 120 carrier-other-other + 64 other-other-other. Mass pairing difference norm 4 (16 of 16): not a root.

## Slips
First coarse run lumped all carriers other than gluon and W as X and called 12 of the 72 outside roots the room; fixed by labels. The half-block third root count: 16 over all copies, 8 per copy (CRY-195's "eight roots" is per copy).

## Failed predictions
4 (half-block thirds are not Higgs-like) and the second half of 7 (quark-lepton events also inside one copy).

## Limits
Labels, names and the family numbering are put in. Block names B0..B2 follow run 1365's frame F_v0 (a choice of frame, CRY-024). Nothing says a line is a physical event: a reading.

## What it is and is not
A count of which kinds of root meet which in E8; not a derivation of any interaction, not a dynamics, no couplings.
