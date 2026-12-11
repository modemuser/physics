# R3 Ring of five vs square of four: lab notes

Prediction before run:
- Reading A (`CRY-978, CRY-979, CRY-1054`: ring of 5 under `W` / `A4` turning-5) and Reading B (`C4` square of four copies `{7,8,0}`) cannot hold simultaneously in W(E8) because Reading A puts `Y'` and `T3'` across nodes 6, 7, 8 while Reading B turns `{7,8,0}` as family/copy.

Observed output (`run.py`, E8 240 roots):
- `C4` preserves RA `Y'` on 46/240 roots, RA `T3'` on 84/240 roots, and RA `(still, turn)` ring place on 40/240 roots.
- `W` (Reading A's order-30 element) preserves RB `copy` on 56/240 roots and RB `Y` on 72/240 roots.
- Across RB positive matter roots (`copy in 1..4`, 64 roots total), `(RB copy, RA kind, RA place)` realizes all 64 distinct combinations, and each single RB copy (1..4) lands across 12 distinct RA `(still, turn)` slots.
- Compatibility fails outright: neither symmetry preserves the other reading's conserved labels.
