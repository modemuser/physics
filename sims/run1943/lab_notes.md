# Run 1943: charge in ticks (7 Dec 2026). Machine side; exact; uses src/python/physics/ (tick's-frame labels; standard order; ticks 0..29).

new: against CRY-975, CRY-978 (in the tick's frame hypercharge is the day's reading, weak isospin the clock of two, colour the clock of three), CRY-1509, CRY-1556: the three charges written as plain counts of a root's dots by the parity of the tick, and colour by the tick mod 3.
reproduced: Y = -f/6 for all 240 roots (the sign is the labels' convention).

Searched first: registry find 'charge even odd ticks' (nothing as a count of dots); CRY-975/978 have the clocks; CRY-1556 the amplitudes.

Tested (7 Dec).

Predicted (by hand, before running): with S_e, S_o the sums of a root's dots on even and on odd ticks: Y = -(S_e + S_o)/6; T3 proportional to S_e - S_o (the ring of two); if the factor is 1/30 then Q = T3 + Y = -(2 S_e + 3 S_o)/15.

Results (exact, 240 of 240, no mismatch): Y = -(S_e + S_o)/6; T3 = (S_e - S_o)/30; Q = -(2 S_e + 3 S_o)/15. So a dot on an even tick carries 2/15 of a unit of electric charge and a dot on an odd tick 3/15 (which parity carries 2 and which 3 depends on where the day is started; the overall sign on the labels' convention). The right-handed electron: three dots on even and three on odd ticks: (6 + 9)/15 = 1. Colour: the sums of dots on ticks = 0, 1, 2 mod 3: leptons, W: three equal sums; a quark doublet: (-7, 3, 3) and its two rotations: the colour is the residue that differs; d^c: (-4, -4, 6); u^c: (-2, -2, 8); gluons: (-10, 0, 10) and its five arrangements; X: (5, 5, -5) and its like.

Limits: the tick's-frame labels are defined in the standard order; partly by construction there (hypercharge is defined as the day's reading); what is not by construction: that the single factor 1/30 on the ring of two gives every electric charge, and the weights 2 and 3.
