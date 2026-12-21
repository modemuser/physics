# Run 2817: the whole table of roots on links, and the day's own time

**Searched first.** `registry.py find day frame energy hypercharge momentum weak isospin speed T3 over Y links`:
ONE-546 (D = -12 Y T_3 on the sides), CRY-1567, CRY-269; with run 2816's searches (CRY-1836: tau goes to 3b/10).
Not found: the day vector as a sum of links; energy and momentum as Y and T_3.

**Tested, and why.** Run 2816 left the neutrino the wrong way round against the sides (pair at rest, pair plus
neutrino moving). The owner asked for the table of all roots and to make it work.

**Predicted before running** (by hand): x_4 = -2 T_3; the first three add to 3 (T_3 - Y); averaged over two ticks
every colourless root is -Y (n_1 + n_2 + n_3), so against that direction the fourth link's part is a there-and-back of
size T_3; then the pair has speed 1/3 and the three are at rest, as by the sides. Held. Quarks: not predicted.

**Results.**
- Formulas hold on all 240. Table: 22 rows (in the record).
- links_of(b) = (5, 5, 5, 0).
- time part = -Y on all 240. Colourless: space part T_3 (1, 1, 1, -2), sign reversed by the tick.
- Pair: time 3/2, speed^2 1/9, m^2 12, m^2/(4E^2) 2/9, clock 1/2. Sides' (D/E)^2 = 1/9.
- Right hand alone: rest (sides D = 0). Pair plus any neutral doublet member: rest (sides D = 0).
- Lone left-handed root: light-like on links; sides 1/25.
- Up pair, one colour: (-1, -1, 1, -1) sorted, time -5/6, m^2 0, speed^2 1. Down pair: (-1, -1, 1, 1), time 1/6,
  m^2 -4, speed^2 25. Measured r^2/2 at one scale 0.8073 and 0.6095.

**Slips.** Run 2816 read the links against the sum of four and called the result a tension; the tick's own kept
direction is three links. A bug in the expected failure's message (keyed on a colour-dependent tuple), fixed.

**Limits.** Which time a mass is read against is now a question with two answers on file (three links, four links).
The map still drops the generation. Quarks miss.
