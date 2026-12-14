# Run 2428: places belong to the modem; a place moves by the summed bit of what is at it

**Searched first.** CRY-NEW-219, 220 (runs 2426, 2427: a QQQ proton parts on E12's tick, its up- and down-type quarks
drifting (-8, 7, -8, 7) and (7, -8, 7, -8) a period; W exchange holds it only as ddd/uuu); CRY-NEW-213 (the world on
E12's tick; the ring and gluons stand still over a period); CRY-NEW-212 (hydrogen fuses at tick 1 in 12 of 60).

**Why.** machine/world.py keeps a place c for every chronon and moves it by the chronon's own bit: the machine doing
the observer's bookkeeping (put in weeks ago from the picture that E8's parts each carry their own shard of space-time).
The observer gets the modem's output, real numbers per place, not per chronon: what a chronon is (T3, Y, colour) should
not move it apart from what shares its place.

**The rule (modem.places.Places; the world in shared mode keeps no places).** A place is a set of chronons at one
point of the four links. Each tick the machine ticks every root (W) and logs its bit; the modem moves every place by
the sum of its chronons' bits on link t mod 4 (bits are linear: a place moves as its total root). Places that land on
one point merge: a meeting; the world applies its meeting rule to the merged place if it holds exactly two chronons
(annihilate, fuse), as before. A body added is one new place. Every step undone exactly. Nothing leaves a place.

**Predictions.**
1. A QQQ proton (one place) moves as the proton root, (-9, 6, -9, 6) a period, for ever one.
2. Hydrogen added as one body moves as p + e, a ring root: at rest after every period.
3. Proton and electron added as two bodies at one point: they merge where their bits first agree; at tick 1 in the 12 of
   60 slot pairs where both first bits are 0 (as CRY-NEW-212), maybe later in others.
4. Running back exact; total root kept.
5. What must part does not: two positrons added apart-then-together merge for good; nothing ever leaves a place. This is
   the gap light has to fill (a chronon leaving its place), flagged before the run.

**Results (modem/places.py, tests/modem/test_places.py; exact).** All five predictions held.
1. The QQQ proton is one place for ever, (-9, 6, -9, 6) a period, the proton root's move (ten periods checked).
2. Hydrogen as one body is at (0, 0, 0, 0) after every period (ten periods).
3. p and e as two bodies at one point: 12 of 60 merge at tick 1, 48 never meet in a year.
4. Running back exact. 5. Two positrons at one point merge at tick 1 and share a place for five years: the gap.

**Flag.** A lone doublet drifts space-like over a period: the proton root (Lbar), (-9, 6, -9, 6), has
sum c^2 - (sum c)^2 = 234 - 36 = 198 > 0. Over a period no lone root moves null: 100 singlets (u, d, e and conjugates)
time-like (rest in space), 26 (gluons, ring) at rest, 114 doublets (L, Q, W, X and conjugates) space-like. So a lone
chronon is light only at the tick (one tick's step lies on one link), never over the observer's period; and a lone
charged doublet outruns light. Not chased here.

**Limits.** world.py keeps its own places as the default (the older reading) until shared places carry the rest of the
tests; the universe and the observer still read the older places. Nothing leaves a place.
