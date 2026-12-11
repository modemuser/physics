# Run 1222: does anything travel on a net that is not a lattice?

**Searched first.** Theorems for any net (`place_keeps_squares`, `RulerOnNet`, `MassOnNet`); run 1211 on regular nets of four and six links. No run on an irregular net.

**Tested.** The scattering rule on (a) the body-centred lattice, (b) a "liquid" net: places thrown at random, each linked to its 7 nearest, links two-way (8.2 links a place on average). The dynamics uses only the links; positions only to measure. A lump of the field at rest is let go.

**Predicted before.** (1) A broad lump travels out as a shell at one speed, alike in all directions, on both. (2) A narrow lump smears on the liquid net. (3) Sum of squares kept exactly.

**Results.**
- (3) held: 1e-16 on both.
- (1) held (`front.py`, 24 ticks, 175 616 places): the radius holding nine tenths of the squares grows by the same step every four ticks. Lattice 3.9 to 4.0 a step (speed 0.99 in cube units, 0.57 links a tick, the known 1/sqrt 3). Liquid, width 4: 9.07, 10.97, 12.90, 14.87, 16.79, 18.71: +1.9 every four ticks, speed 0.48 mean spacings a tick. Three directions alike to 1%.
- (2) NOT shown: a lump two links wide travels on the liquid net too (+1.9 every four ticks). One link wide was only in `run.py`, whose measure is bad.

**Two bad measures of mine.** `run.py`'s power of R² − R0² (1.2 on the liquid net, under 2 even on the lattice) mixes what travels with what bounces to and fro on the links. `front.py`'s printed power of r90 ignores where the lump started. The table of radii is the result; both powers are to be ignored.

**Not tested.** How sharp the front stays; bodies (two amounts with a turn) on the liquid net; a net with a different number of links a place; anything beyond 24 ticks.
