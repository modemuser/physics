# Run 2874: the mass matrix read forward

**Searched first.** ONE-069 (the day's mass matrix of the five families), ONE-038 to ONE-043 (the lifted tick and the
electron's masses by ring mode), CRY-568 (the arrow's mass matrix), CRY-857 (the one i), ONE-605, ONE-607.

**Tested, and why.** ONE-607 made the switch the mass coupling; the owner asked to read the mass matrix. Known: the
package's day gives 1 + 2 + 2 by ring mode, k and -k paired because the lifted tick is real. New: the day read forward
with a phase per tick.

**Predicted before running.** Living phases on the clock of six (j = 0, 5, ..., 25), and the complex ones splitting k
from -k: failed. Only j = 0 and j = 15 live, both real; the guard was restated before commit to what holds.

**Results.** In the record (ONE-608). Measured ratios from physics.data.pdg.

**Slips.** The prediction above.

**Limits.** The standing corners as the package has them (both neutral L and Lbar); whole ticks only.
