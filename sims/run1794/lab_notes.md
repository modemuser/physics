# Run 1794: the shadow reading of seven plus one: how fast do the other kinds' bodies move through our space?

**Searched first.** `registry.py find relative speed kinds rest frame`, `seen.py` on the same and on "shadow": nothing on the relative motion of the 70 kinds. The 70 kinds and their overlaps: CRY-901, CRY-902. The leak by transport: CRY-903.

**Tested, and why.** Could gravity cross without anything being lost here, "you see a shadow of it on the other side"? Reading instead of transport: a count belongs to a place, places are shared between kinds, a walker of another kind reads our count where it passes. For that to give halos around galaxies, matter of a crossing kind would have to be able to sit nearly at rest in our space.

**Predicted (before computing; by hand).** A body at rest in a kind sharing three links moves at a fixed large fraction of the speed of light relative to us; by hand I got two different numbers ($1/3$ and $5/13$), so: compute. And no body of another kind can be at rest relative to us, because our time direction is not in its span.

**Results (exact).** With $\gamma = |w\cdot v|/\sqrt{(w\cdot w)(v\cdot v)}$ for the form $1 - J$, $w$ the sum of our four links:

| links shared | at rest there | slowest possible |
|---|---|---|
| 3 | $5/13 = 0.385$ | $1/\sqrt{10} = 0.316$ |
| 2 | $\sqrt{13}/7 = 0.515$ | $\sqrt{115}/23 = 0.466$ |
| 1 | $3/5$ | $1/\sqrt3 = 0.577$ |
| 0 | $\sqrt7/4 = 0.661$ | $\sqrt7/4$ |

in units of the null speed of the form. The slowest direction is the projection of $w$ on the other kind's span. Parallel copies of our own kind have $\gamma = 1$ and share no place with us.

**What it means.** Whatever is seen through shared places cannot be at rest here: at least $0.316$ of the speed of light. What can be at rest here (parallel copies of our kind) shares no place. So the shadow reading gives no matter that could sit bound around a galaxy (escape speeds about $10^{-3}$, from memory).

**Slips.** The by-hand $1/3$ was the drift of the shared plane, a different thing from a body at rest there; a first script took the square root the wrong way round.

**Limits.** Kinematics only: nothing computed about what a walker reads or how it reacts. Not covered: a two-step route (a parallel copy's count read by a crossing kind and then by us), which needs transport again.
