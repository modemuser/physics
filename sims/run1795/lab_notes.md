# Run 1795: a shadow that stands still: objects at rest in several kinds of E16 at once

**Searched first.** `registry.py find static object extended across kinds brane`: nothing. `seen.py brane`, `seen.py "pairing of links"`: nothing relevant. Setting: CRY-901 (the 70 kinds), CRY-903 (transport fails), CRY-905 (walkers do not cross), CRY-918 (run 1794: no body of another kind is at rest here).

**Tested, and why.** The influence of the other worlds "radiates here losslessly ... a blurred shadow"; "we're just missing a little piece". Reading in place of transport: a count belongs to a place; a walker reads the count of any copy through the place it is at. Run 1794 showed a body of another kind cannot be at rest here. Question: is there an object whose shadow nevertheless stands still in our space?

**Thought through before computing.** (i) A body of another kind is in our copy for one tick only, then in the next parallel copy of our kind: so a galaxy here cannot gather their matter, and a single body there gives no steady reading here. (ii) An object extended along a direction $n_i - n_j$ with $i$ ours and $j$ outside is cut in a point by every copy of our kind and of the kind with $i$ replaced by $j$, and is at rest in both, because $w_B - w_A = n_j - n_i$.

**Predicted.** (1) With world-volume $\mathbb{R}\,w_A + V$, $V$ space-like and meeting our space only in 0: at rest in at most 15 other kinds; the maximum needs a pairing of our four links with the four outside ones, and the 16 kinds are the $2^4$ choices of one link from each pair. Reason: the projection of $V$ to the outside coordinates is one-to-one, and $w_B - w_A$ projects to the indicator of $B$'s outside links, so $V$ holds at most one kind for each of the 15 non-empty sets of outside links. (2) At our event $p$, the distance in $B$'s space from $p$ to the object's line in the copy of $B$ through $p$ equals our own distance from our own centre line.

**Results (exact, sympy).** Both hold.

| $V$ | kinds at rest besides ours | by shared links (3, 2, 1, 0) | distance equal |
|---|---|---|---|
| $n_4 - n_5$ | 1 | 1, 0, 0, 0 | yes |
| $n_4 - n_j$, $j = 5..8$ | 4 | 4, 0, 0, 0 | yes |
| pairing $n_i - n_{i+4}$ | 15 | 4, 6, 4, 1 | yes |

All 24 pairings give 15. The common squared distance is $\tfrac14\big(3\sum a_i^2 - 2\sum_{i<j} a_i a_j\big) = |x|^2$, the paper's own.

So: for an object of this kind, what we read from each of the 15 kinds is that kind's field at our own distance from our own centre: a static $1/r$ centred on our galaxy. The other 54 kinds see the object streaming and are seen by us as an even blur.

**Not shown.** That counts are read across kinds at all (the reading rule is assumed). That such objects form or hold together (no dynamics). The weight with which another kind's count is read. Why a pairing.

**Against observation (values from memory; a guide).** If the 16 slices carry equal mass the extra pull is 15 times ours; the measured ratio of dark to visible is near 5.4. If the slices are alike in shape there is no extended halo and no flat rotation curve, only a rescaled mass. Stars in the other slices would bend our light: searches for dark compact bodies in our halo limit that.

**Slips.** None in the script. By hand I first took "focusing of their stream by our galaxy" as the mechanism (in the reply to us); the one-tick exposure makes it negligible.
