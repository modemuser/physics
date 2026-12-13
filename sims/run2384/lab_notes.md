# run2384: why the pull per pair is the same for three and four nucleons

## Searched first
CRY-NEW-169 (run 2383: ratios t/d, He-3/d, He-4/d miss by +0.5, -0.9, -2.5 per cent; no perspective helps),
matter.seesaws.ground_pull and pull_per_pair (run 2364ff), matter.few_body.

## What is asked
pull_per_pair is 36 w for the deuteron and 30.131 w for A = 3 and A = 4 alike. Ask ground_pull for each pair's
channel content (spin 1 isospin 0, the deuteron's, against spin 0 isospin 1) in the ground state.
## Prediction
C1. A = 3 and A = 4 both have half their pairs in each channel (Wigner's SU(4) supermultiplet, spatially symmetric
    state): the pull per pair cannot tell three from four, and the miss between them lies in the spatial solve.

## Results (out.txt; pair_by_relation.py is a one-off scan of seesaws.ground_pull's formula with b fixed)
C1 FAILED as written: the sameness of A = 3 and A = 4 is not read off the channels but off the slot relations. The
ground states: deuteron (b = 0), triton and He-3 (1, 1, 0), He-4 (1, 1, 0, 0, 1, 1): two thirds of the pairs share a
slot in both, so the day's split per pair is 30.524 w for both and the pull per pair 30.131 w.
Forced by the slots: the ten slots are the pairs of five places (all of size 2); no three are mutually disjoint, so
beyond two nucleons some pairs must share a slot (an exclusion from the five places).
One pair alone: b = 0 splits 54 w, b = 1 42 w, b = 2 30 w (= the SU(4) mean): 6 w less per shared place. The many-body
ground split (30.524) lies below the pair mix (54/3 + 2*42/3 = 46): the spin-isospin cannot put every pair in the
deuteron's channel at once.
Where the t/He-4 split must come from: few_body puts the averaged pull on every pair (exact only for a spatially
symmetric state); a solve with each pair's own slot relation and spin-isospin carried along (mixed symmetry) is the
next test. Cost: 4^A spin-isospin states times the raster: heavy for A = 4; estimate before running.
