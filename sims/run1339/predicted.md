# Run 1339 predicted before (saved before the first run, 28 Nov)

Guide, not a result (exploring). Our picture COS-122, made exact on a line.

Model put in: a line of places, light = a crest that moves one place (link) a tick (the map's rule; places made ahead are crossed one a tick).
Body = a place with a pair of chi that meet every p = 1/m ticks (put in; integer p, staggered phases; NOT the walk's flip rate).
Rule under test: each meeting makes one new place next to the body, alternating sides (between body and right neighbour, then between left neighbour and body), deterministic.
Graph growth (4): places made everywhere, a fixed share g of the places a tick, spread by a golden-ratio sequence, alternating sides.

Predictions (mine, and the sorter's):
P1 matter only: number of places N(t) = N0 + (sum of masses) t, linear; fractional rate falls as 1/N. With the rule "a new place brings its own rho" (new place is itself a body) N grows as exp(t/p): meetings multiply.
P2 stretch of light by matter: empty stretch: ratio exactly 1.000. First guess (written first): 1 + B_path/p. Corrected before running, by hand: a pair of crests straddles a body for as long as their gap S (in links) in ticks, and meetings in that time add S/p links, so each body passed multiplies the gap by (1+1/p): ratio = (1+1/p)^(bodies passed) ~ exp(B_path/p), the second is my prediction (granularity: only means over several crest pairs are checked, to ~10%).
   Stretch only where bodies lie along the path: a path half empty, half matter stays 1 over the empty half.
P3 counts after a made place (filled with mean of neighbours): under the light rule (right movers shift right, left movers left, no coupling) a bump's rms grows as t (exponent 1, waves), not sqrt(t). Under an averaging rule c_i <- (c_{i-1}+c_{i+1})/2 rms^2 = s0^2 + t, exponent 1/2. A rule that flips direction with probability q (put in, as an expected-value update) crosses over from t to sqrt(t) after about 1/q ticks. Fills alone (no relaxation) do not diffuse: they stretch.
P4 graph growth g: ratio = exp(g t_arrival) at every reader, with or without bodies, independent of whether the path has matter. Matter and graph together: product, roughly. Far reader difference: with graph growth redshift depends only on age (distance) and is the same along any direction; with matter-only it depends on the matter on the path (void paths give none).
Possible fails: granularity at p=100 with gaps of 20 links; the arrival tick is later than the distance because places made ahead delay light.
