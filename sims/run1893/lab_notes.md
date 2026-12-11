# Run 1893: two uniform stars below the limit, brought together (static, by hand, with a 3D page)

new: relative to CRY-739 (the limit u to 1 for one body) and CRY-775 (the harmonic profile; counts scatter linearly): where the
summed excess of two bodies first reaches 1. reproduced: nothing. Not Lean, not a simulation: a formula and a picture.

Searched first: `registry.py find` "two bodies limit", "merger", "two stars": only the old map's Einstein-two-bodies records
(top-down, not used). Page: `two_stars.html` (local; WebGL ray march of the analytic field; sliders for separation and M/R).

Set-up: a uniform star of mass M, radius R has u = M/(2r) outside and u = (M/4R)(3 - r^2/R^2) inside (Poisson with uniform
source): 3M/(4R) at the centre, M/(2R) at the surface. Subcritical alone: M/R < 4/3. Two equal stars, centres d apart, excesses
added (when they overlap the densities are simply added: a toy, no matter dynamics).

Predicted (our picture): criticality starts at the point of first contact and grows from there in three dimensions.

Result (in units of M/R; exact piecewise formula, scanned along the axis):
- d = 4R: largest sum 0.876 M/R, just off each star's centre. d = 3R: 0.920. d = 2.5R: 0.957.
- touching, d = 2R: 1.0225 M/R at 0.38 R from each centre toward the other; AT the contact point exactly 1.000 M/R, and at each
  centre exactly 1.000 M/R: three equal values on the axis, with a shallow ridge between.
- d <= 1.5R: the largest value is at the midpoint: 1.219 (d = 1.5R), 1.375 (d = R), 1.5 (d = 0).
So: (a) compact stars, M/R > 0.978: the limit is reached BEFORE contact, deep inside each star near its centre (two regions);
(b) M/R close to 0.978: at contact, along the whole axis between the centres at once (a spindle, not a point);
(c) less compact stars, 2/3 < M/R < 0.82: only after they overlap, and then at the midpoint, as one region growing from a point
in three dimensions: our picture, moved from first contact to the midpoint of the overlap; (d) M/R < 2/3: never, even merged.
Example on the page: M/R = 0.8, d = 1.1R: critical region of volume 0.366 R^3 (a sphere of radius 0.444 R); the merged mass's
limiting radius is 0.8 R.

Failed: 'critical immediately at the point of contact' holds for no compactness as a point; at M/R = 1 exactly the contact point
is one of three places on the axis at the limit.

Limits: by hand and a scan; uniform density put in; overlap by adding densities; the cap u <= 1 not applied (the page marks
where the LINEAR sum reaches 1; what the lattice does there is the open question, batch 18 seeds); no motion.
