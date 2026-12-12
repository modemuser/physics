# Run 2308: drift by family, and whether hydrogen's march is Brownian
Tom (12 Dec), on run 2307's table: "you can't really hold on to the heavier families. They just disintegrate. And this
hydrogen like drift feels a bit like Brownian motion."
Searched: runs 2305-2307 (read_root, Body, the march); CRY-1653, CRY-056.
Built (physics.observer; tested): drift_by_copy(kind), copy_walk_variance(drifts).
## Results (`out.txt`, old labels, copy g = family)
- One frame a day per family, for every kind (e, nu, e^c, nu^c, u, d, u^c, d^c; tested): f(kind, g) = f(kind, 1) -
  (g - 1). e: 6, 5, 4, 3; nu: 3, 2, 1, 0; e^c: -2, -3, -4, -5; u (colours): {-3, -1, 1} - (g - 1); d: {0, 2, 4} - (g - 1).
- Baryons with three colours: u u d F = 0, -3, -6, -9 (families 1..4); u d d F = 3, 0, -3, -6. A pion-like u + anti-d
  (same colour) F = -3 in every family. Hydrogen (uud + e) F = 6, 2, -2, -6.
- Family 1: the proton-like uud is drift-free and the neutron-like udd drifts 3 (proton stable, free neutron decays).
  Not a rule by itself: family 2's udd is drift-free too, the electron drifts 6 and is stable, the pion drifts 3.
- Hydrogen alone is not Brownian: its stack level marches 6 a day with a wiggle bounded in -1.2 .. 3.4 that repeats
  every day (mean square displacement 3.0 at lag 1, 0.67 at 10, 0 at 30 and beyond).
- It is Brownian when the electron's copy is drawn afresh each day: drift 4.5 frames a day and variance growing as
  1.27 a day (exact value var{6, 5, 4, 3} = 1.25). The light state of run 2299 mixes copies 2 and 4 (drifts 5 and 3):
  read a day at a time it marches 5 or 3, variance 1 a day.
## Next
- Which mixing of copies a body carries (the light state's 2 and 4; the S4 of the square and triangle), and the
  diffusion it gives: compare with a Brownian law.
- Whether drift sets lifetimes: the counter-cases (family-2 udd, the electron, the pion) say what else must enter.
