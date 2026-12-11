# Run 1313: how the net departs from special relativity (QUA-118, EIN-119)

## Searched first
`registry.py find Lorentz dispersion` and `find speed gravity waves light`; `seen.py "fourth order" "speed of light direction"`
and `seen.py cubic anisotropy doubler`. Found: QUA-018 (long wavelengths, "three named departures", proven only to
second order, TopDown/Quantum/SpecialRelativity: ccc_long_wave, body_long_wave), BOD-041 (Dirac's law; says "E^2 = mu^2 + cos^2(theta) |p|^2,
the same in every direction" for small momenta), QUA-084 and BOD-056 (a handed part along a body diagonal, speeds
depend on direction at a few links; group speeds "from the law only, not a run", never an expansion with coefficients),
MAT-119 (the doublers), MAT-029 (a shaking charge's wave along a body diagonal read 0.921 against 0.974 to 0.991;
failed; "a spike of short waves"), EIN-119 and QUA-118 (outlines). No record states a coefficient of the quartic term.

## Tested
(1) The expansion of the walk's `1 - r^2` (r = ccc + sss) and of the field's `1 - ccc`, in Lean (TopDown/Quantum/LorentzOnNet.lean)
with explicit bounds, and here in a table: the exact phases (arccos) against the expansions along an axis, a face diagonal,
a body diagonal, and a generic direction, for a range of k, with the residual's scaling exponent.
(2) The group speed |grad omega| in the same directions (by hand and in the table).
(3) The handed part: E(p) against E(-p) for the massless walk.
(4) Field against light (the massless walk) at one momentum.

## Predicted before (saved before the first run of run.py)
Caller's: departures start at relative order k^2 (k^4 in E^2), a direction-dependent part that does not vanish on the net;
light along an axis exact; field and light have one speed at long wavelength and differ at k^2.
Mine, by hand before running: 1 - ccc = k^2/2 - P4/24 - Q4/4; omega^2 = k^2 - Q4/3 exactly to order 4, zero on axes, k^2/9 relative
on body diagonals. The walk has sss = xyz at THIRD order, so the walk's E^2 = k^2 - 2xyz - Q4/3 for the massless body: a handed
cubic, which is relative order k, so the caller's "starts at k^2" is predicted to FAIL for the walk (it holds for the field).
Field and massless walk differ by -2xyz at order three.

## Results
Ran once (run.py, seed 1313 only for the generic direction; numbers in results.json; sympy series of 1-r^2, 1-ccc, omega^2, E^2).
Computed, matching the Lean theorems (proven) and the by-hand series:
- Field: omega^2 = k^2 - Q4/3 + O(k^6); axis exact (residual 1e-13, rounding); face diagonal Q4 = k^4/4, body diagonal Q4 = k^4/3
  (relative -k^2/12 and -k^2/9 in omega^2); resid/k^6 stays at -0.006 (face), -0.002 (body), -0.003 (generic) as k drops by 16.
  Next order (sympy): omega^2 gets -(x^4y^2 + ... - 3x^2y^2z^2)/45 at order 6; no odd orders at all.
- Walk (massless, cos E = r): E^2 = k^2 - 2xyz - Q4/3 + O(k^6) numerically (sympy: order 5 is zero in E^2, order 6 as printed); relative
  departure -0.0097 at k=0.025 on the body diagonal (about -k*0.39), +0.0096 for the reversed momentum: the handed part, odd, relative order k.
  E(p) - E(-p) = -2xyz/k to 3 digits; the field has exactly none.
- Field minus walk: (E^2 - omega^2)/(-2xyz) = 0.9999995 at k=0.025 on the body diagonal; E and omega are equal on axes and face diagonals (xyz = 0); the walk's group velocity is not: on a face diagonal it has a sideways part of relative size k/2 (second read). Walk group speed |v| - 1 = -2xyz/k^2, +-0.385k on the body diagonals, above 1 on the four where xyz < 0.
- Group speed |grad omega| of the field: 1 on axes exactly; face diagonal 1 - 0.125 k^2 (1/8); body diagonal 1 - 0.1667 k^2 (1/6).
  Phase speed: 1 - k^2/24 (face, 0.0417 = 1/24) and 1 - k^2/18 (body, 0.0556).
- Massive walk (mu = 0.3): sin^2 E - sin^2 mu = cos^2 mu (1 - r^2) exact; E^2 - mu^2 - k^2 against -2xyz - Q4/3 - mu^2 k^2/3: ratio 1.006 (axis),
  0.992 (body diagonal) at k = 0.05; the isotropic mu^2 k^2/3 comes from sin against angle, not from direction.

## Slips
1. Failed prediction (the caller's, and mine for the first half-hour): "the walk departs first at relative order k^2". For the field this is right;
for the walk the half trace r contains sss = xyz at THIRD order, so the first departure is a cubic of relative size k, odd under p -> -p and tetrahedral (unchanged by the diagonal mirrors); its sign is the order of the three thirds (reversed order: opposite sign; their mean is the field, BOD-043). Already named qualitatively in QUA-018 ('handed part third order') and QUA-084/BOD-056 (the velocity part as momentum squared, run 1038); new here: the coefficient and that it is the first departure.
BOD-041's sentence "for small momenta E^2 = mu^2 + cos^2(theta)|p|^2, the same in every direction" is true only to leading order;
1 - r^2 = k^2 - 2xyz + ..., not k^2. (QUA-018 already said "handed part third order"; it did not say it is the first departure.)
2. No slip in Lean beyond heartbeat timeouts of nlinarith, fixed by clearing set-variables and using linarith only.

## Limits
(first, what the Lean file does not cover: the massive body's E^2 itself, group speeds, next orders: by hand or computed here.)
Computed for the momenta of the map's laws (the net we calculate on): the coefficients 1/3 are those of this net. Group speeds and
the next order are by hand and by this table, not in Lean. No comparison with measured bounds (experiments bound such terms; not compared here).

## What it is and is not
A statement of the size and order of the net's departures from the Lorentz form, for the field's waves and for the walk. It is not a
derivation of the boost (EIN-002 still borrowed) and not about any other net; nothing is shown about another net; on this net a palindromic step (x,y,z then z,y,x) has no cubic and a quartic -4Q4/3, so the cubic and the 1/3 belong to the step's composition, not to the net.
