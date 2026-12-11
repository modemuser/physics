# run2208: predictions, written before any binding or half-life was computed

Searched first (`registry.py find shell correction nuclear chart`, `find closures layers pairing odd`; `seen.py walk shells
nuclear`, `seen.py replace closures Strutinsky`): the nearest records are CRY-2019 and CRY-2020 (run 2206: the walk's shell term
ADDED on top of the chart's formula, fitted scale near zero, 1.687 -> 1.699 MeV; textbook control 2.506 -> 2.148), CRY-1869 (the
formula, 2 fitted, mean 1.687), CRY-1912 (the chart and half-lives, rho = 0.859). No record REPLACES the hand closures by the
walk's shells. That is the test here.

## The test (a GUIDE: every number below is a fit to measured binding)

- chart: src/python/physics/nucleus.py as it is (PAIR, UNIT fitted; closures, LAYER = 1/4, inner put in).
- A0 (control): the same with UNIT * LAYER * (layers + inner) removed and nothing put back; PAIR, UNIT refitted.
- A: A0 plus -c dE_shell(Z, N), dE from run 2206's shells.npz (control B in the share well, Strutinsky gamma = 1.1 hw, order 6);
  PAIR, UNIT, c refitted by linear least squares on the chart's 2457 (A >= 16, Z, N >= 8), the same way src/python/physics/tests/test_nucleus.py
  refit() reads the chart's two numbers; then evaluated with the no-loss rule on all 2540.
- C: pairing. nucleus.py's odd() is 3 rim(A) counts per odd nucleon, worth UNIT each: it IS an odd-even term, in a surface
  form tied to UNIT, not a_p / sqrt(A). Test: A + a free a_p delta/sqrt(A) (delta = +1 even-even, 0 odd A, -1 odd-odd); and
  A with odd() replaced by the free a_p term.

## Predictions

P1 (A0). Removing the hand shells costs a lot: mean miss 1.687 -> 2.3 to 2.7 MeV (about the textbook's 2.5), with N or Z = 50
and 82 under-bound by +3 to +5 MeV and the rare earths (150 to 208) fine or better.

P2 (A, the main one). The walk's shells recover part of it but LOSE to the chart: mean miss 1.9 to 2.2 MeV, rms 2.6 to 3.0
(chart 1.687 / 2.213). Reason: on the textbook formula the same term recovered only 0.36 MeV, and the spherical term is too
positive mid-shell (no deformation), which the chart's layers term handles by hand. Fitted c between 100 and 250 MeV per walk
unit (the textbook control gave 167).

P3 (A by region). N or Z = 50: better than A0, mean signed about +1.5 to +2.5 (chart +2.70, so similar). N or Z = 82: +1 to +2
(chart +1.92). 150 <= A <= 208: worse than the chart, mean |miss| 1.3 to 2.0 (chart 0.94). A > 208: about the chart's 2.2.

P4 (half-lives, A). rank correlation on 2282 unstable 0.82 to 0.86 (chart 0.859); beta direction within 25 of 1838 of 1863;
measured stable called stable 135 to 158 of 241 (chart 158).

P5 (C). odd() already covers pairing: adding a free a_p/sqrt(A) moves the mean miss by less than 0.05 MeV; replacing odd() by
the free a_p term gives the same mean within 0.05 MeV, a_p of 10 to 13 MeV.

P6 (count). A has one more fitted number than the chart and drops the closure list, LAYER, the impurity form, the cross term and
inner; it adds the well's numbers (r0, a, D, r_v, isospin 33/51, Coulomb sphere) and Strutinsky's (gamma, hw100, order,
continuum subtraction). Counted plainly, A does NOT have fewer put-ins; it has different ones, most of them from run 2200's well.
