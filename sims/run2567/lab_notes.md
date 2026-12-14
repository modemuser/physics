# Run 2567: the hollow nuclear established results, with the package as it is

Seven established results on the nuclear side are hollow in `registry/established.json`: H-105 (a closure at 184
neutrons, or none), H-106 (shell gaps at the closures), H-110 (the neutron drip line), H-117 (hypernuclei exist), H-118
(even-even nuclei have 0+ ground states), H-119 (first 2+ energies and B(E2)), H-123 (no single photon between two 0+
states). The question: with the current settings, no new put-in and no refit, what does the package compute for each,
and how does it compare with the IAEA table where a measured value exists. Module `physics/nuclei/established.py`,
tests `tests/nuclei/test_established_nuclei.py`.

## Searched first
- `registry.py find drip line`: no record on the drip line itself (the words match a thousand unrelated records). The
  established entry H-110 notes that the rule of no loss closes the largest misses on the neutron-rich light edge
  (boron-19, boron-21, carbon-22, helium-10, within 2 to 7 MeV; run 2158) and an earlier scratch comparison in a deck
  plan (8 Dec); never tested.
- `registry.py find shell gaps closures`: CRY-1868 (the series 2, 6, 14, 28, 50, 82, 126, 184 as an exact count on E8,
  184 = 240 - 56), CRY-1869 (the cluster chart, 1.69 MeV mean miss, a fit), CRY-1870 (the put-in series is the
  textbook's (n^3 + 5n)/3), CRY-1871 (open: no closure at 184 decided; the measured masses end at 160 neutrons, the
  alpha energies at 177), CRY-1993/1994 and CRY-2012 to CRY-2014 (the walk in a Woods-Saxon well: the magic numbers in a
  window of g_v/g_s, put in), CRY-NEW-371 (run 2558: the chart's put-ins in config and taken out one at a time). H-106
  quotes the discussion's measured gaps (8.6, 5.2, 4.4, 5.2, 4.7, 4.5, 3.6 MeV at 8, 14, 20, 28, 50, 82, 126) and its
  fitted formula's (9.7, 7.7, 7.0, 6.1, 2.6, 2.4, 3.3), and asks that the measured column be recomputed from the table.
- `registry.py find ground state spin even`: CRY-1921 (spin and parity are not given by the places; a layer is twice
  J = 0, twice J = (n-2)/2 and so on under the so(3) of the older places), CRY-1943 (the measured gammas as a table:
  673 first 2+, 410 B(E2), 357 E0-only rows), CRY-1951 (no J = 1 operator on a cluster: the photon direction is a scalar
  of every so(3) in the commutant), CRY-NEW-186 (run 2398: k deuterons on touching pixels have ground spin 1, 0, 1, 0).
- In the package: `nuclei.chart` (binding, payout_less_cost, the closures as config `chart_closures`, a put-in that
  already holds 184 and 258), `nuclei.chart_shake` (the take-out table, and closure_drop: the drop at a closure, measured against the chart),
  `nuclei.slots` (carrier_closures, rule_closures, binding_closures: closures counted on E8's roots),
  `nuclei.spin_isospin.touching` (A <= 8 nucleons on touching slots: the ground state's total spin S),
  `particles.hadrons` (baryons as three quark roots; strange is the d of another ring place), `nuclei.measured`
  (IAEA: binding only; no J^pi, no levels, no gammas, no half-lives).
- New relative to these: the seven measured or published statements set against the package's own outputs in one
  place, with the size of each miss; the drip line and the shell gaps computed from the chart for the first time as
  tests; the ground-state spin of the even-even nuclei up to A = 8 read off `touching`.

## Predictions (written before any computing)
1. 184: the chart closes there, because config's `chart_closures` holds 184; the chart's two-neutron gap at N = 184
   for Z = 114 to 120 will be a clear peak, about 2 to 3 MeV. This is the put-in speaking, with the E8 count (CRY-1868,
   184 = 240 - 56; slots.carrier_closures with the place rule ends at 184, 240) behind it. Nothing measured to compare.
2. Shell gaps: in part. The chart shows a gap at every closure (they are put in); sizes off: too large at 8 and 20,
   too small at 50 and 82, by up to a factor of two.
3. The drip line: in part. Up to neon the chart's border lies within 2 to 4 neutrons of the measured one, mostly too
   far out (the chart overbinds the neutron-rich light edge).
4. 0+: in part. `touching` gives S = 0 for the even-even nuclei up to A = 8 (helium-4 is already tested); there is no
   parity and no orbital part, and no route above A = 8. The measured J^pi cannot be read from `nuclei.measured`.
5. First 2+ and B(E2): no route (no excited state with an angular momentum anywhere in the nuclear code).
6. Hypernuclei: in part at most: the Lambda's quark roots sum to something no nucleon holds, so the nucleons' Pauli
   principle does not exclude it; no binding of a Lambda anywhere.
7. No single photon between two 0+: no route on clusters (CRY-1951 stands).

## What was computed (module `nuclei/established.py`, tests `tests/nuclei/test_established_nuclei.py`)

The chart: B(Z, N) = `chart.binding`, P(Z, N) = `chart.payout_less_cost`,

    B(Z, N) = u B(He-4) + PAIR (P(u) - 1) - UNIT [push + 1/4 (layers + inner) + odd] - BIT x kind,   u = A/4,

with no nucleon held at a loss: B(Z, N) = max(P(Z, N), B(Z - 1, N), B(Z, N - 1)). Every setting as shipped in config.

| result | state | what the package gives |
|---|---|---|
| H-105 a closure at 184 | stated (a prediction; nothing measured reaches it) | the chart closes at 184: D peaks there for every even Z = 110..124, 1.10 to 3.52 MeV against at most 0.72 elsewhere between 126 and 258; E8's place rule ends its closures at 184, 240 |
| H-106 shell gaps | in part: the place reached, the sizes missed | a peak of D at every closure, measured and chart alike (15 of 15); sizes off by -2.1 to +3.8 MeV, rms 2.04 |
| H-110 the drip line | missed on the light edge | where the masses show the drip (He, Li, Be, B, O) the chart is short by 2, 2, 2, 4, 0 neutrons; He to Mg but O: a measured bound nuclide beyond the chart's border (1 to 6); from Al on the border lies beyond every measured nuclide |
| H-118 even-even 0+ | in part | S = 0, not degenerate, for all six even-even nuclei up to A = 8; no orbital part, no parity, nothing above A = 8 |
| H-117 hypernuclei | in part (the exclusion half) | the Lambda is a colourless baryon of charge 0 with one strange quark whose quarks are neither the neutron's nor the proton's; no binding |
| H-119 first 2+ and B(E2) | no route | no nuclear excitation with an angular momentum |
| H-123 no single photon 0+ to 0+ | no route | no photon operator with J = 1 on a cluster |

### H-106: the gaps at the closures
D(c) = S2(c) - S2(c + 2), S2(c) = B(c) - B(c - 2) along a line of the other kind, averaged over every measured line
that has the three nuclides (`chart_shake.closure_drop`, measured from `nuclei.measured.ground_states`). Measured
column recomputed from the table, as H-106 asked; chart less measured in MeV:

| c | 6 | 8 | 14 | 20 | 28 | 50 | 82 | 126 |
|---|---|---|---|---|---|---|---|---|
| neutrons: measured | 9.59 | 8.27 | 5.44 | 4.32 | 5.11 | 4.53 | 4.50 | 3.59 |
| neutrons: chart less measured | -0.96 | +1.42 | +3.10 | +3.11 | +1.14 | -1.89 | -2.05 | -0.21 |
| protons: measured | 12.73 | 12.24 | 7.88 | 6.19 | 6.78 | 6.01 | 3.72 | |
| protons: chart less measured | -0.20 | -0.41 | +3.80 | +3.35 | -0.57 | -2.14 | -0.55 | |

The measured column against H-106's (the discussion's reading): 8.27 against 8.6 at 8 neutrons (the discussion's
average was over other lines); 5.44, 4.32, 5.11, 4.53, 4.50, 3.59 against 5.2, 4.4, 5.2, 4.7, 4.5, 3.6. The place: D(c)
exceeds D(c - 2) and D(c + 2) (each where it is not itself a closure) at every one of the fifteen, in the chart and in
the masses. The size: rms 2.04 MeV, mean size 1.66.

Taken out one at a time (config.override, nothing refitted), the inner seats carry the overshoot at 14 and 20
(neutrons 14: 8.55 shipped, 6.27 with chart_inner = 0, 5.44 measured; 20: 7.43, 4.67, 4.32), and the open layers give
only 1.1 and 1.6 MeV of the drop at 50 and 82 neutrons (2.64 and 2.45 with them, 1.53 and 0.89 without; 4.53 and 4.50
measured). Which setting would be needed: a layer cost that grows with the shell (about 2.5 times the plain 1/4 a seat
at 50 and 82) and an inner cost that is about a third of the shipped one at 14 and 20; taking the inner term out alone
raises the chart's rms over the table from 2.21 to 2.36 MeV (run 2558), so this is a trade inside the chart. The route
that would set the gaps from E8 is the walk in the share well (CRY-1993, CRY-2012 to CRY-2014), not yet a term of the
chart.

### H-105: 184
The first chart closure above the measured neutron edge (the masses end at N = 160) is 184. E8's place rule
(`slots.carrier_closures` with links carried by a place) counts 2, 6, 8, 14, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184,
240: its last closure below the 240 roots is 184 = 240 - 56 (CRY-1868). On the chart, for each even element Z = 110
(the heaviest measured) to 124 (below the next proton closure, 126), over even N strictly between the closures 126 and
258 with all three nuclides held on their own, D(N) = [B(N) - B(N - 2)] - [B(N + 2) - B(N)] is largest at N = 184:

    Z      110   112   114   116   118   120   122   124
    D(184) 1.10  1.80  1.76  1.60  2.40  3.08  3.32  3.52  MeV
    next   0.72  0.62  0.69  0.71  0.72  0.55  0.58  0.57

At Z = 126 the chart holds nothing below N = 186. The package stands on a closure at 184 (and none at 172). It rests on
config's closure list, the E8 count behind it; the 9 Dec reading 'none, a ninth place would be needed' is not what the
package computes. Prediction 1 held in kind; the size is 1.1 to 3.5 MeV, wider than the 2 to 3 predicted.

### H-110: the drip line
The chart holds a nuclide when S_n > 0 on it: P(Z, N) > B(Z, N - 1) (the lighter neighbour as the chart holds it, so
S_2n > 0 follows). Its border is the heaviest held N. The masses hold a nuclide when B(Z, N) > B(Z, N - 1) and
B(Z, N) > B(Z, N - 2), where measured (`nuclei.measured.binding`, unrounded); they show the drip when a measured isotope
beyond the heaviest bound one is unbound.

    Z               2   3   4   5   6   7   8   9  10  11  12  13  14  20  26
    chart border    4   6   8  10  10  14  16  16  20  20  22  28  28  42  52
    measured bound  6   8  10  14  16  16  16  20  21  23  25  24  26  36  41
    drip shown      y   y   y   y   .   .   y   .   .   .   .   .   .   .   .

Where the drip is shown (He, Li, Be, B, O): the chart is short by 2, 2, 2, 4 and exact at oxygen (16). From helium to
magnesium every element but oxygen has a measured bound nuclide beyond the chart's border, by 1 to 6 neutrons (mean
2.9 over the ten). From aluminium on, for all 97 elements with a bound measured nuclide, the chart's border lies at or
beyond the measured edge: there the masses give only a lower bound and the chart's border is its prediction, e.g.
calcium 42, iron 52, nickel 56, tin 112, lead 184, uranium 206 neutrons. Against the established statement's fluorine
22 and neon 24 (observed bound, masses not measured) the chart gives 16 and 20. Prediction 3 FAILED in direction: the
chart's border lies inside the measured one on the light edge, not beyond it. Which function would be needed: the chart
is fitted on nuclides of 16 nucleons and more, and few_body covers A <= 4 only; a binding for the light neutron-rich
nuclei (5 <= A < 16 off the valley) is missing. To compare the observed drip beyond the measured masses (F-31,
Ne-34), `nuclei.measured` would need the observed nuclides (the half-life or discovery columns of the IAEA file).

### H-118: 0+
`spin_isospin.touching(A, Z)`: A nucleons on distinct slots, every pair neighbours, the day product with spin through
the event of two; the ground state's total spin from S(S + 1) = <S^2>. For the even Z, N >= 2 with A <= 8 (four
touching pixels of a deuteron each):

    helium-4, helium-6, helium-8, beryllium-6, beryllium-8, carbon-8:   S = 0, degeneracy 1 each
    (for contrast lithium-6, odd-odd: S = 1, degeneracy 3; CRY-NEW-186 has the deuterons' 1, 0, 1, 0)

Prediction 4 held. In part only: J = S needs no orbital part, and the package has neither orbital angular momentum nor
parity for a nucleus; nothing above A = 8 (the slots touch at most four pixels). Rule 4: the measured J^pi (IAEA's jp
column) is not in `nuclei.measured`, so no test compares with it; a function `nuclei.measured.spin_parity(Z, N)` would
make the comparison possible (850 of 850 even-even 0+, run 2180's recount).

### H-117: hypernuclei
`particles.hadrons.baryon(UP, DOWN, STRANGE)`, strange being the d of ring place 1: colourless (asserted while built),
Pauli-checked, charge 0, one strange quark; its three quark roots are, for no order of colours, the neutron's (u, d, d)
or the proton's (u, u, d). So the Lambda is a fermion of its own and no nucleon's exclusion keeps it out. Half of H-117.
The other half, that it binds, has no route: no Lambda root on the slots (nuclei.seesaws holds the ten proton and ten
neutron roots only), and spin_isospin is Wigner's SU(4) of the two nucleons; needed: a Lambda on the slots and its pull
with a nucleon (the day product extended by the strange generation), then the gain of a Lambda added to a light
nucleus. A slip of exploration: the three left-handed quark roots of a baryon do not sum to a root (neither for the
neutron nor the Lambda), so the slot of a Lambda cannot be read off hadrons.baryon.

### H-119 and H-123: no route
No test was written for either. H-119 needs an excited nuclear state with J = 2 and a quadrupole operator; the
package's only nuclear spectrum is spin_isospin's (spin and isospin, no orbital part): its excited states are
spin-isospin states, not the 2+ of a vibration or rotation. H-123 needs a photon operator of J = 1 on a cluster; CRY-1951
found the photon's direction a scalar of every so(3) in the commutant, and no code since adds one. Also missing in the
data module: `nuclei.measured` reads no levels and no gammas (registry/data has iaea_levels.csv and iaea_gammas.csv).

## Predictions against results
1. 184: held (a closure at 184 on the chart and in E8's count); the size 1.1 to 3.5 MeV, wider than the 2 to 3 said.
2. Shell gaps in part: held. Too small at 50 and 82: held (by about 2 MeV, a factor up to 1.8). Too large at 8 and 20:
   half held: too large at 14 and 20 (both kinds, 3.1 to 3.8), at 8 neutrons by 1.4 but at 8 protons 0.4 too small.
3. The drip line within 2 to 4, too far out: FAILED in direction (too close in, by 1 to 6; exact at oxygen).
4. 0+ on touching slots: held (S = 0 for all six).
5. 2+ no route: held. 6. Hypernuclei in part at most: held (the exclusion half). 7. No photon operator: held.

## Slips
- The first border scan stopped a dozen neutrons after the first held N and gave N = 2 for every element from vanadium
  on (the proton-rich start); replaced by a scan over all N up to 4Z + 12.
- The first peak rule compared a closure with the one two after even when that was a closure too, and failed neutrons 6
  (beside 8); two closures side by side share the drop, so the rule skips a neighbour that is a closure.
- The miss table was first pinned without the closure 6 that config's list holds; it is in now (fifteen closures).

## Limits
- Everything is the chart as shipped: two fitted energies (PAIR, UNIT), the measured B(He-4) and B(d), and the put-in
  ratios and closures (run 2558). The gaps at the closures exist because the closures are put in; what is tested is
  their place against the masses and their size.
- D at a closure is an average over the measured lines of the other kind; single lines differ.
- The 0+ test runs about 80 s (the three A = 8 diagonalisations).

## Tests
`PYTHONPATH=. python -m physics.tests.nuclei.test_established_nuclei`: 6 of 6 pass (two state a miss with its size:
the gap sizes and the drip line). test_sides 3 of 3, test_config 4 of 4, test_numbers 4 of 4 (the new module has no
bare number).
