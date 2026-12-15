# Run 2558: the cluster chart shaken

The binding chart `physics/nuclei/chart.py`:

    B(Z, N) = u B(He-4) + PAIR (P(u) - 1) - UNIT [push + 1/4 (layers + inner) + odd] - BIT x kind,   u = A/4
    BIT = 20 ln 2 x B(d)

Every number it uses is put in config, each put-in and term is taken out in turn (nothing refitted), and the two
fitted energies are put at the day's fractions of the nucleon, kappa/6 and kappa/ℸ with kappa = m_N c^2/ℸ.
Physics in `physics/nuclei/chart_shake.py`; tests `physics/tests/nuclei/test_chart_shake.py`.

## Searched first
- `registry.py find`: "cluster chart" 0 records; "chart_pair" 0; "PAIR UNIT" 0; "helium-4 units" 5 records:
  CRY-1869 (run 2158: the chart's 1.69 MeV mean miss against the five textbook terms' 2.51, and a ledger of about
  fifteen numbers set with the table in view, with their free optima: one pair left out 0.88, the bit 31.1 MeV,
  LAYER 0.257, inner 0.23 to 0.24 and its end 28, odd 0.86; its open item: "what the formula scores with everything
  set in view of the table taken out"); CRY-1870 (10 B(d) (N - Z)^2/A against the fitted asymmetry 22.2; the top of
  B/A at Z = 28, N = 34); CRY-1892 (2.80 MeV a link, B(t)/3); CRY-2024 (run 2211: the closest pile of 10 units has 25
  pairs, the chart's table says 24); CRY-NEW-185 (two closed helium-4 units barely pull on each other).
- `seen.py`: "cluster chart" and "chart_pair" in `notes/inputs-2026-12-13.md` (the inputs ledger: B(He-4) measured,
  PAIR fitted, the formula borrowed) and run 2397's notes; "PAIR UNIT" nothing; "helium-4 units" the map's HL-75,
  HL-96, HL-102 lines.
- New here: no earlier run took the chart's numbers out one at a time with nothing refitted, or set PAIR and UNIT to
  fractions of kappa. CRY-1869 freed each weight and refitted; this run does the opposite (neutral, no refit), which
  answers CRY-1869's open item.

## Predictions (from the run's brief, written before running)
1. kappa/6 and kappa/30 (each 1.2 per cent off the fit, in opposite directions) cost less than 0.5 per cent in rms
   over A >= 16, because the errors partly cancel.
2. The formula with everything ripped out keeps the shape (closures, the iron peak) and loses the scale.

## The ledger
Before this run config held the four energies; the ratios, the closures and the 20 were typed in `chart.py`. Now:

| number | value | config | price |
|---|---|---|---|
| B(He-4) | 28.296 MeV (IAEA) | `helium4_binding` | measured |
| B(d) | 2.22457 MeV (IAEA) | `deuteron_binding` | measured |
| PAIR | 5.2800 MeV, fitted | `chart_pair` | measured (fitted) |
| UNIT | 1.0309 MeV, fitted | `chart_count` | measured (fitted) |
| push ratio | 1 | `chart_push` (new) | whole 1 |
| layer seat | 1/4 | `chart_layer` (new; was `LAYER`) | rational 1/4 |
| inner, once more | 1 | `chart_inner` (new) | whole 1 |
| inner range | 8 < n < 28 | `chart_inner_range` (new) | whole (8, 28) |
| odd ratio | 1 | `chart_odd` (new) | whole 1 |
| pairs left out | 1 | `chart_left_out` (new) | whole 1 |
| closures | 0, 2, 6, 8, 14, 20, 28, 50, 82, 126, 184, 258 | `chart_closures` (new; was `CLOSURES`) | whole (tuple) |
| positions a bit | 20 | `chart_bit_positions` (new) | whole 20 |

Still typed in `chart.py`, with what each is:
- ln 2 in BIT: a bit's worth in nats.
- the 3 in `odd` (three light links of a unit, open by the rim): called a count; nothing in the package counts it.
  Scaled by `chart_odd`. The next shake's first candidate.
- the 6 in `_pairs_whole` (6u): half the raster's twelve neighbours, counted (`chart_shake.raster_neighbours`).
- `_PAIRS_COUNTED` (0 to 10 units): counted on the raster; its tenth entry is 24 where run 2211 counted 25 (CRY-2024).
  Not changed here: no number may move in this run.
- `_PAIRS_SMOOTH`: three coefficients of a least-squares fit to counted piles of 10 to 80 units (a fit to counts, no
  measurement in it).
- S(k): the raster's lattice Green function with Watson's number (closed form); L = 144, kmax = 520 and the four trial
  centres are numerics.
- A/2 pixels a nucleus spans: a pixel holds at most a deuteron (the one-holon rule of the sheet).
- the push's sign: `light.exchange.sign(1)`; kind_bits: log2 C(A, A/2) - log2 C(A, Z), counted.
- the rule that no nucleon is held at a loss: a rule, no number.

Outside the chart: `tests/nuclei/test_chart.py` types `NH = 0.782` MeV (the neutron less hydrogen, a measured number)
and uses it in the valley and decay tests. Too few digits for the CODATA scan of `test_config` to catch. Left alone
(the shipped chart's test does not change in this run); it should come from `physics.codata`.

test_chart before and after the move: 23 of 23, the same printout; every binding and every payout_less_cost over the
2540 nuclides hashes the same (sha256 135d8fd6...), BIT = 30.839035789979032 MeV both times.

## The take-out table
One number or term at its neutral value, nothing refitted, formula - measured in MeV, over the 2540 measured
nuclides of `nuclei.measured.ground_states()` (rms by region; the relative rms and the share within 1 per cent over
the 2484 with A >= 16; B/A top over all):

| taken out | rms | max (at Z, N) | A < 56 | 56-119 | >= 120 | He-4 | C-12 | O-16 | Fe-56 | Pb-208 | rel, A>=16 | within 1% | B/A top |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| nothing (shipped) | 2.21 | 9.89 (7, 16) | 2.75 | 2.21 | 2.05 | 0.00 | -2.24 | 1.63 | 0.72 | 0.20 | 0.55% | 95.7% | (28, 34) |
| units, B(He-4) = 0 | 1024.0 | 1778.7 | 244.1 | 639.0 | 1271.0 | -28.30 | -87.13 | -111.56 | -395.4 | -1456.5 | 85.4% | 0% | n/a |
| pairs, PAIR = 0 | 735.3 | 1403.7 | 112.0 | 395.2 | 929.5 | 0.00 | -12.80 | -24.77 | -204.4 | -1081.4 | 56.3% | 0% | (2, 2) |
| counts, UNIT = 0 | 516.8 | 1215.1 | 54.1 | 225.8 | 663.5 | 0.00 | 3.29 | 11.97 | 102.7 | 709.1 | 37.2% | 0.2% | (82, 96) |
| bits of kind, BIT = 0 | 155.8 | 415.6 | 31.6 | 61.8 | 200.5 | 0.00 | -2.24 | 1.63 | 6.97 | 249.9 | 12.5% | 8.7% | (30, 52) |
| push, ratio 0 | 508.6 | 1200.9 | 49.7 | 218.9 | 653.6 | 0.00 | 3.29 | 11.97 | 98.7 | 709.1 | 36.5% | 0.4% | (80, 92) |
| layers, ratio 0 | 8.08 | 17.66 (87, 146) | 4.33 | 6.85 | 9.28 | 0.00 | -2.24 | 1.63 | 4.73 | 0.20 | 0.99% | 81.6% | (26, 32) |
| inner, ratio 0 | 2.36 | 9.89 (7, 16) | 3.34 | 2.31 | 2.05 | 0.00 | -2.24 | 1.63 | 2.27 | 0.20 | 0.62% | 93.7% | (24, 28) |
| odd, ratio 0 | 2.71 | 9.13 (12, 25) | 3.60 | 3.05 | 2.22 | 0.00 | -2.24 | 1.63 | 0.72 | 0.20 | 0.70% | 93.5% | (28, 34) |
| no pair left out | 5.63 | 11.03 (11, 6) | 5.79 | 6.17 | 5.30 | 0.00 | 3.04 | 6.91 | 6.00 | 5.48 | 1.12% | 80.6% | (22, 28) |
| no closures | 8.08 | 17.66 (87, 146) | 4.33 | 6.85 | 9.28 | 0.00 | -2.24 | 1.63 | 4.73 | 0.20 | 0.99% | 81.6% | (26, 32) |
| no nucleon rule | 2.79 | 28.80 (2, 8) | 5.07 | 2.25 | 2.10 | 0.00 | -2.24 | 1.63 | 0.72 | 0.20 | 1.37% | 95.5% | (28, 34) |
| all out | 135.9 | 182.3 (58, 82) | 46.8 | 131.0 | 152.8 | 0.00 | -7.27 | -14.43 | -96.1 | -164.9 | 13.9% | 0.3% | flat |

What each carries (rms with it out, against 2.21 with it in):
- The scale lives in four energies: the units (1024 MeV), the pairs (735), the counts (517; the push is nearly all of
  it, 509 with the push alone out), the bits of kind (156).
- The shape terms carry a few MeV each: the closures (layers and inner together) 8.08, the pair left out 5.63, odd
  2.71, the rule 2.79 (its whole weight is in the light neutron-rich nuclei: 28.8 MeV at helium-10), inner alone 2.36.
- No closures and layer ratio 0 give the same chart to the last digit: with no closure no layer is ever open.
- Inner is the smallest term: 0.15 MeV of rms over the table, 1.55 MeV at iron-56.

## The day's fractions
kappa = m_N c^2/ℸ = 31.2973 MeV (`few_body.walk_scale`, m_N c^2 the mean of proton and neutron from CODATA 2022,
ℸ = `alphabet.DALETH` = 30). The 6: half the raster's twelve neighbours, the touching pairs a unit holds in the bulk;
counted on the chart's raster by `chart_shake.raster_neighbours()` (12, equal to `len(few_body.NB)`), the same 6 as the
chart's own pile, P(u) = 6u less the rim. So PAIR = kappa/6 says a unit in the bulk earns kappa from its pairs. Other
sixes in the package (`light.CHRONON_WEIGHT` = 1/6 of the hypercharge, ℸ/5) were not used.

In kappa units, as a guide: PAIR/kappa = 0.1687, UNIT/kappa = 0.0329, B(He-4)/kappa = 0.904, B(d)/kappa = 0.0711.

| PAIR, UNIT (MeV) | rms | A < 56 | 56-119 | >= 120 | Pb-208 | rel, A>=16 | within 1% | B/A top |
|---|---|---|---|---|---|---|---|---|
| fit 5.2805, 1.0310 (two numbers refitted) | 2.21 | 2.75 | 2.21 | 2.05 | 0.26 | 0.55% | 95.7% | (28, 34) |
| kappa/6, kappa/30 = 5.2162, 1.0432 | 15.31 | 3.43 | 7.55 | 19.44 | -21.36 | 1.26% | 27.3% | (28, 34) |
| kappa/6 with the fitted UNIT | 9.31 | 3.13 | 5.03 | 11.67 | -12.91 | 0.89% | 89.6% | (28, 34) |
| fitted PAIR with kappa/30 | 6.49 | 2.80 | 3.33 | 8.12 | -8.18 | 0.71% | 95.3% | (28, 34) |
| s kappa/6, s kappa/30, s fitted = 1.0625 | 5.51 | 3.11 | 5.57 | 5.95 | 0.61 | 0.72% | 87.9% | (22, 28) |

The refit reproduces the shipped numbers (5.2805 against 5.2800, 1.0310 against 1.0309).

Prediction 1 FAILED. The two fractions are off in opposite directions as numbers, but PAIR is paid and UNIT is
charged, so a PAIR 1.2 per cent low and a UNIT 1.2 per cent high both take binding away, and the errors add:

    dB = (kappa/6 - PAIR) (P(u) - 1) - (kappa/30 - UNIT) [cost - u cost(He-4)]
    lead-208:  -0.064 x 204.9  -  0.012 x 687.6  =  -13.1 - 8.5  =  -21.6 MeV   (measured in the table: -21.4 + 0.2)

The rms goes from 2.21 to 15.3 MeV and grows with size; the relative rms over A >= 16 from 0.55 to 1.26 per cent.
With one scale kept free (the 5 : 1 of kappa/6 to kappa/30 held, the fit's ratio is 5.12 : 1) s = 1.0625 and the rms
is 5.51: the ratio alone costs about 3.3 MeV of rms, the scale the rest.

## Ripped out
With every fitted and put-in number at neutral (PAIR, UNIT, BIT 0; push, layer, inner, odd 0; no pair left out; no
closures) the chart is B = u B(He-4) = 7.074 MeV a nucleon for every nuclide: rms 136 MeV, 13.9 per cent, B/A flat,
every closure drop exactly 0.

What is counting and what needs an energy:
- counting, no energy in it: P(u) (touching pairs of the pile on the raster of twelve neighbours), S(k) (the raster's
  spread), push = Z^2 S(A/2) - Z, kind_bits = log2 C(A, A/2) - log2 C(A, Z), the open seats of the layers (given the
  closures), odd = 3 rim parity;
- an energy for each: the units (B(He-4)), the pairs (PAIR), the counts (UNIT), the bits (BIT = 20 ln 2 B(d)).

Every term that makes shape is a count times one of the four energies, so taking the energies out takes the shape
out too. Prediction 2 FAILED as written: the ripped-out formula has no closures and no iron peak. What holds is the
weaker form: the shape lives in the counts and survives any scale near the fit. At kappa/6 and kappa/30 the drops after
the closures are the fit's within 0.05 MeV (measured / fit / kappa / all out):

    p 28: 6.78 / 6.21 / 6.25 / 0     n 28: 5.11 / 6.25 / 6.29 / 0     p 50: 6.01 / 3.87 / 3.84 / 0
    n 50: 4.53 / 2.64 / 2.65 / 0     n 82: 4.50 / 2.45 / 2.47 / 0     p 82: 3.72 / 3.17 / 3.14 / 0
    n 126: 3.59 / 3.38 / 3.42 / 0

and B/A tops at nickel-62 (28, 34), where the measured B/A tops, for the fit and for kappa.

Does the formula with only kappa-fractions and counts reach within 1 per cent of the measured binding for A >= 16?
No. With PAIR = kappa/6, UNIT = kappa/30 and the counts (B(He-4) and B(d) still measured, they are not fractions of
kappa here) the relative rms over the 2484 nuclides with A >= 16 is 1.26 per cent, 27.3 per cent of them are within
1 per cent, the worst is 7.3 per cent; heavy nuclei are held too little by 1 to 1.3 per cent (lead-208 -21.4 MeV).
The fitted chart: 0.55 per cent, 95.7 per cent within 1 per cent.

## Slips
- The test was first written with guessed numbers in its discovery bands, to see it red on the missing module; every
  pinned number was replaced by the number the run printed before it passed (the shipped mean miss was guessed 1.6868,
  is 1.6880).
- To compare the type checker on the old `chart.py` I stashed and popped the working tree's tracked changes, in a
  tree other agents share. Only this run's two files were modified at the time; both came back, and the binding hash
  is unchanged. Not to be done again in a shared tree.

## Limits
- Measured on `ground_states()` (bindings rounded to 1 keV a nucleon), as test_chart is.
- One take-out at a time, plus all at once; pairs of take-outs are not measured.
- The refit, as the shipped fit, reads PAIR and UNIT on the chart before the rule of no loss, over the 2457 nuclides
  with A >= 16, Z >= 8, N >= 8.
- B(He-4) and B(d) stay measured in the kappa row; their kappa ratios (0.904, 0.0711) were not set to fractions.
- The B/A top of the row with B(He-4) = 0 is the least negative B/A and means nothing.
- `test_chart_shake` is not yet in `tests/run_all.py` (not edited in this run); it runs in about 9 s.

- Driver removed from the package on 15 Dec, last in commit 1facc051: nuclei.chart_shake._print_row and its __main__ printout.
