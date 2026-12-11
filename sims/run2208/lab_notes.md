# run2208: the walk's shells REPLACE the nuclear chart's hand-put shells

on 9 Dec we felt that the walk's shells are "a much truer formula for the nuclear chart, much closer to the truth, less stuff put
in". Run 2206 (CRY-2019) added the walk's Strutinsky term ON TOP of the chart's formula. That formula already holds the shells by
hand, so the added term had nothing to do. Here the hand shells are taken OUT and the walk's put IN.

**Answer: (A) loses to the chart.** Mean miss 1.687 -> 2.094 MeV, rms 2.213 -> 2.676. Rank correlation of half-lives
0.859 -> 0.795. The walk's shells recover 0.33 of the 0.74 MeV that removing the hand shells costs (A0: 2.425). (A) has one more
fitted number than the chart, and counted plainly it does NOT have fewer put-ins (see the count below). Everything here is a
GUIDE: fits to measured binding.

## Searched first

- `registry.py find shell correction nuclear chart` and `find closures layers pairing odd`; `seen.py walk shells nuclear` and
  `seen.py replace closures Strutinsky`.
- Nearest: CRY-2019 and CRY-2020 (run 2206: the term added on top; fitted scale 13.7, near zero; the textbook control
  2.506 -> 2.148); CRY-1869 (the formula, 2 fitted, 1.687 MeV); CRY-1912 (the chart and half-lives, rho = 0.859);
  CRY-2012 to CRY-2014 (the share well of control B).
- No record replaces the hand closures by the walk's shells.

## Tested

The shells are run 2206's `shells.npz`, reused unchanged: control B in the share well, Strutinsky smoothing with
gamma = 1.1 hw(A) and order 6, continuum subtracted. Fits are linear least squares on the chart's 2457 nuclei
(A >= 16, Z, N >= 8), done exactly as `holodeck/test_nucleus.refit()` does them; the refit of the chart reproduces
PAIR = 5.2799 and UNIT = 1.0309. Each fit is then evaluated with nucleus.py's no-loss rule on all 2540 nuclei. Half-lives come
from `make_nuclear_chart.lifetimes()` and `half_life_numbers()`, imported unchanged, with the three clock numbers refitted.

- **A0** (control): nucleus.py with UNIT * LAYER * (layers + inner) removed. PAIR and UNIT refitted.
- **A**: A0 - c dE_shell(Z, N). PAIR, UNIT and c fitted.
- **C1**: A plus a free a_p delta / sqrt(A), where delta is +1 for even-even, 0 for odd A and -1 for odd-odd. odd() is kept.
- **C2**: A with odd() replaced by that free a_p term.
- **C2b** (added post hoc, after C2 was seen): A with odd() replaced by an odd-nucleon cost a_p n_odd / sqrt(A). This is
  the same staggering as C2 without C2's smooth +a_p/sqrt(A) part.
- **C3**: the chart plus a free a_p delta / sqrt(A).

## (C) What odd() is

The chart's `odd(Z, N) = 3 rim(A) (Z mod 2 + N mod 2)` counts, worth UNIT each, so each odd nucleon costs
3 rim(A) UNIT, with rim = 1 - P/6u, the missing share of neighbours. This **is** an odd-even (pairing) term. It has a surface
form tied to UNIT, not the textbook's a_p / sqrt(A), and it carries no free strength.

## Results (out.txt; MeV, measured less calculated)

| | chart (before) | A0: hand shells out | **A: walk shells in** | C1: A + a_p | C2b: A, odd() -> a_p n_odd/sqrt(A) |
|---|---|---|---|---|---|
| fitted | PAIR 5.280, UNIT 1.031 | 5.192, 1.021 | 5.235, 1.030, **c = 165.2** | + a_p = -1.54 | 5.247, 1.033, c 159.4, a_p 18.8 |
| mean / rms, all 2540 | **1.687 / 2.213** | 2.425 / 3.198 | **2.094 / 2.676** | 2.093 / 2.676 | 2.019 / 2.607 |
| within 1 / 2 MeV | 40.7 / 66.9 % | 28.0 / 52.8 | 32.0 / 56.1 | 32.3 / 56.1 | 33.3 / 59.2 |
| N or Z = 50 (55): mean, signed | 2.70, +2.70 | 3.65, +3.35 | **2.65, +0.78** | 2.65, +0.85 | 2.62, +0.73 |
| N or Z = 82 (62) | 2.35, +1.92 | 4.32, +3.84 | **2.19, +1.07** | 2.20, +1.13 | 2.10, +0.99 |
| A > 208 (376) | 2.23, -1.90 | 2.40, -0.59 | 2.43, -0.87 | 2.43, -0.87 | 2.49, -1.00 |
| 150 <= A <= 208 (704) | **0.94**, +0.70 | 1.54, +0.33 | 1.50, +0.85 | 1.50, +0.86 | 1.41, +0.78 |
| 16 <= A < 100 (776) | **2.00**, -0.53 | 3.15, -2.29 | 2.90, -2.05 | 2.89, -2.04 | 2.63, -1.45 |
| 100 <= A < 150 (628) | 1.82, +1.30 | 2.58, +0.84 | **1.60**, +0.43 | 1.59 | 1.59 |
| N or Z = 28 (36) | **1.08**, -0.77 | 1.99 | 2.76, -2.61 | 2.68 | 2.58 |
| N = 126 (14) | **1.13**, -1.07 | 5.33, +5.33 | 2.44, +1.09 | 2.44 | 2.33 |
| Sn-100, Sn-132, Pb-208 | +6.78, +6.38, -0.25 | +10.84, +13.93, +10.71 | +5.71, +8.16, +4.87 | | +5.82, +7.68, +4.56 |
| half-lives: rho all 2282 / beta 1861 | **0.859** / 0.830 | 0.764 / 0.791 | 0.795 / 0.805 | 0.801 / 0.816 | 0.753 / 0.741 |
| beta direction of 1863 | 1838 | 1836 | 1833 | 1833 | 1835 |
| measured stable called stable of 241 | 158 | 150 | 156 | 152 | 158 |
| unstable called stable of 2299 | 49 | 49 | **40** | 38 | 72 |

C2 (odd() replaced by a_p delta / sqrt(A), a_p = 10.98) gives 2.423 / 3.074. It is worse because the delta form brings a smooth
+a_p/sqrt(A) that no free term absorbs (A < 16 goes to -3.24). C3 (chart + a_p): a_p = -1.00, mean 1.686, rms 2.217, so
nothing changes.

**Where (A) wins and loses against the chart.**
- (A) wins at the 50 and 82 lines. The mean signed miss there goes +2.70 -> +0.78 and +1.92 -> +1.07. It also wins at
  100 <= A < 150 (1.82 -> 1.60), and on unstable nuclei called stable (49 -> 40).
- (A) loses in three places:
  - the light and middle nuclei (16 to 100: 2.00 -> 2.90, over-bound by 2 MeV; N or Z = 28 goes from 1.08 to 2.76). This is
    where the chart's `inner` term works by hand.
  - the deformed rare earths (0.94 -> 1.50). This is the spherical term's known fault mid-shell.
  - the doubly magic heavy nuclei: Pb-208 goes from -0.25 to +4.87, Sn-132 from +6.38 to +8.16, and N = 126 from -1.07 to
    +1.09. With one scale c, the walk's gaps at 126 and 82 come out too weak where those at 50 and 28 come out too strong.
- The red band in panel (c) of the svg, at A about 50 to 90, is the light and middle over-binding.

## Predicted (predictions.md) against found

| | predicted | found | |
|---|---|---|---|
| P1 A0 | 2.3 to 2.7; 50 and 82 at +3 to +5; rare earths fine or better | 2.425; +3.35, +3.84; rare earths 0.94 -> 1.54 | held, except the rare earths (worse, failed) |
| P2 A | loses; mean 1.9 to 2.2, rms 2.6 to 3.0; c 100 to 250 | 2.094 / 2.676; c = 165 | held |
| P3 50 / 82 | +1.5 to +2.5 / +1 to +2 | +0.78 / +1.07 | 50 better than predicted (failed on the good side); 82 held |
| P3 150 to 208 | 1.3 to 2.0 | 1.50 | held |
| P3 A > 208 | about 2.2 | 2.43 | held, roughly |
| P4 half-lives | rho 0.82 to 0.86; beta within 25; stable 135 to 158 | 0.795; 1833 (-5); 156 | rho failed (lower); the other two held |
| P5 pairing covered | a free a_p gains < 0.05; replacement within 0.05, a_p 10 to 13 | C1 gains 0.001 (a_p = -1.5): held. C2 replacement +0.33 worse, a_p = 11.0: failed (the delta form's smooth part). C2b gains 0.075 in binding but loses half-lives (0.753) | partly failed |
| P6 count | A not fewer put-ins | as predicted (below) | held |

## Count of fitted numbers and put-ins (B)

**The chart (CRY-1869).**
- *Fitted, 2:* PAIR and UNIT.
- *Measured, 2:* B(He-4) and B(d).
- *Shell part, put in, about 6:*
  - the closure rule 2(T_(k-1) + k), with 8 and 20 added by hand (12 numbers in all);
  - LAYER = 1/4;
  - the impurity form 4f(s - f)/s^2;
  - the cross term -(s_Z + s_N)/2 x_Z x_N;
  - `inner`: the window 8 < n < 28 and its doubling.
- *Rest, put in:* push ratio 1; odd ratio 1 and 3 light links; one pair left out; the bit 20 ln 2 B(d).
- *Counted, no number:* the pile pairs, the spread S(k), and the no-loss rule.

**(A).**
- *Fitted, 3:* PAIR, UNIT and c.
- *Measured, 2:* the same.
- *The rest of the chart's put-ins* stay. The six shell put-ins above go.
- *Shell part, put in, about 9 numbers and 3 choices:*
  - the well's shape, the modem's share alpha. This is not a number.
  - r0 (R = 24 at A = 100), a = 2.4, D = 0.10, g_v/g_s = 0.8 (run 2200; chosen there for closures, not tuned to binding);
  - the isospin term 33/51 (textbook);
  - the Coulomb field of a uniform sphere of radius R;
  - Strutinsky: gamma = 1.1 hw, hw100 = 0.018 scaled as A^(-1/3), order 6, and the continuum subtraction;
  - numerical: q < 0.8, lmax 15, nk 56;
  - the step's m = pi/4 (control B).

So (A) has one more fitted number and about as many shell put-ins or more. It is not "less stuff put in".

One fair point in (A)'s favour: the well's numbers were never chosen while looking at binding. The chart's LAYER, `inner` and the
added 8 and 20 were chosen with the binding table in view ("read off as a free count it comes out 0.234 against 1/4").

## NEW relative to earlier records

- CRY-1869 and CRY-1912: the first test that takes the formula's hand shells OUT. Without them, and with nothing put back, the
  formula is at 2.425 / 3.198 with rho = 0.764. So the hand shells are worth 0.74 MeV of mean miss and 0.095 of rho.
- CRY-2019 and CRY-2020: there the walk's term was added on top and had nothing to do (c = 13.7). Here it does work, with
  c = 165 per walk unit; the textbook control gave 167, so it is the same scale. It recovers about 45 per cent of what the
  hand shells carry, and it beats them at the 50 and 82 lines.
- New on pairing: odd() is the chart's pairing term (3 rim per odd nucleon). A free a_p/sqrt(A) adds nothing on top of it,
  either in the chart or in A.

## Slips

- None in the main fit. C2 was weaker than expected because its delta form brings a smooth part. C2b was added after C2 was
  seen, and is marked post hoc in out.txt.

## Limits

- The shells are spherical only, with no pairing inside the shell sum. The well is run 2200's and was not refitted; one
  smoothing width; 251 of the measured nuclei have the sharp filling in the pseudo-continuum. All of these come from run 2206.
- He-4 is not exact in A: dE(He-4) = -0.0067 is not taken off per unit. A < 16 is outside the fit.
- One round, as the rules ask. Not tried: a hybrid that keeps `inner` (the light-nucleus fix) and drops only the closure
  layers; refitting the well (D, r_v) to binding; or a deformation energy.
