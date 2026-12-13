# run2357: the four lightest from the bottom's pieces alone (step 3 of notes/NUCLEUS-BOTTOM.md)

## Searched first
CRY-NEW-140 (run 2356: a holon holds a nucleon or a linked deuteron), matter.day_split (step 1), 8 Dec scratch
piles.py (deuteron 1.26 / 3.16, triton 1.57 / 4.25, helium-3 1.10 / 3.85, helium-4 2.04 / 6.15 counts, measured 1.65,
6.31, 5.74, 21.04; one nucleon a pixel only), CRY-NEW-134 (the swap's gain), CRY-NEW-138 (the fold binds inside).

## Built
Holons on mutually neighbouring raster sites (a pair, a triangle, a tetrahedron; all at the neighbour distance).
Contents: nucleon roots, or a linked deuteron (a place) for a p + n. D = sum over holons of |V|^2 + sum over pairs of
holons of [c c K_charge + a a K_nu + rest K_rest](neighbour); gain B = 15 A - D; least D over every choice of roots.
Spreads (matter.day_split): A all free (mu = 0; the every-second-holon idea out); B charge free, neutrino part and rest
mu = 1/2 (8 Dec); C charge free, neutrino part mu = 1/2, rest inside the holon; D only the charge crosses.
Nothing measured enters; the measured ratios are only compared: d : t : He-3 : He-4 = 1 : 3.81 : 3.47 : 12.72.

## Predictions
T1. Wherever a deuteron holon is allowed it is chosen and gains 24 inside, so no form has helium-4's jump.
T2. At best t and He-3 within a factor two of 3.8 and 3.5.
T3. With singles only, form B reproduces 8 Dec's 1.26, 1.57, 1.10, 2.04 (a check of the code).

## Results (out.txt; exact enumeration; 1 s)
Neighbour weights: free 0.2563, taken in at mu = 1/2: 0.0523.
  A all free:  singles d 6.15, t 7.69, He-3 7.69, He-4 12.30 (ratios 1.25, 1.25, 2.0); = 0.2563 x the one-holon counts
               24, 30, 30, 48.
  B 8 Dec:     singles 1.255, 1.569, 1.098, 2.039 (ratios 1.25, 0.87, 1.62): T3 HELD, 8 Dec's scratch reproduced.
  C, D:        singles weaker still (D: d and t 0, He-3 and He-4 -0.59).
  Deuteron holons allowed: chosen in every form: d 24, t and He-3 about 24, He-4 two deuteron holons about 48
  (ratios 1.0, 1.0, 2.0). T1 HELD. T2 FAILED (best t, He-3 ratios 1.25 against 3.81, 3.47).

## Reading
- Every form is a sum over pairs, and like pairs gain less than the best p-n pair; so helium-4's six pairs gain at most
  6 x the deuteron: He-4/d <= 6, measured 12.72. No pairwise count of any spread can reach it (by hand, from the form).
- What gives the measured shape in textbook physics is motion: the deuteron is barely bound because the cost of
  confining two nucleons nearly cancels their pull. The bottom has no cost of motion; the walk (on record at E12) has
  never been put into a nucleus. This is the first missing piece the bottom points to.
- Taking out the every-second-holon idea (form A) scales the counts and changes no ratio's shape.
Ported 13 Dec: the logic now lives in physics.matter.day_split.holding_balance, best_holding (tests in tests/test_day_split.py).
