# run2368: light between the protons: helium-3 against the triton, with no new number

## Searched first
registry "coulomb helium-3", "raster spacing fermi"; seen.py "helium-3 triton coulomb": nothing on the light between
helium-3's protons on the new map (CRY-105 is a parked Coulomb-on-FCC target spec, not this). CRY-NEW-151 (run 2367):
the quarter of the spin split, t/d 3.76, He-4/d 12.61, the deuteron at x_d = 0.88.

## What is tested
The model of run 2367 has helium-3 equal to the triton: no light. The light between two protons is the only push that
is charge. On the raster with unit u (neighbours at sqrt2 u) the walk is kappa (1 - Hop/12), slow limit kappa k^2 u^2/3
= hbar^2 k^2 / 2m, so kappa = 3 hbar^2 / (2 m u^2), and the light between two protons at distance |r| u, in units of
kappa:
    e^2 / (|r| u kappa) = alpha sqrt(2 m c^2 / (3 kappa)) / |r|
kappa itself from the deuteron: kappa = B_d / b_d (b_d its binding in units of kappa at x_d = 0.88).
First order: Delta B = (light per unit distance) <sum over proton pairs 1/|r_ij|> in the ground state (spatially
symmetric in Wigner's limit, so <1/r> is the same for every pair).
Given (measured, passed in by the run, never inside the package): alpha, m c^2 = 938.92 MeV, B_d = 2.2246 MeV.

## Predictions
L1. The raster unit u comes out between 1.0 and 1.5 fm (the nucleon's size).
L2. Helium-3 lies below the triton by 0.6 to 0.9 MeV (measured 8.482 - 7.718 = 0.764); He-3/d 3.40 to 3.50 (3.47).
L3. Helium-4 loses about as much (one proton pair, more compact): 0.7 to 1.1 MeV.

## Results (out.txt; package: few_body.ground, mean_inverse_distance, light_per_unit; seconds)
kappa = B_d / b_d = 2.2246 / 0.05743 = 38.73 MeV; raster unit u = 1.267 fm, neighbours 1.792 fm.
Light between two protons one unit apart: 1.136 MeV (= e^2/u, checked).
                 B (MeV)   light   with light   measured
    triton        8.355      0        8.355       8.482
    helium-3      8.355    0.655      7.700       7.718
    helium-4     28.045    0.749     27.296      28.296
He-3/d 3.461 (3.469), t/d 3.756 (3.813), He-4/d 12.27 (12.72).
L1 HELD (u = 1.267 fm). L2 HELD (0.655 MeV against the measured 0.764 split; helium-3 within 0.02 MeV). L3 HELD (0.749).
Now He-4/d with its light is 12.27: helium-4 is short by 1.0 MeV (3.5 per cent); run 2367's 12.61 had no light.
Limits: first order in the light; the four in a ball of R2 = 8 (tight; <1/r> may be high); Wigner's limit.
Given, passed in by the run: alpha (config), m c^2 = 938.92 MeV, B_d = 2.2246 MeV; nothing measured inside the package.
