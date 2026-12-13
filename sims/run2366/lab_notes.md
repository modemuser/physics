# run2366: the seesaws in the package; their SU(4) taken as exact, against the light nuclei

## Searched first
CRY-NEW-147 (run 2363, the universal curves and what the table needs), CRY-NEW-148 (run 2364, the w layer: channels
54/6, 42/18, 30/30; the deuteron's disjoint triplet too strong), CRY-NEW-149 (run 2365, the seesaws close into SU(4)).

## What this run is (a run is a module)
The readings of runs 2360 to 2365 go into the package: `matter/seesaws.py` (proton, neutron, electron, neutrino, w,
place, deuteron and its partner, the tower of six seesaws and its closure; the day product in slots; the w layer; spin
through the event of two; channels; ground_pull) and `matter/few_body.py` (the walk of A nucleons in relative
coordinates, gain, threshold, light_nuclei). Tests: `tests/test_seesaws.py`, `tests/test_few_body.py`, in run_all.
The run scripts of 2363 to 2365 stay as the record of those runs; their logic now lives in the package.

## The question
Taken as given: the seesaws' SU(4) is exact, so every pair, the deuteron included, pulls the SU(4) mean, 30 w
(the mean of the two channels for every slot relation, CRY-NEW-148). Then one strength x = 30 w / kappa for all.
Put in: kappa (the walk's), x (one strength, scanned; the measured t/d chooses it, outside the package).

## Predictions (before the run)
S1. With equal pulls, t/d = 3.81 is reached just above the deuteron's threshold (x below 0.8).
S2. At that x, He-4/d lands between 6 and 25 (measured 12.72): right order, within a factor two.

## Results (out.txt; the package's light_nuclei, Wigner's limit; seconds a point)
Exact SU(4), every pair 30 w, x = 30 w / kappa:
    x     t/d    He-4/d
    1.2   5.10   13.46
    1.5   4.34   10.76
    2.0   3.85    8.98      <- t/d at the measured 3.81
    3.0   3.50    7.71
S1 FAILED: t/d reaches 3.81 only well above threshold (x = 2.0 against x_c = 0.706), not just above it.
S2 HELD: at that x, He-4/d = 8.98 against the measured 12.72 (0.71 of it), right order with one strength.
Against the day with the w layer (run 2364, the deuteron alone at 54 w): t/d at most 1.59, He-4/d at most 3.46. Taking
the seesaws' SU(4) as exact moves both to nature's order.
The price, plainly: with every channel at 30 w the spin-zero pair (n-n, p-p, p-n singlet) binds exactly as the deuteron:
the dineutron is bound, which nature's is not (the table needs g_s/g_t = 0.68, run 2363). SU(4) exact has no room for it.

## Slip
The whole line of runs 2345 to 2364 kept its physics in run scripts against CONTRIBUTING section 3 (a run is a module):
audit of 13 Dec; ports into the package under way (day_split, slots, nucleon_force, valence/field), this run's own part
(runs 2359 to 2364: seesaws, few_body) done here.
