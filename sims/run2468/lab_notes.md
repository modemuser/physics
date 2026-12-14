# Run 2468: set G = 1 in the holon and see what comes out (cell: G x one holon)

Searched first: registry find "hbar action tick" (QUA-132, old map, Lean: hbar is the unit of turn, energy a turn a
tick), "G Planck" (CRY-582, old map: G = 24/(pi^2 (3 G0 - 1)) = 0.7648 axis-steps^2 under untested assumptions);
in the package G appears only as G = 1 in spacetime.gravity.clock (u = GM/2 rho). No measured G in the data (no
CODATA table; PDG's summaries have none).
Set c = hbar = G = 1 in the holon's counts: the link, the tick, a day's squared bits. A root's mass m^2 = 4 E_e E_o
(the seesaw), its horizon r_s = 2 G m, its pull on another G m^2 against the charge's alpha = 1/128.
Predictions: every root has mass (no side is 0); the proton m = 6 sqrt 6 = 14.7, r_s = 29.4 links; gravity between
two protons beats their charge by G m^2/alpha = 216 x 128 = 27648. Measured, gravity is about 1e-36 of the charge:
G = 1 in these units is wrong by about 1e40, and the code will say so once a measured G is in the data.
Read per tick (a day's count over 30) the proton is sqrt6/5 = 0.49 and its horizon 0.98 of a link.

Results (test_owed_G_equal_one_in_the_holons_counts; passes, owed): as predicted. Masses squared over the 240:
36, 144, 196, 200, 216, 360, 400, 900 (sides (3,3) .. (15,15)); the proton 216, r_s = 29.39 links (0.98 per tick);
G m^2/alpha = 27648. No new code was needed, so the test never ran red. Owed: a measured G (CODATA) in the data.

Part 2, with CODATA 2022 in the data (registry/data/fetch_codata.py, codata_constants.csv: 355 constants; reader
physics.codata; tests/test_codata.py: exact ones exact, G to 22 ppm, the proton's mass agrees with PDG's).
Predicted before running: alpha_G = G m_p^2/(hbar c) = 5.906e-39, 8.09e-37 of alpha; G = 1 too strong by about 1e40.
Results: as predicted. alpha_G = 5.9062e-39; G = 1 in the counts is 10^40.53 too strong. Lead (no mechanism, a
count match): 1/alpha_G = 2^126.993, 0.5 per cent from 2^127.
