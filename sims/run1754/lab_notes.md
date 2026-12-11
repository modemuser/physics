# Run 1754: a matter wave in gravity (COW phase, H-093)

Searched first: `registry.py find interferometer` (QUA-094, a Bell-type net, not gravity), `find neutron`
(unrelated records), `find matter wave` (none). H-093 listed hollow. Name checked free.

Predicted (coordinator): all four items land. Tested: `check.py` (two arms, n = 1000, m = 0.37,
g = 1e-4, h = 1, 5, 20): Delta = n m (N1 - N2) agrees with m g h n up to the second-order
remainder (3.7e-4, 1.9e-3, 8.1e-3, equal to the exact remainder m n (r1 - r2) with r = U^2/(2+U));
fringe |R(a)v + R(b)v|^2 = 2|v|^2(1 + cos(a - b)) to 1e-15. Sign: Phi2 - Phi1 = g h, N = 1 - Phi
+ Phi^2/(2+Phi); the lower arm (larger N) turns more by + m g h n.

Results: `Physics/Gravity/MatterWaveInGravity.lean`, builds, no sorry/axiom/native_decide: rot_split,
two_path_turn, fringe, interference_output, N_first_order, clock_difference_bound, cow_phase,
phase_ratio_families, matter_wave_in_gravity. All four items landed.

Slips: a rewrite with `<- mul_assoc` hit real multiplication (fixed by naming the pattern); an unused
helper `hc` removed. Prediction failures: none.

Limits: bodies at rest on each arm; no horizontal motion, wavelength, loop area (T = L/v is
kinematics, not proven); the three premises of ThreeFamiliesOneClock are hypotheses; potentials
taken 0 <= Phi (first-order bound uses nonnegative Phi); not added to Physics.lean; no registry change.
