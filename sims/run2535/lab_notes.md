# run 2535: the basics of the big sheet in the four standard views

Searched: registry.py find views textbook (576 hits, none a view cell of these rows); seen.py lapse (only the established-results list and
the old map). Free names checked (tests/laws/test_views_of_the_basics.py, sims/run2535).

Tested: 61 tests in tests/laws/test_views_of_the_basics.py, each the textbook form of a row in one view tied to the machine's form
(physics.alphabet shares, spacetime.gravity clock and ruler, modem.tick_laws). Measured values only from physics.codata, particles.measured,
spacetime.measured.

Predictions (before the run): the shares tests exact (Fractions) or to float rounding; the couplings tests within CODATA's uncertainty for
the textbook forms; the machine's 1/day within a few per cent of alpha/sin^2 theta_W; the machine's 2^-127 within 1 per cent of G m_p^2/(hbar c);
N alpha_G^2 from Newton-Friedmann and the measured H within 2 per cent of 16 year.

Results: all 61 pass (first run: 6 fails, all slips of the test, none of the machine: a window k = 30/0.123456789 landed on the whole number
243; h is hbar times 2 pi only to 1e-8 as CODATA rounds hbar; the tau and muon energy equivalents exist in J, not in MeV). Held:
alpha_W = alpha/sin^2 theta_W is within 3 per cent of 1/day; G_F from 1/day and the PDG W mass within 3 per cent; 2^-127 within 1 per cent;
N alpha_G^2 within 2 per cent of 1920; 15/64 within 6 per cent of the weak mixing angle.

Cannot-be (21 cells): the four alphabet rows in all four views, E_k in statistical and newton, kappa in einstein, statistical, newton. The test
for each view shows its law unchanged when time is rescaled by any real factor (Lorentz interval, Schroedinger phase, Markov stationary state,
free fall) while the letters are whole; for E_k and kappa that the view's energies run through every real value, so a whole window or divisor is
not picked out.

Left out (8 cells): chi newton (no textbook count pair to sum), N alpha_G^2 quantum and statistical (no textbook form), information newton,
sin^2 theta_W einstein and newton, alpha_s einstein and quantum (no measured alpha_s in the data modules to compare; no textbook form tied to
the machine without it).

Limits: the cannot-be tests show that the view's law is indifferent to the time unit, not that no other route to a tick exists. The alpha_W
and mass-ratio cells compare with measured values to stated tolerances; they are not exact.
