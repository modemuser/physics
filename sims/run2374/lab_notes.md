# run2374: the modem's screening: where the observed coupling equals the machine's 1/128

## Searched first
registry: "vacuum polarization", "running coupling", "screening of charge": nothing. CRY-NEW-157/158/159 (the machine
holds 1/128; the modem must carry it to 1/137.036).

## What is built (modem/screening.py; standard QED at one loop, the names are the readings)
A charged pair of mass m screens the charge seen at energy sqrt(s) by
    Delta alpha_f(s) = (alpha/3 pi) N_c Q^2 [ -5/3 - 4 m^2/s + (1 + 2 m^2/s) beta ln((1 + beta)/(1 - beta)) ],
    beta = sqrt(1 - 4 m^2/s)   (above the pair's threshold; continued below it), -> (alpha/3pi) N_c Q^2 (ln(s/m^2) - 5/3).
On the modem ln(s/m^2) = 2 (phi_s - phi_m): the screening is charge^2 times the distance on the Mercator from the pair's
mass to the energy read at. The coupling seen: alpha(s) = alpha(0)/(1 - sum Delta alpha_f(s)).
Hadrons are not pairs of free quarks at low energy: their part is passed in from e+e- data at M_Z (0.0276, from memory)
and run above M_Z with the free quarks (u, d, s, c, b; times 1 + alpha_s/pi).
Measured masses, alpha(0), Delta alpha_had are passed in by the run (from memory, not fetched).

## Question
At which sqrt(s) does 1/alpha(s) = 128?
## Predictions (by hand before the run)
S1. On-shell (this scheme): near 175 GeV, the electroweak scale v/sqrt2 = 174.1 GeV or the top's mass 172.6.
S2. MS-bar (by hand from 127.951 at M_Z, slope b/2pi = 80/(18 pi)): 88 GeV. The two differ: the scale is scheme-bound.

## Results (out.txt; modem.screening; test test_modem.test_the_screening_of_the_charge_by_pairs)
Check: at M_Z the leptons screen 0.03142 at one loop (0.03150 quoted with higher loops), the top -0.00006; with the
hadrons' 0.0276 the coupling seen is 1/128.956 (on-shell, quoted 128.95).
    on-shell: 1/alpha = 128 at sqrt(s) = 180.2 GeV (one-loop leptons); 178.7 GeV with the leptons' higher loops;
              hadrons 0.0275 / 0.0277: 182.0 / 178.4 GeV.          So 179 +- 2 GeV.
    MS-bar:   1/alpha = 128 at 88.1 GeV (W loops left out).
S1 FAILED at its precision: 179 +- 2 GeV is 2.8 per cent above v/sqrt2 = 174.1 and 3.6 above m_t = 172.6, outside
the hadrons' band. Near the electroweak scale, not at a named one. S2 HELD (by construction).
The scale at which the machine's 1/128 is seen depends on the scheme (88 or 179 GeV): an energy is not yet a good
handle; the scheme-free number stays 1/alpha(0) - 128 = 9.036.
Mercator distances from 179 GeV: electron 12.77, muon 7.44, tau 4.62, top 0.04 (ln of energy over mass).
Slip: the first version of the test had ln(s/m^2) as four Mercator distances; it is two (the module was right).
