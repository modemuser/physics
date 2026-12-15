# run2376: the hadrons' screening through the modem in reverse: where do the quarks screen from?

## Searched first
CRY-NEW-160/161 (screening in code; hadrons and top 4.30 of 9.036, data), particles/hadrons.py (hadrons as colourless
sums of quark roots, charges from the roots, no masses).

## What is tested (top down)
Take the data: Delta alpha_had(M_Z) = 0.0276 (five quarks; from memory). Read it backwards through the screening: the
quarks (u, d, s, c, b, weights N_c Q^2 counted on the roots: 4/3, 1/3, 1/3, 4/3, 1/3) screen as free pairs from which
Mercator place? V1: one common place for all five. V2: c and b at their masses (1.5, 4.8 GeV), u, d, s at one place.
V3: no colour (a colourless pair: the charged mesons, a scalar pair screening 1/4 of a fermion, charge 1): how many
charged meson kinds at which place.
## Predictions
Q1. V2: the light quarks screen from about m_pi/2 = 70 MeV: they are not free; they screen as the lightest bound pairs
    (two pions, threshold 2 m_pi). Between 50 and 150 MeV.
Q2. V1: the common place is a few hundred MeV (the confinement scale), between 150 and 500 MeV.

## Results (out.txt; modem.screening place_for_screening, scalar_pair_screening; test test_modem)
Weights from the roots: u, c 4/3; d, s, b 1/3; sum 11/3.
V1: one place for all five quarks: 307 MeV. Q2 HELD. A third of the nucleon, m_N/3 = 313 MeV, screens 0.02749
    (data 0.0276: -0.4 per cent; the data's error is about 0.4 per cent too).
V2: c, b at their masses, u, d, s at one place: 67 MeV (93 with the factor 1 + alpha_s/pi). Q1 HELD: m_pi/2 = 70 MeV.
V3: colourless charged pairs alone (scalars, charge 1): the data need 14 (at m_pi) to 21 (at m_rho) such pairs; the
    roots give two charged mesons from u, d. Colour has to count: the screening sees three colours of quark.
Reading (top down): the quarks screen as pairs of colour-counted charges, but from a bound place, not their bare
masses: all five from a third of a nucleon (a constituent quark), or the light three from half a pion. The binding we
miss is confinement, and its scale is the nucleon's third: m_N/3, a fraction of the unit we already have.
The scalar form is the far form only (valid for m^2 << s).

- Driver removed from the package on 15 Dec, last in commit 1facc051: modem.screening.scalar_pair_screening.
