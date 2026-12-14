# Run 2459: what sets u = alpha for hydrogen's electron; asking the code (cells: atom x lens, charge x lens)

Searched first: CRY-NEW-158 (alpha = (1 - u^2)/120, the hinge u = -1/4 gives 1/128), CRY-NEW-159 (open: the modem must
carry 1/128 to the observed 1/137.036, a shift of 9.036), CRY-NEW-160 (one-loop screening: the observed coupling is
1/128 at 179 +- 2 GeV on-shell with the measured hadrons), CRY-NEW-161/162 (leptons placed by Koide 2/9; the quarks'
weight 11/3 screens from one place, m_N/3), CRY-NEW-258/259 (hydrogen at the lens, u = alpha).
The chain: holon 1/128 at an energy E_m -> screened by charged pairs down to zero energy -> alpha(0) -> the lens
reads the electron at u = alpha(0) -> B_1s. The one link the holon does not set: E_m.
Asked as a test (tests/atoms/test_binding.py, modem.screening.alpha_at_zero new): the E_m at which the lens's 1s
binding equals NIST's plus the 1s Lamb shift found in run 2458, with pairs: e, mu, tau, top (PDG masses), the five
light quarks from one place m_N/3 (weight 11/3), nucleon mass PDG.
Prediction: E_m between 150 and 250 GeV (CRY-NEW-160's 179 used the measured hadron data; the m_N/3 place screens
0.02749 against 0.0276, so E_m shifts a little).

Slip: the first draft typed M_Z and v/sqrt2 into the test; both replaced (M_Z, m_t from the PDG table).
Results (test_owed_the_holon_sets_the_energy_at_which_hydrogens_alpha_is_read; screening.alpha_at_zero and
energy_for_alpha_at_zero new; passes, owed):
- The code's answer: the holon's 1/128 must be read at E_m = 184.99 GeV = 1.0717 m_t = 2.0286 M_Z = 104 m_tau for
  the lens to give NIST's hydrogen (plus the Lamb shift). Prediction (150 to 250 GeV) right.
- Read at M_Z: 1/alpha(0) = 136.064; at m_t: 136.943, hydrogen 0.14 per cent too deep.
- Owed: nothing in the holon sets E_m. Near m_t and near 2 M_Z: leads, not results (the quarks' single place screens
  0.4 per cent short of the hadron data, which alone moves E_m).
Noted: tests/modem/test_modem.py's screening tests type lepton and top masses in; move them to particles.measured.
