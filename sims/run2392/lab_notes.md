# run2392: the strong coupling run from the hinge to where it is strong

## Searched first
CRY-NEW-178 (proton and electron mirror roots, machine ratio 1; the 1836 is binding), CRY-NEW-162 (quark screening from
one place, m_N/3 = 313 MeV: a reading of the confinement scale), CRY-NEW-163 (the hinge E_h = 197 m_N = 185 GeV, put in;
m_p/m_e needs its own route), CRY-NEW-158 (alpha_W = 1/ℸ at the hinge), CRY-345 (alpha_s as a target, open), MAT-111.
New in the package: modem.screening.strong_inverse_coupling (one loop, b0 = 11 - 2 n_f/3, thresholds as arguments).
## What is tested
1/alpha_s is a straight line on the modem's Mercator (ln mu), bent at each quark. From the hinge down, where does it
become strong? Two definitions fixed now: the one-loop pole Lambda_3 (1/alpha_s = 0, three light quarks) and the place
where alpha_s = 1. Inputs, measured, as guides in this folder only: alpha_s(M_Z) = 0.1180, M_Z = 91.1876, m_c 1.27,
m_b 4.18, m_t 172.7 GeV, m_N = 0.93892 GeV.
(A) the measured alpha_s(M_Z): does alpha_s = 1 fall at m_N/3? (B) the machine's own 1/ℸ at the hinge (strong = weak).
(C) the value at the hinge that puts alpha_s = 1 at m_N/3: is it a machine number?
## Predictions
P1. (A) alpha_s = 1 at about 0.29 GeV, 9 per cent below m_N/3; Lambda_3 about 0.14 GeV.
P2. (B) fails by many orders: alpha_s stays weak down to about 1e-9 GeV.
P3. (C) 1/alpha_s(E_h) about 9.4; not a fraction with small numbers within 0.5 per cent (guide only either way).
P4. Even a clean (C) gives m_p/E_h, not m_p/m_e: the electron's mass against the hinge is a second step.

## Slip
First run (out_slip.txt): strong_inverse_coupling counted only the quarks in thresholds (c, b, t), so u, d, s never
screened (b0 = 11 below the charm, not 9). Fixed: light = 3 flavours always on (argument), test extended. Rerun below.
## Results (out.txt)
A. Measured alpha_s(M_Z) = 0.1180: 1/alpha_s(E_h) = 9.3303; alpha_s = 1 at 0.2864 GeV (m_N/3 = 0.3130, 8.5 per cent
   below); Lambda_3 = 0.1425 GeV. P1 HELD.
B. Machine 1/ℸ at the hinge (strong = weak): alpha_s = 1 only at 1.5e-7 GeV; alpha_s(M_Z) = 0.034. P2 HELD (many
   orders; the place is 1.5e-7, not 1e-9 as guessed).
C. alpha_s = 1 at m_N/3 needs 1/alpha_s(E_h) = 9.2034 (alpha_s(M_Z) = 0.1198, 1.5 per cent above the measured 0.1180,
   2 sigma). Nearest: 28/3 +1.4%, 9 -2.2%, 3 pi +2.4%. P3 HELD (no clean value within 0.5 per cent).
   Guide, formed after the number: in A, 1/alpha_s(E_h) = 9.3303 is 0.03 per cent from 28/3. Two loops move this value
   by about 0.04 (0.4 per cent), and E_h is itself put in, so a 0.03 per cent match is below the method's accuracy
   and cannot be read. Not a result.
P4 HELD as a limit: E_h = 197 m_N is put in in nucleon units, so this run tests consistency (a strong coupling of about
1/9.2 at the hinge, run on the modem, reaches strong at a third of the nucleon), not a derivation of m_p or of m_p/m_e.
## What it says
The proton's scale is reached by the running from a coupling of about 1/9.2 to 1/9.3 at the hinge; the weak's 1/ℸ is
not it (three to four times too weak). The strong coupling needs its own machine number; none found.
