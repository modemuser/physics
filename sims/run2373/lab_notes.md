# run2373: the fine-structure constant through the modem

## Searched first
CRY-NEW-157 (alpha_em(M_Z) = alpha omega / 30 = 1/128 at the hinge (5/8, 3/8)), CRY-1554 (the hinge, alpha omega =
15/64), CRY-010 (sin^2 theta_W = 3/8 at full symmetry: here omega), CRY-152 (open), CRY-1508 (the hinge identities,
modem.projection). machine.tick.DAY = 30.

## What is put into the package (modem/projection.py: readings as names)
    weak_mixing(u)   = alpha omega            = (1 - u^2)/4    sin^2 theta_W
    weak_coupling()  = 1/DAY                                   alpha_W = g^2/(4 pi): one per tick of a day (a count match)
    FRAME            = 4 DAY = 120                             four chronons a frame
    fine_structure(u) = weak_coupling() weak_mixing(u) = (1 - u^2)/FRAME = cos^2 theta / 120 = 1 / (120 cosh^2 phi)
    hinge_of_fine_structure(alpha_em): back through the modem, |u| = sqrt(1 - 120 alpha_em), theta, phi, shares.
So the modem reads 1/alpha_em = 120 cosh^2 phi: the frame times the projection's stretch.

## What is tested
Read the measured alpha_em (from memory, not fetched: 1/127.951 at M_Z, MS-bar; 1/137.035999 at zero energy) back
through the modem: which u, theta, phi, shares.
## Predictions (u^2 at the measured values worked out by hand before the run; the shapes are the test)
M1. At M_Z: u^2 = 1/16 within 0.1 per cent (the hinge, u = -1/4).
M2. At zero energy: u^2 = 1/8 within 0.1 per cent (by hand 0.124318): 1/alpha_em = 120/(7/8) = 960/7 = 137.14.
M3. The thirds (u = -1/3, alpha omega = 2/9) give 1/135, between the two: the running passes the observer's angle.

## Results (out.txt; modem.projection; test test_modem.test_the_fine_structure_constant_through_the_modem)
                          u         u^2      theta     phi      alpha   omega   1/alpha_em
    hinge u = -1/4       -0.25000  0.062500  -14.48   -0.2554  0.6250  0.3750  128
    measured at M_Z      -0.24928  0.062141  -14.44   -0.2546  0.6246  0.3754  127.951
    thirds u = -1/3      -0.33333  0.111111  -19.47   -0.3466  0.6667  0.3333  135
    measured at zero     -0.35259  0.124318  -20.65   -0.3684  0.6763  0.3237  137.036
    u^2 = 1/8            -0.35355  0.125000  -20.71   -0.3695  0.6768  0.3232  960/7 = 137.14
M1 FAILED as written, M2 FAILED as written: u^2 = 1 - 120 alpha_em magnifies the miss; at M_Z u^2 is 0.6 per cent
from 1/16, at zero 0.55 per cent from 1/8 (in 1/alpha_em: 0.04 and 0.08 per cent). M3 HELD: the thirds (1/135) lie
between the two measured values.
Reading: the running from the Z to zero energy is, through the modem, a slide of the shares from the hinge (5/8, 3/8)
past the thirds (2/3, 1/3) to (0.676, 0.324); theta from -14.4 to -20.6 degrees, phi from -0.255 to -0.368.
The test checks the exact readings (128, 135, 120, 15/64, 1/30) and the measured u^2 as numbers, not as 1/16 and 1/8.

## Caveat found after the run (13 Dec, from memory, not fetched)
Away from zero energy alpha_em is scheme-dependent: 1/127.951 at M_Z is the MS-bar value; the on-shell value is
alpha/(1 - Delta alpha) = 1/128.95 (Delta alpha = 0.059: leptons 0.0315, hadrons 0.0276). sin^2 theta_W = 0.23122 is
MS-bar too (on-shell 1 - M_W^2/M_Z^2 = 0.223). The 0.04 per cent of 128 holds in MS-bar only; on-shell 128 is 0.7 per
cent off. Only the zero-energy value (0.1 ppb) is scheme-free. Directly measured running (Bhabha scattering at LEP,
TRISTAN) is good to about a per cent.
