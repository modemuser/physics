# Run 2538: the holon's 1/128 read the modem's way: at the Z, the W counted, alpha(0) without the 185 GeV

## Searched first
- `registry.py find`: "alpha 128 Z mass", "MSbar scheme", "running alpha screening", "1/128 hinge", "W boson antiscreen",
  "Mercator distance screening", "alpha hat Z": no record. `seen.py` "MS-bar", "127.9": only the hinge's sin^2 (CRY-1554).
- The chain so far (modem.screening, runs 2374 to 2377, 2459; CRY-NEW-159..163, CRY-NEW-340): the holon gives
  1/alpha = 128 exactly at the hinge (modem.projection.fine_structure(-1/4)). Screened down to zero energy by the charged
  pairs (e, mu, tau; the quarks at one place m_N/3 with weight 11/3; the top), each pair taken with the on-shell
  one-loop form (ln(s/m^2) - 5/3 for light pairs), 128 read at M_Z gives 1/alpha(0) = 136.064; 137.036 needs the read
  at E_m = 185 GeV, which nothing in the holon sets (tests/atoms/test_binding.py, the owed test).
- New here: which coupling the hinge's 128 is. Not the coupling of a scattering at energy sqrt(s) (the on-shell
  form with its -5/3), but the modem's own: each pair screens by charge squared times its Mercator distance,
  ln(mu^2/m^2) = 2 (phi_mu - phi_m), nothing else; that is the MS-bar coupling. And above M_W the W pair antiscreens.

## The formula
    1/alpha(0) = 1/alpha_hinge + sum_f (w_f / 3 pi) ln(mu^2 / m_f^2) - (1 / 6 pi)   (mu >= M_W; pairs with m_f < mu)
with w = N_c Q^2 for a Dirac pair (e, mu, tau 1; the quarks 11/3 at m_N/3; the top 4/3 above m_t) and w_W = -21/4
(a charged gauge vector: -22/3 for its loop, +1/3 for its Goldstone, in units of the Dirac pair's 4/3); -1/(6 pi) is
the W's matching constant at one loop. The W's -21/4 and 1/6 are borrowed (gauge theory at one loop), to be found.
The -5/3 of the old chain is the process constant: 1/alpha_MSbar(M_Z) - 1/alpha_on-shell(M_Z) = -(1/pi)(100/27 - 1/6 -
(7/4) ln(M_Z^2/M_W^2)), the standard conversion, which this formula reproduces (100/27 = (5/9)(20/3)).

## Predictions (before the run)
1. Read at mu = M_Z: 1/alpha(0) = 137.06 +- 0.03 (one-loop budget of CRY-NEW-163), against 137.036.
2. The slope with the scale: d(1/alpha(0))/d ln mu = (2/3 pi)(20/3 - 21/4) = 17/(18 pi) = 0.30 between M_W and m_t,
   against 40/(9 pi) = 1.41 for the on-shell chain without the W: a factor 2 in the scale moves the result by 0.2,
   not by 1.
3. The scale that gives 137.036 exactly lies between M_W and M_Z.

## Results
1/alpha(0) from the hinge's 128 read the modem's way (modem.screening.inverse_alpha_at_zero_read_by_the_modem):

| scale | 1/alpha(0) |
|---|---|
| M_W = 80.36 GeV | 137.020 |
| M_Z = 91.19 GeV | 137.058 |
| m_t = 172.6 GeV | 137.250 |
| 2 M_Z | 137.282 |
| on-shell chain at M_Z (before) | 136.064 |

CODATA: 137.036.
- Prediction 1 HELD: 137.058 at M_Z, 0.016 per cent above, inside the one-loop budget (+-0.03).
- Prediction 2 HELD: the slope between M_W and m_t is 17/(18 pi) = 0.3006 to 1e-12.
- Prediction 3 HELD: 137.036 comes out at mu = 84.8 GeV, between M_W and M_Z.
- The modem's reading minus the on-shell chain at M_Z is the textbook conversion
  (1/pi)(100/27 - 1/6 - (7/4) ln(M_Z^2/M_W^2)) to 0.01 (the top's below-threshold on-shell term is the rest).

What changed: the 185 GeV that nothing set is gone. It was the price of reading the hinge as a scattering
coupling (with the process constant -5/3) and leaving the W out. Read as a distance on the Mercator, with the W, the
hinge sits at the Z and the scale barely matters: a factor 2 moves 1/alpha(0) by 0.2, not 1.

## Put in, borrowed, measured
- Interpretation (config "alpha_reading"): the hinge's 1/128 is the modem's coupling at M_Z.
- Borrowed (config "w_screening"): the W's weight -21/4 and matching 1/6, gauge theory at one loop; to find from the
  holon's gauge roots.
- Measured: the masses (e, mu, tau, nucleon, top, W, Z), from particles.measured. The holon does not yet set M_Z.

## Limits
- One loop throughout: the leptons' higher loops (about 0.011), the hadrons at one place m_N/3 (about 0.015), the QCD
  correction to the quarks' conversion (about 0.02) are each of the size of the 0.022 left.
- The quark place m_N/3 was set by the hadrons' on-shell screening (CRY-NEW-162).

## Slips
- A stray `cat >>` with no input hung one shell command; stopped, no file changed.
