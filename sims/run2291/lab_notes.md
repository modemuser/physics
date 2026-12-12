# Run 2291: the lens's own waves set the mass per Mercator row
Searched: runs 2288-2290 (fish-eye = Mercator through the exponential; Higgs links on rows 0, ln phi, 2 ln phi, pole);
the book's Fock symmetry of hydrogen (the fish-eye's waves are spherical harmonics).
Question: the rate (mass per Mercator row) without a fit.
By hand: on the sphere in Mercator's rows, ds^2 = sech^2 y (dy^2 + dpsi^2), so the Laplacian is cosh^2 y (d_y^2 + d_psi^2)
and Y = f(y) e^(i m psi) with eigenvalue -l(l+1) obeys
   -f'' - l(l+1) sech^2(y) f = -m^2 f            (Poeschl-Teller),
bound states exactly at m = 1 .. l, tails f ~ e^(-|m| |y|). So the rate per row is the azimuthal number |m|: one golden
row (ln phi) weighs phi^-|m|. The rate is set by which m the window lets through.
Tested: (1) Poeschl-Teller numerically (bound energies -m^2); (2) the hidden-plane azimuths of all 240 roots and of the
12 neutral Higgs roots: which rotation the window keeps, hence which |m| survive; (3) the copies' mass matrix with each
link weighed by the surviving harmonic at its Higgs root's place on the sphere.
Predictions: the window is a decagon, so the surviving m are multiples of 5 (or 10); rate per golden row phi^5 = 11.09.
The leptons' gaps (guide only) are 5.9 and 11.1 rows at m = 1, i.e. about 1.2 and 2.2 rows at m = 5: I expect no
exact match, but the 1 : 2 shape of rows 1 and 2.

## Results (`out.txt`, ~3 min)
- Poeschl-Teller checked: bound energies -m^2, m = 1 .. l (to 1e-3 on the grid).
- The hidden plane: the 240 roots sit at radii 0 (20), R phi^-2 (50), R phi^-1 (100), 0.7435 (10), R (50), 1.203 (10),
  every ring at azimuths 18 + 36k deg or 36k deg. Sum of e^(i m psi) over the 240 vanishes except m = 10, 20, ...:
  the window keeps a ten-fold turn, so the lens's surviving waves have m = 10 (prediction "5 or 10": 10).
- The obvious wave: l = m = 10, Y ~ sin^10 theta e^(10 i psi) = sech^10(y) e^(10 i psi): peaked on the equator (the
  window's edge, the focal circle), zero at the pole. Exact weights at the Higgs links' rows k ln phi:
  sin theta = sech(k ln phi) = 2/(phi^k + phi^-k): row 0: 1; row 1: (2/sqrt5)^10 = (4/5)^5 = 0.32768; row 2:
  (2/3)^10 = 0.01734; pole: 0. (Lucas numbers for even k: 2/L_k.) Asymptotically phi^-10 a row: the rate is forced.
  cos(10 psi) = -1 on every Higgs link off the pole: one sign, no interference between links.
- Masses (heaviest / each), l = 10: marked over levels 1 : 1.10 : 9.4 : 64.9; summed 1 : 1.01 : 32.8 : 51.0.
  The heavy pair is now copies 1 and 3 (their link sits on the focal circle); copies 2 and 4 lose their link (pole).
  Higher l (a dial, not used): l = 12: 1 : 1.6 : 2.3 : 18; l = 14: 1 : 1.0 : 4.5e3 : 1.8e4; l = 20: 1 : 1.2 : 6 : 1.3e3.
## Verdict
HELD: the lens forces the rate: m = 10 from the window's ten-fold turn, weights (2/L_k)^10, asymptotically phi^-10 =
1/123 a golden row; an exponential hierarchy with nothing chosen (given the fish-eye and the obvious l = m).
FAILED: the leptons' pattern (1 : 16.8 : 3477). Again two near-degenerate heavy states: the four copies' links come in
mirror pairs ((1,3) and (3,1) on the equator), so the lens cannot split them. The remaining gap is in the copies (four
copies in the old labels, three families observed), not in the lens. The 1 : 2 shape of rows 1 and 2 does not survive:
the log weights are 1.12 and 4.06.

## SLIP (found in run 2294, 12 Dec)
The old-label links were keyed by the pair of copies, so where several Higgs roots join the same pair only the last was
kept: 12 terms instead of 26 (links 1-4, 2-3, 3-2, 3-4, 4-1, 4-3 have three roots each, 2-4 and 4-2 two, all at one
depth). Corrected numbers in sims/run2294/out_slip_check.txt and run 2294's notes. The tick-frame runs (2292, 2293) are
not affected.
