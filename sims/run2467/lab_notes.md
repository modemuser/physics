# Run 2467: the lens's missing piece, hydrogen's 1s Lamb shift (cell: atom x lens)

Searched first: registry find "lamb shift self energy", seen.py "lamb bethe", grep bethe/lamb/uehling/self-energy
in src: nothing but run 2458's residual (CRY-NEW-258/259: NIST's 1s lies 3.37e-5 eV = 8.15 GHz above the lens).
What is new: the residual as the electron's two meetings the lens leaves out.

The lens (Dirac's levels, mu sech y) is whole for one electron and a point charge: a series in alpha^2. The Lamb
shift has ln alpha, so it is no term of that series. Leading order (Bethe; Kroll and Lamb; Uehling), s states:
  dE = 4 alpha (Z alpha)^4 mu^3 / (3 pi n^3 m^2) [ ln (Z alpha)^-2 - ln k0(n,s) + 5/6 - 1/5 ]
- self-energy: ln k0, Bethe's logarithm, a sum over hydrogen's own levels, computed here (Dalgarno-Lewis: one
  radial equation per photon energy k), not typed in; 5/6 = 11/24 + 3/8 (the 3/8 the anomalous moment): put in.
- vacuum polarization: -1/5 from the slope at zero of modem.screening.pair_screening (Delta alpha = alpha s/(15 pi m^2)),
  the same screening that runs 1/128 to 1/137 (run 2459).
Predictions: ln k0(1s) = 2.984 (Bethe's own 2.98 is the target to reach); the slope gives exactly 1/15; the leading
Lamb shift of 1s is about 8.14 GHz, within 1 per cent of run 2458's residual (the next orders, alpha (Z alpha)^5,
are about 2 per cent and partly cancel).

Results (test_the_lens_misses_the_electrons_two_meetings_the_lamb_shift; atoms/lamb.py new):
- Bethe's logarithm from hydrogen's own levels: ln k0(1s) = 2.98387 (Bethe's 2.98413; 1e-4 from the grid and the
  K^-1/2 extrapolation). Check on the way: J(0) = sum |p_0n|^2/dE_n = 3/2 (Thomas-Reiche-Kuhn) to 3e-8.
- The screening's slope at zero is 1/15 to 3e-9 (space-like sign; time-like the package gives -1/15). Slip: at
  s = 1e-6 the one-loop formula cancels terms of size 1e6; a Richardson step at s = 1e-3 fixes it.
- 1s Lamb shift at leading order 3.3559e-5 eV against the residual 3.3720e-5 eV: 0.48 per cent short. Prediction
  (within 1 per cent) right. Left out: alpha (Z alpha)^5 and higher, recoil, the proton's size.
Part 2, the holon's distance (a time and a velocity but no distance). test_seesaw.py::
test_a_holons_distance_is_its_velocity_over_the_ticks: u a tick, -u the next, back over a year. Swings 0 (128
roots), 1/19 (60; sides 9, 10), 1/5 (40; 6, 9 the proton and electron), 1/3 (12; 5, 10). None goes 1 a tick.
The old cell ("none: the machine keeps no places", pointing at a bus test) was wrong.
