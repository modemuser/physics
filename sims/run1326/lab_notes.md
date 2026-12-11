# Run 1326: weight against inertia, the walk's fall at first order in the field at every wavelength (D14, QUA-080)

## Searched first
`registry.py find equal fall`, `find weight inertia`, `seen.py weight inertia`, `seen.py falls alike mass`.
Found: QUA-080 (the clash, open), MassAngleKnot (law sin^2 E = S^2 cos^2 k + c^2 sin^2 k, slope of
(N/L)^2 is -4), BOD-053 / QUA-014 (the paper's reading, ratio 2 - m cot m), BOD-026 (inertia tan m),
STA-035 (rays with sqrt(m^2+p^2): equal fall at rest), BOD-049 (hand angle must follow the clock),
WAL-111, WAL-137. Nothing on the map treats the fall at every wavelength, or a general rule theta = f(m, N).

## Tested
The map's law in a weak field, theta = f(m, N) with slope a = df/dN at N = 1 (N = 1 - U), light's
speed squared c^2 = 1 - g U (the map: g = 4). Hamilton's rays (put in, the reading STA-035 uses):
dx/dt = dE/dk, dk/dt = -dE/dx. To first order in U the change of speed is dv/dt = U' F(m, k) with
F = -E0_kk dE/dU + E0_k d^2E/dkdU. Finite differences on the full implicit law against a closed form.

## Predicted before (by hand, written before the first real run)
F = (1 - v^2) (a cot m - (g/2) v^2 / (cos^2 m - v^2)), v = cos m sin k / sin E, at every k in (0, pi/2).
So: (1) with a = tan m and g = 0, F = 1 - v^2 for every m (equal fall at every speed);
(2) with a = tan m, g = 4, at the same v two masses differ by 2 v^2 (sin^2 m2/(cos^2 m2 - v^2) - sin^2 m1/(cos^2 m1 - v^2)), about 2 v^2 (m2^2 - m1^2);
(3) with a = m (rest phase m N) at v = 0, F = m cot m (below 1);
(4) agreement with finite differences to about 1e-6.

## Results
Computed, one round (results.json). Cases: m in {0.05, 0.2, 0.5, 0.8, 1.2}, k in {0.05, 0.3, 0.7, 1.1, 1.45},
(a, g) in {(tan m, 0), (tan m, 4), (m, 4), (0.3, 2)}: 100 cases.
- The closed form holds. 83 of 100 cases agree to better than 1e-4. The other 17 are at k = 1.45 (and m = 1.2, k = 1.1), where cos E = cos m cos k is small and F is large (about -137); there the gap falls a hundredfold when the difference step falls tenfold (h = 1e-4: -3.80, h = 1e-5: -0.035 at m = 1.2, k = 1.45): it is the finite difference's error, not the form's.
- (1) a = tan m, g = 0: F = 1 - v^2 for all four masses at v = 0.1, 0.3, 0.5 (0.99, 0.91, 0.75): equal fall at every speed.
- (2) a = tan m, g = 4: at v = 0.3 the four masses 0.05, 0.2, 0.5, 0.8 give F = 0.7295, 0.7218, 0.6692, 0.4957 (the m -> 0 value 1 - 3 v^2 = 0.73); at v = 0.1: 0.96995, 0.96917, 0.96395, 0.94835. Unequal fall at every speed above nothing, the miss about 2 v^2 m^2 for small m, large when v nears cos m (the walk's top speed for that mass).
- (3) a = m (rest phase m N), at k = 0.001: F = 0.99797, 0.98656, 0.91523, 0.77697, 0.46653 for m = 0.05 ... 1.2, which is m cot m (0.99917, 0.98652, 0.91524, 0.77695, 0.46654 to the step's accuracy).

## Slips
- Prediction (4) (agreement to about 1e-6) failed as worded near k = pi/2 with step h = 1e-4; the gap shrinks as h^2 (checked at three h for three cases), so it is the difference step. The first scratch try asked for v above cos m, which the walk cannot reach (v at most cos m at k = pi/2); restricted.

## Limits
- First order in the field. Hamilton's rays (a packet as a point moving at the group speed, its wave number pushed by -dE/dx) are put in, the reading STA-035 uses; no packet is stepped on the net here. The field enters only through the rest phase theta = f(m, N) and light's speed c^2 = (N/L)^2 in the map's law (MassAngleKnot): a rule whose field enters the step another way is outside.
- One line, one direction of motion along the slope of the field.

## What it is and is not
Computed numbers that check the by-hand closed form; the identity itself is proven in Lean (TopDown/Body/WeightInertiaUnique). It says nothing about which requirement the model keeps; that is D14.
