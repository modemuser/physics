# Run 2534: area and information inside the modem's layers (big sheet cells)

Cells: area at the holon, waves, screen, lens; information at the waves, projection, lens and holons.
Package: `physics/thermo/modem_information.py`; tests: `physics/tests/thermo/test_modem_information.py`.

## Searched first

- `scripts/registry.py find area information bits`: 54 old-map records (CRY-646 and kin on gravity under the two
  working rules); none on the information of the carriers, the Fisher information of the depth, the shell of the
  four-link net or the carrier lattices' index.
- `scripts/registry.py find carrier lattice determinant`: MAT-131 (storeys' determinants, counted), CRY-1025 (glue
  between E8 and the links); the carrier parts A1, A2, A4 with determinants 2, 3, 5 are CRY-1893 (quoted in
  `physics/modem/modulation.py`). New here: the steady part's 30, the product 900 and the index 30 of the four parts.
- `scripts/seen.py`: "fisher information", "index 30 carriers", "shell 6r^2+2", "information carriers bits",
  "areal radius 1-N^2": nothing on these.
- Package: `thermo/information.py` (Shannon, phase bits), `thermo/entropy.py` (wave and lens entropy, CRY-NEW-262),
  `spacetime/gravity.py` (areal radius, net Green function, horizon S = A/4), `modem/lens.py` (`ruler_at_depth`:
  psi^2 = e^{2y} sech^2 y already there), `modem/modulation.py` (projectors P_d, pieces, brightness).

## Probe before the predictions (one round, scratch, not a result)

Before writing predictions I counted (scratch script) the distinct pieces P_d a over the 240 roots: 13, 5, 13, 51 for
d = 1, 2, 3, 5; joint (2, 3, 5): 240; pairs of clocks: (2,3) 29, (2,5) 115, (3,5) 183. Sides (E_e, E_o): 11 classes,
u: 7 values; H(u) = 2.097 bits, H(sides) = 2.967 bits of log2 240 = 7.907. The Gram determinants of the rational
kernel bases of 30(1 - P_d): 30, 2, 3, 5. These numbers were seen before the tests were written; the tests fix them.

## Tested and why; predictions (written before the tests ran)

1. Area of one holon: the ruler squared psi^2 = (2 omega)^2 = (2 E_e/B)^2 on the 240 roots. Predict: the seven values
   (1+u)^2 for u in {0, +-1/19, +-1/5, +-1/3}, 1 on the 128 at rest, N psi^2 = m^2/B^2 = 4 E_e E_o/B^2 exactly, and
   psi^2 >= 4/9 > 0, N >= 1/2: no horizon (N = 0) inside one holon.
2. Area in the waves: the lattices L_d = E8 cap image(P_d) have Gram determinants 30, 2, 3, 5 (squarefree, so the
   bases are saturated); product 900 = DALETH^2, so the four carrier lattices fill E8 to index DALETH. Pure roots of
   each part: 0, 2, 6, 20 (A1, A2, A4).
3. Area on the screen: the places at r steps from a place of the four-link net are those with max|x_i| = r: 6r^2 + 2
   (BFS on net.box(32) for r < 8). Gauss: the outflux of the box Green function through the ball of r steps is
   (pi/2)(1 - V_r/n) with V_r = (r+1)^3 + r^3, to 1e-12; on the infinite net pi/2 at every r, with G -> 1/r.
4. Area at the lens: R = rho psi^2 at u = tanh y equals 2M/(1 - N^2), N = e^{-2y}: A = 16 pi M^2/(1 - e^{-4y})^2,
   exact in Fractions for rational u; A -> 16 pi M^2 as y -> infinity; A e^{-2y} is not constant (the sphere's area does
   not scale as e^{2y}; the ruler psi^2 = e^{2y} sech^2 y does carry the e^{2y}).
5. Information in the waves: sum_d P_d = 1 (no bit lost); the three clocks together tell all 240 roots apart, no two do.
6. Information through the projection: (alpha, omega) -> u, N, psi, theta, phi are bijective (omega_from_N(N) = omega
   exactly); the clock and ruler see only u: 7 classes, 2.10 bits; with B the sides, 11 classes, 2.97 bits; 4.94 bits
   of a root (which root within its class) do not cross.
7. Information at the lens: Fisher information of one tick's bit (Bernoulli omega(y), omega = 1/(1 + e^{-2y})) about the
   depth y: I(y) = (d omega/dy)^2/(alpha omega) = 4 alpha omega = sech^2 y = 1 - u^2 = focus_weight(2, y); and the
   lens entropy's slope dh/dy = -y I(y).
8. Information of holons: ways multiply, 240^N states, N log2 240 bits; a hole of N protons holds 4 pi N^2 alpha_G nats
   (alpha_G = 2^-127, put in); the hole holds more than its holons past N* = ln 240/(4 pi alpha_G) = 2^127 ln 240/(4 pi).

## Results

(below, after the tests ran)
Module `physics.tests.thermo.test_modem_information`: 8 tests, all pass (the first run was red on the missing module).

1. Holon: as predicted. The seven values (1+u)^2; 1 on 128; N psi^2 = 4 E_e E_o/B^2 on all 240; psi^2 in [4/9, 16/9],
   N in [1/2, 2]: no horizon inside one holon.
2. Waves (area): as predicted. det L_d = 30, 2, 3, 5, each squarefree (so the cleared rational bases are the whole
   lattices); product 900 = DALETH^2, index DALETH; pure roots 0, 2, 6, 20.
3. Screen: shell 6 r^2 + 2 for 1 <= r < 8 by breadth-first walking of net.box(32); ball (r+1)^3 + r^3; outflux of the box
   Green function (pi/2)(1 - V_r/n) to 1e-12 for r < 8.
4. Lens (area): R = 2M/(1 - N^2) exactly (Fractions) and A = 16 pi M^2/(1 - e^{-4y})^2 to 1e-12; horizon limit and the
   small-y limit pi M^2/y^2 hold; A e^{-2y} varies by more than a factor 2 over y = 0.5..2: not e^{2y}.
5. Waves (information): one carrier 13, 5, 13, 51 states (H = 3.46, 1.53, 2.85, 5.20 bits); two clocks 29, 115, 183;
   the three clocks 240, log2 240 bits.
6. Projection: bijective (omega_from_N(N) = omega exactly); u: 7 classes, 2.10 bits; sides: 11 classes, 2.97 bits;
   4.94 bits of a root stay behind.
7. Lens (information): Fisher I(y) = 4 alpha omega = sech^2 y (sympy, exact), equal to focus_weight(2, y) and with
   dh/dy = -y I(y); Cramer-Rao width cosh y/sqrt n.
8. Holons: eight bits tell all 240 roots, and so all ordered pairs, apart; N* = 2^127 ln 240/(4 pi) (about 7.4e37), where
   4 pi N^2 2^-127 = N ln 240; below it the hole of their mass holds less than the holons, above it more.

## Failed predictions and slips

- Shell count: predicted 6 r^2 + 2 "for r < 8" including r = 0; at r = 0 the shell is the one place (1, not 2). The
  formula holds for r >= 1; the test says so.
- The probe numbers of section "Probe" were seen before the predictions; they are not independent predictions.

## Limits

- The holon's area is read as the ruler squared (places a link, the working rule (2 omega)^2); the mass relation and
  the bounds are exact, but nothing here ties psi^2 to a horizon area of one holon: one holon has none (N >= 1/2).
- The carrier lattices' index DALETH is exact; that the carriers' cells are the waves' "area" is the row's choice of
  word (squared covolumes; the three-clock plane's cell area sqrt 3 is a true area).
- Screen: the shell is a cube's surface (Chebyshev), area 24 r^2 at 4 per place; the 1/r of G is from CRY-NEW-263.
- The holons' crossing uses alpha_G = 2^-127 (a put-in, config "gravity_halvings", run 2530).
- Fisher information is per tick for independent draws of omega(y); a root's day is not independent draws.
