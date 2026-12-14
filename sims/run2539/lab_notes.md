# Run 2539: the W's -21/4 counted on E8's gauge roots; one spin law for the photon and the gluons

## Searched first
- `registry.py find`: "beta function gauge", "Nielsen Hughes", "11/3 gluon", "W boson charge root": none;
  "asymptotic freedom": CRY-155 (open; b0 = 11 - 2 n_f/3 = 7 on E8's colour generators, old crystal) and CRY-135.
- The package: modem.screening.strong_inverse_coupling types b0 = 11 N_c/3 - 2 n_f/3; run 2538 (CRY-NEW-358) borrowed
  the W's weight -21/4 and matching 1/6 as numbers (config "w_screening"). particles names the force roots: gluon, W, X.
- New here: both from one place: the sum over E8's roots of a generator squared, times one spin law per root kind.

## The law (the part still borrowed)
A field of spin s adds to the one-loop coefficient of a U(1) generator G (screening positive):
    c(s) = -(-1)^(2s) [ (2s)^2 - 1/3 ] Tr G^2,
per Weyl fermion (s = 1/2: 2/3), per complex scalar (s = 0: 1/3), per gauge root (s = 1: -11/3): the paramagnetic
(2s)^2 (spin) against the diamagnetic 1/3 (orbit). A heavy vector, decoupled, leaves the matching (1/12) Tr G^2.

## Predictions
1. Sum over the W roots of Q^2 = 2 (W+ and W-); over the gluon roots 0; over the X roots 34/3; all force roots
   40/3 = 10 x 4/3 (the adjoint of SU(5) against its 5).
2. The photon's coefficient from the W: 2 x (-11/3) + 1 Goldstone x 1/3 = -7; in units of a Dirac pair (4/3):
   -21/4; its matching 2/12 = 1/6. Run 2538's numbers, now counted.
3. The same law on the gluon roots with the colour generator T3c: sum T3c^2 = 3, b0 = 11 - (2/3) n_f.

## Results (tests/modem/test_spin_law_on_the_roots.py, 3 tests, seen red first)
- Prediction 1 HELD: Tr Q^2 over E8's roots: W 2, gluon 0, X 34/3; together 40/3 = 10 x 4/3.
- Prediction 2 HELD: w_weight() = (2 x (-11/3) + 1 x 1/3)/(4/3) = -21/4 exactly; w_matching() = 2/12 = 1/6.
  Run 2538's reading now takes them from the roots (config "w_screening" removed); 1/alpha(0) = 137.058 unchanged.
- Prediction 3 HELD: Tr T3c^2 over the gluon roots = 3; b0 = 11, 23/3, 7 for n_f = 0, 5, 6.

What moved: the W's two numbers were borrowed as numbers; now they are a count on E8 (two roots of charge one, one
Goldstone they eat) times one law, the same law that gives the gluons' 11. What stays borrowed: the law itself,
c(s) = -(-1)^(2s)((2s)^2 - 1/3) and the heavy vector's matching 1/12 (config "spin_screening_law"); to find from the
walk with two chiralities (the spin's 4 against the orbit's 1/3).

## Limits
- The Goldstone count (one complex scalar per pair of W roots) is the massive vector's third helicity, not counted on
  a root: the Higgs is open (CRY-156).
- The X roots (34/3) are taken as heavy and decoupled; their mass is not set.
- strong_inverse_coupling still types 11 N_c/3 - 2 n_f/3; the test shows it equals the roots' b0, the code is not
  yet switched over.
