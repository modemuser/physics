# Run 2555: the depth of the numbers: continued fractions of phi, sqrt2, e, ln 2, pi

## Searched first
`registry.py find` "continued fraction", "irrational": BOT-115 (open: where the reals enter), BOT-116 (Lean: a finite
box, or one fed with a repeating feed, has a fraction as its mean; every fraction in [0,1] is reached), BOT-117 (Lean:
an irrational mean needs infinitely many states; a whole-number rule reaches sqrt2 - 1). "Hurwitz golden", "Markov
Lagrange", "Brouncker pi": nothing. New here: the depth (Lagrange value) of the numbers the framework uses, and the
continued fraction in which each is regular.

## What is tested, and why
How well a number is approximated by fractions: Hurwitz's constant, the Lagrange value
L(x) = limsup over n of ([a_n; a_n+1, ...] + [0; a_n-1, ..., a_1]), with the Markov ladder sqrt5 (phi), sqrt8 (sqrt2),
sqrt221/5, ... below 3. A finite continued fraction is a fraction (BOT-116: the machine makes every one); a repeating
one is a square-root number (a fixed point of the modular group, the symmetry of the Stern-Brocot tree); the rest are
infinite and not repeating.

## Predictions (before the code)
1. phi = [1; 1, 1, ...] has L = sqrt5, sqrt2 = [1; 2, 2, ...] has L = sqrt8: the first two steps of the ladder.
2. e = [2; 1, 2, 1, 1, 4, 1, 1, 6, ...]: regular (1, 2k, 1), not repeating; its terms grow, so L(e) is infinite.
3. pi = [3; 7, 15, 1, 292, 1, 1, 1, 2, 1, 3, ...] and ln 2 = [0; 1, 2, 3, 1, 6, 3, 1, 1, 2, ...]: no pattern in the
   plain continued fraction.
4. In a continued fraction with whole-number squares as numerators both are regular:
   pi = 3 + 1^2/(6 + 3^2/(6 + 5^2/(6 + ...)))  (odd squares; Lange 1999)
   ln 2 = 1/(1 + 1^2/(1 + 2^2/(1 + 3^2/(1 + ...))))  (all squares; Euler's transform of 1 - 1/2 + 1/3 - ...)
   Both converge to the value (checked to 1e-9 with enough terms).

## Results (physics/depth.py; tests/test_depth.py, 3 tests, red first on the import)
1. HELD: phi = [1; 1, 1, ...] has L = sqrt5, sqrt2 = [1; 2, 2, ...] has L = sqrt8, exactly (sympy); the third step
   sqrt221/5 comes out of the period [2, 2, 1, 1]; Markov's ladder from the triples x^2 + y^2 + z^2 = 3xyz.
2. HELD: e's plain continued fraction is [2; 1, 2k, 1, ...] to 40 terms; its terms grow, so L(e) is infinite (e is
   approximated better than any square-root number).
3. HELD: pi = [3; 7, 15, 1, 292] and ln 2 = [0; 1, 2, 3, 1, 6, 3, 1, 1, 2], no pattern.
4. HELD, with a slip: Lange's pi = 3 + 1^2/(6 + 3^2/(6 + ...)) reaches 1e-11 at 3000 levels. The ln 2 form with all
   squares converges only as the series does (error 1/2n, checked: 2n times the error -> 1), so the 1e-9 predicted
   failed. Found instead: ln 2 = 2 artanh(1/3), the Mercator at u = 1/3 (the thirds), by Gauss's continued fraction
   artanh x = x/(1 - 1^2 x^2/(3 - 2^2 x^2/(5 - ...))): 1e-15 at 20 levels. So the observer's depth ln2/2 is
   artanh(1/3), the modem's own map at the share 1/3.
- The big sheet's constants have a new group, "the numbers": pi, e, ln 2, phi, sqrt2, each with its cell.

## Limits
- Whether the algebra puts these continued fractions in its own places (the odd squares of pi, the squares of ln 2)
  is a lead, not tested. Not yet surveyed: the Lagrange value of every square-root number the package produces.
