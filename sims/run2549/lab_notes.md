# Run 2549: the machine's quadratic irrationals on the Markov ladder

From a side discussion (14 Dec): how well each irrational number of the machine is approximated by fractions.

## Searched first
`registry.py find` / `seen.py`: "Hurwitz" (22 records: Hurwitz's quaternions, D4, a different thing), "Markov" (Markov
chains, different), "Lagrange spectrum", "most irrational": nothing. "continued fraction": BOT-115 (open: where do
the reals enter?) and BOT-116 (Lean: a finite box gives fractions). "quadratic irrational": CRY-1744 (rapidities
tanh^2 = 5/243, 5/147, 5/75, 5/27). The stretch lambda_n tends to the plastic number (CRY-330), a cubic: outside a
test of quadratic irrationals.
New here: the Lagrange values of the package's quadratic irrationals.

## The mathematics (standard)
The Lagrange value of x, L(x) = limsup over n of 1/(q^2 |x - p/q|)... precisely sup of c with |x - p/q| < 1/(c q^2)
infinitely often. For a continued fraction [a0; a1, a2, ...], L(x) = limsup_n ([a_n; a_(n+1), ...] + [0; a_(n-1),
..., a_1]); for an eventually periodic one (exactly the quadratic irrationals, Lagrange) the limsup is a maximum
over the period, exact in the quadratic field. Below 3 the values are a discrete ladder sqrt(9 m^2 - 4)/m over the
Markov numbers m (x^2 + y^2 + z^2 = 3xyz): sqrt5 (m = 1), sqrt8 (2), sqrt221/5 (5), sqrt1517/13 (13), ... -> 3.
A continued fraction is a path down the Stern-Brocot tree (all ratios from 0/1 and 1/0 by mediants, run 2545's
picture); L depends only on the tail, so it is the same for numbers related by PGL(2, Z).

## The numbers (each with its source in the package; normalisations such as 1/sqrt195 left out)
phi (the families' golden split; the screen's golden radii), sqrt2 (CHSH 2 sqrt2; the constants' index 2), sqrt3
(a body on a link at sqrt3/2 of the light speed's unit; omega_L = sqrt3 omega), sqrt5, sqrt6 (the four at rest,
m = 24 sqrt6), the rapidities' tanh = sqrt15/27, sqrt15/21, 1/sqrt15, sqrt15/9 (CRY-1744).

## Predictions (before the code)
- The lead from the side discussion: they sit on the first steps (sqrt5, sqrt8): the structure prefers the most
  irrational numbers.
- Mine, from the continued fractions by hand: phi -> sqrt5 (step 1) and sqrt2 -> sqrt8 (step 2) hold; but sqrt3 =
  [1; 1, 2, 1, 2, ...] has L = 2 sqrt3 = 3.46, above 3 and off the ladder; sqrt5 = [2; 4, 4, ...] has L = 2 sqrt5
  (not phi's class); sqrt6 = [2; 2, 4, ...] gives 2 sqrt6; the sqrt15 rapidities have partial quotients >= 3 and L > 3.
  So: only phi and sqrt2 on the ladder; the lead holds in part.

## Results (physics/markov.py; tests/test_markov.py, 3 tests, red first on the import; 2.7 s)
| number | continued fraction | L | step |
|---|---|---|---|
| phi | [1; (1)] | sqrt5 = 2.236 | 1 |
| sqrt2 | [1; (2)] | 2 sqrt2 = 2.828 | 2 |
| sqrt3 | [1; (1, 2)] | 2 sqrt3 = 3.464 | none (above 3) |
| sqrt5 | [2; (4)] | 2 sqrt5 = 4.472 | none |
| sqrt6 | [2; (2, 4)] | 2 sqrt6 = 4.899 | none |
| tanh, tanh^2 = 5/243 | [0; 6, (1, 33, 1, 12)] | 9 sqrt15 = 34.86 | none |
| tanh^2 = 5/147 | [0; 5, (2, 2, 1, 2, 2, 10)] | 14 sqrt15/5 = 10.84 | none |
| tanh^2 = 5/75 | [0; 3, (1, 6)] | 2 sqrt15 = 7.75 | none |
| tanh^2 = 5/27 | [0; 2, (3, 11, 3, 4)] | 3 sqrt15 = 11.62 | none |
Ladder: sqrt5, 2 sqrt2, sqrt221/5, sqrt1517/13, sqrt7565/29, 10 sqrt26/17 (Markov numbers 1, 2, 5, 13, 29, 34).

- My prediction HELD: phi on step 1, sqrt2 on step 2, every other number above 3, off the ladder.
- The side discussion's lead holds in part: the two numbers that carry the most (the golden split, Bell's 2 sqrt2)
  are the two most irrational numbers there are; the link's sqrt3, the four's sqrt6 and the rapidities are not.
- phi and sqrt5 share the field Q(sqrt5) but not the class: L(phi) = sqrt5, L(sqrt5) = 2 sqrt5. Where the package
  writes sqrt5 rather than phi the number is a different one for approximation (house style already writes
  Q(sqrt5) in phi).

## Limits
- The list MACHINE is chosen from the package's stated results, by hand; normalisations left out.
- The plastic number (the stretch's limit, a cubic), pi (a full turn, a unit) and e (the modem's map) are outside a
  test of quadratic irrationals.
