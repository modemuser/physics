# Run 1322: every way to make a tick from the three thirds, and the law each gives

Question QUA-129: does anything on the map force an
order of the thirds, or a pattern of orders?

## Searched first

- `registry.py find order thirds`, `find palindrome walk`, `find isotropic homogeneous walk body-centred`;
  `seen.py order thirds`, `seen.py palindrome`, `seen.py screw hand`.
- Found: QUA-126 (field: no odd term, quartic -Q4/3), QUA-127 (walk: cubic -2xyz from the fixed order),
  QUA-128 (palindrome over two ticks: half trace cos2x cos2y cos2z, quartic -4Q4/3), QUA-129 (this question),
  QUA-130 (palindrome with theta not 0: two bands), BOD-043 (field = mean of body and mirror), BOT-059
  (tick in thirds), BOT-056 (rounds commute, rounds NOR rounds), BOT-023, COS-042/043/048 (the screw: axis
  t mod 3, hand and period put in), MAT-119 (weyl is D'Ariano and Perinotti's first form at -p; weylMirror
  their second), MAT-121 (doubler), MAT-124 (walk then mirror: 8 and 8 zeros per true zone, run 1282),
  STA-003 (the body-centred net cited to D'Ariano and Perinotti 2014), notes/BOXES.md W33 (their theorem:
  linear, unitary, local, homogeneous, isotropic two-component automaton on the body-centred net).
- Where the walk's order was chosen: `DiracWalk.lean` header: "This is the walk of Bialynicki-Birula 1994
  and of D'Ariano and Perinotti 2014 on this lattice"; `weyl p = qx qy qz`. The order came in with the
  borrowed walk (lab_notes.md line about run 1012/1013 era), not from a step of the map.

## Tested

For one hand, the move at momentum p is a unit quaternion; a tick with the thirds in order σ is
w_σ(p) = q_σ1 q_σ2 q_σ3 (operator product; on the net the rightmost third acts first). The other hand gets
the conjugate. Patterns: the six fixed orders; alternating two orders (all nine even/odd pairs and the
even/even pairs); cycling the three cyclic orders (xyz, yzx, zxy: "the screw of orders"); cycling all
six (two sequences); the one-shot exp(-(x i + y j + z k)) and the mean of the two orders. For each:
period T, sympy series of the massless half trace of the T-tick product (both hands) turned into E^2 a
tick, zeros of E per zone of the body-centred net (massless, numerical), evenness under p -> -p, and with
one flip angle mu every tick whether U_T + U_T^-1 is a scalar (one band, two-fold). Then the field's
thirds (TickAsGraph G_k R_k) checked to commute.

## Predicted before (saved before the first run)

Caller's, in the brief: six fixed orders fall into two classes, +2xyz and -2xyz; the mean is not unitary.
Mine:
1. Even permutations (xyz, yzx, zxy) give ccc + sss, cubic -2xyz; odd ones ccc - sss, +2xyz. The two
   classes are mirror images; each class is one law up to conjugation.
2. Any even/odd pair alternated: no cubic; the quartic depends on which pair (the palindrome xyz/zyx gives
   -4Q4/3, others something else, perhaps not invariant under swapping axes).
3. Even/even pairs (e.g. xyz then yzx): the cubic survives, -2xyz.
4. The screw of orders (xyz, yzx, zxy): all even, so the cubic survives, -2xyz. Period 3. The two hands may
   have different laws at period 3 (the conjugate reverses the product).
5. All six: no cubic; quartic depends on the sequence.
6. One-shot exp: E = k exactly, but not local (not one link a tick); mean: not unitary.
7. Zeros per zone: fixed 2 (MAT-119), palindrome 8 (MAT-124), others somewhere between, likely more for
   longer periods.
8. One band with a fixed flip angle mu: fixed orders yes; palindrome yes (proven); screw and all-six: I
   guess not (no reason for a scalar beyond period 2).
9. The field's thirds commute (G_k R_k with G_j R_j), so for the field the order is no input.
10. The screw of COS-048 (axis t mod 3) is, as a sequence of thirds, the fixed order x y z x y z ..., not
    the cycling of three orders.

## Results

(see below, written after the run)

Exact = sympy series (truncated polynomials to e^6), E^2 a tick from cos(T E) = Re W. Zeros: 48^3 grid then
Nelder-Mead, deduplicated per zone of the body-centred net ([0,2pi)^3 modulo pi(a,b,c), a+b+c even);
"not isolated" = more than 300 grid minima (lines or surfaces), not resolved. One band: max off-scalar part
of U_T + U_T^-1 at 12 random momenta (seed 1322), mu = 0.3, and with flips 0.5, 0.1 alternating (mu 0.3,
theta 0.2). Odd part: max |Re W(p) - Re W(-p)| at 20 random momenta.

| pattern (ticks, operator order) | period | first departure of E^2 from k^2 | zeros E=0 per zone (hand of each) | even in p | one band, theta 0 / theta 0.2 |
|---|---|---|---|---|---|
| fixed xyz, yzx, zxy (the map's class) | 1 | -2xyz (order 3) | 2 (one of each hand) | no | yes / yes |
| fixed zyx, yxz, xzy (mirror class) | 1 | +2xyz | 2 (one of each) | no | yes / yes |
| alternate sigma, reverse(sigma): xyz/zyx, yzx/xzy, zxy/yxz | 2 | -4Q4/3 (order 4), none odd to order 6 | 8 (four of each) | yes | yes / NO (0.4 to 0.8) |
| alternate even with an odd that is not its reverse (6 pairs) | 2 | -(4x^2y^2 + x^2z^2 + y^2z^2)/3 and axis relabellings: one axis singled out | 4 (two of each); at T E = pi not isolated | yes | yes / NO |
| alternate two even (xyz/yzx) or two odd | 2 | -+2xyz kept | not isolated | no | yes / NO (0.66) |
| screw of orders xyz, yzx, zxy (and its mirror) | 3 | -2xyz kept (+2xyz mirror) | 18 to 22, the two hands differ (numerical, not reliable as exact counts) | no | NO / NO |
| xyz, zyx, zyx, xyz (palindrome of palindromes) | 4 | -4Q4/3, nothing odd to order 6 | not isolated at period 4 (4E = 0 also catches E = pi/2) | yes | yes / YES |
| all six (three sequences) | 6 | -4Q4/3 at small k | 28 to 117, not isolated for one | NO (odd part 0.7 to 1.4 at finite k) | NO / NO |
| all at once exp(-(x i + y j + z k)) | 1 | E = k exactly | - | yes | yes, but not local: reaches every place, not one link a tick (by hand) |
| mean of the two orders | - | the field's ccc | - | yes | not unitary: |mean|^2 = 0.978 at (0.4,0.3,0.2) |

- Period-4 scan (orders xyz/zyx, two of each, flips mu +- theta two of each): 16 of 36 pairings keep one
  band with theta = 0.2 (to 1e-15 at 6 momenta each), among them (xyz, zyx, zyx, xyz) with the map's own
  flips (+, -, +, -) and (xyz, xyz, zyx, zyx) with (+, -, +, -): the map's two-tick step, then the mirror's.
  Their massless laws (extra_period4.py): k^2 - 4Q4/3, nothing at orders 3 and 5, both hands.
- The field's thirds G_k R_k commute (max commutator 2.5e-16 at 5 random sets of steps; proven in
  TopDown/Quantum/OrderOfThirds). The walk's thirds do not (0.23 at (0.4,0.3,0.2)).

Predictions: 1 held. 2 held (no cubic for every even/odd pair; the quartic depends on the pair: the
reverse pairs give -4Q4/3, the other six single out one axis). 3 held. 4 held (cubic kept; the two hands'
zero counts differ). 5 held only at small k: FAILED at finite k, all six keep an odd part (a hand) and lose
the one band. 6 held. 7 held for the fixed and palindrome; the others are not cleanly isolated. 8 held
(screw and all six: not one band). 9 held. 10 held: COS-048's screw, axis t mod 3, is x y z x y z ... as a
sequence of thirds, the fixed order; cycling three orders is another pattern (x y z y z x z x y).
Not predicted: a period-4 palindrome keeps one band with theta not 0 (answers QUA-130's open question in
the computed sense).

## Slips

- First attempt hung minimising thousands of grid minima on a surface of zeros (alt xyz/yxz at T E = pi);
  stopped, a cap of 300 minima added ("not isolated"). Second attempt crashed on the hands of a capped
  case; mended. Only the third, full run is reported (run.log, results.json).
- extra_period4.py was written after the scan found the one-band period-4 pairings (a reading of their
  law only, not a second chase of a number).

## Limits

- Zero counts for periods 3, 4 and 6 are numerical and partly not isolated; the reliable ones are periods
  1 and 2 (they match MAT-119 and MAT-124).
- One-band and evenness are checked at finitely many random momenta, not proven (period 2 at theta 0 is
  proven in PalindromeWalk).
- Only products of the map's three thirds are considered as a tick; any other unitary local step (D'Ariano
  and Perinotti's whole class) is not searched.
- The net is the body-centred net we calculate on.

## What it is and is not

A table of the ways to build a tick from the three thirds. It does not say which one the map should take;
it says which requirement picks which.
