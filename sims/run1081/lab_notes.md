# Run 1081: the direction built from the winding of hands on the links (2026-11-20; probing)

(the question: build the direction from the winding of the hands on the links and test it.)

The build, with what is put in said plainly.
- A hand at every site: a complex number h(x) (the spiral of runs 1046 to 1050).
- On each of the eight links of a site, the winding: the angle between the hand here and the hand at the
  other end.
- The direction at the site: b = lambda/8 times the sum over the eight links of (the link's direction times its
  winding). For a hand that winds evenly, exp(i k.x), this is lambda k.
- The body's step reads b as in `Direction.direction_law`: tau_y sigma.b in two halves round the dwell flip,
  with the sign of the parity. Nothing else in the step is changed.
Put in: lambda (how much turn per winding); whose hands these are (here: given from outside); and the choice
between two ways to take the winding when the hand also changes in size: (i) the angle alone;
(ii) the angle weighted by the hand's size, Im(conj h(x) h(x+e)) over the mean size squared (a current).

Tests (the step solved as a matrix on one period along x, as in run 1080; waves in all three directions).
W1. One winding k: prediction: the law of one direction b = lambda k, exactly (1e-14); both spin states alike.
W2. Two windings laid over each other, h = a1 exp(i k1.x) + a2 exp(i k2.x), k1 - k2 along x so that the
    pattern has a period: the direction then swings smoothly from site to site (no hand is zero if a1 != a2).
    Prediction: the wave reads the mean of b b^T over the period, to 1e-3 at period 64, both spin states
    alike to 1e-13 (the direction swings in a plane and does not turn).
W3. Is that mean the sum of the two windings, a1^2 k1 k1^T + a2^2 k2 k2^T over a1^2 + a2^2 (what two streams of
    bodies carry)? Prediction: NOT for (i) or (ii) exactly. By hand (the splitting of a wave's stress into
    current squared over density plus the gradient of its size squared): for way (i) weighted by density the
    part missing is the gradient of the size taken twice, which lies along the line of the pattern. I expect
    the parts across that line to agree and the part along it to be off, by a share of order (a2/a1)^2.
W4. As a2 comes close to a1 the hand passes near zero once per period, the winding jumps there, and the
    reading fails as the sharp changes of sign did in run 1080.

First output of W2 to W4 is void for the comparison with two streams: I gave the second winding a part along
z that the first did not have, so the two did not differ along x only and the pattern was not the one on the
sites. (The readings against the mean of the sites stand: way (ii) 5e-5 off at every a2.) Mended: the two
windings differ along x only.
Added before the rerun, a third way to take the winding: (iii) the hand's size times the winding of its angle,
b = lambda sqrt(rho/mean rho) grad(angle). Prediction W5: for (iii) the mean of b b^T is the two streams' sum
in every part except xx (along the line of the pattern), where the gradient of the size taken twice is missing.

## Results (`winding1081.py`, `res_winding.json`; period 64 quoted)

W1 held: a hand that winds evenly gives b = lambda k at every site from its eight links, and the body obeys the
   law of that one direction (to the 3e-8 of the finite differences), rest energy untouched (1e-16), both
   spin states alike (2e-15).
W2 held for ways (ii) and (iii) away from a2 = 1: the wave reads the mean of the sites' readings to 4e-5 to
   1e-4 (readings 1e-2), spin states alike to 1e-14. Way (i), the angle alone: 4.5e-4 at a2 = 0.3, 7e-3 at 0.6.
W4 held: as a2 nears a1 the angle alone fails (off by as much as the reading, spin states 8e-4, |b| up to 2.3
   where the hand is small), and (iii) starts to (5.5e-3). Way (ii), the current, stays good at every a2:
   it is small where the hand is small.
W3, W5: against what two streams carry (lambda^2 (k1 k1^T + a2^2 k2 k2^T)/(1 + a2^2)), mean of b b^T:

   | a2 | way | xx | yy | zz | xy | xz | yz |
   |---|---|---|---|---|---|---|---|
   | 0.3 | two streams | 0.0225 | 0.0081 | 0.0056 | 0.0113 | 0.0094 | 0.0068 |
   | 0.3 | (i) angle | 0.0269 | 0.0081 | 0.0056 | 0.0135 | 0.0113 | 0.0068 |
   | 0.3 | (ii) current | 0.0157 | 0.0093 | 0.0065 | 0.0112 | 0.0094 | 0.0078 |
   | 0.3 | (iii) size x angle | 0.0188 | 0.0081 | 0.0056 | 0.0113 | 0.0094 | 0.0068 |
   | 0.6 | two streams | 0.0225 | 0.0081 | 0.0056 | 0.0064 | 0.0053 | 0.0068 |
   | 0.6 | (iii) | 0.0106 | 0.0081 | 0.0056 | 0.0064 | 0.0053 | 0.0068 |
   | 0.9 | two streams | 0.0225 | 0.0081 | 0.0056 | 0.0014 | 0.0012 | 0.0068 |
   | 0.9 | (iii) | 0.0024 | 0.0081 | 0.0056 | 0.0014 | 0.0012 | 0.0068 |

   W5 held: with (iii) five of the six parts are the two streams' to the last digit; the part along the line on
   which the two windings differ is short, by 17%, 53%, 89%. That is the gradient of the hand's size taken
   twice. Two equal windings in opposite senses are a hand that does not wind at all along that line: it
   only swells and shrinks, and all of that part of the momentum taken twice is in the swelling.

## Reading

- The build works for what a winding is: one stream gives one direction from the links, exactly as the law of
  one direction; several windings laid over each other give a direction that changes smoothly from site to
  site, and a long wave reads its mean.
- It is not yet the whole of what the streams carry. A hand has two gradients, of its angle (the winding) and
  of its size, and the momentum taken twice is the sum of both taken twice. The winding gives one. A site
  reads one direction (run 1080), so the size's gradient needs a place of its own; not looked for.
- Put in and open as before: lambda; whose hands; that the body should read the count (a sum over places) and
  not the hands at its own place; what the body writes back into the hands (`ReadWrite` says it must).
- My fault in this run: the first comparison with two streams used windings that did not differ along the
  line only (void, named above).

## chi's four numbers beside the hand (`chi1081.py`; 20 Nov)


My reading of it (from the chi paper as I summarised it on 18 Nov; not reread today): a chronon's
chi = t 1 + x.sigma is four numbers, the ticking t and the remembered direction x; a body is two chronons
(the two halves P and M of its four complex numbers). Then a site already holds a direction with no link at
all: the current, the remembered direction of one chronon minus the other's, psi^dagger tau_z sigma psi.
And the winding of the hand along the links is a second direction. For a body with spin the momentum taken
twice is not the winding twice but CURRENT TIMES WINDING, T_ij = Im(psi^dagger tau_z sigma_i d_j psi), made
even in i and j. That has no part hidden in the size of the hand.
Test on the adopted step's own waves, body on both sublattices (the half on odd sites is the half on even
sites one step on), derivative d_j = 1/8 sum over the eight links of link direction x value at the other end.
X1. One stream: current over density is the speed of the law, dE/dk (guess: to 1e-3 at small k).
X2. One stream: T_ij = density x speed_i x k_j, even in i and j to 1e-3.
X3. Two streams laid over each other (as in W2, differing along x): the mean over a period of T_ij is the sum
    of the two streams' own, in all six parts, xx included, at every a2 (to rounding: cross terms average out).


So: the hand is c, the two numbers off the diagonal of chi (its size and its angle); alpha and omega are the
two on the diagonal. In chi the three are tied: alpha omega - |c|^2 is the mass squared, so the SIZE of the
hand is held by alpha and omega.

Results.
The hand with both its gradients (`out_hand2.txt`, period 64, the link gradient of W2):
   | a2 | part xx: two streams | winding twice | size's gradient twice | both |
   |---|---|---|---|---|
   | 0.3 | 2.620 | 2.188 | 0.433 | 2.620 |
   | 0.9 | 4.351 | 0.458 | 3.894 | 4.351 |
   | 1.0 | 4.808 | 0.000 | 4.808 | 4.808 |
   (x 1e-3.) The other five parts are in the winding alone. Both together are the two streams' sum in all
   six parts to 1e-17 (it is an identity once written: the gradient of c taken with its conjugate).
   So c's two numbers carry the whole of it: the angle's gradient is the winding, the size's gradient is the
   part that was missing in W5; and by chi's own tie the size is alpha times omega less the mass squared.
My own side track (`chi1081.py`), kept for the record:
X3 held (1e-17), but it is the same kind of identity.
X1 FAILED: the current psi^dagger tau_z sigma psi taken at the start of a step, mean of the two halves, is
   not the speed of the law. For k = 0.05 along x it gives (0.154, 0.041, 0.001) against (0.154, 0, 0); the
   part across depends on the spin, and on each half alone the parts are as large as the speed (0.10 and
   0.21 along, -0.25 and +0.25 across). The speed itself comes out right from the step's own slope in k.
X2 FAILED with it (25% off, uneven in i and j).
   So "the remembered direction of one chronon minus the other's" is not, at one instant of the step, the
   direction of motion. Not pursued.
Not done: what in the body's step would read two gradients where a site reads one direction (run 1080);
whose c; what is written back.
