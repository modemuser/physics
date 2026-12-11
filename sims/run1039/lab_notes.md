# Run 1039: the ruler as a rule (2026-11-18, probe; box W39)

Why this box now (most valuable boxes first, breadth and depth). The kinds of things (W43) have given
masses. The core of paper II is bodies in a field, and there the open box is W39: what rule is underneath the
adopted step (the dwell flip, the halves). `mass_law` and `dwell_law` have the same shape: a flip that turns the
walk without it into its inverse. So ask of a rule "these pass, the rest bounce": what carries a ruler?

Set-up. A = go your link and be counted from the other end, Gamma = the turning rule, W0 = A Gamma. Both A and
Gamma turn W0 into its inverse. A flip by the angle a about Gamma is the phase e^{-+ia} on what passes/bounces;
a flip about A is "stay with cos a, go one more link with -i sin a".
Worked out before the run, on the two travelling patterns (Gamma and A are two mirrors at the angle nu0):
  the flip about Gamma, the same at every step: cos E = cos(a) cos(nu0), a mass (`mass_law`);
  the flip about Gamma, +theta at one step and -theta at the next: sin E = cos(theta) sin(nu0). That is the
  law of the dwell (`dwell_law`) for a thing without mass.

Predictions.
U1. Without mass, the phase on what bounces taken as +2 theta and -2 theta in turn: the two steps have the
    phases +-2E with sin E = cos(theta) sin(nu0), to 1e-13, for the field, the two fours apart, and random
    choices of what passes on 27 links. So for every rule: the same flip is a mass when it is the same at
    every step and a ruler when it alternates.
U2. A flip about A the same at every step is a mass as well: cos E = cos(a) cos(nu0), to 1e-13.
U3. With a mass, four ways to add the dwell; I list what each gives against the adopted step's law
    sin E = cos(theta) sin(E0), cos E0 = cos(mu) cos(nu0):
    V1 mass and dwell both about Gamma (phases mu + theta, mu - theta in turn; paper II's earlier walk)
    V2 half the mass about Gamma, dwell about A, half the mass about Gamma
    V3 half the mass about A, dwell about Gamma, half the mass about A
    V4 mass about Gamma then dwell about A, no halves
    Guess: none is the adopted law exactly, because A and Gamma are not at right angles (they are at the
    angle nu0, which depends on the momentum); V2 and V3 are nearest and agree with it for small values.

Results (`ruler1039.py`, `res_ruler.json`).
U1 held: 2.4e-15 (field, two fours, 27 links with 1, 3, 7 random patterns passing).
U2 held: 1.1e-15.
U3: none is the adopted law (held), but not for the reason I gave, and V2, V3 are not near it for large values.
    mu 0.3, theta 0.2, |p| 0.5 along an axis: adopted 0.56357; V1 0.56651, V2 = V3 0.56584, V4 0.56738.
    At rest all four have E = mu exactly (adopted: 0.29384 for mu = 0.3): the dwell does not slow the thing at
    rest. Reason: at rest the two mirrors A and Gamma are the same mirror on the travelling pair, and a flip
    about it, +theta then -theta, undoes itself. V1's exact law: cos 2E = cos^2(nu0) cos(2mu) - sin^2(nu0)
    cos(2theta) (1e-15); that is the law of paper II's earlier walk with two angles in turn.
So on one travelling pair a rule can carry a ruler for a thing without mass, and a mass, but not a clock for the
mass: that needs a flip at right angles to the mass flip at rest, and one pair has no room for it.

Second part: two pairs (`pairs1039.py`). The rule "each four by itself" carries two fields, the one the other
twisted by chi (X = multiply each link by chi). X commutes with Gamma and X A = -A X. So X Gamma and i X A are
flips that turn W0 into minus its inverse, that is, they turn the walk with a quarter turn per step, i W0, into
its inverse.
Predictions.
U4. For "each four by itself" without mass, the flip about X Gamma by theta, the same at every step: phases
    with sin E = cos(theta) sin(nu0) up to a quarter turn per step (|cos 2E| matches), to 1e-13. A ruler that
    does not alternate.
U5. Guess: with the mass about Gamma and the flip about X Gamma or i X A (with and without halves), one of them
    has the adopted law sin E = cos(theta) sin(E0), cos E0 = cos(mu) cos(nu0), up to the quarter turn; at rest
    sin E = cos(theta) sin(mu). I do not know which.

Results, second part (`pairs1039.py`, `res_pairs.json`).
U4 failed: the flip about X Gamma at every step does not give the dwell law (miss 1.4).
U5: seven ways tried on "each four by itself", the flip the same at every step. One has the adopted law
    exactly, at 200 random momenta, masses and dwell angles (6.7e-16, phases as they are, no quarter turn):
      g   half the mass as a flip about A, the dwell as a flip about i X A, half the mass about A.
    At rest (mu 0.3, theta 0.2) it has 0.2938 = arcsin(cos(0.2) sin(0.3)). The others: f (dwell about X Gamma
    between half mass flips about A) misses by up to 0.09; a to e (mass about Gamma) by 0.4 to 1.1, and at rest
    they have E = mu, no slowing.
Why g works, found after the run and proven (`Kinds.ruler_law`, `Kinds.twist_mirror`): K = X A squares to -1
and turns the walk with its mass, S, into minus its inverse. Then for V = S (cos theta + sin theta K):
V - V^{-1} = cos(theta) (S - S^{-1}). `mass_law` is the same with a plus: a mirror that turns the walk into
its inverse, applied at every step, is a mass (sum, cosines); a mirror that turns it into minus its inverse is
a ruler (difference, sines). The twist X supplies the minus, because going back along a link changes the four.

Summary of run 1039 (box W39).
- For every rule: the phase on what bounces is a mass if it is the same at every step, and a ruler for a thing
  without mass if it is +theta and -theta in turn (U1). A flip about A ("stay with cos, go one link more with
  -i sin") is a mass too (U2).
- On one travelling pair there is no clock for a mass: at rest the dwell undoes itself (U3).
- With two pairs (each four by itself) there is: mass = a flip about A in two halves; dwell = a flip about
  X A, the hop taken with the sign of its four, by the same angle at every step. Law: sin E = cos(theta) sin E0,
  cos E0 = cos(mu) sqrt(ccc^2 + sss^2): the adopted step's law with the two-fours law in place of ccc + sss.
  No +theta and -theta in turn. The halves of the mass are still there.
- Not done: the amounts written (the source), so nothing on the square root (W40) or on falling; spin; the
  body of paper II itself in this form (its +-theta in turn is probably this twist seen step by step; by hand,
  not checked).
- Predictions: U1, U2 held; U3 held with a wrong reason; U4 failed; U5 found one of seven.
