# Run 1129: two shares as two fields, each written by the slope of a body's energy in the other (2026-11-20; by hand, then checked)

Our image: what you can tell about yourself differs from what others can tell from outside; a membrane
wherever you put it; inside you know your parameters, outside it boils down to what lives on the surface.
Then.

By hand, from Einstein's equations for bodies at one instant at rest and free (nothing holding them):
   space:  psi^4 x flat,  psi = 2 omega = 1 + sum_i b_i / (2 r_i)          (each term obeys the plain rule)
   clock:  N psi = 2 alpha = 1 - sum_i c_i / (2 r_i)                        (likewise; the slicing that keeps the instant)
   N = alpha / omega. One body: b = c = M, alpha + omega = 1: paper one.
A body of mass M where the others have made the shares (alpha, omega) has energy E = M alpha/omega, and
   b = M / (2 omega)            = slope of E in (2 alpha),
   c = M (2 alpha) / (2 omega)^2 = minus the slope of E in (2 omega).
Each body reads one share and writes the other. To second order b = M (1 - U_o/2), c = M (1 - 3 U_o/2), U_o the
others' potential at its place. One field doing both jobs writes M / (1 + u)^2 = M (1 - U_o): their mean.

CORRECTION to what I told we before checking: the paper does not leave "half against all" open for steady
cases. `pair_held`: a pair held at rest writes paper one's amount if what holds it writes its stress;
`pair_in_orbit`: a bound pair writes its total energy on the average. What is open there is second order
and a pair on the lattice. The two-share account is for bodies at rest and FREE at an instant, where clock
and space really have different strengths (the far clock and the far ruler agree only when the virial
relation holds).

## Predictions
T1. At 40 digits, for two bodies with ANY four strengths: the space psi^4 x flat has zero curvature scalar,
    and the clock (1 - v)/psi obeys the rule of the instant (its Laplacian in that space is zero). (These are
    identities; a check of my formulas.)
T2. Two bodies, M = 1 and 0.7, 20 apart, strengths solved self-consistently: b reduced by half the others'
    potential and c by three halves, to second order; the far ruler's mass is M1 + M2 - M1 M2/d to second
    order (the right binding); the mean of the far clock's and ruler's is M1 + M2 - 2 M1 M2/d, what one
    field writing "all" gives.
T3. (b + c)/2 = M/(1 + u)^2 exactly when the two shares at the body's place are 1 +- u (one field).
T4. alpha + omega - 1 = sum (b_i - c_i)/(4 r_i): positive, second order, a pair term: about M1 M2/(4 d r) near
    body 1.

## Results
T1. Held: for three sets of four freely chosen strengths, the space's curvature scalar is 1e-44 and the clock's
    Laplacian in that space is 1e-44 or 0, against single terms of 2e-3.
T2. Held: body 1 (others' potential 0.035): b reduced by 0.0168 (half: 0.0175), c by 0.0490 (three halves: 0.0525),
    one field's a by 0.0326 (all: 0.0350); the differences are third order. Far ruler's mass 1.66641 against
    M1 + M2 - M1 M2/d = 1.66500 (the right binding to second order). Mean of the far clock's and ruler's 1.63417;
    one field's 1.63478; M1 + M2 - 2 M1 M2/d = 1.63000.
T3. Held exactly: (b + c)/2 = M/(1 + u)^2 when the shares at the body are 1 +- u.
T4. Held: alpha + omega - 1 near body 1 is 4.4e-3, 2.0e-3, 1.2e-3 at 2, 5, 10 away (M1 M2/(4 d r): 4.4e-3, 1.8e-3,
    0.9e-3); the square of the field there is 0.29, 0.055, 0.017. A pair term of second order, small beside U^2.

## What it means
For bodies at one instant at rest and free, Einstein's theory has the two shares as two fields, each with
its own count through a membrane, and each body writes into one share the slope of its energy in the other.
The single field of the lattice writes their mean, exactly. Then the far clock comes out right and the far
ruler is short of mass by half the binding; in the paper's own terms that is the part the second-order
repair of the ruler supplies. And alpha + omega departs from one by a pair term.
This does NOT overturn the paper's account of steady pairs (`pair_held`, `pair_in_orbit`): there the clock's
and the ruler's far masses agree, by the stress of what holds the pair or by the mean over the orbit.
Not done: this against the paper's tensor count term by term (are they the same repair in two sets of
coordinates?); what a lattice with two share-fields would look like; Lean; held bodies with their stress.
Not written into any paper: it touches paper one's "the shares add to one", which is to be decided.
