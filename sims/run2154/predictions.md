# run2154: predictions, written before any script was run (9 Dec)

## The coordinator's (verbatim from the brief)
L1. W on R^8 splits as 1 + 1 + 2 + 4: b fixed, u2 reversed, a plane of thirds, a four-space of fifths; the movers within the five lie in the four-space, those within the three in the plane.
L2. D2's displacement per day is linear in the root and commutes with W; its part along b is proportional to f and its part along u2 to sigma, matching the plate's lattice time and drift up to constants.
L3. D2's parts in the plane of thirds and the space of fifths are not zero for a general root (guess), so there is steady motion that a coarse observer does not see; the 26 movers within the five and the three return to their pixel after a day or travel only in hidden directions (one of the two; say which).
L4. The affine tick shifts every point by the same amount along b per day: the grade is a clock common to all pixels.
L5. b + u2 + the plane of the thirds is a four-space kept by the tick and D2 projected on it reproduces the plate's hop only in two of its four dimensions (time and one drift axis); the plane of the thirds is new relative to the plate (guess).
L6. D is not a multiple of an isometry on all of R^8, so the day's image of the 240 roots is not a scaled E8 (guess); it may be on single eigenspaces.
L7. Without a meeting rule the sets that stay together are exactly those with equal D, i.e. equal components where the l's are not zero.

## Mine (by hand, before running; P_i the projectors, a_i = P_i a, theta the highest root)
N1. The affine tick on points, with core's s_0 (alpha, n) -> (s_theta alpha, n + <alpha, theta>) read as the function
    x -> <alpha, x> + n pulled back, is A x = W x + theta (reflection in <x, theta> = 1 last). A^30 x = x + b exactly
    (sum_t W^t theta = b, and so f(theta) = 1). No fixed point; a screw: one axis x_0 + s b, x_0 rational, not a lattice
    point (guess). Along b every point advances b/30 a tick.
N2. L2 will FAIL in its first half: D2 is not linear. D(a) = sum_t <W^t a, theta> W^t a is quadratic and even,
    D(-a) = D(a) (a function of the chronon, the root with its opposite), and D(W a) = D(a) (one value a ring).
    D(a) = 30 E(a a^T C) theta, E the average over the tick's powers:

        D(a) = (f^2/30) b + (15/2) sigma^2 sigma(theta) u2 + 15 |a_3|^2 theta_3 + (15/2) |a_5|^2 theta_5 + (3/2) <a, K a> K theta,

    K = (1/30) sum_t 5 (t|5) W^t rational with K^2 = 5 P_5 (it is sqrt5 on the four-space). So the b part goes as f^2 and
    the u2 part as sigma^2, signs lost; the direction in each eigenspace is theta's, the same for all roots.
    'Before' variant: W^(-1) D.
N3. Under D2 NO root is back on its pixel after a day (theta feels all three clocks). +-u2 goes one whole root a tick,
    always the same way: the only root whose thirty steps are parallel, so the fastest: |D| = 30 sqrt2; all others slower.
N4. My added variant D12 (pixels turned by the affine tick AND the hop along the own root): after a day x + b + f(a) a.
    The 28 roots with f = 0 (20 + 6 movers and +-u2) are back on the common shift; others go f a.
N5. My added variant D4 (hop by the bit along the ninth mirror's root as the chronon's frame sees it, W^(-t) theta):
    linear, symmetric, commutes with W: D4 = sum over theta's ring of <a, r> r = l_1 P_1 + l_2 P_2 + l_3 P_3 + (l_5 P_5 + m K),
    l_1 = 1, l_2 = 15 sigma(theta)^2 / ... = 15 if sigma(theta) = +-1 (guess it is), l_3 = 15 |theta_3|^2. This is the form L2 expects.
    Not a multiple of an isometry on R^8 (l_1 = 1 against 15).
N6. D3 (hop along the mirror theta, which does not turn in the pixel's frame) is the one-dimensional raster Z theta of
    CRY-252: displacement f theta a day.
N7. The lattice of the 56 movers is exactly the grade-0 layer of E8's lattice (A7, det 8), and E8 / (A7 + Z w) = Z/8,
    w = (b +- u2)/2. Lattice cut by the eigenspaces: Z b, Z u2 (A1), A2, A4; their sum has index 30 in E8's lattice.
N8. A carries a layer of one set of eight to a layer of the other; the grade advances by 0 and 1 on alternate ticks
    (which is which by sigma(theta)), by 1 every two ticks, by 15 a day, for every pixel.
N9. No linear map takes the plate's hop to D2 on any part: the plate's hop is odd in the root, D2 even. For D4 a linear
    map on the two used directions exists trivially (f and sigma on both sides).
N10. Under D2 the six period-3 roots share one D (two rings, opposite), so run 2150's triangle stays together; the
    twenty period-5 roots fall in two classes of ten (guess). A closed four does not stay together (guess: its roots
    have f = -3 but lie on different rings with different fifths' parts).
N11. Image of the 240 under D2: far fewer than 240 points, in a cone on five fixed directions; not a root system.
