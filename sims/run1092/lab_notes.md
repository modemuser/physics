# Run 1092: a share alpha/omega for each of the three parts of a step (2026-11-20; probing, not adopted)



## The build (single waves only)
Field. Its step over eight links is three parts, one per axis. Part a: with share alpha_a the value stays,
with share omega_a = 1 - alpha_a it moves along +-a. A wave then has cos(omega) = product over a of
(alpha_a + omega_a cos k_a).
Body. Its move is three parts; the two halves take the axes in opposite orders, so the sub-steps are
(z|x), (y|y), (x|z). After each sub-step a dwell of its own angle th1, th2, th3 (the same flip as the
step's dwell). The sign of each dwell from step to step is not known in advance: both patterns are run
(all three with the step's sign; the middle one opposite).

## Predictions
F1. Field: omega^2 = sum of omega_a k_a^2 to fourth order in k: the three lengths, each from its own share.
B1. Body, light (no mass): for one of the sign patterns the table d(E^2)/d(p_a p_b) is diagonal, the two
    spin states do not split (1e-12), and the lengths differ with the angles at order angle squared.
B2. Because sub-step 1 is z for one half and x for the other, th1 and th3 will each shorten x and z
    together, not one axis each: the body reads y against (x, z) cleanly, but x against z only through
    th1 - th3, if at all. I expect: lengths of x and z equal whenever th1 = th3.
B3. With mass 0.3 the same table times the law's factor, rest energy changed only at order angle squared.

## Results
F1. Held (8e-5, the grid's k^2 term): the field with a share per part reads the three lengths.
B1. Half. Table always diagonal (1e-12), light's spin states never split. But ONE extra dwell, wherever it
    sits, only slows all three axes alike (cos^2 0.3 = 0.91267). Lengths differ only when two or more
    dwells are on. Read off the numbers for light (all 20 cases fit to 5 digits; s_k = sign pattern):
       length of y       = cos^2(s1 th1 - s2 th2 - s3 th3)
       length of x and z = cos^2(s1 th1 + s2 th2) cos^2(th3)
B2. Held, and stronger than said: x and z are equal in every case, also for th1 != th3. The body as built
    reads y against (x, z): one difference, not two. Cause as expected: the two halves take the axes in
    opposite orders, which ties x to z.
B3. FAILED. With mass 0.3 and two or more dwells on, the two spin states split by 0.4% to 4% (momenta up
    to 1). With one dwell no split, and x, z differ from y by 1% (0.88025 against 0.88831).

## What it means
Our smell is right for the field: three shares, three lengths. For the body a dwell after each part is
not it as built: it reads one of the two differences and splits the spin states of a body with mass.
Not tried: dwells placed symmetrically round each part (before and after), the y part as the odd one out
being a clue (y is the axis both halves take at the same moment), the body reading lengths through the
spread of the frame (run 1087) instead.
