# Run 1774: what a frame is, exactly (checks for notes/frame-dossier.md)

2 Dec 2026. Exact integer and rational arithmetic only (Python ints, fractions, sympy for
characteristic polynomials). No registry edits, no Lean, no git.

## Searched first

Read in full: BOT-403, BOT-404, CRY-004, CRY-017, CRY-020, CRY-022, CRY-024, CRY-025, CRY-034,
CRY-035, CRY-041, CRY-044, CRY-049, CRY-050, CRY-053, CRY-055, CRY-056, CRY-063, CRY-080, CRY-123,
CRY-127, CRY-129, CRY-185, CRY-191, CRY-208, CRY-218, CRY-225, CRY-230, CRY-233, CRY-241, CRY-242,
CRY-244, CRY-246 to CRY-249, CRY-251 to CRY-257, CRY-259, CRY-263 to CRY-265, CRY-268, CRY-269,
CRY-285, CRY-544, CRY-548, CRY-552, CRY-554, CRY-556, CRY-557, CRY-559, CRY-562, CRY-563, CRY-583,
CRY-627, CRY-674, CRY-677, CRY-679, CRY-708, CRY-768, CRY-774, CRY-781, COS-047; headers of
Physics/Stack/Nine.lean and Physics/Tick/HopAndDay.lean (definitions `frame`, `frameOf`, `theStraight`,
`aDay`, `hub_chain`).

Found before computing: the Lean frame is the delta-coefficient (Nine.frameOf = coefficient on the
closing node); the day is a translation (CRY-552, CRY-252); the frames a day of a root are its
pairing with the day's vector, -6..6 with counts 5,6,15,20,30,30,28,30,30,20,15,6,5 (CRY-053); ring
lengths 30/gcd(30, f) (CRY-252, Lean). CRY-554
sits beside CRY-552's four conjugate days in E12; CRY-768's search on 2 Dec did not list it.

## Tested, with predictions written before computing

C1. Frames of E9: 240 roots at every delta-coefficient. Prediction: yes (textbook; Lean CRY-034).
C2. The day T9^30 for two orders (out from the hub; bipartite): a pure translation; the
    distribution of frames a day f over the 240; sum 0; sum of squares 1800 = 60 * 30; mean |f| 9/4.
    Prediction: all hold, distribution as CRY-053.
C3. First return of each root to its own E8 part: after r = 30/gcd(30, f) ticks, at frame offset
    f/gcd(30, f). Prediction: offset +-1 for 182 roots, +-2 for 30 (f = +-4), 0 for 28.
    The 30 roots with f = +1 form exactly one ring of the tick. Prediction: yes.
C4. "Every root one frame a day": by hand, no linear map that sends roots to roots moves every root
    up one frame (r and -r move by opposite amounts). Check numerically on the day: sum of f is 0.
C5. The four-arm word R (CRY-123's hub_chain) on the whole stack. Predictions (by hand, before
    computing): R is an involution (R^2 = 1), its linear part is -1 on the span of the four arms and
    +1 across it; it moves a root x by 2<x,h> frames (-4,-2,0,2,4 with counts 1,56,126,56,1);
    the eight-mirror word (arms of h, then arms of -h) is the shift by 4h (square 32).
C6. 120 in E9. Predictions: (a) no element of W(E9) has period (order of its E8 part) 120: an
    element of GL_8(Z) of order n needs cyclotomic factors of total degree at least the least sum
    of phi over prime powers of n, and for 120 that is phi(8)+phi(3)+phi(5) = 10 > 8; (b) the sum of
    the squared marks of affine E8 is 120 = 4 * 30, and the day's square is a quarter of it; for
    the other affine ADE types sum m^2 / h is not 4. (c) The day's translation square |b|^2 equals
    h only for E8 (to check on all affine ADE: compute c^h).
C7. E12's four days D_j = (eight node mirrors, then the mirror in delta_j - theta)^30, delta_1 =
    delta, delta_{j+1} = delta_j + alpha_{9+j}: each an Eichler transformation with the same b and
    its own delta_j (CRY-552). Prediction: holds; the four delta_j are null, pair to -1 in pairs.

## Results (frames.py, output in out.txt; under a second of run time)

C1. Held. 240 roots, $\alpha + n\delta$ of square 2 for every $n$; $\delta$ null and in the kernel.
C2. Held, in all three orders tried (out from the hub; bipartite F then G; tower numbering then
    closing): $T_9^{30}$ is a pure translation; frames a day $f$ over the 240:
    $-6..6$ with counts 5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5 (CRY-053 reproduced);
    $\sum f = 0$, $\sum f^2 = 1800 = 60\cdot 30$, mean $|f| = 9/4$. One tick moves frames by
    $-2,-1,0,1,2$ with counts 1, 56, 126, 56, 1 (only the closing mirror counts; CRY-252).
C3. Held. First return of a root to its own E8 part: offsets $\pm1$ for 91 + 91 = 182 roots,
    $\pm 2$ for 15 + 15 = 30 (exactly the $f = \pm 4$), 0 for the 28 at rest; ring lengths
    2:2, 3:6, 5:30, 6:12, 10:40, 15:90, 30:60, as $30/\gcd(30,f)$ for every moving root (the
    28 'exceptions' the script prints are exactly the 28 at rest, where the formula is not meant:
    they come round in 2, 3, 5 ticks at the same frame). The 30 roots with $f = +1$ are exactly one
    ring of the tick. By algebra: $T^r\alpha = \alpha + c\delta$ and $T\delta = \delta$ give
    $\gcd(30,f)\,c = f$.
C4. By hand, exact: a linear map sending roots to roots sends $-r$ to minus the image of $r$, so if
    $r$ moves up $k$ frames, $-r$ moves down $k$; no linear map (no word in mirrors, at any rung)
    moves every root one frame up. Under the day $\sum f = 0$ (C2).
C5. Held, every prediction. Four arms of $\theta$ found by search (listed in out.txt). $R$ sends
    $\theta$ at frame 0 to $-\theta + 4\delta$; $R^2 = 1$; frame change $2\langle x,\theta\rangle$,
    counts 1, 56, 126, 56, 1 at $-4,-2,0,2,4$; arms of $-\theta$ after arms of $\theta$ = the shift
    by $4\theta$ (square 32); $\theta$ back at itself 8 frames up.
C6. Held. (a) Orders allowed in $GL_8(\mathbb Z)$ by cyclotomic degree, below 200:
    1-10, 12, 14, 15, 16, 18, 20, 21, 24, 28, 30, 36, 40, 42, 60; 120 needs degree 10. So no
    element of $W(E_9)$ has an E8 part of order 120. (60 is not excluded by this argument; whether
    $W(E_8)$ has an element of order 60 was not checked.) (b) $\sum m_i^2 = 120$ for affine E8 and
    $\sum m_i = 30$. Across affine ADE, $\sum m^2/h$ is 1 (A), 4/3, 3/2, 8/5, 12/7 (D4, D5, D6, D8),
    2 (E6), 8/3 (E7), 4 (E8): 4 only for E8. (c) The first pure translation in the powers of the
    affine Coxeter element comes at $c^k$ with $k$ the lcm of the Coxeter numbers of the finite
    diagram's arms (A2..A7: $n$; D4: 2; D5: 6; D6: 4; D8: 6; E6: 6; E7: 12; E8: 30); only for E8
    is that $k$ equal to $h$, and only for E8 is $|b|^2 = h$ (A5: $|b|^2 = 30$ but $h = 6$).
    Not predicted: $\sum m^2 / |b|^2 = 4$ also for D4, D6, D8, E6, E7 (not for D5, A).
C7. Held. $\delta_j\cdot\delta_k = -1$ ($j\ne k$), $\delta_j^2 = 0$. With the eight node mirrors out
    from the hub, then the mirror in $\delta_j - \theta$, each $D_j = T_j^{30}$ is
    $x \mapsto x - \langle x,b\rangle\delta_j + \langle x,\delta_j\rangle b - 15\langle x,\delta_j\rangle\delta_j$
    on all twelve simple roots, with the same $b = (3,6,8,15,10,6,3,1)$, $|b|^2 = 30$ (this order's
    day; CRY-552's $b$ is another order's, same orbit).
C8 (added after C1-C7, prediction: H changes non-uniformly). Principal height
    $H = \sum$ of the nine coefficients $= 30n + \mathrm{ht}(\alpha)$, $|\mathrm{ht}| \le 29$;
    mark-weighted count $S = 120n + S_8(\alpha)$, $|S_8|\le 119$ (CRY-259's count). One tick changes
    $H$ by a spread of values (-10..10 out from the hub, -7..7 bipartite), not by a constant: the
    principal grading is a grading of the algebra, not a step of the tick. The day vectors
    (1,0,0,3,0,2,0,1) and (3,6,8,15,10,6,3,1) and the hub coweight (10,15,20,30,24,18,12,6) all have
    square 30.

## Slips

None in numbers. In C3 the script's 'exceptions' counter also counted the 28 at rest (formula
$30/\gcd(30,0) = 1$ not meant for them); read off and stated above.

## Limits

Exact but finite checks; no Lean. Three orders of the nine mirrors (not all 256; CRY-244, CRY-255
have all 256 for the distribution). C6a is a bound on $GL_8(\mathbb Z)$, not an enumeration of
$W(E_8)$'s element orders. C7 checks one order of the eight node mirrors.
