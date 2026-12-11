# Run 1969: predictions, closed before any computation (6 Dec)

Searched first: `registry.py find` (null link pair opposite; photon light pair of χ; opposite one link null; stabiliser link polarisation)
and `seen.py` (null sum two roots link; emission absorption Compton; "2 n_i"). On file: CRY-1697 (2 n_i is null and label-free, set aside
without a reason), CRY-1631 (free body gives off no light; Compton an identity; 18 angles for light on one link), CRY-1613 (f n_i), CRY-1619
(product -2 between pixels is a translation), CRY-1654 (the opposite has opposite bits), CRY-876 (Weyl pair 3 + 1). Not on file: the two
members of the pair as roots of E12 with their product; the classification of null sums; emission and Compton with k restricted to
multiples of links; the pair under the stabiliser of a link; what one member meets.

Notation: r_1 = alpha + a n_i, r_2 = -alpha + b n_i, c = a + b, p_i = -<v, n_i> = T - f_i for a frame v = sum f_i n_i.
These are by-hand expectations (guides), to be checked by the script.

P1. Both are roots (squared length 2) for every whole a, b; their product is -2 for every a, b: they never meet (-1); they are a root and
    its opposite shifted along the null link. In general a sum of two roots is null iff their product is -2 (|r+s|^2 = 4 + 2<r,s>).
    With E8 parts +-alpha the link parts must be null and mutually perpendicular, hence parallel: one link (or one other null ray such
    as (1,1,1,-1)); on two different links never, unless one coefficient is 0.
P2. The sum c n_i has zero product with everything in E8: all 256 day vectors, the five chi, all label directions. All 240 alpha allowed.
    If a and b are the two day sums, a = f(alpha), b = f(-alpha), the sum is ZERO (guess: this will matter).
P3. Free body, same norm: needs p_i = 0, i.e. T = f_i; no time-like frame has it; some space-like ones do. With v' a frame of the same
    kind: none for the electron (CRY-1631: never e to e). Bound pair (kinds kept, generations free): guess: some solutions exist.
    Compton with k = c n_i, k' = c' n_j: c' = c p_i / (p_j + c), finitely many (divisors of p_i p_j); the angle depends only on the pair
    of links: 1 - cos theta_ij = m^2 / (p_i p_j), at most 6 values per frame (guess 6 for (-6,-5,-4,-3)); the relation holds as an
    identity; v' is not a root's frame of the same kind (guess: none).
P4. Under W(E8) x S_3 (the stabiliser's part that keeps a, b) the 240 pairs are one orbit; the permutation representation is
    1 + 35 + 84 (even under alpha -> -alpha) + 8 + 112 (odd): no piece of dimension 2 or 3. The S_3 of the other links fixes every pair
    (helicity nought as far as this group sees). The affine translations change a and b and keep c: the only invariant is c.
P5. alpha + a n_i meets (product -1) exactly 56 of the 240 roots at E8 for every alpha, a, i, and 56 on its own link. Against beta + d n_j
    on another link the number is 1, 56, 126, 56, 1 for a d = -1, 0, 1, 2, 3 and 0 otherwise. So 'meets nothing' is false at the same
    place and true only against other links with a d <= -2 or >= 4.
