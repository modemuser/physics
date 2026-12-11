# run2168: predictions (closed before run.py was written; 9 Dec 2026)

Tested: at E17 = E8 + E8' + Z t (CRY-1902), how the three E8s sit (the first; E8' orthogonal to t; the rational E8''
orthogonal to N on the nine links), what the turn of seventeen reflections does to them, what the 240 vectors of E8'
and of E8'' are in the 126 four-link stages, and how many mutually orthogonal E8s E_n holds for n <= 40.
Why (9 Dec); run 2166's last line asked exactly this.

Searched first (registry.py find, seen.py): 'E17', 'nine links', 'two E8', '126', 'orthogonal E8', 'three E8'.
On file: CRY-1902 (E17 = E8 + E8' + Zt; nine links = nine pixels; 'how the two sit was not worked out'), CRY-1901,
CRY-1903, CRY-1609, CRY-1518, CRY-1757 (c_n; polynomial at 1 is 9 - n), CRY-1759 (returns 9, 13, 18, 25, 38),
CRY-291 (ladder N = 8..40), BOT-247 (our image: two E8s with parallel lines between them), CRY-1776.
NOT on file: E8' against E8''; the turn of E17; the 126 stages; three or more orthogonal E8s; E25, E33 as sums.

Notation: M_17 = Z^9 on the links, <a, b> = sum a_i b_i - A B (A = sum of coefficients). By hand before the run
(these are predictions, to be asserted or refuted by run.py):

P1. E8' = {a in Z^9 : 2(a_1 + a_2) + a_3 + .. + a_9 = 0}; its roots by level A: 44 (A = 0), 42 + 42 (+-1), 35 + 35,
    14 + 14, 7 + 7 (+-4). E8'' = {x in (Z/3)^9, sum 0, all coordinates congruent mod 1}: denominators 3 only;
    E8'' cut M_17 = A8 (index 3). E8' cut E8'' = A6 + A1 (44 roots) exactly, each E8 being A6 + A1 + <14> glued
    (N = 8 nu_0 + 11 t, nu_0 = (7,7,-4^7) in E8', norm 14). <t, N> = -88, <N,N> = -72, <t,t> = -8, so
    cosh(eta) = 88/24 = 11/3, tanh(eta) = 4 sqrt7 / 11: NOT a clean number for the modem's u; no relation expected.
    An isometry E8'' -> E8': the reflection in d = (-2,-2,1^7) (norm 6), which swaps t and N/3; rational, not in
    O(M_17). The boost with the same effect on the time axes does NOT carry E8'' to E8' (guess). So E8' 's roots are
    the edges and triangles reflected in d: 44 edges stay, 28 edges go to the level +-3 roots, 168 triangles to the rest.
    Lattice E8' + E8'': do not know the index; guess it contains M_17 with index 3.
P2. The turn c_17 = (tick in the standard order) then s_10..s_17: s_10..s_17 permute the nine links (a 9-cycle),
    s_9 x = x - <x, n_1>(n_1 + theta) is the only reflection that mixes links with the first E8. So c does NOT keep E8',
    nor t, nor N as a vector (N goes to N + multiple of (n_1 + theta)); infinite order; its polynomial has the factor
    x + 1 (17 odd), a Salem factor, and no other cyclotomic factor (E17 is not a return: CRY-287, CRY-291).
    What passes between the first E8 and the links in a turn: a multiple of theta one way, a multiple of one link the
    other way (CRY-1760's c(a) = W a + g_1(a) n_k). The 9-cycle alone acts on E8'' as A8's Coxeter element, order 9,
    polynomial Phi_3 Phi_9: neither the tick (Phi_1 Phi_2 Phi_3 Phi_5) nor E8's Coxeter element (Phi_30).
    Do not know: whether E8' 's roots are real roots of E17 (then W(E8') sits in W(E17) and E8' can tick by its own
    element; that would be an element OTHER than the turn). Guess: yes.
P3. 126 stages; against one: 1, 20, 60, 40, 5 sharing 4, 3, 2, 1, 0 links; <N_S - N_S', same> = 2(4 - k); each stage's
    twelve steps an A3. E8'': a step is never time-like (space-like -2 or -2/3, or nothing: 21, 70, 35 stages);
    a triple is at rest in the 15 stages disjoint from it with m^2 = 4/27 = (1/9)(4/3), a third of the mass a link has
    in a stage that does not hold it (m^2 = 4/3), space-like elsewhere. A closed four of the first holon, carried by the
    isometry pixels -> links, is a doubled step: at rest in 0 stages (against 35 of 70 under run 2166's pairing at E16).
    E8': level +-1 roots at rest in 15 stages with m^2 = 4/3 (a link's), level +-2 in 1 stage (4/3), level +-3 in 15
    (16/3), level +-4 in 15 (12); and, unlike E16, some roots of E8' are MOVING bodies in some stages
    (e.g. (-1,0|1,1,0^5) on a stage with link 1 and three empty links: m^2 = 4/3, not at rest).
P4. At most floor((n - 1)/8) orthogonal E8s by signature; reached: a new one at n = 17, 25, 33 (41 beyond range):
    E25 = E8^3 + <-16>, E33 = E8^4 + <-24> (by hand: genus of U + A_(n-10) has discriminant form <-(n-9)>; class number
    one assumed). Also expected at E25: E8 + D16+ + <-16> for another time axis. Against 9, 13, 18, 25, 38: only 25
    (and 9 as the stack) coincide; 13, 18, 38 do not. A comparison, not a result.
P5. Reading, expected: E17 is two holons whose only lattice bond is a time-like line; the nine links carry the third
    (rational) E8 of edges and triangles; 'adjacency' is the reflection in d or the sharing of A6 + A1.
Where I do not know: the index relations of E8' + E8''; real-rootness; whether any compression of the turn to E8' is
an isometry (guess: no).
