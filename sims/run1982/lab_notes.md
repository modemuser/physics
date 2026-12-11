# Run 1982: what is still by hand in the masses, looked for in the algebra (the kept sector, the joining pair)

Files: predictions.md (closed before computing), run.py, out.txt, draft_record.json. Exact (integers, Fractions, sympy; the sector eigenvalues in Gaussian rationals; the 256-sign search
screened in complex floats, hits then identified by exact word/sign). Tick's-frame labels, standard order, one colour, standard bracket sign. About 25 s. No record, no commit, no Lean.
Preamble (Lift, Tits' lift, sector_basis, tables) is run 1979's (1968's, 1966's), copied.

## Searched first
registry find "lifted mirror sector", "joining pair half day"; seen "kept sector opposite", "half day reflection weak root": CRY-1632, 1698, 1704, 1711, 1733, 1742, 1743 are the relevant ones.
Not on file: any list of which named elements carry a lifted mirror to its inverse; the 16 sign choices (1698 had the 4 uniform ones); the unkept 5 x 5 table. `ls sims/run1982`: free.

## Tested (labels: tick's own throughout; "older labels" not used)
1. Orders and commutation of the lifts n_14, n_23, h2 (Tits lift of the reflection in u2), C4 = lift of s_theta s_8 s_7, the lifted tick (nine lifts in the standard order), W^6, W^15, the turn of three, R.
2. g n g^-1 against n, n^-1; where g sends the kept states; sign elements.
3. The group generated (sympy, 480 signed points); a word search (<= 3 letters x 256 sign elements) for eigenvectors among the ten sector vectors; the table in the full sector basis; 16 sign choices x ten joining pairs; the unkept 5 x 5.
4. The ten joining roots L0[p] under named matrices, orbits, conjugates of C4, words <= 3 over 20 letters.
5. Up, down, lepton, neutral at J = 1X and 2X.

## Results (STRUCTURE unless said)
1. Orders on the 248 (= on the 240 root vectors): n_14, n_23, h2: 4 (2 on roots); lifted C4: 8 (4 on roots; C4^4 = -1 on the 128 matter roots, +1 on the 112); lifted tick 30; W^6: 5; turn of three: 3; R = n_14 n_23: 4.
   The lifted W^15 has order 2 and differs from the Tits lift h2 by a sign element (-1 on 128 roots): two lifts of one half day. Commuting as lifts: n_14, n_23, h2, W^15, R all commute; n_23 commutes with C4, n_14 does not;
   h2 commutes with W^6 and the turn of three, not with C4 (nor the tick, as lifts; on roots it does); the tick commutes with W^6 and W^15; C4 commutes with none of the others except n_23.
2. n -> g n g^-1: h2, W^15, R: n (both mirrors; they keep the sectors; h2 sends Q(2/3) in +i to Q(-1/3) in +i: the other member of the doublet, same sector). C4, C4^-1, C4^2 (n_14 only), the tick, W^6, the turn of three:
   a different element (neither n nor n^-1, nor up to sign), so they do not act on the sectors. NO named element of the five carries +i to -i. The sign elements (squares of lifted mirrors, torus elements of order 2, -1 on 112 roots)
   do: (12)^2, (13)^2, (24)^2, (34)^2 invert n_14 and n_23; (1X)^2, (4X)^2 invert n_14 only; (2X)^2, (3X)^2 invert n_23 only; (14)^2, (23)^2, C4^4, h2^2 invert neither. Every Q, u^c, d, e state keeps its place and kind and goes to the opposite sector.
   So (Q: +i, u^c: -i) and (Q: -i, u^c: +i) are exchanged by a named sign element, and (s14, s23) = (+i,+i), (+i,-i), (-i,+i), (-i,-i) are one orbit of them. This keeps oppositeness.
3. The five generators generate W(E8) on the roots (696 729 600) with all 256 sign elements: 178 362 777 600 signed elements; not enumerable; searched words <= 3 (484 distinct elements) x 256 sign elements (13312 kept the supports of >= 4 sector vectors).
   PROOF-sized remark: a signed permutation is an integer matrix, its eigenspaces for the real eigenvalues 1, -1 are closed under complex conjugation, the sector vectors E_r +- i c E_w are conjugate to each other:
   no element of the group has a FIXED space (or -1 space) holding exactly one sector of a split pair. Only eigenvalue +-i can, and the only elements doing it on {Q:s, u^c:-s} are n_14^+-1 n_23^+-1 times a sign element (32 each): the mirrors themselves.
   Selection rule (3c, exact): when the joining field is fixed by both lifted mirrors (a on {1,4}, b on {2,3}) the table in the full sector basis couples only (lambda, lambda^-1): (i,1;-i,1), (1,i;1,-i) and their conjugates.
   A v on J not fixed by the mirrors (J = 1X, 4X, 2X, 3X, 12, ...) adds couplings of the X state (1,1) with +-i (class C) or between the two mirrors (class B).
   16 sign choices (3d, a=2, b=3, v=5): rank 3 at J in {1X, 4X, 2X, 3X} exactly for (s14, s23; t14, t23) = (i,i;-i,-i), (i,-i;-i,i), (-i,i;i,-i), (-i,-i;i,i): opposite ON EACH mirror, absolute signs free. At J = 1X, 4X rank 3 needs only t23 = -s23,
   at J = 2X, 3X only t14 = -s14. Equal sectors on both: rank <= 2 at every J (0 at the mirror pairs). Class A (J = 14, 23) never reaches 3, class B never.
   The unkept table (all five Q, all five u^c, 3e): rank 4, mass^2 = x (x - b^2)^2 (x - a^2 - v^2)^2 at J = 1X (x (x - a^2)^2 (x - b^2 - v^2)^2 at 2X): two doubled values. The kept 3 x 3 is (x - b^2)(x^2 - (a^2 + v^2) x + v^4/4):
   keeping a sector turns the doubled pair into three different masses.
4. Pairs. R: orbits {1X,4X}, {2X,3X}, fixes {14}, {23}. W^6: two orbits of five: neighbours of the pentagon 1 2 3 4 X: {12, 23, 34, 4X, 1X}; non-neighbours {13, 24, 3X, 14, 2X}; fixes none; W^10 fixes all ten (neutral roots lie in the ring of three).
   The turn of three (run 1966's: places (1 2 3), 4 and X fixed): orbits {12,23,13}, {14,24,34}, {1X,2X,3X}, {4X}: fixes only {4,X}. C4 fixes {1,4} only; C4^2 fixes {1,4}, {2,X}, {3,X} (with sign +1 on the lift);
   W^k C4 W^-k: k = 6 fixes only {2,X}, k = 24 only {3,X}, k = 15 and 5: {2,X}, {3,X}; k = 12: {1,3}; k = 18: {2,4}. Words <= 3 (1383 distinct elements over C4, W, W^15, P3, R, the ten mirror reflections):
   fixed set exactly {14}: 83; {1X}: 8 (e.g. s23 s24); {4X}: 10 (P3); {2X}: 14 (P3 R, C4 C4 s13); {3X}: 14; {2X,3X}: 6 (C4 s1X C4); {1X,4X}: none.
   What this gives: the frame's own C4 fixes the pair {1,4}, which lies in the same W^6 orbit (the non-neighbours) as {2,X} and {3,X}; C4^2 fixes {1,4}, {2,X}, {3,X}. That favours the class {2X,3X}, never one pair: a single pair only by conjugating C4 by a power of W^6 or composing
   with the places' permutations (any pair then: a 3-cycle of places fixes the complementary pair, trivially). The turn of three fixes {4,X} (class {1X,4X}), so named elements split between the two classes.
5. Classes (kept sector, exact): {2,X} against {1,X}: up (x - A^2)(x^2 - (B^2 + v^2) x + v^4/4) with A = the amount on the mirror pair sharing a place with J: 1X: A = a (pair {1,4}), B = b; 2X: A = b, B = a: the two exchanged.
   Down = lepton = (x - a^2)(x - b^2)(x - a^2 - b^2 - v^2/2) in both (symmetric). Neutral: 6 x 4 table of rank 3, one kept member without a term: {2,3} at 1X, {1,4} at 2X. All four opposite-sector choices give the same polynomials. Same as run 1979's printed forms.

## Predictions that FAILED
- P1/P2: h2 does not commute with neither mirror: it (and the lifted W^15 and R) commutes with both. Expected "neither" for h2; it is "n".
- P3: the group is not tens of thousands to millions: it is all of the signed W(E8), 1.8e11.
- P4: "never one pair from one element": one pair is fixed by W^6 C4 W^-6 ({2,X}), by P3 ({4,X}), by s23 s24 ({1,X}). (The first is C4 turned along the pentagon, the others trivial.)
- Held: orders; no element picking a sector in a fixed space; W^6 two orbits; C4 / W^15-conjugate fix sets; item 5.
- Not predicted: the unkept table's doubling; opposite is only needed on the mirror J does not touch; sign elements exchange all four absolute choices.

## Slips / limits
- The J = 14 and 23 lines of 3c use the replacement phi[J] = v of run 1979 (v replaces a or b), as there.
- The search is words <= 3 times the sign elements, not the whole group (too big); the "no fixed space" statement is the integer-matrix argument, not a search. Eigenvalue screening used floats (1e-9); every printed hit has the same word shape.
- Fixed-joining-root statements are on the Weyl group (roots); the lifts fix those roots with sign +1 for C4 on {1,4}, C4^2 on {1,4},{2,X},{3,X}, the turn of three on {4,X} (checked).
- Sector eigenvalues of the mirrors n^2 = -1 states only; one colour; the older labels not used. No Lean; whether the keeping is a rule of the meeting is not touched.

## New relative to which record
CRY-1698 (opposite rank 3, equal rank 0; four uniform choices; nothing tells +i from -i): now also the 16 choices (opposite on each mirror; the absolute signs are an orbit of named sign elements), the selection rule, the real-fixed-space argument, the doubled unkept table.
CRY-1742/1743: the frame's pairs and the half day: h2 commutes with the mirrors, so it neither picks nor exchanges the sector; the joining class by C4^2 and W^6. CRY-1704: the mirrors identification itself unchanged.

## Verdict for the things by hand
Given by a named object: the relative sign (Q against u^c opposite) as a selection rule for fields the mirrors fix (an exact computed statement, plus a one-line argument B(n psi, n psi') = B(psi, psi')); the absolute sign as a symmetry (named sign elements, complex conjugation).
Narrowed: the pair holding X to a class of two: {2X,3X} by C4 and the tick's five-cycle, {4X} by the turn of three. Untouched: that a sector is kept at all (only seen that unkept gives doubled masses), and which class.
