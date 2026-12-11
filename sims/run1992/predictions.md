# Run 1992: predictions (written before any computation; 7 Dec 2026)

**Tested.** The six-link frame of E14 (run 1990: f_i(a) = <a, C6^-i b>, i = 0..5, chain 5,6,7,8,0, b = m + y) read on
four of its six links, as a body that we know lives on four links (E12). Split: four-link part (T4 = sum over S of f_i,
s4_i = f_i - T4/4, m4^2 = T4^2 - sum_S f_i^2) and remainder on the other two links (f_j, f_l; T_R = f_j + f_l,
m_R^2 = 2 f_j f_l), with the exact identity m6^2 = m4^2 + m_R^2 + 2 T4 T_R. Control: E13, four of five links.

**Searched first** (`registry.py find`: "four of six links", "remainder on two links", "E14 frame on four links",
"frame restricted to four links": 0 records each; `seen.py`: "E14 six links four", "remainder links generations lepton
down": 0 lines). On file and built on: CRY-1734, CRY-1741 (E12 frame), CRY-1745, CRY-1747 (ring of five), CRY-1752
(rings and links), CRY-1754 (run 1990: k = 5, 6). Not on file: a frame read on fewer links than the storey has.

**Predictions** (by hand, before any run).
1. Four-link part against E12. Gram of the six vectors d_i = C6^-i b is |m|^2 + <y, C^-i y> = 25/2 + (35/2, 5/2, -13/2,
   -19/2, -13/2, 5/2) = (30, 15, 6, 3, 6, 15) by lag; E12's is 25 + (5, -1, -3, -1) = (30, 24, 22, 24). So NO choice of
   four links reproduces the E12 frame (all 15 differ in the Gram; same <b,b> = 30 only). Frames are linear in the root,
   so the four-link part is a different linear map E8 -> R^4. I expect the 128-ladder property to be lost for most
   subsets.
2. The key guess: the day sum of a single link, <a, d_i>, sees the generation, because b has day sums -1, -1, -1 on
   alpha_6, alpha_7, alpha_8 (copy 1,2,3,4 -> offsets -1, -2, -3, +6). Only the full sum T6 is generation-blind (run
   1990). So the four-link part's own time T4 and the remainder's T_R = T6 - T4 should BOTH carry a generation term,
   equal and opposite. The remainder tells generations apart unless the two weights coincide; I do not know whether it
   separates all four copies (expect: yes for most of the 15 subsets, with collisions possible for symmetric subsets).
   The size of the generation term: order 1 to 10 (units of days).
3. Lepton against down quark. In the older labels the remainder is a combination of Y, T3, p1+p3 colour, B - L and the
   three generation forms, so it separates lepton from down quark trivially through those charges (a lepton has no
   colour, a different Y), not by anything new. In the tick's labels I do not know; I expect the remainder to depend on
   the place(s) and to differ for L and d^c at the same pair of places.
4. Ring of five. The remainder is not a function of the place only (run 1990: place -> place is not a function for any
   k, own time depends on place at every k). I expect the remainder form to lie mostly outside the span of the five ring
   forms B5_j (its overlap small). No clock.
5. E13, four of five links: remainder is ONE link, f_j = <a, C5^-j b>; it sees the generation by the same argument
   (0 for T5-blind sum). Prediction: the generation term is present; the four-link part there also differs from E12
   (Gram of d_i: 20 + <y,..> = lags (30, 20, 10?, ...) computed, not equal to E12).
6. Four-link part's m4^2 is not (3/4)T4^2 - 5 on any large set.

I do not know: how many of the 15 subsets are equivalent as sets of statistics (the rotation of the chain moves a subset
by C6 and so acts on the roots; I expect 3 classes by the distance of the omitted pair: 1, 2, 3); whether the remainder
separates lepton from down quark at a fixed generation and place beyond charges.
