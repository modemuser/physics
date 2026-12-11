# Run 1969: a χ and its opposite on one null link of E12, taken as an object (6 Dec)

Exact (integers, Fractions; `src/python/physics/` read-only). One round. Files: `predictions.md` (closed before computing), `run.py`, `out.txt`,
`draft_record.json`. A lead; the object is not called the photon here.

## Searched first
`registry.py find`: "null link pair opposite", "photon light pair of χ" (0 at half), "opposite one link null" (1173, too wide),
"stabiliser link polarisation"; `seen.py`: "null sum two roots link", "emission absorption compton", "2 n_i" (0). Read: CRY-1631, CRY-1697,
CRY-1613, CRY-1611, CRY-876, CRY-1654, CRY-1655, CRY-1619; `sims/batch28/X2/`, `sims/run1964/` (norm4, dot4, the frame table reused),
`sims/run1965/`. On file: 2 n_i is null and label-free (CRY-1697, set aside with no reason given); a free body gives off no light and
Compton is an identity, 18 angles for light on one link with k' anywhere (CRY-1631); product -2 between pixels is a translation (CRY-1619).
New here, relative to CRY-1697 and CRY-1631: the two members as real roots of E12 and their product; the classification of null sums of
two roots; emission and Compton with BOTH k and k' on links; the pair under the link's stabiliser; what one member meets.

## Tested
r_1 = α + a n_i, r_2 = -α + b n_j in E12 simple-root coordinates, all 240 α, links i, j, a, b in -3..3; charges of c n_i; emission
v → v' + c n_i for all roots' frames and for pairs of bodies with the kinds kept; Compton v + c n_i = v' + c' n_j, all whole solutions
(complete: p_j + c divides p_i p_j); the 240 pairs as a representation; products of one member with roots at E8 and on other links.

## Results (all computed exactly; nothing in Lean)
1. Object. For every α, a, b on one link: |r_1|² = |r_2|² = 2, ⟨r_1, r_2⟩ = -2, r_1 + r_2 = (a + b) n_i, null. Both are real roots
   (α - aδ is a root of E9; s_10, s_11, s_12 permute the links as S_4 and fix E8). They never meet (-1): they are a root and its opposite
   shifted along the link. s_{r1} s_{r2} is a shear: (T - 1)x = -⟨x, r_2⟩s - ⟨x, s⟩r_1, s = r_1 + r_2; (T-1)³ = 0, infinite order
   (for a + b = 0 it is the identity). In general |r + r'|² = 4 + 2⟨r, r'⟩: a sum of two roots is null iff their product is -2. With
   E8 parts ±α the link parts must be null and perpendicular, hence proportional: one link, or one null ray off the links such as
   (1,1,1,-1). On two different links ⟨r_1, r_2⟩ = -2 - ab and |sum|² = -2ab: null only if ab = 0 (one member bare). Other null sums of
   two roots: E8 products -1, 0, 1, 2 with link products -1, -2, -3, -4 (counted in a box; these sums carry an E8 part or are 2α + m).
2. Charges. Each link has product 0 with all 8 simple roots of E8, hence with the day vector of all 256 orders, the five χ, and the
   directions of charge, Y, T_3 (norms 4/3, 5/6, 1/2, both dictionaries) and colour. All 240 α are allowed. But if a and b are the
   members' own day sums, a + b = f(α) + f(-α) = 0 for all 240 in all orders: the sum is the zero vector. A non-zero c is not supplied
   by the day sums (CRY-1613's f n_i is one member's, not the pair's).
3. Emission. ⟨v - c n_i, v - c n_i⟩ = ⟨v, v⟩ + 2c p_i, p_i = T - f_i. Same body after needs p_i = 0: 48 (root, link), all space-like
   (norms 2, 8); among the 182 time-like frames the least |p_i| is 1. (CRY-1631's result, restricted to links: reproduced.) To another
   root's frame: 608 ordered pairs, always c = ±4; never between two electrons in one dictionary. A pair of bodies with both kinds kept
   (old labels, generations free), e or e^c with each quark kind: 16 solutions each (256), always c = ±8, both bodies change, and the
   summed charge, T_3, Y, colour are never all kept. The same two roots in another cyclic alignment: least ⟨k, k⟩ = 12, never light.
   Compton on links: i = j forces c' = c; i ≠ j: c' = c p_i/(p_j + c), 1 - cos θ_ij = m²/(p_i p_j), independent of c; the relation
   1/ω' - 1/ω = (1 - cos θ)/m holds on every solution (0 failures). Angles: 6 per ladder frame (m² = 238: cos = -2/15, -43/195, -4/13,
   -29/90, -5/12, -41/78; m² = 142: -5/66, -11/60, -16/55, -17/54, -43/99, -26/45); 4 for (-6,-4,-2,-4); for (6,6,6,6) and for the
   observer's w the single value -1/3 (the tetrahedron). No forward or small angles: link to link is always a large-angle scattering.
   The scatterings whose v' is again a root's frame: 224 over all time-like frames, every one with c = c' = f_j - f_i (±2, ±4):
   the body's two day sums are exchanged (the mirror in n_i - n_j, a root of E12).
4. Pairs under the link's stabiliser. It contains W(E9) (fixes δ = -n_1) and the S_3 of the other links. The translations send
   (a, b) → (a + ⟨α, β⟩, b - ⟨α, β⟩): c = a + b is the only invariant; for fixed c all (α, a) are one orbit. S_3 fixes every pair; it
   acts on the plane across the link (n_1^⊥ / n_1) as its two-dimensional piece (traces 0, -1), but the pair has no component there.
   As a representation of W(E8) the 240 pairs split 1 + 35 + 84 (even under α ↔ -α) + 8 + 112 (odd), exact (minimal polynomial and
   traces). No piece of dimension 2 or 3. READING: 'two polarisations' would live in the plane across the link; this object does not
   reach it. CRY-876's triplet belongs to the walk's spin, a different object; no relation was computed.
5. One member alone meets 56 of the 240 roots at E8 for every α, a, i, and 56 on its own link for every d. Against β + d n_j on another
   link: 1, 56, 126, 56, 1 for ad = -1, 0, 1, 2, 3; none for ad ≤ -2 (all products ≥ 0) or ad ≥ 4 (all ≤ -2). 'Meets nothing' is false at
   its own place and link for every α and a; it holds only against other links, far along (|ad| large). The null sum c n_i has product 0
   with everything at E8 and on its link, -cd with d n_j, -c p_i ≠ 0 with a time-like body.

## Predictions
Held: P1, P2 (including the zero sum for day-sum coefficients), P4, P5, the free body, the Compton formulas and 6 angles.
Failed: P3's last guess, 'v' is never a root's frame of the same kind': 224 exchange scatterings land on roots' frames (32 by old kind,
184 by tick's-frame kind counted per root). Half right: the bound pair has solutions (guessed), but none keeps the labels (not foreseen),
and c is always ±8.

## Slips
The first pass printed '(T - 1)² = 0' for the shear: false in all of E12 (true on E8 + the link); the line now prints (T - 1)³ = 0.
Section 6 (exchange scatterings, and the four single-link differences between electron-type roots, which mix the two dictionaries) was
added after seeing the first output; it is a follow-up inside the round, not predicted.

## Limits
'Root' means a real root shown by the E9 plus S_4 argument, not a general theorem on norm-2 vectors of E12. The general null-sum table
is counted in a box |a_i| ≤ 2. Frames are in the standard order with old labels unless said. No walk, no speed, no amplitude, no rule
that sends or takes in anything: emission here is addition of vectors only. The stabiliser's full structure (beyond W(E9) × S_3) was
not worked out. 'Polarisation' and 'helicity' are readings.

## Next
(a) The pair's c: what in the machine gives a + b ≠ 0 (a level difference on the stack between where the pair is made and where it
ends?). (b) The exchange scattering as a rule: light c = f_j - f_i on link i out on link j swaps two day sums: test against the 24 orders
of CRY-1631 and the generations. (c) A pair with link parts in the plane across the link (α + a n_i + t, t in n_i^⊥) for two polarisations.
