# run2155: do E12's four null links map onto b, u2 and the plane of thirds? (9 Dec)

One exploratory run to a brief. Question (9 Dec): the tick keeps in E8 a four-space V4 = b + u2 + plane of thirds
(1 + 1 + 2) whose form is positive; E12's complement M has the form of signature (3,1) and four null links. Do the links
map onto b, u2 and the plane in a way the tick respects, so that M supplies time's sign and V4 the clocks?

Words: chronon, pixel, the plate, tick, day. W = the tick on E8 (standard order of `src/python/physics/`), b = (3,6,8,15,10,6,3,1) the
day vector (|b|² = 30), u2 = (1,2,2,3,2,2,1,1) (|u2|² = 2, W u2 = -u2), P_1, P_2, P_3, P_5 the tick's projectors (run
2154), f = <a, b>, σ = <a, u2>, a_3 = P_3 a. M: links n_1..n_4, n_i·n_i = 0, n_i·n_j = -1 (form 1 - J), τ = n_1+n_2+n_3+n_4
(τ·τ = -12), δ' = n_1-n_2+n_3-n_4 (4), T(x) = sum of link coordinates, space parts s_i = (1/2)(±1,±1,±1). ω a primitive
cube root of one. Kinds: **[exact]** integers / rationals / sympy algebraic numbers, every case enumerated or an exact
identity; **[by hand]**; **[reading]**. Floats appear only where roots of a polynomial are displayed.
Nothing outside `sims/run2155/` was edited (run 2154's `common.py` is imported read-only); no record filed; nothing
committed. Compute: 3 seconds.

## Searched first (before any script)
`registry.py find` and `seen.py`, word sets: "invariant form tick signature"; "isometry order six links"; "intertwine
tick links"; "still five four links"; "W_12 eigenspace projection"; "tetrahedron opposite" (all six: 0 records, 0 lines);
then shorter: "null links" (76 records), "tetrahedron" (52), "still five" (8), "plane thirds" (0), "characteristic
polynomial E12" (0), "signature" (75). Read: lab notes of runs 2154, 2139, 2150 (head), 2142 (the W_12 section); CRY-531,
CRY-975, CRY-1017, CRY-1078, CRY-1835 by their texts.
- On file: the four null links and 1 - J (CRY-531, Lean); signature (3,1) (CRY-130); the still five with W of type (3,2)
  and b = (2,2,2,-3,-3) (CRY-975, CRY-1017, CRY-1078 in Lean); the tick's eigenspaces (CRY-973); D4 and run 2154's Φ on
  τ and δ' (CRY-1835); W_12's polynomial and K with Gram ((8,4),(4,8)) (runs 2142, 2150); CRY-533 (the old walk uses both
  tetrahedra).
- Not found: any form on V4 other than E8's own; any isometry of M with the tick's spectrum; any map between the links
  and the still five; where K sits in E8 and in M; the polynomial of W_12 as a deformation.

## Tested
Parts A to E of the brief. `common.py`, `run.py` (parts A to E and a part 2 added after the first look), `run.out`,
`results.json`, `make_dashboard.py`, `dashboard.html`.

## Predicted
`predictions.md`, before any script: the coordinator's N1 to N5 (verbatim), mine P1 to P12 (by hand first).

## Results

### A. Forms on V4 kept by the tick [exact]
Solving Wᵀ S W = S on V4 (basis b, u2, two roots r1, r2 of the plane's A2): exactly three constants,

    q = c1 |P_1 x|² + c2 |P_2 x|² + c3 |P_3 x|²          (all invariant bilinear forms: 4, the fourth antisymmetric on the plane).

Signature (3,1) in **two** ways: c1 < 0 < c2, c3 (b time-like) or c2 < 0 < c1, c3 (u2 time-like). c3 < 0 gives two or
more minus signs. [Trivial: three inequivalent parts, a turn by a third on a plane commutes only with scalars among
symmetric maps.]

### B. Isometries of (M ⊗ Q, 1 - J) with spectrum 1, -1, ω, ω̄ [exact]
- **Two families.** The turned plane must be positive, so of the fixed vector v1 and the reversed vector v2 one is
  time-like: (a) v1 time-like, v2 space-like; (b) v1 space-like, v2 time-like. For orthogonal rational v1, v2 a rational
  g exists exactly when

      q_M(v1) q_M(v2) = - (a rational square)          (then the plane has determinant 3 × square)   [by hand, and built in `g_from`]

- **Permutations of links and -1 (48 maps): none.** (3-cycles have 1 twice, 4-cycles have ±i.) The 4-cycles (1234) and
  (1432), the plate's link order, have τ fixed and δ' reversed and polynomial x⁴ - 1: **a quarter turn where the tick
  has a third**.
- **With τ fixed** (family a): the axis a (space coordinates) needs a·a = 3k². Up to 7: (1,1,1), (1,1,5), (1,5,7): the
  cube diagonals and others; **never a cube edge**. For the diagonal of link 1 (v2 = 4n_1 - τ = 3n_1 - n_2 - n_3 - n_4,
  norm 12), 8 maps in all (4 links × 2 senses):

      g_τ:   n_1 → τ/2 - n_1,      n_k → n_k' + (3n_1 - n_2 - n_3 - n_4)/6     (k' the next of 2, 3, 4)

  rational, **not integer**, not a permutation. It is (the mirror across the plane perpendicular to s_1) × (a third turn
  about s_1). **It does not send the tetrahedron to the opposite one**: only n_1 goes to its opposite corner; the other
  three go to space parts (-1/6, -1/6, 5/6) and its turns, which are not cube corners. Its ring of six is
  n_2, g n_2, n_3, g n_3, n_4, g n_4 (links on every second step).
- **The map that does send the tetrahedron to the opposite one** (space inversion × a third turn, the cube's S6, 8 of
  them) has polynomial (x-1)(x+1)(x²-x+1): sixth roots, not the tick's. **Minus it is the tick's spectrum with τ
  reversed**: the 8 maps n_i → n_σ(i) - τ/2 (σ a 3-cycle; space parts permuted, T reversed) are family (b), fixed vector
  a cube diagonal. In V4 they correspond to u2 time-like and b the axis.
- **The plate's drift axis δ' (a cube edge)**: not with τ fixed (-12 × 4 = -48 is not minus a square: it needs √3). It
  IS the reversed axis of a rational g with another fixed vector, e.g. v1 = (-1, 1, 3, 1) or (3, 1, -1, 1) (norm -4,
  T = 4, a frame moving at (speed/light)² = 2/3); entries in halves, not integer.
- **Lattice automorphisms with the spectrum exist.** Search: all integer isometries whose images of the links have
  coordinates within ±4: 2,832; with the spectrum 80; by (norm of fixed, norm of reversed) of the primitive vectors:
  (-2, 2): 12, (-6, 6): 32, (2, -2): 36 (the last is family b). None fixes or reverses τ; none permutes the links.

      g_5 = (3-cycle of links 1, 2, 3) × (mirror in n_1+n_2+n_3-2n_4):   n_1 → n_2 → n_3 → n_1,   n_4 → n_1+n_2+n_3-n_4
            fixed n_1+n_2+n_3 (norm -6; T = 3, space -s_4: a frame moving along link 4's direction at 1/3 of light),
            reversed n_1+n_2+n_3-2n_4 (norm 6), plane = differences of links 1, 2, 3 (pure space, perpendicular to s_4).
      g_Z = (n_1 ↔ n_2) × (third turn of the A2 orthogonal to n_1, n_2):   n_3 → 2n_1+2n_2-n_4,   n_4 → n_1+n_2+n_3-n_4
            fixed n_1+n_2 (norm -2), reversed n_1-n_2 (norm 2, space part (0,1,1), a face diagonal). M = U + A2.

  So the three reversed axes met are a cube edge (the plate's quarter turn), a face diagonal (g_Z) and a cube diagonal
  (g_τ, g_5). [reading of the exact list]

### C. The maps Φ with Φ g = W Φ [exact]
- For each g the intertwiners are a **4-dimensional** rational space: a scale λ1 on v1 → b, a scale λ2 on v2 → u2, and
  a number z = x + yω on the plane. **Every invertible one is an isometry from (M, 1 - J) onto (V4, q) for exactly one
  q**:

      c1 = q_M(v1) / (30 λ1²),     c2 = q_M(v2) / (2 λ2²),     c3 = (plane's scale) / |z|²

  So b is time-like exactly when g's fixed vector is. **[Trivial: Schur.]** In that sense time's sign always comes over
  from M, and **the constants are not unique**: c1 is fixed only up to squares within a class of g, and the classes
  differ: -12/30, -6/30, -2/30, -4/30 times squares for g_τ, g_5, g_Z, g_δ'.
- **Φ_5 (the still five).** The five weights of the still A4 (checked: Gram 1 - J/5, differences = the 20 still roots,
  the tick permutes them (c_1 c_2 c_3)(c_4 c_5)):

      c_k = b/15 - w_k (k = 1, 2, 3; w_k the weights of the plane's A2 in the class of θ_3),    c_4, c_5 = -b/10 ± u2/2
      b = 5 (c_1 + c_2 + c_3),     u2 = c_4 - c_5

  Under q = c1|P_1|² + c2|P_2|² + c3|P_3|² all five are null exactly when c2 = -3c1/5, c3 = -c1/5; at
  **(c1, c2, c3) = (-5, 3, 1)**: c_k·c_l = -1, c_k·c_4 = c_k·c_5 = +1, c_4·c_5 = -3. So **c_1, c_2, c_3, -c_4 are four
  null vectors with mutual product -1: the Gram of the four links.**

      Φ_5:  n_1, n_2, n_3 → c_1, c_2, c_3,     n_4 → -c_4,     Φ_5 g_5 = W Φ_5,     Φ_5 (n_1+n_2+n_3-n_4) = -c_5

  an isometry for q = -5|P_1|² + 3|P_2|² + |P_3|², and **a bijection of lattices M → P_V4(Λ)** (E8's lattice projected on
  V4 = the dual of the still A4; index 1; 5Φ_5 maps into the still A4 itself). The three links the automorphism turns
  are the three objects the tick cycles; the fourth link and its mirror image are minus the two objects it exchanges.
  All five cannot be links (five null vectors with mutual product -1 need five dimensions: det(1 - J) = -4 at 5 × 5).
  Pulled back by Φ_5: b ↔ 5(n_1+n_2+n_3); u2 ↔ n_1+n_2+n_3-2n_4; the five places (V4 part -b/5) ↔ -(n_1+n_2+n_3);
  the six added places (c_5 - c_k and c_4 - c_k) ↔ six lattice vectors of norm -2 (minus a sum of two null vectors:
  -(n_k + n_4) and -(n_k + g n_4)); the grade vectors (b ± u2)/2 ↔ (3,3,3,-1), (2,2,2,1);
  **P_V4 θ = -(c_j + c_5) ↔ n_i + n_l - n_4, a lattice vector of norm 2.**
- **Φ_Z (into E8's own lattice).** n_1, n_2 → (b ± u2)/2, the two grade vectors of run 2153 (lattice vectors of E8-norm
  8, which the tick exchanges); n_3, n_4 → b + r, b + r' (r, r' roots of the plane at 60°). An isometry for
  **q = -(1/15)|P_1|² + |P_2|² + |P_3|²**; maps M into Λ ∩ V4 (the still A4) with index 3. 12 such maps (sign of u2, six
  turns). Φ_Z(τ) = 3b + r + r', not along b.
- **Φ_τ (τ's own frame).** With g_τ: Φ_τ(τ) = 2b/15, Φ_τ(4n_1 - τ) = -6 u2, weights to weights:

      n_1 → b/30 - 3u2/2,     n_k → b/30 + u2/2 + w   (k = 2, 3, 4):   Φ_τ(n_3) = P_V4 θ,   Φ_τ(g_τ^j n_3) = P_V4 W^j θ

  an isometry for **q = -(45/2)|P_1|² + (1/6)|P_2|² + |P_3|²**. It is the generator of the intertwiners of g_τ into the
  dual of Zb + A1 + A2; not into P_V4(Λ) (3Φ_τ is). **Against run 2154's Φ**: Φ_τ(τ) = 2b/15 exactly, and
  Φ_τ(δ') = -2u2 + 2w: run 2154's value in its b and u2 parts, plus a vector of the plane of thirds (norm 8/3). For all
  240 roots Φ_τ carries the plate's 60-tick hop (f/2)τ - (15σ/2)δ' onto twice D4's day **in the b and u2 parts**, and
  onto -15σ w in the plane (not D4's 20 a_3). [By construction: both normalisations say a hop is one bit along θ.]
  Variant Φ_places: links 2, 3, 4 → the three added places of a set (the ring of six → the six added places),
  q = (-9/10, 1/6, 1), n_1 → -b/6 + 3u2/2, not a lattice vector.
- **Run 2154's Φ on both τ and δ' exactly**: no invertible rational intertwiner for any g tried (the solution kills the
  plane, rank 2); it needs τ fixed and δ' reversed, i.e. √3. Over Q(√3) it exists (a third turn about the cube edge),
  with (c1, c2, c3) = (-45/2, 1/2, 2/μ²), μ the free scale on the plane.
- **All three demands at once: no.** Isometry is automatic; lattice to lattice holds for Φ_5 and Φ_Z (fixed vector not
  τ); agreement with run 2154 on τ holds only for g_τ's maps (not integer), on δ' only in the b and u2 parts. Free
  constants after each choice: none for Φ_5 and Φ_Z up to the sign of u2, a sixth turn and which links; λ1, λ2, z for
  the bare question.

### D. E12's own tick [exact; root positions displayed in floats]
- det(x - W_12) = (x² + x + 1)(x¹⁰ - x⁸ - x⁵ - x² + 1), the ten irreducible over Q, values -1 at x = 1 and +1 at x = -1:
  **no eigenvalue 1 or -1; W_12 keeps no vector and reverses none.** Real roots 1.26123..., 0.79287...; the other eight
  on the unit circle at 0.1383, 0.2399, 0.3912, 0.4553 of a turn and their conjugates. Neither E8 nor M is kept.
- Intertwiners Φ W_12 = W Φ from E12 to V4: a 2-dimensional space, all with image in the plane of thirds (rank 2).
  [Trivial given the factorisation.] The 4 × 4 block of W_12 on M alone is not an isometry (x⁴ - x³ - x² - x - 1).
- **K = ker(W_12² + W_12 + 1)** has basis (0,0,1,0,-1,0,0,-1 | 0,-1,1,0), (3,3,5,6,4,3,3,1 | 1,-1,0,1), Gram ((8,4),(4,8)).
  **Its E8 part is the tick's plane of thirds exactly** (P_3 K_E8 = K_E8, no part on b, u2 or the fifths) and W acts on
  it as W_12 does on K. The E8 parts are 3 × weights (norm 6, Gram ((6,3),(3,6)), in the A2 root lattice); **the M parts
  are roots of the A2 orthogonal to links 1 and 4** (norm 2, Gram ((2,1),(1,2)); contains n_3 - n_2 and
  n_1 - n_2 + n_4, the latter with T = 1: the plane of a g_Z-type turn with the pair (n_1, n_4), not a plane of pure
  space for τ). 6 + 2 = 8. Read as a map on the plane, K pairs a root of M with a vector of norm 6: c3 = 1/3, where
  Φ_5, Φ_Z, Φ_τ all have c3 = 1.
- **What replaces b and u2.** Weaken the edge between nodes 9 and 10 to s (0 ≤ s ≤ 1):

      det(x - W_12(s)) = (x² + x + 1) [ (x⁴ - 1)(x - 1)(x + 1)(x⁴ + x³ + x² + x + 1)  -  s² x (x⁸ + x⁷ - x⁵ - x⁴ - x³ + x + 1) ]

  (the s² bracket is x times E8's own Coxeter polynomial). **x² + x + 1 is a factor for every s.** At s = 0 the ten is
  [(x-1)(x+1)(x⁴+x³+x²+x+1)] × [x⁴ - 1]: the tick's b, u2 and fifths times the spectrum of a **quarter** turn of four
  links (B). As s grows: the double root 1 (b and the added fixed vector) opens into the real pair (0.961, 1.041 at
  s = 1/4; 0.793, 1.261 at s = 1); the double root -1 (u2 and the added reversed vector) becomes a pair on the circle
  at 0.486 → 0.455 of a turn; the fifths go 0.2 → 0.138 and 0.4 → 0.391; the quarter 0.25 → 0.240. Only the third
  stays. Weakening the edge 8-9 instead: at s = 0 E8's Coxeter polynomial × A4's, and x² + x + 1 is NOT a factor for
  s < 1.

### E. The hop D4 carried to M [exact, all 240 roots]
Per tick the hop is g_t W^(-t-1) θ; its V4 part pulled back is g_t m_t, m_t = Φ⁻¹ P_V4 W^(-t-1) θ, six vectors in turn.
The part of D4 in the fifths (6 a_5) has no image. Per day, for an isometry Φ with constants (c1, c2, c3):

    q(D4 a) = c1 f²/30 + c2 (225/2) σ² + 100 c3 |a_3|²

a function of (f, σ, |a_3|²) [trivial]. With the tick count as time and space read in the frame of g's fixed vector:

    (speed / light)² = σ²/4 + (2/9)(c3/c2) |a_3|²          (light = ±u2: f = 0, σ = ±2, a_3 = 0)

| | Φ_5 | Φ_Z | Φ_τ |
|---|---|---|---|
| (c1, c2, c3) | (-5, 3, 1) | (-1/15, 1, 1) | (-45/2, 1/6, 1) |
| the six step vectors m_t | n_4 - n_k (T = 0) and n_i + n_l - n_4 (T = 1) in turn: lattice vectors of norm 2 | norm 262/225, not lattice | **null**: n_4, n_3, n_2 on odd ticks, the mirror images n_k + (3n_1-n_2-n_3-n_4)/6 on even ticks; T = 1 each |
| positions | **on M's lattice at every tick** (denominator 1) | denominator 15 | denominator 6 |
| light, per day | 15 (n_1+n_2+n_3-2n_4): interval 1350 | 15 (n_1 - n_2): T = 0, space (0,15,15), interval 450 | -(5/2)(4n_1 - τ): T = 0 (T = 0, -1, 0, -1, ... tick by tick), space -10 s_1, interval 75 |
| time-like / stays / space-like | 10 / 20 / 210 | 10 / 20 / 210 | 10 / 20 / 210 |
| faster than light (ticks as time) | none | none | 78 roots |
| (speed/light)² by class (f,σ,|a_3|²) | (1,1,2/3), (5,1,2/3): 97/324; (3,1,0): 1/4; (0,0,2): 4/27; (2,0,2/3), (4,0,2/3): 4/81 | 43/108; 1/4; 4/9; 4/27 | 41/36; 1/4; 8/3; 8/9 |

- **Light (±u2) is space-like for E12's form under every intertwining Φ with b time-like**, since its day's hop has no
  part along b. That is the working rules's 'T = 0' said in M's form: under Φ_Z and Φ_τ T is exactly 0 per day. It is not null.
- **In M's form 210 of the 240 roots are space-like, 10 time-like (the five places and their opposites: only a b
  part), 20 stay (the movers within the five: no V4 part)**, for all three maps. Always space-like for any
  c1 < 0 < c2, c3: the 8 roots with f = 0 (light, the six movers within the three). The others would need |c1| above
  about 375 c2.
- Under Φ_τ every single hop is **null for E12's form** (g_t times a null vector with T = 1; on odd ticks the vector is
  a link); the positions are not lattice points. Under Φ_5 every position is a lattice point of M and every hop is a
  multiple of a difference n_4 - n_k (one link forward, one back: norm 2, space-like).
- Against the working rules's 'Two times' (light 1/2 cube side a tick with T = 0; a body on a link at √3/2 of that): Φ_τ gives
  light T = 0 and |space| = 1/(2√3) cube side a tick along a cube diagonal; Φ_Z gives T = 0 and 1/√2 along a face
  diagonal; the plate (run 2139) 1/2 along a cube edge. The value 1/2 along an edge is reached by an intertwiner only
  over Q(√3) (c2 = 1/2). No class of roots moves at √3/2 of light in any of the three.
- Against run 2139 (per 60 ticks 225σ² - 3f², 114 space-like, 100 time-like, 26 at rest): with Φ_τ per 60 ticks
  -3f² + 75σ² + 400|a_3|²: the same time part, a third of the σ part (cube diagonal against cube edge), and the plane of
  thirds added, which turns the 100 time-like into 10.

### F. Odd things, kept
- **A quarter against a third.** On M the turn that has τ fixed and the plate's drift axis reversed is the 4-cycle of
  links (x⁴ - 1); the tick on V4 is (x-1)(x+1)(x²+x+1). They agree on the 1 and the -1 (which is all run 2154's Φ used)
  and differ in the plane. E12's own tick at s = 0 also carries x⁴ - 1 beside the tick's factors. The obstruction to a
  rational map with both is that 3 is not a square.
- **Edge, face diagonal, cube diagonal**: the reversed axes of the plate's quarter turn, g_Z, and g_τ / g_5.
- **The cube's S6 is minus the tick**: the map sending the tetrahedron to the opposite one corresponds to -W on V4,
  with u2 in time's place and b the axis.
- **Four of the five are four links** at q = (-5, 3, 1); the numbers 5 and 3 are the still five's own (b = 5(c_1+c_2+c_3),
  c_4·c_5 = -3). The three cycled weights alone are three null vectors with product -1 (the count of E11's links).
- The six added places are, through Φ_5, minus sums of two null vectors (norm -2).
- P_V4 θ = -(c_j + c_5): the mirror's root, seen in V4, is minus a sum of one cycled and one exchanged object.
- K joins a root of M to three times a weight of E8's plane: the ratio of norms is 3.
- 2/9 appears as the coefficient 100/450 in (speed/light)² = σ²/4 + (2/9)(c3/c2)|a_3|². Not connected to the angle
  2/9 here; a count, kept.

## Predictions: held or failed
- **N1 held**, both parts: no eigenvalue ±1; only the plane of thirds corresponds; K's E8 part IS the tick's plane.
- **N2 in part.** Such a g exists (held). "Its fixed vector is time-like": one family of two (family b has τ-like
  reversed). "Rational only for a cube diagonal": with τ fixed the axes are a·a = 3k² (cube diagonals, also (1,1,5),
  (1,5,7)); never a cube edge (held). "The plate's drift axis is NOT such an axis": held with τ fixed; **fails without
  that**: δ' is the reversed axis of a rational g whose fixed vector is (3,1,-1,1).
- **N3 FAILED on its main point**: g_τ does not send the tetrahedron to the opposite one (only n_1); the map that does
  has sixth roots. Not a permutation: held. "Not a lattice automorphism": held for g_τ, **failed in general**: g_5 and
  g_Z are lattice automorphisms with the spectrum.
- **N4 held**, with the caveat that it is Schur's lemma: any invertible intertwiner is an isometry for one q, and b is
  time-like iff g's fixed vector is. The free constants are as guessed (two scales, a scale and a turn in the plane).
  "Not all three at once": held (√3).
- **N5 FAILED**: light is space-like (T = 0), not null; 210 roots space-like, 10 time-like, 20 stay, under each of the
  three maps.
- Mine: P1 held. P2 held. P3 held. P4 held (but I had not seen that family b sits in the cube's group with time
  reversed, as minus the S6). P5 held; the class of g_5 (-6, 6) was found by the search, not predicted. P6 held. P7
  held. P8 held (and the b, u2 parts of Φ_τ(δ') equal run 2154's, which I had not predicted). P9 held. **P10 failed in
  spirit**: I said the five are not the links; four of the five with one sign are, at q = (-5, 3, 1). P11 held (both
  guesses; the plane on M's side had no guess). P12 held, except that under Φ_τ 78 roots, not 6, outrun light.

## What is trivial, plainly
- A: three constants. C: that every intertwiner is an isometry for some q, and that q(D4 a) is a function of
  (f, σ, |a_3|²). D: that only the plane of thirds can correspond once the ten is coprime to x² - 1.
- That light is space-like in M's form: its day's hop has no b part.
- Φ_τ(τ) = 2b/15 agreeing with run 2154: both say one hop is one bit along θ, whose b part is b/30.
Not trivial: which g exist over Z (g_5, g_Z); that four of the five weights are four links for one q and that Φ_5 is onto
E8's projected lattice; that the grade vectors are null images of links (Φ_Z); where K sits; the factor x⁴ - 1 at s = 0
and that the third survives every s; the √3 obstruction.

## Slips
- First definition of the five weights had the plane's weights in the wrong class (c_k = b/15 + w_k): the Gram was
  right but the differences were not roots; the check was recorded and not asserted, so a first Φ_5 came out with
  thirds in its pull-backs. Fixed (c_k = b/15 - w_k), now asserted; everything quoted is from the rerun.
- First test of "run 2154's Φ on τ and δ'" accepted rank-2 solutions; now the rank is reported (2: the plane killed).
- By hand before the run I first took the cube's S6 for the tick's spectrum; corrected before `predictions.md` was
  written (P4).
- `results.json`, key B.lattice_automorphisms: the entry "any_with_fixed_vector_along_tau" is computed by a clumsy
  expression; its value (false) was checked against the classes (no norm -12).

## Limits
- Standard order of the nine only. The old labels / the tick's frame are not involved (no labels used).
- Lattice automorphisms: a search in a box (images of links within ±4), not a classification; classes are told apart
  only by the two norms. Rational g: a criterion and examples, an infinite family.
- E: three maps carried, not the family; the fifths' part of D4 (6 a_5) is dropped by every map into V4.
- D: the deformation is one choice of which edge to weaken; root positions along s are floats for display.
- No comparison with measured values of any kind.

## Put-ins and choices
- Inherited: D4 (the hop by the bit along θ as the chronon's frame sees it), run 2139's link order (only where the
  plate is quoted), the standard order.
- Mine: which g to carry (g_τ about link 1, g_5 with link 4 apart, g_Z with the pair (1,2)); the normalisations
  "weights to weights / roots to roots" (c3 = 1), Φ_τ fixed by "a link goes to P_V4 θ", Φ_Z by "n_1 ± n_2 → b, u2",
  Φ_5 by the five weights; reading speeds in the frame of g's fixed vector with the tick count as time; the box of
  the search; the edge 9-10 for the deformation.

## What is new, against what
- Against **CRY-1835 (run 2154)**: its "nothing here supplies a sign" is answered: the tick keeps exactly a
  3-parameter family of forms on V4, two sign patterns are (3,1), and M's form is carried onto one of them by any
  intertwiner; its Φ on τ, δ' is the b, u2 part of Φ_τ and cannot be completed rationally (√3); D4 carried to M per tick.
- Against **CRY-531**: isometries of M of order 6 with the tick's spectrum, among them two classes of lattice
  automorphisms (g_5, g_Z); the 4-cycle of links as the quarter turn with τ fixed and δ' reversed.
- Against **CRY-975 / CRY-1017 / CRY-1078**: the still five's weights in (b, u2, plane) coordinates; the form
  -5|P_1|² + 3|P_2|² + |P_3|² in which all five are null and c_1, c_2, c_3, -c_4 have the links' Gram; Φ_5 onto P_V4(Λ);
  P_V4 θ = -(c_j + c_5); the added places as c_5 - c_k, c_4 - c_k.
- Against **CRY-1812 (run 2139)**: the drift axis as a cube edge is tied to the quarter turn; the tick's own reversed
  axis in τ's frame is a cube diagonal; with the thirds carried, 210 space-like instead of 114.
- Against **CRY-1830 / runs 2142, 2150 (W_12, K)**: K's E8 part is the tick's plane of thirds (3 × weights), its M part
  the A2 orthogonal to links 1 and 4; the ten as a deformation of (x-1)(x+1)Φ_5 × (x⁴ - 1) with x² + x + 1 kept for
  every s. (CRY-1830's own text was not read in full; this is against the lab notes of runs 2142 and 2150.)
- Against **CRY-1834 (run 2153)**: the grade vectors (b ± u2)/2 as images of two null links (Φ_Z); the six added places
  as norm -2 vectors of M (Φ_5).
