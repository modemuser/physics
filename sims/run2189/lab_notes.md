# run2189: frames dealt onto the four null links of E12, combined on each link by a product

One exploratory round. Exact integers and
Fractions. Peak memory 108 MB, 2.5 min. Files: predictions.md (written first), run.py, out.txt, results.json.

## Searched first
`registry.py find frames null links product`, `find Weyl product link closes`, `seen.py "geometric product" frames`,
`seen.py Clifford stack`. Read: CRY-830, CRY-1564, CRY-1703, CRY-1705, CRY-1619, CRY-1520, CRY-1611, CRY-123,
CRY-774, CRY-552, CRY-559, CRY-1022, CRY-1929, CRY-1930, CRY-1976, CRY-1977; notes/NUCLEUS.md sections 2-5;
notes/frame-dossier.md section 4. No earlier record combines frames on a link by a product. Closest:
CRY-1022 (one tick per link, a day = Eichler shear along its link), CRY-552/559 (four conjugate days, product
loxodromic), CRY-049/CRY-123 (two mirrors in one root a frame apart = a shift). No quaternion (chi) map of the
E8 roots in src/python/physics/: P3 skipped.

## Construction (stated before computing)
E12 = E8 + L exactly: basis (a_1..a_8, n_1..n_4) is unimodular, Gram diag(C_E8, -(J - I)) (checked; det -3 both).
Frame k goes to link i = k mod 4 at height c = k div 4 + 1 (H0 = 1: the first layer one step up its link; H0 = 0
was also run). A frame with E8 content a is the vector X = a + c n_i, a real root of E12 (norm 2, CRY-1703).
- P1: link i carries W_i = product of the reflections s_(a_k + c_k n_i) (12x12 integer matrices). W_i fixes n_i and
  splits as  W_i x = w_i x + <tau_i, x> n_i  on E8, w_i in W(E8), tau_i in E8.
- P2: Clifford product in Cl(E12) over Q, orthogonal basis: E8 in standard coordinates, f_1, f_2, f_3 (square 1),
  f_0 (square -3), n_i = (f_0 + w_i)/2 with w_i the vertices (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1).

## Results

**A. The product on a null link (P2, P1; exact).**
$$(a + c\,n_i)(a' + c'\,n_i) = a a' + (c' a - c\,a')\,n_i ,$$
the $cc'$ term is gone ($n_i^2 = 0$) but the cross terms survive (A1). On $m$ frames of one link
$$V = a_1 a_2\cdots a_m + B\,n_i = A\,(1 + u\,n_i),\qquad (u\,n_i)^2 = 0,$$
checked as $(V - a_1\cdots a_m)\,n_i = 0$ (A2): an E8 versor times $\exp(u\wedge n_i)$, a null rotation. Its action
$x \mapsto (-1)^m V x \tilde V / (V\tilde V)$ equals the 12x12 product of P1 on all 12 basis vectors (A3; m = 2..8).
Across links $(a + c n_i)(a' + c' n_j)$ keeps $cc'\,n_i n_j = cc'(-1 + n_i\wedge n_j)$ (A4).
So: **Our product makes each link a copy of the stack** — the affine Weyl group of E8 along $n_i$,
$W_i = (w_i, \tau_i) \in W(E8)\ltimes E8$. The four products do not commute (D), the whole product in stack order is
not the product grouped by link, and for the free chain at A = 8 it has infinite order. This is the four stacks of
CRY-830(b), CRY-552, CRY-1022 reached by our route. Textbook in kind (reflections in $a + c\delta$ generate the
affine Weyl group; two of them a step apart are a translation).

**B. Q1, one root.**
- Level reading (a frame = a level of the stack; content = the roots $W^t a$ at the ticks spent there). The 212
  moving roots light all four links and close no link (E8 or E12) at K = 4, 8, 12 frames; $\ell_R(w_i)$ is 4 to 8 per
  link. The 28 roots at rest ($f = 0$) oscillate between two neighbouring levels: they light exactly two links;
  on those, the day's product is the identity of E12 on both for 10 of the 28, on one for 16, on none for 2.
  Over one day a root with $|f| = 1$ visits 3 levels, $|f| = 2$ 3 or 4, $|f| \ge 3$ 4 to 7. **No root lights a
  single link**: the 'light = one link' picture of CRY-1520 does not appear in this reading.
- Tick reading (frame k = the root at tick k): no link closes in E12 at 30, 60, 120 ticks; at 120 ticks the 28 at
  rest close all four links in E8 (to +1), the 212 moving roots none.
- Body reading (frame k = the generation $C_4^{k \bmod 4} a$, one day each, 128 matter roots): each link carries one
  root repeated, so after two layers (8 frames, two days a link) every link closes in E8 and keeps a translation
  $$\tau_i = C_4^i\,a,\qquad |\tau_i|^2 = 2,\qquad \langle \tau_i, b\rangle = f(C_4^i a) = f_i$$
  (checked for all 180 roots with four distinct generations, 720 links). So **the summed body of CRY-1564,
  $V = \sum_i f_i n_i$, is the $b$-component of the product picture**: the product keeps the whole generation root on
  each link, the sum keeps only its pairing with the day vector. With heights set by the stack level instead of the
  layer, the link whose day sum is 0 closes in E12 (64 of 128 roots have one).

**C. Q2 closure (nucleon objects of runs 2175, 2188).**
- S1 free chain (a linked p, n pair alternating, one nucleon a frame): links 0, 2 carry the proton, 1, 3 the
  neutron; all four close in E8 exactly at A = 8, 16, 24, ... (4, 8, 12, ... a kind); never in E12; the leftover
  translation grows, $|\tau_i|^2 = 2, 8, 18, 32$ at A = 8, 16, 24, 32. Same with H0 = 0.
- S2 alphas (a closed four a frame). An alpha's E8 part is $-1$ on the span of its four, $+1$ across ($\ell_R = 4$,
  the shape of CRY-123's four arms). The 30 fours span only 15 four-spaces, two fours each; no two are complementary,
  so $-1$ never occurs; one alpha never closes a link, two close it only if they share a four-space, three never.
  Same four every frame: all links close in E8 at A = 32, 64, 96, ... (8 alphas, 16 a kind); fours in tick order
  (orbit of 10 fours): no closure up to 40 alphas. Never in E12 with H0 = 1 (with H0 = 0 the first layer has no
  link part and the interleaved product is trivially the identity at A = 8, 16: an artefact, the reason H0 = 1).
- S3 one nucleon followed by the tick (frame k = $W^k r$): dealing a ring of ten onto four links sorts the kinds
  (links 0, 2 one kind, 1, 3 the other); no closure up to A = 80 for any of the 20 starting roots.
- S4 free choice, one link, heights 1..m: **no word of m <= 8 nucleon roots is the identity of E12** (meet in
  the middle, all 20^m words). Sanity: with the opposites (the lepton roots) allowed, 40 words of m = 4 close
  ($p, p$ then $-p, -p$: a translation and its inverse). Guess, not shown: the 20 nucleon roots lie in an open
  half-space ($\langle r, \sum h\rangle = 3$ for all 20), so their translations cannot cancel.
- Per kind, closures fall every 4 (S1) or every 16 (S2): 8, 20, 28 occur in S1 only as members of the sequence
  4, 8, 12, 16, 20, 24, 28, ...; 50, 82, 126 never. No magic numbers.

**D. Q3 binding.** Defined before computing: $B = \sum_i (m_i - \ell_R(w_i))$, $m_i$ reflections on link $i$,
$\ell_R(w) = \operatorname{rank}(w - 1)$ the reflection length in W(E8) (Carter): the reflections that cancel.
Since $\ell_R \le 8$, $B \ge A - 32$ and $B/A \to 1$: saturation with a bounded deficit, set by the rank of E8 and
the four links, not by dynamics. S1: a sawtooth of period 8 (B = A at A = 8k, flat for four nucleons, then +2 a
nucleon); S2 period 32; tick order: +1 a nucleon after the first 16. No shell gaps at magic numbers.

## Predictions: held and failed
Held: A1-A4 (A3 after a slip, below), B1, C1, C3, D1, D2, E. B2 held in direction (rest 2 links, moving 4).
Failed: B3's "never closed in E12" fails with stack-level heights (the generation with day sum 0 closes);
C2 in part: no complementary four-spaces exist, so the $-1$ closure never occurs (closure only through a shared
four-space). The brief's "what survives is the product of the E8 parts" is half right: the cross terms survive
as the translation $\tau_i$.

## Slips
- A3 first FAILED: the versor was built $v_1 v_2\cdots v_m$, whose sandwich applies $v_m$ first; P1 applies $v_1$
  first. Rebuilt as $v_m\cdots v_1$: holds.
- The first run put layer 0 at height 0 (no link part): spurious "E12 identity" for alphas at A = 8, 16. Heights now
  start at 1; the H0 = 0 lines are kept in out.txt for comparison.
- The tick-on-fours lookup first used unsorted tuples (KeyError); fixed.
- out.txt's S4 header says "heights 0..m-1"; the code uses heights 1..m (H0 = 1). Label only.

## Limits
One round. The shell-model filling order is not in the code (not tried). Chi as quaternions (P3) not tried.
The order inside a frame is tick order; other orders not scanned. Closure is per link; across links only the
free chain at A = 8 was examined. S4 stops at m = 8. Nothing in Lean.

## What is new, relative to which record
- Relative to CRY-1564 (four days summed on four links): the product version; the sum is its $b$-component,
  $f_i = \langle\tau_i, b\rangle$.
- Relative to CRY-830(b), CRY-552, CRY-1022 (four stacks, one per link): our product construction lands exactly
  on them: each link's product is an element of the affine Weyl group along that link.
- Relative to CRY-1976, CRY-1977 (sums: a line, capacities 16, 40, then 20 a frame): the product gives
  closures only on a period of 8 nucleons (free chain) or 8 alphas, no magic numbers, and a binding that saturates
  by the rank bound; nucleon roots alone never close a link in E12 up to 8 frames.
- Relative to CRY-123 (four arms): an alpha on a link has the same E8 form, $-1$ on a four-space.
