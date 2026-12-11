# run2246: the nine-cell to the tetrahedron (11 Dec 2026)

Exact SymPy computation for Step 2: how the projections from $E_8$ to $E_{12}$'s four null links
($M = \operatorname{span}_{\mathbb{Z}}(n_1, n_2, n_3, n_4)$ with Gram $I_4 - J_4$) carry the nine mutually
adjacent holons of the tick's nine-cell $S_a$ (and $S_b$), which of the 72 directed edges (and 240 roots)
become null links, $A_3$ space steps, or vanish, and what exact figures appear in 4D spacetime and 3D space.

## Searched first
`scripts/registry.py find` and `scripts/seen.py` for "cell holon nine five", "hydrogen shell tetrahedron
projection", and "tetrahedron four links E12 nine". Read `CRY-1834`, `CRY-1835`, `CRY-1836`, `CRY-1887`,
`CRY-1888`, `CRY-1897`, `CRY-1492`, `HL-50`, `HL-75`, and lab notes of `run2155` and `run2161`.
- On file: `CRY-1834` and `CRY-1887` establish the two 9-simplices $S_a, S_b$ sharing the origin $p_0 = 0$
  and the five places $h_1, \dots, h_5$ ($b = -\sum h_k$), exchanged by the tick $W$; `CRY-1836` (`run2155`)
  constructs the tick-equivariant maps $\Phi_5, \Phi_\tau, \Phi_Z$ between $M$ and $V_4 = \mathbb{R}b \oplus
  \mathbb{R}u_2 \oplus V_3$; `CRY-1492` defines the four-day frame map $v_{C_4}$ using $C_4 = s_0 s_8 s_7$;
  `CRY-1897` notes an $A_3$ has at most 4 mutually adjacent holons (a tetrahedron).
- Not on file: how any of these projections ($\Phi_5^{-1} \circ P_{V_4}$, $\Phi_\tau^{-1} \circ P_{V_4}$,
  $\Phi_Z^{-1} \circ P_{V_4}$, $v_{C_4}$, $v_{\text{latch}}$) carries the 9 holons, 72 directed edges, 168
  signed triangles, and 126 four-holon subsimplices of $S_a$ into $M$ and 3D space, nor the exact image of
  $S_a$ on the hexagonal plane $V_3$.

## Tested
1. Exact construction of $S_a$, $S_b$, all 72 directed edges, 168 signed triangles, and the $1+1+2+4$ eigenspace
   projectors $P_1, P_2, P_3, P_5$ of $W$.
2. Exact images of $S_a$, $S_b$, the 72 edges, and all 240 roots under:
   - Map A: $\Pi_5 = \Phi_5^{-1} \circ P_{V_4}$ (both $\tau$-frame and $v_1 = n_1+n_2+n_3$ rest frame),
   - Map B: $\Pi_\tau = \Phi_\tau^{-1} \circ P_{V_4}$ and $\Pi_Z = \Phi_Z^{-1} \circ P_{V_4}$,
   - Map C: the four-day frame map $v_{C_4}(x) = \sum_{j=0}^3 \langle C_4^j x, b \rangle n_{j+1}$,
   - Map D: the latch frame map $v_{\text{latch}}(x)$.
3. Exact fate of all $\binom{9}{4} = 126$ regular tetrahedra (4-cliques) inside $S_a$ under $\Pi_5$, $\Pi_\tau$,
   and $v_{C_4}$, plus the exact 2D image of $S_a$, $S_b$, and the 240 roots on $V_3$.

## Predictions (written before running)
- **P1 (Collapse under $P_{V_4}$ and $\Pi_5$):** Since the 20 movers $h_i - h_j$ lie in $V_5 = \ker P_{V_4}$,
  $P_{V_4}$ collapses all five places $h_1, \dots, h_5$ to $-\tfrac{1}{5}b$, so the 9 holons of $S_a$ collapse
  to 5 distinct points in $M$ under $\Pi_5$: $0$, $-(n_1+n_2+n_3)$ (multiplicity 5), and $-(n_j + n_4)$
  for $j = 1, 2, 3$ (multiplicity 1 each).
- **P2 (Edges and triangles under $\Pi_5$):** The 20 five-to-five mover edges collapse to $0$; the 6
  added-to-added edges $a_i - a_j$ map to $\pm(n_j - n_i)$ ($i, j \in \{1,2,3\}$), 6 of the 12 $A_3$ space
  steps of norm $+2$. No edge of $S_a$ maps to a single null link $\pm n_k$, whereas some signed triangles
  may map to null vectors or single links (check all 240 roots).
- **P3 (3D space figures under $\Pi_5$ and $\Pi_\tau$):** Under $\Pi_5$ in the $\tau$-frame, the 4 nonzero
  images $\{h, a_1, a_2, a_3\}$ form a distorted triangular pyramid (not a regular tetrahedron); in $g_5$'s
  own rest frame (orthogonal to $v_1 = n_1+n_2+n_3$), $0$ and $h$ coincide, leaving an equilateral triangle
  $\{a_1, a_2, a_3\}$ with the collapsed 6 holons at its centre. Under $\Pi_\tau$, all 5 places project to
  pure time $-\tfrac{3}{2}\tau$, so in 3D space the 9 holons collapse to the origin (multiplicity 6) plus an
  equilateral triangle ($a_1, a_2, a_3$), not a regular tetrahedron.
- **P4 (Four-day frame map $v_{C_4}$):** Because $\operatorname{rank} v_{C_4} = 4$ and $C_4$ does not
  commute with $W$, $\ker v_{C_4} \ne V_5$. Predict $v_{C_4}$ separates more than 5 of the 9 holons of $S_a$
  (at least 6, possibly all 9) and sends at least some edges or subsets to distinct 3D tetrahedra.
- **P5 (Isometric obstruction):** Because the 8 edges of $S_a$ from $p_0$ have positive-definite Gram
  $I_8 + J_8$ while $M$'s 4 null links have Lorentzian Gram $I_4 - J_4$, no $E_8$-isometry maps edges of
  $S_a$ onto the 4 null links; mapping onto null links requires either changing the metric on $V_4$ (as
  $q_5$ does) or using a rank-4 linear projection ($v_{C_4}$) that discards 4 dimensions.
- **P6 (Tick swap $S_a \leftrightarrow S_b$):** Under $\Pi_5$, the tick $W$ acts via $g_5$, fixing $0$ and
  the collapsed 5 places $-(n_1+n_2+n_3)$ while sending $-(n_j + n_4) \mapsto -(n_{j+1} + n_1+n_2+n_3-n_4)$,
  reflecting the 3D triangle across the $u_2$ axis.

## Results [exact, SymPy; 0 fails on rerun diff]

All assertions in `sims/run2246/run.py` passed (`|sum(S_a)|^2 = 72`, 72 edges + 168 signed triangles = 240
roots, $W(S_a) = S_b$, $\Pi_5(S_b) = g_5 \Pi_5(S_a)$).

### 1. Map A: $\Pi_5 = \Phi_5^{-1} \circ P_{V_4}$ (the lattice bijection $M \leftrightarrow P_{V_4}(\Lambda_{E_8})$)
- **What is lost:** $\ker \Pi_5 = V_5$ (dimension 4, the tick's four-space of fifths). Exactly **20 roots**
  vanish: the 20 movers $h_i - h_j$ within the five places.
- **Vertices of $S_a$ in $M$ (5 distinct 4D points, 5 distinct 3D $\tau$-space points):**
  - $p_0 \mapsto (0, 0, 0, 0)$ (3D $\tau$-space $(0,0,0)$),
  - $h_1, \dots, h_5 \mapsto (-1, -1, -1, 0) = -(n_1+n_2+n_3)$ (all 5 collapse; $T = -3$, 3D $\tau$-space $(-\tfrac12, -\tfrac12, \tfrac12)$),
  - $a_1 \mapsto (-2, -1, -1, 1) = -(n_1+n_2+n_3) + n_4 - n_1$ ($T = -3$, 3D $(-\tfrac32, -\tfrac32, \tfrac12)$),
  - $a_2 \mapsto (-1, -1, -2, 1) = -(n_1+n_2+n_3) + n_4 - n_3$ ($T = -3$, 3D $(-\tfrac12, -\tfrac32, \tfrac32)$),
  - $a_3 \mapsto (-1, -2, -1, 1) = -(n_1+n_2+n_3) + n_4 - n_2$ ($T = -3$, 3D $(-\tfrac32, -\tfrac12, \tfrac32)$).
- **The nine-cell becomes a regular $A_3$ tetrahedron in $\tau$-space:**
  All four points $\{h, a_1, a_2, a_3\}$ lie at equal $\tau$-time $T = -3$ and have pairwise squared 3D
  distances equal to $2$ (every edge between them is an $A_3$ space step $n_i - n_j$). Choosing any of
  $h_1, \dots, h_5$ with $\{a_1, a_2, a_3\}$ gives **5 exact regular tetrahedra** of side $\sqrt{2}$ among
  the 126 four-holon subsimplices of $S_a$. (In $g_5$'s own rest frame orthogonal to $v_1 = n_1+n_2+n_3$,
  $p_0$ and $h_1..h_5$ coincide at $(0,0,0)$ while $\{a_1, a_2, a_3\}$ form an equilateral triangle of side
  $\sqrt{2}$ at squared distance $13/6$ from the origin.)
- **Which edges and roots become links or $A_3$ steps:**
  - Among the 72 directed edges of $S_a$: **20** vanish (`five->five`), **36** become all 12 $A_3$ space
    steps $\pm(n_i - n_j)$ (`five<->added`: 30, `added<->added`: 6, Minkowski norm $+2$), and **16** are
    timelike (`origin<->five`: 10 of norm $-6$; `origin<->added`: 6 of norm $-2$). **Zero** edges of
    $S_a$ map to single null links $\pm n_k$.
  - Among all 240 roots: **80** (all signed triangles) map to single null links $\pm n_k$, **20** to other
    null vectors, **20** to $0$ (120 of norm $0$ total), **36** to $A_3$ steps, **52** timelike ($q_M \in \{-6,-2\}$),
    and **32** other spacelike ($q_M \in \{2, 6\}$).

### 2. Maps B1 ($\Pi_\tau$) and B2 ($\Pi_Z$)
- **$\Pi_\tau$:** $\ker \Pi_\tau = V_5$ (20 roots vanish). $S_a$ collapses to 5 points in 4D ($p_0 \mapsto 0$,
  $h_k \mapsto -\tfrac32 \tau$, $a_j \mapsto -\tfrac32 \tau +$ null offset) and **4 points** in 3D $\tau$-space
  (origin of multiplicity 6 plus an equilateral triangle of side $\sqrt{2}$, **0** regular 3D tetrahedra).
  Of the 72 edges: 20 vanish, 30 (`five<->added`) are non-link null vectors, 6 (`added<->added`) are $A_3$ steps,
  16 are timelike. Of 240 roots, 30 signed triangles become single null links.
- **$\Pi_Z$:** $\ker \Pi_Z = V_5$ (20 roots vanish). $S_a$ collapses to 5 points in 4D and 5 in 3D, with
  **0** regular 3D tetrahedra, 2 $A_3$ edges, and 0 single-link roots.

### 3. Maps C ($v_{C_4}$) and D ($v_{\text{latch}}$)
- **$v_{C_4}$:** Rank 4; $\ker v_{C_4}$ has dimension 4 (`dim(ker cap V5) = 1`, 0 in $V_1, V_2, V_3$),
  killing only **2 roots**. $S_a$ projects to **8 distinct 4D points** ($h_4, h_5$ coincide at $(-6,-6,-6,-6)$)
  and **5 distinct 3D $\tau$-space points** ($p_0, h_4, h_5$ at origin; $h_1=a_1$; $h_3=a_3$; $h_2$; $a_2$).
  Of 126 four-holon subsimplices, 98 keep rank 3 in 4D and 36 keep rank 3 in 3D, but **0** are regular
  3D tetrahedra (squared distances 4, 5, 8, 12). **0** edges map to single links (even up to scale) or $A_3$ steps.
- **$v_{\text{latch}}$:** Rank 3 (5D kernel, 4 roots killed); 7 distinct 4D vertices, 4 distinct 3D vertices,
  0 regular 3D tetrahedra.

### 4. Hexagonal plane $V_3$ (bridge to Step 3 / Step 2b)
In dual $A_2^*$ coordinates $(m_1, m_2) = (\langle x, r_1\rangle, \langle x, r_2\rangle)$: $p_0$ and all five
$h_1, \dots, h_5$ project to $(0, 0)$, while $(a_1, a_2, a_3)$ project to the equilateral triangle $(1, 0)$,
$(0, -1)$, $(-1, 1)$ of squared norm $2/3$ (and $(b_1, b_2, b_3)$ to $(-1, 1)$, $(1, 0)$, $(0, -1)$). Across
all 240 roots, $P_3$ takes 13 distinct values: 72 at $0$, 162 at the 6 weights of $A_2^*$ (norm squared $2/3$),
and 6 at the $A_2$ roots (norm squared $2$).

## Verdicts on Predictions
- **P1:** **HELD** on vertex count (5 distinct points under $\Pi_5$); **SLIP** in our prior formula for the
  added vertices: $\Pi_5(a_j)$ are $-(n_1+n_2+n_3) + n_4 - n_k$ ($k \in \{1,2,3\}$), not $-(n_j + n_4)$, because
  $\Phi_5(n_4) = -c_4$.
- **P2:** **HELD and sharpened** (20 five-five edges vanish; 0 edges map to single links; **36** edges (both the 6 added-added AND the 30 five-added edges) map to all 12 $A_3$ space steps; 80 signed triangles map to
  single null links $\pm n_k$).
- **P3:** **PARTIALLY FAILED (positive surprise!)** for $\Pi_5$ in $\tau$-frame: $\{h, a_1, a_2, a_3\}$ do NOT
  form a distorted pyramid: they form an **exact regular $A_3$ tetrahedron** of side $\sqrt{2}$ at constant
  $\tau$-time $T = -3$ (5 copies in $S_a$). Held for $g_5$'s rest frame and $\Pi_\tau$ (origin + equilateral triangle).
- **P4:** **HELD** on separation ($v_{C_4}$ separates 8 of 9 holons in 4D, kills 2 roots), **FAILED** on
  producing regular 3D tetrahedra (0 regular 3D tetrahedra, 0 single-link or $A_3$-step edges).
- **P5:** **HELD** (exact signature obstruction: $I_8+J_8$ is positive definite, $I_4-J_4$ has signature $(3,1)$).
- **P6:** **HELD** ($\Pi_5(S_b) = g_5 \Pi_5(S_a)$ verified identically).

## Limits
- Computed in the standard reflection order `(4,2,3,5,1,6,7,8,0)` and for one choice of $\Phi_5, \Phi_\tau, \Phi_Z$
  from `CRY-1836`; no Lean theorem yet.

