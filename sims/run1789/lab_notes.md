# Run 1789: six diamonds nearest to filling (H-044, H-047, H-084, H-098, H-048, H-006)

2 Dec 2026. Five short exact computations and one check of hypotheses, from the list "Nearest to
filling" in `notes/diamonds-sweep-2026-12-02.md`. One sub-script per item:
`a_h4_witting.py`, `b_e10_levels.py`, `c_zero_modes.py`, `d_brill_lindquist.py`,
`e_anomalies.py`, `f_coleman_mandula.py`. Python: `.venv/bin/python`. No registry edits, no git.

Our test for every item. Each item says what outcome would have counted against the framework, and whether it
occurred.

## Searched first (before any prediction)

`scripts/registry.py find` and `scripts/seen.py`, two sets of words an item:

- H-044: "H4 golden", "600-cell", "icosian": nothing in the registry. "Witting": only CRY-642
  (run 1669: shells, 120 lines, 2025 frames done; Witting rays and the H4 fold not done).
  "Eisenstein": CRY-684 (run 1703) states that T^10 (T the Coxeter element of E8) has order 3
  with no fixed vector, "E8 becomes an Eisenstein module"; the 40 rays were not counted there.
  Reused: `tower/e8.py` (the 240 roots in simple-root coordinates, the Cartan matrix, mirrors).
- H-047: "E10 level A9", "supergravity three-form", "Peterson multiplicity". FOUND: CRY-331
  (run 1545, computed, hostile read M passed) already gives E10's A9 level decomposition through
  level 6: 120 (level 1), 210 (level 2), 440 (level 3, the (8,1) tensor) and more, deleting
  Bourbaki node 2; CRY-335, CRY-339 extend it. The diamond was left hollow although the
  computation was on the map. The diamond's figure 2640 for level 3 is from memory; CRY-331
  says 440. This run redoes it independently (own Peterson recursion, own Freudenthal) and says
  which is right.
- H-084: "zero mode wall", "Jackiw Rebbi": CRY-631 (run 1660), CRY-666 (run 1684), WAL-161 (old
  map, run 1282: a state at 0 and at pi at each edge). Run 1684's t3/t3b found 8 zero modes a
  wall (6 extended + 2 compact) on the 16 components, charge +-1/2 each on a smooth wall. Code
  reused by path: `sims/run1684/lib84.py` (build_U, tick16), `lib60.py`, `lib1659.py`; it runs.
- H-098: "ADM mass", "Brill Lindquist", "interaction energy two bodies", "shortfall mass two
  bodies". Found: MAT-015 / EIN-048 and `TopDown/Einstein/EnergyEquationAtRest.lean` (old map:
  the charged Brill-Lindquist data as a reading); CRY-793 (Lean: two bodies at rest with the
  superposed excess are not vacuum); CRY-818 (run 1768: the stress carries Newton's force);
  CRY-572 / run 1636 (the net: two bodies fall short of the sum of the single far masses by
  -M1 M2/d (1 - O(M/d)), compared there with STA-049's (M1 + M2 - M1 M2/d)/(1 - M1 M2/(4 d^2))).
  No ADM or Komar mass of the tower's metric is on the map.
- H-048: "anomaly hypercharge", "Fermat cubic multiplet": CRY-808 (Lean: on the complete sixteen
  the anomaly sums of a five-slot charge select nothing), CRY-109, CRY-625, CRY-013, MAT-055.
  The per-multiplet setting of Lohitsiri and Tong is named as not done in CRY-808's open.
  Reused: `tower/sixteen.py` (the sixteen roots, slot names, Y6 = (-2,-2,-2,3,3)).
- H-006: "Coleman Mandula", "boost internal symmetry day": CRY-832 (E8's reflections fix every
  link; boosts act on the complement), CRY-831 (the day as a light-front boost, "a change of
  viewpoint and not a motion": a reading), CRY-836 (Lean, the formula), CRY-552 (the four days
  D_j on E12), CRY-748, CRY-810 (Lorentz only to fourth order). Read: `spine/null-links.md`,
  `spine/frames-stack.md`, `spine/e10-billiard.md`. No record checks whether a day preserves the
  walk's set of hops.

## Predictions (written before any script was run)

1. H-044. (a) Project the 240 roots onto the real 4-space where the Coxeter element c of E8 has
   the eigenvalues e^{2 pi i m/30}, m in {1, 11, 19, 29} (the exponents of H4; this 4-space is
   defined over Q(sqrt5), since those m are exactly the units = +-1 mod 5). Predicted: 240
   distinct images on exactly two shells of 120, squared radii in the ratio phi^2 exactly (radii
   in the ratio phi), each shell the 120 vertices of a 600-cell (normalised inner products
   {1, phi/2, 1/2, 1/(2 phi), 0, ...} with counts 1, 12, 20, 12, 30, 12, 20, 12, 1 from each
   vertex). (b) w = c^10 has order 3 and no fixed vector; the units {+-1, +-w, +-w^2} cut the
   240 roots into 40 orbits of 6 = 40 rays in C^4; each ray orthogonal (Hermitian) to 12 others;
   40 orthogonal tetrads, each ray in 4. Against the framework: none of this can fail if the
   roots are E8's (it is E8's own arithmetic); a failure would mean the project's 240 are not
   E8's roots or my code is wrong. So: a check of the framework's objects, not a test that could
   break physics.
2. H-047. Delete node 2 (Bourbaki, the project's numbering); A9 is the chain 1-3-4-5-6-7-8-9-10;
   the level is the coefficient on node 2. Predicted: level 0: adjoint of A9 (99 = 45 + 45 + 9
   roots and Cartan) plus the tenth Cartan direction = gl(10), 100; level 1: one irrep, Lambda^3,
   120; level 2: Lambda^6, 210; level 3: the (8,1) tensor [Lambda^8 x V minus Lambda^9],
   dimension 10 x 45 - 10 = 440, with the ten null weights of multiplicity 8 entirely inside it
   (outer multiplicity 0 for Lambda^9 = 10). So the published table is reproduced, and the
   diamond's "2640" is a slip of memory. Against the framework: a level-3 content other than the
   (8,1) (for example an extra 10 with outer multiplicity, or a total other than 440) would break
   the match to 11-dimensional supergravity's fields (metric, 3-form, 6-form, dual graviton).
3. H-084. The 16-component tick of run 1684 along one cube axis splits into sectors (blocks that
   commute with the free tick for all k and with the meeting X). Predicted: 6 dispersive
   two-component Dirac species whose crossings sit at quasi-energy 0 (and the same number at pi)
   and 2 flat bands at 0; at one smooth wall: one extended zero mode per dispersive species
   (6), plus 2 compact ones from the flat bands that are not Jackiw-Rebbi modes; and as many
   pi-modes. Against the framework: a count other than one per species (two in a species, or
   none in some species, or extended zero modes in a sector with no species) would make the
   walk's mass flip different from Jackiw-Rebbi's index.
4. H-098. psi = 1 + m1/(2 r1) + m2/(2 r2): M_ADM = m1 + m2 exactly; the mass at body i's own end
   (inversion through r_i = m_i/2) M_i = m_i (1 + m_j/(2 d)) exactly; E = M_ADM - M1 - M2 =
   -m1 m2/d exactly; in terms of the end masses E = -M1 M2/d + M1 M2 (M1 + M2)/(2 d^2) + O(M^4/d^3).
   For the tower's metric (N = (1 - u)/(1 + u), psi = 1 + u, u = U/2 harmonic): Komar mass of
   any surface = the sum of the M_i it encloses, so no interaction energy in the metric itself
   (the stress is traceless and G_00 = 0, CRY-818, so Tolman's integrand vanishes). The tower's
   shortfall of run 1636 is then in the net's dynamics (what M each body's profile carries), not
   in the metric: same leading coefficient -M1 M2/d as Brill-Lindquist, different second order
   (STA-049's 1/4 against Brill-Lindquist's 1/2). Against the framework: a positive interaction
   energy, or a leading coefficient other than -1.
5. H-048. Without nu^c and without the gravitational condition: the cubic becomes
   e^3 + (u - 2Q)^3 = (u + 4Q)^3 (Fermat, n = 3); its quantised solutions are trivial; the SM
   is the one with u + 4Q = 0, the other trivial ones are the SM with u^c and d^c renamed and the
   vector-like Q = L = e = 0; gravity then holds automatically. With nu^c: the cubic factorises,
   the solutions are the plane span{Y, B - L}, its u^c <-> d^c image, and a vector-like plane
   Q = L = 0. The tower's hypercharge (Y6/6 on the plus set) is on the first plane; the tower's
   colour- and weak-blind charges read off the roots (traceless five-slot w) are exactly that
   plane. So the tower satisfies, does not select within the plane (CRY-808), and its plane is
   exactly the anomaly-free plane (the converse is the new part). Against the framework: the
   tower's per-multiplet charges failing an anomaly condition, or root-linear charges outside
   the anomaly-free set.
6. H-006. Predicted: the four days D_j of CRY-552 are isometries of E12's lattice that mix E8
   with the links (D_j n_k = n_k + b + 15 n_j for k != j), so they do not keep the set of the
   walk's hops {n_j + e} (960 roots), and so are not symmetries of the walk's step; every
   isometry that keeps the hop set keeps the span of the links and E8 separately (a direct
   product): the Coleman-Mandula conclusion holds for the walk's lattice symmetries. The
   theorem's hypotheses are not met anyway (no exact Poincare group, no S-matrix). Verdict
   expected: escaped (hypothesis of exact Poincare invariance not met), with the conclusion's
   lattice analogue holding. Against the framework: a lattice isometry that keeps the hop set
   (a candidate symmetry of the walk) and mixes E8 with the links.

## 1. H-044: the H4 fold and the 40 Witting rays (`a_h4_witting.py`, `results_a.json`; exact, sympy over Q(sqrt5) and integers; 19 s)

Objects: the project's 240 roots (`tower/e8.py`, simple-root coordinates, Bourbaki order), the
form $\langle u, v\rangle = u^T A v$ with $A$ the Cartan matrix, the Coxeter element
$c = s_1 s_2 \cdots s_8$ (characteristic polynomial $\Phi_{30}$, order 30).

**(a) The fold.** Over $\mathbb{Q}(\sqrt5)$, $\Phi_{30} = f_1 f_2$ with

$$f_1(x) = x^4 + \tfrac{1-\sqrt5}{2}\,(x^3 + x^2 + x) + 1, \qquad f_2 = f_1\big|_{\sqrt5 \to -\sqrt5},$$

$f_1$ having the roots $e^{2\pi i m/30}$, $m \in \{1, 11, 19, 29\}$ (the exponents of $H_4$). The
H4 space $V_1 = \ker f_1(c)$ is spanned, in simple-root coordinates, by

$$b_1 = \varphi\alpha_1 + \alpha_2 + \varphi\alpha_3 + \varphi\alpha_4 + \alpha_5,\quad b_2 = -\varphi\alpha_1 + \alpha_6,\quad b_3 = -\varphi\alpha_3 + \alpha_7,\quad b_4 = -\varphi(\alpha_2 + \alpha_4) + \alpha_8,$$

$\varphi = (1+\sqrt5)/2$: the explicit projection is the orthogonal projector $P_1 = B(B^TAB)^{-1}B^TA$
onto this span. Result (exact): the 240 images are distinct and lie on exactly two shells of 120,

$$|P_1\alpha|^2 \in \Big\{1 - \tfrac{1}{\sqrt5},\; 1 + \tfrac{1}{\sqrt5}\Big\}, \qquad \frac{1 + 1/\sqrt5}{1 - 1/\sqrt5} = \varphi^2 ,$$

so the radii are in the ratio $\varphi$. On each shell, from every vertex the normalised inner
products are $1, \tfrac{\varphi}{2}, \tfrac12, \tfrac{1}{2\varphi}, 0, -\tfrac{1}{2\varphi}, -\tfrac12, -\tfrac{\varphi}{2}, -1$
with counts $1, 12, 20, 12, 30, 12, 20, 12, 1$: the vertex figure of the 600-cell (exact on three
vertices a shell; the same single pattern on all 120 numerically to $10^{-9}$). So
$240 = 120 + 120$, two copies of the 600-cell's vertices, radii in the ratio $\varphi$.

**(b) The Witting rays.** $w = c^{10}$ satisfies $w^2 + w + 1 = 0$ and has no fixed vector (exact):
E8's lattice is a module over the Eisenstein integers $\mathbb{Z}[w]$, of rank 4. The six units
$\pm1, \pm w, \pm w^2$ cut the 240 roots into **40 orbits of 6**: 40 rays in $\mathbb{C}^4$. With
Hermitian orthogonality read as "$v \perp u$ and $v \perp wu$", each ray is orthogonal to exactly
12 others; there are exactly **40 orthogonal tetrads**, each ray in 4; between two rays that are
not orthogonal, the squared length of the projection of $v$ on the complex line of $u$ is
$\tfrac23(a^2 + ab + b^2) = \tfrac23$ ($a = \langle u, v\rangle$, $b = \langle wu, v\rangle$) against
$|v|^2 = 2$: squared overlap $\tfrac13$, for all $40 \times 27$ such ordered pairs. These are
the numbers of the Witting configuration (40 rays, 40 bases, 4 bases a ray, overlaps 1/3:
memory, like the diamond's source).

Reached, as the source gives it: "240, 2160, 6720 vectors by norm; 120 lines; 2025 frames; 40
Witting rays; H4 fold with golden ratio" (Conway and Sloane, memory): the last two are new here,
the others were CRY-642, CRY-635. All of H-044's statements are now reached on the project's roots.

Would have counted against the framework: nothing physical; a failure would have meant the
project's 240 are not E8's roots. It did not occur. Prediction held in every part.

Limits: the 600-cell pattern is exact on three vertices a shell and numerical (1e-9) on the rest;
the projection is identified with the published fold by its property (two 600-cells, ratio phi),
not by comparing matrices with a paper. No physics is claimed: this is E8's own arithmetic on the
tower's objects. Slip: my first overlap invariant used $a^2 - ab + b^2$ (wrong sign for the Gram
$[[2,-1],[-1,2]]$ of $u, wu$) and gave two classes; corrected to $a^2 + ab + b^2$, one class, 1/3.

## 2. H-047: E10 by level under A9 (`b_e10_levels.py`; `results_b_L3.json` to level 3, `results_b.json` to level 4; exact, 16 s and 40 s)

E10 = the tower's E8 + node 9 on node 8 + node 10 on node 9 (det of the Cartan matrix $-1$).
**Deleted node: node 2** (Bourbaki, the project's numbering; it hangs on node 4). The rest is the
chain $1 - 3 - 4 - 5 - 6 - 7 - 8 - 9 - 10 = A_9$, the gravity line; the level $\ell$ is the
coefficient on $\alpha_2$. Root multiplicities by my own Peterson recursion,

$$(\beta \mid \beta - 2\rho)\,c_\beta = \sum_{\beta' + \beta'' = \beta} (\beta' \mid \beta'')\,c_{\beta'} c_{\beta''},\qquad c_\beta = \sum_{k \ge 1} \tfrac1k\,\mathrm{mult}(\beta/k),$$

over all positive roots with $\ell \le 4$ (745 roots to $\ell = 3$; $\delta$ has multiplicity 8);
the decomposition by peeling highest weights with my own Freudenthal formula for $A_9$:

| level | roots | A9 irreps (labels read on the chain from node 10) | dimension | 11D field |
|---|---|---|---|---|
| 0 | 45 + 45 roots, 10 Cartan | adjoint of $gl(10)$ | 100 | metric (vielbein) |
| 1 | 120 real | $\Lambda^3$, $[0,0,1,0,0,0,0,0,0]$ | 120 | 3-form |
| 2 | 210 real | $\Lambda^6$, $[0,0,0,0,0,1,0,0,0]$ | 210 | 6-form |
| 3 | 360 real + 10 null of mult 8 | $(8,1)$, $[1,0,0,0,0,0,0,1,0]$, outer mult 1; $\Lambda^9 = \mathbf{10}$ outer mult $8 - 8 = 0$ | 440 | dual graviton $A_{a_1\ldots a_8\mid b}$ |
| 4 (check) | 850 real + 45 null of mult 8 | $[0,0,1,0,0,0,0,0,1]$ (1155) + $[2,0,0,0,0,0,0,0,0]$ (55) | 1210 | beyond the diamond |

(In the script's labels, read from node 1, the highest weights are $[0,0,0,0,0,0,1,0,0]$,
$[0,0,0,1,0,0,0,0,0]$, $[0,1,0,0,0,0,0,0,1]$.) The inner multiplicity of the null weight in the
$(8,1)$ irrep is 8, the Kostka number $K_{(2,1^7),(1^9)} = 9!/(9\cdot 7!) = 8$, equal to the root
multiplicity of the null roots: no separate $\mathbf{10}$ at level 3.

So the published table (Damour, Henneaux, Nicolai 2002: $gl(10)$, the 3-form, the 6-form and the
dual graviton at levels 0 to 3) is reproduced line by line, and level 4 agrees with CRY-331's
independent run (1155 + 55). **The diamond's "2640" at level 3 is a slip of memory**: the (8,1)
tensor of $SL(10)$ has dimension $10 \cdot 45 - 10 = 440$, and nothing of dimension 2640 occurs at
level 3. This duplicates CRY-331 (run 1545, 28 Nov), which the diamond did not cite.

Would have counted against the framework: anything at level 3 besides the (8,1), or forms other
than $\Lambda^3$, $\Lambda^6$ at levels 1, 2. Did not occur. Prediction held.

Limits: this is E10's algebra (textbook in kind), matched to 11D supergravity as a table of
representations; DHN's dynamical statement (null geodesic motion equals the small-tension
expansion to height 30) is not tested. Slip: my first recursion skipped the multiples $k\gamma$ of
norm above 2 (e.g. $2\alpha$, norm 8), whose $c = \mathrm{mult}(\gamma)/k$ is not zero; a
non-integer multiplicity (14/15 at $\delta + \alpha_5$) caught it.

## 3. H-084: zero modes per two-component species (`c_zero_modes.py`, `results_c.json`; floating point, tolerances 1e-7 to 1e-9; 16 s)

Run 1684's code runs as it is (`sims/run1684/lib84.py`: `build_U`, `tick16`, `U0x`, `Umx`); nothing
was missing. The tick is $U = e^{-i m(x) X} U_0$ on 16 components a site along one cube axis.

(1) **Sectors.** The matrices commuting with $U_0(k)$ for all $k$ and with $X$ (hence with $U$ for
every profile $m(x)$) form an algebra of dimension 22, not abelian. A generic Hermitian element
splits the 16 components into **8 invariant sectors of 2 components each** (the split is not
unique, since the algebra is not abelian; every 2-dimensional sector found had one of the three
behaviours below).

(2) **Per sector, free and with a uniform mass.**
- 6 sectors are **two-component Dirac species**: two dispersive bands that cross at quasi-energy
  0 (four of them at $k = 0$, two at $k = 2\pi$) and at $\pi$ (at the other point), and a uniform
  meeting angle $m = 0.3$ opens a gap of exactly $m$ at both: $\cos\omega = \cos m\cos(k/2)$.
- 2 sectors are **flat**: one band at 0 and one at $\pi$ for every $k$; no species, no gap to open.

(3) **One smooth wall** (run 1684's t3b: $N = 128$, $m_0 = 0.3$, $m(x)$ from $+m_0$ to $-m_0$ through a
tanh of width 5 sites): 16 zero modes and 16 $\pi$ modes on the ring, 8 + 8 at each wall. Projected
on the sectors, at one wall:

| sector kind | sectors | zero modes a sector | $\pi$ modes a sector | kind of mode |
|---|---|---|---|---|
| Dirac species | 6 | **1** | 1 | extended, decaying away from the wall |
| flat | 2 | 1 | 1 | compact (within 4 sites) |

So **one normalisable zero mode per two-component species at one wall**, exactly as Jackiw and
Rebbi's index says, $n_0 = \tfrac12|\mathrm{sgn}\,m(+\infty) - \mathrm{sgn}\,m(-\infty)| = 1$; together
with CRY-631 (density $e^{-2m|x|}$) and CRY-666 (charge $\pm\tfrac12$ on the smooth wall) this is the
whole statement of the diamond. Two features are the walk's own and not in the source: each
species also has one mode at quasi-energy $\pi$ (a walk is periodic in quasi-energy; the $\pi$
crossing is the second Dirac point of the same sector), and the 2 flat sectors each add one
compact mode at 0 and at $\pi$ that is not a Jackiw-Rebbi mode (run 1684's "2 compact").

Would have counted against the framework: two zero modes in some species, none in some, or an
extended zero mode in a flat sector. None occurred. Prediction held (6 + 2, and the $\pi$ modes).

Limits: one dimension along a cube axis; one profile (smooth, width 5) and one $m_0$; numerical
eigenvectors (zero modes to 1e-7 in quasi-energy); the sector split is a numerical choice inside
a non-abelian commutant (the counts per sector are the same for all sectors of a kind); not Lean.
The $\pi$ modes are a lattice-time feature that a continuum Dirac field does not have.

## 4. H-098: Brill-Lindquist (`d_brill_lindquist.py`, `results_d.json`; exact, sympy; 1 s)

Data: $\psi = 1 + \dfrac{m_1}{2r_1} + \dfrac{m_2}{2r_2}$, $d$ the coordinate separation, metric $\psi^4\delta$
on a slice of time symmetry.

- **ADM mass** (monopole of $\psi$ at infinity): $M_{\rm ADM} = m_1 + m_2$ exactly.
- **Mass at body 1's own end** (invert through the sphere $r_1 = m_1/2$, $r_1 = (m_1/2)^2/\rho$,
  $\psi' = \psi\,\tfrac{m_1}{2\rho}$, read the monopole at $\rho \to \infty$):
  $$M_1 = m_1\Big(1 + \frac{m_2}{2d}\Big),\qquad M_2 = m_2\Big(1 + \frac{m_1}{2d}\Big)\quad\text{exactly.}$$
- **Interaction energy**:
  $$E = M_{\rm ADM} - M_1 - M_2 = -\frac{m_1 m_2}{d}\quad\text{exactly},$$
  and in the end masses
  $$E = -\frac{M_1M_2}{d} + \frac{M_1M_2(M_1+M_2)}{2d^2} - \frac{M_1M_2(M_1^2 + 3M_1M_2 + M_2^2)}{4d^3} + O(M^5/d^4);$$
  for equal end masses in closed form $M_{\rm ADM} = 2\sqrt{d(d + 2M)} - 2d$.
  This is Brill and Lindquist's result as the diamond's source states it (negative, Newtonian at
  large separation); the exact $-m_1m_2/d$ with $M_i = m_i(1 + m_j/2d)$ is the form usually quoted
  from the paper (memory; the paper itself was not opened).

**The tower's metric** (CRY-775, CRY-793): $g = \mathrm{diag}(-N^2, \psi^4\delta)$ with $\psi = 1 + u$,
$N = (1-u)/(1+u)$, $u = U/2 = \tfrac{M_1}{2r_1} + \tfrac{M_2}{2r_2}$. Its spatial part is
Brill-Lindquist's data with $m_i = M_i$ (CRY-793's $G_{00} = 0$ is the time-symmetric constraint).
Komar's mass of a surface for this static metric, $\tfrac{1}{4\pi}\oint \psi^2\,\nabla N\cdot dS$, has
the integrand $\psi^2\nabla N = -2\nabla u$ **exactly for any $u$**, so it is $\sum$ of the $M_i$ the
surface encloses: $M_1$ round body 1, $M_1 + M_2$ at infinity (= the ADM mass). So the tower's
metric carries **no interaction energy of its own**: its far mass is the sum of the parameters of
$u$ (consistent with CRY-818: the stress is traceless and $G_{00} = 0$, so Tolman's integrand
vanishes). Brill and Lindquist's $-m_1m_2/d$ is measured against the masses at the throats' other
ends, which the tower's bodies do not have (CRY-739: very dark objects, not throats); "bare mass"
without throats can only mean the parameter $m_i$, which the tower reads as the Komar mass round
body $i$.

**Against the tower's own shortfall** (run 1636, CRY-572): on the net the far mass of two bodies
falls short of the sum of the single-body far masses, $\Delta M = -M_1M_2/d\,(1 - O(M/d))$, because
each body's parameter drops: $m_i \approx M_i(1 - M_j/2d)$, $M_j$ the single-body mass. Brill-Lindquist
inverted gives $m_i = M_i/(1 + m_j/2d) \approx M_i(1 - M_j/2d)$: **the same at first order** if one
reads the net's single-body far mass as Brill-Lindquist's end mass. At second order they differ:
the recorded net numbers (run 1636, $q = 1$, $M = 0.60$ cubes: $\Delta M\,d/M^2 = -0.962, -0.981, -0.9906$
at $d = 8, 16, 32$) give $1 + \Delta M d/M^2 = 0.30/d = M/(2d)$, which is STA-049's
$E = -\tfrac{M_1M_2}{d} + \tfrac{M_1M_2(M_1+M_2)}{4d^2}$, not Brill-Lindquist's $\tfrac{\ldots}{2d^2}$
(that would be $M/d = 0.60/d$, i.e. $-0.981$ at $d = 32$ against the net's $-0.9906$). Since the two
masses are defined differently (end masses against single-body far masses), the second order is a
difference of definitions as much as of physics; the leading coefficient $-1$ is the same, exactly.

Would have counted against the framework: a positive interaction energy, a leading coefficient
other than $-1$, or a tower metric whose far mass is not the sum of the enclosed Komar masses.
None occurred. Prediction held, including the 1/4 against 1/2 at second order.

Limits: the comparison with run 1636 uses that run's recorded digits (three digits, $q = 1$), not
a new run; Komar's integral is taken in the continuum metric, not on the net; the paper was not
opened (the abstract and the standard form, memory).

## 5. H-048: Lohitsiri-Tong (`e_anomalies.py`, `results_e.json`; exact, sympy; 0.3 s)

Left-handed Weyl multiplets with hypercharges $Q\,(3,2)$, $u\,(\bar3,1)$ for $u^c$, $d\,(\bar3,1)$ for $d^c$,
$L\,(1,2)$, $e\,(1,1)$ for $e^c$, and optionally $n\,(1,1)$ for $\nu^c$. The conditions:

$$SU(3)^2U(1):\ 2Q + u + d = 0,\qquad SU(2)^2U(1):\ 3Q + L = 0,$$
$$U(1)^3:\ 6Q^3 + 3u^3 + 3d^3 + 2L^3 + e^3 + n^3 = 0,\qquad \text{grav}^2U(1):\ 6Q + 3u + 3d + 2L + e + n = 0 .$$

**Without $\nu^c$, gravity not imposed** (Lohitsiri and Tong's setting): after the two linear
conditions the cubic is, as an exact identity,

$$-72Q^3 - 36Q^2u - 18Qu^2 + e^3 \;=\; e^3 + (u - 2Q)^3 - (u + 4Q)^3 ,$$

Fermat's $x^3 + y^3 = z^3$ with $x = e$, $y = u - 2Q$, $z = u + 4Q$. By Euler's case $n = 3$ (cited,
not proven here; an integer search with $|x|, |y| \le 30$ found no nontrivial solution) the
rational solutions have $xyz = 0$:
- $z = 0$: $(Q, u, d, L, e) = Q\,(1, -4, 2, -3, 6)$: **the Standard Model** ($Q = 1/6$: $1/6, -2/3, 1/3, -1/2, 1$);
- $y = 0$: $Q\,(1, 2, -4, -3, 6)$: the same with $u^c$ and $d^c$ renamed;
- $x = 0$: $Q = L = e = 0$, $d = -u$: vector-like.
The gravitational condition then vanishes on all three automatically. This is the published
statement, reproduced.

**With $\nu^c$** (all four conditions): $n = 6Q - e$ and the cubic factorises,

$$-18\,Q\,(u - 2Q + e)(u + 4Q - e) = 0 ,$$

three planes: $u = 2Q - e,\ d = e - 4Q$ (this is $\mathrm{span}\{Y, B - L\}$: $Y$ at $(Q, e) = (1/6, 1)$,
$B - L$ at $(1/3, 1)$, giving $(1/3, -1/3, -1/3, -1, 1, 1)$); its $u^c \leftrightarrow d^c$ image; and the
vector-like $Q = L = 0$, $d = -u$, $n = -e$. No Fermat equation remains.

**The tower.** Its hypercharge per multiplet, $Y_6/6$ summed on the plus set of each of the
sixteen roots (`tower/sixteen.py`), is single-valued on every multiplet and is
$(Q, u^c, d^c, L, e^c, \nu^c) = (1/6, -2/3, 1/3, -1/2, 1, 0)$: all four anomaly sums are 0. It is the
$z = 0$ point of the published solution (with $\nu^c$, the point of the $\{Y, B-L\}$ plane with $\nu^c$
neutral). What selects it:
- the tower's charges read off the roots, colour- and weak-blind, in the D5-Cartan form
  $\tfrac12\,w\cdot s$ with $w = (a,a,a,b,b)$: per multiplet $(-\tfrac a2, \tfrac a2 - b, \tfrac a2 + b, \tfrac{3a}{2}, -\tfrac{3a}{2} + b, -\tfrac{3a}{2} - b)$,
  **exactly the plane $\mathrm{span}\{Y, B-L\}$**, every point anomaly-free: the anomalies select nothing
  inside it (CRY-808's finding, now per multiplet), and conversely the anomaly-free plane of the
  published setting with $\nu^c$ is exactly the plane of root charges (up to the renaming and the
  vector-like plane, which are not of that form);
- in the tower's own plus-set form (the five-slot affine charge of CRY-808), $(a,a,a,b,b)$ gives
  $(a + b, 2a, 2a + 2b, 3a + b, 2b, 0)$: $\nu^c$ is neutral by construction (its plus set is empty)
  and every anomaly sum is a multiple of $3a + 2b$ (e.g. the cubic $4(3a+2b)(9a^2 + 6ab + 5b^2)$), so
  any one condition gives $3a + 2b = 0$, i.e. $Y$. Here the selection comes from the trace term
  that the affine form adds (CRY-808: an unregistered ansatz) and from $\nu^c$'s empty plus set,
  not from Fermat's theorem.

So: the tower's assignment **is** the published solution (not a different one); the tower's
construction **satisfies** the anomaly conditions on its whole plane of root charges and does not
select within it; it selects $Y$ only through the five-slot form (or weak blindness, CRY-808),
which in the per-multiplet language is the statement "$\nu^c$ is neutral".

Would have counted against the framework: the tower's per-multiplet charges failing a condition,
or root charges outside the anomaly-free set. Neither occurred. Prediction held; one wording of
mine was off: I had labelled the branches the other way round (sympy's first branch is the
renamed one).

Limits: Euler's theorem for $n = 3$ is cited, not proven; integer quantisation is that of the
roots (charges in sixths). Not Lean (CRY-808 is Lean for the complete-sixteen form).

## 6. H-006: Coleman-Mandula (`f_coleman_mandula.py`, `results_f.json`; exact integers; 0.2 s)

**The theorem** (Coleman and Mandula 1967, as the diamond states it, memory; hypotheses as read
on the Wikipedia page by the sweep): every connected Lie group of symmetries of a relativistic
S-matrix is locally the direct product of the Poincare group and an internal group whose
generators commute with the Poincare group (internal charges are Lorentz scalars). Hypotheses:
(H1) exact Poincare invariance of the S-matrix; (H2) a mass gap, and for any mass finitely many
particle types below it; (H3) non-trivial scattering, the amplitudes analytic in $s$ and $t$ (no
free theory); (H4) the symmetry a connected Lie group whose generators are integrals of local
currents acting on single-particle states and additively on many; (H5) massive particles (the
massless case is a separate extension).

**The framework's situation**, hypothesis by hypothesis:
- H1 not met: there is no exact Poincare group; boosts keep the walk's mass only to fourth order
  in the link momenta (CRY-810), and the walk departs from Lorentz's shell at fourth order with a
  hand (CRY-748). Space-time symmetry sits in the complement $M$ of E8 in E12 (Gram $1 - J$,
  signature (3,1)), whose automorphisms include real boosts (CRY-832).
- H2 not decided: the walk has massless species and flat bands (sector count of item 3), and no
  particle spectrum is fixed.
- H3 not met as things stand: the walk is first-quantised and acts label by label (CRY-832); there
  is no S-matrix and no interaction between labels beyond the meeting of CRY-666, which is not an
  S-matrix.
- H4 not met: the symmetries in question are discrete lattice automorphisms (Weyl-group elements),
  not a connected Lie group.

**Is the day a symmetry of the walk at E12, or a relabelling?** Decided here by one exact
computation. On E12's lattice ($E_8 \oplus M$, links $n_j$ with $n_j\cdot n_k = -1$ for $j \ne k$,
$n_j\cdot n_j = 0$), the four days of CRY-552,

$$D_j x = x - \langle x, b\rangle\delta_j + \langle x, \delta_j\rangle b - 15\langle x,\delta_j\rangle\delta_j,\qquad \delta_j = -n_j,\ b = -(1,0,0,3,0,2,0,1),\ b\cdot b = 30,$$

are isometries of determinant 1 that act as

$$D_j n_j = n_j,\qquad D_j n_k = n_k + 15\,n_j + b\ \ (k \ne j),\qquad D_j e = e + (e\cdot b)\,n_j\ \ (e \in E_8):$$

they send a link into E8 plus links and an E8 vector into E8 plus a link: they mix E8 with $M$.
The walk's hops are the 960 roots $n_j + e$ (CRY-832). $D_j$ sends **only 28 of the 960 hops to
hops** (58 up to sign): exactly those on link $j$ with $e\cdot b = 0$, the 28 roots of $A_1 + A_2 + A_4$
that never leave their frame (CRY-053). A hop on another link goes to $n_k + (15 + e\cdot b)n_j + (e + b)$,
whose E8 part has norm $2 + 2e\cdot b + 30 \ge 20$: not a root, not a label of the walk. So a day is
not a map of walk states to walk states, hence not a symmetry of the walk's step: it is a
relabelling of E12's lattice (CRY-831's "change of viewpoint", now computed).

Conversely, **every isometry that keeps the hop set mixes nothing**: among the hops (and their
opposites) the inner product $-3$ occurs only for pairs $n_j + e,\ n_k - e$ ($k \ne j$), whose sums are
the twelve vectors $\pm(n_j + n_k)$, all in $M$ and spanning it (rank 4). An isometry that keeps the
hops permutes these sums, so keeps $M$ and hence $E_8 = M^\perp$: it is a direct sum of an isometry
of E8 and one of $M$. The reflections that do keep the hops are W(E8) (fixing every link, CRY-832)
and the reflections in $n_j - n_k$ (norm 2), which permute the links. So the lattice symmetries of
the walk are of Coleman-Mandula's form, internal times space-time, exactly.

One thing the lattice argument does not exclude: the walk acts label by label, so the
label-dependent translation $|x, e\rangle \mapsto |x + (e\cdot b)n_j, e\rangle$, the part of a day that
does map walk states to walk states, commutes with a free, translation-invariant walk. Its
generator is a charge times a momentum, $(e\cdot b)P_j$, exactly the kind of symmetry Coleman and
Mandula exclude for an interacting S-matrix, and which free theories have. By hand: a contact
interaction at one place between two labels with different $e\cdot b$ is not invariant under it
(the two would be moved to different places), so it is broken as soon as labels meet; this is not
computed on the walk. The deciding computation, if it is wanted: take the X meeting of run 1684
(or CRY-647's fusion of two labels) on a lattice, and check whether $e^{-i\theta(e\cdot b)P_j}$
commutes with the interacting step.

Would have counted against the framework: a lattice isometry keeping the walk's hops that mixes E8
with the links (a candidate symmetry combining internal and space-time labels non-trivially).
It does not exist (proven by the argument above, checked exactly). The days mix, but are not
symmetries of the walk. Prediction held.

Verdict for the diamond: **escaped**: H1 (exact Poincare invariance), H3 (an interacting S-matrix)
and H4 (a connected Lie group) are not met. And the theorem's conclusion holds anyway for every
lattice symmetry of the walk's hop set; the day is a relabelling (it moves 932 of the 960 hops off
the hop set). Undecided only for the free label-dependent translations once interactions exist.

Limits: the hop set is taken from CRY-832 (forward links, 960 roots, with or without their
opposites); symmetries acting on the walk's internal components (coin, chirality) rather than on
the lattice are not covered; the argument "keeps the hops, so keeps $M$" is by hand with the
inner products and sums computed exactly; not Lean.

## Slips (all items)

- Item 1: overlap invariant with the wrong sign at first ($a^2 - ab + b^2$), corrected.
- Item 2: Peterson recursion first skipped the multiples of norm above 2; caught by a non-integer
  multiplicity.
- Item 5: the two non-trivial branches were labelled the other way round in my prediction.
- A heredoc append to these notes was refused by the shell's safety check; the notes were
  written with the editor instead. Nothing else was affected.

## Proposed states (nothing written to the registry or to `registry/diamonds.json` by this run)

| diamond | state proposed | record text to write | still missing |
|---|---|---|---|
| H-044 | filled (from part) | On the project's 240 roots (run 1789, exact over Q(sqrt5)): projecting onto ker f1(c), f1 the factor of Phi_30 over Q(sqrt5) with the exponents 1, 11, 19, 29 of H4, gives 240 distinct images on two shells of 120 with squared radii 1 -+ 1/sqrt5 (ratio phi^2), each the vertices of a 600-cell (vertex figure 1, 12, 20, 12, 30, ...). The element c^10 of order 3 with no fixed vector makes E8 a Z[w]-module; the units cut the roots into 40 rays, each orthogonal to 12, in 40 orthogonal tetrads, 4 a ray, overlap 1/3 otherwise: the Witting configuration. | Nothing of the diamond; the 600-cell pattern is exact on three vertices a shell, numerical (1e-9) on the rest. Pure E8 arithmetic: no physics. |
| H-047 | filled (from hollow) | Deleting node 2 (Bourbaki, the project's numbering) leaves A9 = 1-3-4-...-10. With multiplicities from Peterson's recursion (run 1789, exact; independently CRY-331, run 1545), E10 decomposes as gl(10) (100) at level 0, Lambda^3 (120), Lambda^6 (210) and the (8,1) tensor (440) at levels 1, 2, 3, the ten null roots of multiplicity 8 lying wholly inside the (8,1): DHN's table of the metric, the 3-form, its dual and the dual graviton, line by line. The diamond's "2640" was a slip: the (8,1) of SL(10) has dimension 440. | DHN's dynamical statement (geodesic motion equals the small-tension expansion to height 30) is not tested; a representation table only. Correct the 2640 in `notes/HOLLOW-DIAMONDS.md`. |
| H-084 | filled (from part) | Run 1684's tick on one cube axis splits into 8 invariant two-component sectors (run 1789): 6 are Dirac species (crossings at quasi-energy 0 and pi, gap exactly m), 2 are flat. At one smooth sign flip of the meeting angle each species has exactly one normalisable zero mode (and one pi mode), each flat sector one compact mode: one zero mode per two-component species, Jackiw and Rebbi's index; with CRY-631 (density e^{-2m|x|}) and CRY-666 (charge 1/2) the diamond is whole. | One dimension, one profile, numerical eigenvectors; the pi modes and the compact flat-band modes are the walk's own additions (kept as features, not defects). Not Lean. |
| H-098 | part (stays; content added) | For psi = 1 + m1/(2r1) + m2/(2r2) (run 1789, exact): M_ADM = m1 + m2, the mass at body i's own end M_i = m_i(1 + m_j/2d), E = -m1 m2/d exactly = -M1M2/d + M1M2(M1+M2)/(2d^2) + ... The tower's static metric (N = (1-u)/(1+u), psi = 1+u) has Komar integrand psi^2 grad N = -2 grad u for any u, so its far mass is the sum of the profile parameters and it carries no interaction energy itself; the tower's shortfall is on the net (run 1636: m_i ~ M_i(1 - M_j/2d)), equal to Brill-Lindquist's at first order (-M1M2/d) and STA-049's 1/4, not Brill-Lindquist's 1/2, at second order. | The tower's bodies have no throats, so Brill-Lindquist's end masses have no counterpart; a definition of a body's own mass on the net that could be compared at second order; the flux of the stress through a plane (CRY-818) is the force, not the energy. |
| H-048 | filled (from part) | Per multiplet (run 1789, exact): without nu^c the cubic anomaly after the linear conditions is the identity e^3 + (u - 2Q)^3 = (u + 4Q)^3; its trivial solutions are the Standard Model (z = 0), its u^c <-> d^c renaming and a vector-like one, and the gravitational condition then holds by itself, as Lohitsiri and Tong state. The tower's hypercharge (1/6, -2/3, 1/3, -1/2, 1, 0) is the z = 0 solution. With nu^c the cubic factorises into three planes, one exactly span{Y, B-L}, which is exactly the plane of the tower's colour- and weak-blind root charges (w.s)/2: anomalies select nothing inside it; the tower picks Y by the five-slot form (nu^c's empty plus set, CRY-808), not by Fermat. | Euler's case n = 3 cited, not proven. Why the five-slot affine form (the trace) is the tower's is CRY-808's open. |
| H-006 | escaped (from undecided) | Hypotheses not met: no exact Poincare group (CRY-810, CRY-748), no interacting S-matrix (the walk is first-quantised, label by label), discrete Weyl-group symmetries, not a connected Lie group. And the conclusion holds anyway on the lattice (run 1789, exact): the days D_j mix E8 with the links (D_j n_k = n_k + 15 n_j + b) but keep only 28 of the walk's 960 hops and send the rest to non-root labels, so a day is a relabelling and not a symmetry of the walk; every isometry that keeps the hop set keeps the span of the links and E8 apart (a direct product). | The label-dependent translations (e.b) P_j commute with the free walk (a charge times a momentum, the kind the theorem excludes for an interacting S-matrix); that an interaction between labels (the X meeting, CRY-647's fusion) breaks them is by hand, not computed. |

