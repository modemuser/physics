# run2247: the tick's five-fold eigenplane as a quasicrystal screen (11 Dec 2026)

Exploratory run (one round) for Addendum 2: cut-and-project of $E_8$'s root lattice onto the tick's
$72^\circ$ eigenplane $V_{5,1}$ inside the 4-space $V_5$ ($\Phi_5(W|_{V_5}) = 0$), with a window in the
complementary 6-space $V_\perp = V_4 \oplus V_{5,2}$ ($1 + 1 + 2 + 2$ dimensions: day vector $b$, $u_2$,
the 3-fold plane $V_3$, and the $144^\circ$ conjugate plane $V_{5,2}$).

## Searched first
`scripts/registry.py find` and `scripts/seen.py` for "quasicrystal cut-and-project Elser Sloane H4 phason",
"Moody Patera Irwin Penrose inflation five-fold", "icosian 600-cell", and "72 144 icosian H4 inflation golden".
Read `HL-103`, `CRY-1102`, `CRY-1118`, `CRY-1127`, `CRY-1893`, `CRY-1934`, `CRY-2039`, and `paper/refs.bib`.
- On file: $W$ splits $\mathbb{R}^8 = \mathbb{R}b \oplus \mathbb{R}u_2 \oplus V_3 \oplus V_5$ (`CRY-973`,
  `CRY-1835`), where $\Phi_5$ on $V_5$ splits over $\mathbb{Q}(\sqrt{5})$ into two planes ($72^\circ$ and
  $144^\circ$) swapped by $\sqrt{5} \mapsto -\sqrt{5}$ (`CRY-1934`, `CRY-2039`); `CRY-1102`, `CRY-1118`
  (Lean), and `CRY-1127` construct $E_8$ as the icosian ring over $\mathbb{Z}[\varphi]$ from $W^6$
  (citing Moody and Patera, Conway and Sloane); `CRY-1893` shows the 8-reflection element $c$ keeps
  $\sqrt{2}, \sqrt{3}, \sqrt{5}$ scaled copies of $E_8$ while $W$ keeps only integer multiples on $E_8$
  as a whole; `paper/refs.bib` carries `truini2020`, `boyle2026`, `conway1999` (added verified entries
  `elser1987`, `moody1993`, `fang2015`).
- Not on file: any cut-and-project of $\Lambda_{E_8}$ onto $V_{5,1}$ with a 6D window in $V_\perp$,
  its 2D pattern, diffraction spectrum, inflation factor under $W$, or local phason rearrangements.

## Tested
1. Exact SymPy verification of $P_{5,1}, P_{5,2}$, $A_4 = \Lambda_{E_8} \cap V_5$,
   $A_4^{\text{still}} = \Lambda_{E_8} \cap V_4$, glue group $\Lambda_{E_8} / (A_4^{\text{still}} \oplus A_4)
   \cong \mathbb{Z}/5\mathbb{Z}$, and the integer inflation operator $\Sigma = (I + W + W^{-1})|_{V_5}$.
2. Exhaustive cut-and-project enumerations on $\Lambda_{E_8}$:
   - Pure $A_4$ slice ($x_{V_4} = 0$, disk window $|x_{5,2}| \le R_2 = 1.0$, plus $R_2 = \sqrt{4/5}$),
   - Full 6D $E_8$ covering-radius ball window ($|x_\perp|^2 = |x_{V_4}|^2 + |x_{5,2}|^2 \le R_{\text{cov}}^2 = 1.0$),
   - Full 6D $E_8$ root-shell ball window ($|x_\perp|^2 \le 2.0$, inner patch $R_{\text{screen}} = 6.0$).
3. Tests of 5-fold and 10-fold rotational symmetry, aperiodicity, bond lengths and bond-angle stars,
   2D Bragg diffraction peaks $I(\mathbf{k})$, exact inflation ($\Sigma$ for $\varphi$, $\Sigma^2$ for $\varphi^2$),
   and window shifts ($\delta w \in V_{5,2}$ vs $\delta w \in V_4$).
4. Standalone SVG drawings: `screen_A4.svg`, `screen_E8_ball.svg`, `diffraction_5fold.svg`, `phason_shift.svg`.

## Predictions (written before running)
- **Q1 (Exact 72/144 split from $W$ alone):** $K = (2(W + W^{-1}) + I)P_5$ satisfies $K^2 = 5P_5$, giving
  exact orthogonal projectors $P_{5,1} = \tfrac{1}{2}(P_5 + K/\sqrt{5})$ ($72^\circ$ plane $V_{5,1}$) and
  $P_{5,2} = \tfrac{1}{2}(P_5 - K/\sqrt{5})$ ($144^\circ$ plane $V_{5,2}$), swapped by $\sqrt{5} \mapsto -\sqrt{5}$.
- **Q2 (Five glue cosets and 6D ball layering):** $\Lambda_{E_8} / (A_4^{\text{still}} \oplus A_4) \cong
  \mathbb{Z}/5\mathbb{Z}$. For $|x_\perp|^2 \le R_\perp^2$: when $R_\perp^2 < 4/5$, only the $k = 0$ slice
  ($A_4$) enters; at $E_8$'s covering radius $R_\perp = 1$, the 10 minimal vectors $\pm c_j \in (A_4^{\text{still}})^*$
  of squared norm $4/5$ enter (cosets $k = \pm 1 \bmod 5$, each a disk of radius $1/\sqrt{5}$ in $V_{5,2}$);
  at $R_\perp = \sqrt{2}$, norms $0, 4/5, 6/5, 2$ enter (all 5 cosets).
- **Q3 (Five-fold quasicrystal and Bragg diffraction):** Both the pure $A_4$ cut and the full 6D $R_\perp = 1$
  ball cut are aperiodic Delone sets with exact 10-fold symmetry, bond angles at multiples of $36^\circ$,
  and sharp Bragg peaks with consecutive peak radii in ratio $\varphi = (1 + \sqrt{5})/2$.
- **Q4 (Exact inflation factor from $W$):** $\Sigma = (I + W + W^{-1})|_{V_5}$ is an integer unimodular
  matrix ($\det \Sigma = +1$) on $A_4$ acting as $+\varphi I$ on $V_{5,1}$ and $-\varphi^{-1} I$ on $V_{5,2}$.
  For the pure $A_4$ disk cut, $\Sigma$ inflates the quasicrystal identically by factor $\varphi$. On the 5
  glue cosets, $\Sigma$ acts as $k \mapsto 3k \pmod 5$ (swapping $|y|^2 = 4/5$ and $6/5$), so on the full
  6D $R_\perp = 1$ ball, $\Sigma$ preserves the $k = 0$ layer while $\Sigma^2$ ($k \mapsto -k \bmod 5$)
  inflates the entire $R_\perp = 1$ point set by $\varphi^2$.
- **Q5 (Window shifts = phason flips vs coset shifts):** Shifting the window along $V_{5,2}$ ($\delta w =
  \epsilon f_1$) induces discrete local phason flips with quantized jump lengths (projections of $A_4$ roots)
  whose count scales roughly linearly with $\epsilon$ at small $\epsilon$, whereas shifting along $V_4$
  rescales the layer disk radii globally.

## Results [exact SymPy algebra + exhaustive Cholesky NumPy enumeration; 0 diff on rerun]

### 1. Exact $72^\circ / 144^\circ$ split, $A_4 \oplus A_4^{\text{still}}$ glue group, and integer inflation
- **Orthogonal projectors from $W$ alone:** $K = (2(W + W^{-1}) + I)P_5$ satisfies $K^2 = 5 P_5$, giving
  exact orthogonal projectors $P_{5,1} = \tfrac{1}{2}(P_5 + K/\sqrt{5})$ ($72^\circ$ plane $V_{5,1}$,
  $\operatorname{tr}(W P_{5,1}) = (\sqrt{5}-1)/2 = 2\cos 72^\circ$) and $P_{5,2} = \tfrac{1}{2}(P_5 - K/\sqrt{5})$
  ($144^\circ$ plane $V_{5,2}$, $\operatorname{tr}(W P_{5,2}) = -(\sqrt{5}+1)/2 = 2\cos 144^\circ$), swapped
  identically by $\sqrt{5} \mapsto -\sqrt{5}$.
- **Lattice decomposition:** $\Lambda_{E_8} \cap V_5 = A_4$ (20 movers, $\det G_{A_4} = 5$) and
  $\Lambda_{E_8} \cap V_4 = A_4^{\text{still}}$ (20 still roots, $\det G_{\text{still}} = 5$). Every lattice
  vector lies in one of 5 glue cosets $\Lambda_{E_8} / (A_4^{\text{still}} \oplus A_4) \cong \mathbb{Z}/5\mathbb{Z}$
  generated by a root $g$ with $|g_{V_4}|^2 = 4/5$ and $|g_{V_5}|^2 = 6/5$. The 240 roots split by coset as
  $k = 0$: 40 ($20 + 20$), $k = 1, 2, 3, 4$: 50 each.
- **Exact inflation from $W$:** In the simple-root basis of $A_4$, $\Sigma = (I + W + W^{-1})|_{V_5}$ is the
  integer matrix `[[0,1,0,-1],[0,1,1,-1],[-1,1,1,0],[-1,0,1,0]]` with $\det \Sigma = +1$, acting as $+\varphi I$
  on $V_{5,1}$ and $-\varphi^{-1} I$ on $V_{5,2}$, and multiplying the 5 glue cosets by $3 \pmod 5$. Its square
  coupled with $-P_{V_4}$, $T_2 = -P_{V_4} + (I + W + W^{-1})^2 P_5$, is an integer unimodular automorphism of
  $\Lambda_{E_8}$ ($\det T_2 = \pm 1$) sending cosets $k \mapsto -k \pmod 5$.

### 2. Cut-and-project datasets ($R_{\text{screen}} = 7.5$)
- **Pure $A_4$ slice ($x_{V_4} = 0$, $R_2 = 1.0$):** 261 points (`screen_A4.svg`). Exact 5-fold ($72^\circ$, error
  $1.61\times 10^{-14}$) and 10-fold ($36^\circ$, error $1.15\times 10^{-14}$) rotational symmetry; aperiodic
  (max inner translation match $0.704$). Shortest bond lengths: $0.459506$ (10 pairs, $0^\circ \bmod 36^\circ$)
  and $0.743496 = \varphi \times 0.459506$ (360 pairs, exact ratio $\varphi$).
- **6D $E_8$ ball below $4/5$ ($R_\perp = 0.89$, $R_\perp^2 = 0.7921 < 4/5$):** 191 points, all in coset $k = 0$
  ($x_{V_4} = 0$).
- **6D $E_8$ covering-radius ball ($R_\perp = 1.0$):** 711 lattice points (`screen_E8_ball.svg`): 261 in $k = 0$
  ($|x_{V_4}|^2 = 0$), 225 in $k = 1$, and 225 in $k = 4$ ($|x_{V_4}|^2 = 4/5$). Because each minimal vector
  in $(A_4^{\text{still}})^*$ of norm $4/5$ sits in a 5-fold fiber over the same $V_{5,1}$ position (5 points per
  coset), the 711 $E_8$ points collapse to **351 distinct 2D points** ($261 + 45 + 45$), with shortest nonzero
  2D bond length $0.390879 = \sqrt{2/5}/\varphi$ (190 pairs, 38 along each of the 5 directions $18^\circ \bmod 36^\circ$).
- **6D $E_8$ root-shell ball ($R_\perp = \sqrt{2}$, $R_{\text{screen}} = 5.5$):** 4,181 points across all 5 cosets
  ($V_4$ squared norms $0, 4/5, 6/5, 2$).

### 3. Bragg diffraction & exact inflation
- **2D Bragg diffraction (`diffraction_5fold.svg`):** Sharp 10-fold diffraction rings. Along the $18^\circ$ ray,
  exact dual vectors of $A_4^*$ give bright Bragg peaks at $k_\parallel = 6.429801$ ($I = 0.1500$),
  $10.403636$ ($I = 0.5259$), and $16.833436$ ($I = 0.7892$), with consecutive radial ratios
  $1.6180339887$ and $1.6180339887$ (exact $\varphi$ to 10 digits).
- **Exact inflation:**
  - Pure $A_4$: all 31 of 31 points in the deflated window ($|x_{5,2}| \le 1/\varphi$, $|x_{5,1}| \le 7.5/\varphi$)
    map under $\Sigma$ into the pattern with exact radial scaling $\varphi$ (max error $8.9\times 10^{-16}$).
  - Full 6D $E_8$ ball $R_\perp = 1$: all 51 of 51 points in the deflated 6D window map under $T_2$ into the
    $R_\perp = 1$ pattern with exact radial scaling $\varphi^2$ (max error $8.9\times 10^{-16}$).

### 4. Window shifts (phasons along $V_{5,2}$ vs $V_4$ shifts)
- **Along $V_{5,2}$ ($\delta w = \epsilon f_1$, `phason_shift.svg`):** Local phason rearrangements inside $r \le 6.8$:
  for pure $A_4$, $(211\text{ base})$: $\epsilon = 0.10$ flips 3 pairs (all jump $0.45951$), $\epsilon = 0.15$
  flips 9 pairs (all $0.45951$), $\epsilon = 0.25$ flips 21 pairs (all $0.45951$), $\epsilon = 0.40$ flips 42
  pairs (41 at $0.45951$, 1 at $0.74350$). For the full 6D $E_8$ ball ($R_\perp = 1$): $\epsilon = 0.15$ flips
  25 pairs at quantized lengths $\{0.39088, 0.45951, 0.63246\}$.
- **Along $V_4$ ($\delta w$ along $b$ or a minimal still weight):** Rescales entire coset disk radii globally
  and activates new cosets ($k = 2, 3$ appear from $\epsilon = 0.15$ along $b$ or $\epsilon = 0.30$ along a still
  weight), lifting the 5-fold $V_4$-fiber degeneracy and changing total counts ($656 \to 941$ along $b$ at $\epsilon = 0.50$).

## Verdicts on Predictions
- **Q1:** **HELD** (exact SymPy verification of $K^2 = 5P_5$, traces $2\cos 72^\circ$ and $2\cos 144^\circ$,
  and $\sqrt{5} \mapsto -\sqrt{5}$ swap).
- **Q2:** **HELD** (only $k = 0$ below $R_\perp^2 = 4/5$; $k = 0, 1, 4$ at $R_\perp = 1$; all 5 cosets at $R_\perp = \sqrt{2}$).
  *New finding:* each $k = \pm 1$ screen point in $R_\perp = 1$ carries a 5-fold $V_4$-fiber of the 5 minimal
  still-$A_4^*$ weights of norm $4/5$ (711 $E_8$ points = 351 distinct 2D points).
- **Q3:** **HELD** (10-fold symmetry to $10^{-14}$, aperiodic, sharp Bragg peaks along $18^\circ \bmod 36^\circ$
  with exact radial ratio $\varphi$).
- **Q4:** **HELD** (31/31 exact $\varphi$-inflation under $\Sigma$ for pure $A_4$; 51/51 exact $\varphi^2$-inflation
  under $T_2 = -P_{V_4} + (I + W + W^{-1})^2 P_5$ for the 6D $R_\perp = 1$ ball).
- **Q5:** **HELD** ($V_{5,2}$ shifts induce discrete local phason flips with quantized jump lengths
  $0.45951, 0.39088, 0.63246$; $V_4$ shifts globally activate/resize coset layers).

## Published relatives (cited and set apart)
- **Elser and Sloane (1987)** (`elser1987`): cut-and-project of $E_8$ onto a 4D $H_4$ quasicrystal of symmetry
  $[3,3,5]$; here we project onto a 2D $72^\circ$ eigenplane $V_{5,1}$ inside the 4-space $V_5$ fixed by the
  tick $W$, with a 6D complementary window $V_4 \oplus V_{5,2}$.
- **Moody and Patera (1993)** (`moody1993`): quasicrystals in 1 to 4 dimensions from $E_8$ via the icosian ring
  over $\mathbb{Z}[\varphi]$; already cited for the icosian structure of the clock of five (`CRY-1127`), here
  realized explicitly as the $W$-eigenplane cut-and-project with $\Sigma = (I + W + W^{-1})|_{V_5}$ as inflation.
- **Fang and Irwin (2015)** (`fang2015`) and **Truini, Marrani, Rios and Irwin (2021)** (`truini2020`): use
  $E_8$ / Elser-Sloane quasicrystal projections and $E_8$ Kac-Moody structures in physics; our 2D screen plane
  and 6D complement are selected without free parameters by the 9-reflection affine Coxeter element $W$.
- **Boyle and Mygdalas (2026)** (`boyle2026`): spacetime quasicrystals (listed in `paper/refs.bib`).

## Limits
- One exploratory round, standard reflection order `(4,2,3,5,1,6,7,8,0)`. Spherical/disk windows used here
  (`R_2 = 1.0`, `R_perp = 1.0`); the canonical Voronoi window of $A_4$ (a decagon) was not separately tested,
  so the $R_2 = 1.0$ cut includes 10 short $0.4595$ pairs around the inner ring. Nothing in Lean.

