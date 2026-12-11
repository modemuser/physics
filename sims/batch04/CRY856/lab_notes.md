# Run batch4/CRY856: second read of CRY-856 (`sims/run1789` item f) and the deciding calculation

2 Dec 2026. Part B item B4 (`notes/batch4/QUEUE.md`). Independent verification of `CRY-856` (`sims/run1789/f_coleman_mandula.py`) and execution of the deciding calculation named in `CRY-856` and `QUEUE.md`.

## Searched first

Commands run before any code or predictions:
- `.venv/bin/python scripts/registry.py find CRY-856 isometry direct sum` (230 matches; top match `CRY-856`).
- `.venv/bin/python scripts/registry.py find label translation interacting step commutes` (32 matches; top match `CRY-856`).
- `.venv/bin/python scripts/seen.py CRY-856 run1789 isometry` (2 matches: `MAP.md`, `registry/results/crystal.jsonl`).
- `.venv/bin/python scripts/seen.py label-dependent translation U_int direct sum` (2 matches: `MAP.md`, `registry/results/crystal.jsonl`).
- `.venv/bin/python scripts/registry.py find CRY-647 fusion interaction` (4 matches; `CRY-856`, `CRY-645`, `CRY-647`, `CRY-652`).
- `ls -la sims/batch4/CRY856 notes/batch4/CRY856.md notes/batch4/review/CRY856.md`: confirmed all three target paths did not exist.

Files read:
- `CRY-856`, `CRY-832`, `CRY-647`, `CRY-552`, `CRY-853` in `registry/results/crystal.jsonl`.
- `sims/run1789/f_coleman_mandula.py`, `sims/run1789/results_f.json`, `sims/run1789/lab_notes.md` (item 6).
- `sims/run1684/lib84.py`, `sims/run1684/lib60.py`, `sims/run1684/lib1659.py`, `sims/run1684/t4b.py`, `sims/run1684/lab_notes.md`.
- `sims/run1670/lib70.py`, `sims/run1670/d.py`, `sims/run1670/lab_notes.md`.
- `sims/run1673/a.py`, `sims/run1673/lab_notes.md`.
- `tower/charges.py` (imported by `deciding_commutator.py` solely to tag the neutral colourless subsets `B0` and `N0` via `electric` and `colour`); `tower/e8.py`, `tower/sixteen.py`, `tower/days.py` read for reference only (not imported).

## What is tested

1. **Direct-sum claim for hop-preserving isometries (`sims/run1789` item f):**
   - Independently reconstruct $E_{12} = E_8 \oplus M$ with Gram matrix $G = \mathrm{diag}(A_8, 1 - J)$, the 240 $E_8$ roots $R_8$, the 960 forward hops $H = \{n_j + e : j \in \{1..4\},\ e \in R_8\}$, the backward hops $-H$, and the four days $D_j$.
   - Check $D_j$ (isometry, $\det$, hops mapped into $H$ and $H \cup (-H)$, exact action on $n_k$ and $e$).
   - Check the stabiliser proof: all pairwise inner products in $H \cup (-H)$, characterise all pairs with inner product $-3$, verify their sums span $M$, prove that every linear (and affine) isometry of $(\mathbb{R}^{12}, G)$ keeping $H$ (or $H \cup (-H)$) is a direct sum $T|_{E_8} \oplus T|_M$, and determine the exact stabiliser group ($W(E_8) \times S_4$ for $H$; $W(E_8) \times (S_4 \times \mathbb{Z}_2)$ for $H \cup (-H)$).
   - Check for any edge case or counterexample (including affine translations, real non-integral isometries, or subtle loopholes in `f_coleman_mandula.py`).

2. **Deciding calculation (`[exp(-i theta (e.b) P_j), U_int]`):**
   Build `U_int` and `T_j(theta) = exp(-i theta (e.b) P_j)` independently in Python (both symbolic with `sympy` and numeric with `numpy`/`scipy`), and test commutation across all natural realizations of the interacting walk named in `CRY-856`:
   - **(a) Free step $U_0$** on an $N$-site ring along a cube axis (with 16 spinor/link components per $E_8$ label): verify $[T_j(\theta), U_0] = 0$ both for 1 walker and (additively) for 2 walkers.
   - **(b) 1-walker interacting step $U_{\text{int}}^{(1)} = \exp(-i m X) U_0$**:
     - with CRY-644's $(10,6)$ meeting $X_B$ (both all 60 roots and the 12 neutral Dirac-mate roots on $M_+ \leftrightarrow M_-$),
     - with CRY-647's orthogonal fusion coupling $X_{\text{fus}}$ ($e_1 \cdot e_2 = 0$, both full and neutral same-copy Dirac-mate coupling $N_0 = I_4 \otimes P_{16}$).
   - **(c) 2-walker on-site contact interacting step $U_{\text{int}}^{(2)} = V_{\text{contact}}\, (U_0 \otimes U_0)$ on an $N$-site ring** (run 1684's contact meeting $X$, plus CRY-647's fusion contact):
     - with additive generator $G^{(2)} = (e_1 \cdot b) P_{j,1} + (e_2 \cdot b) P_{j,2}$ and $T_j^{(2)}(\theta) = \exp(-i \theta G^{(2)})$,
     - testing BOTH a label-preserving on-site $X$ contact ($V_{\text{contact}} = \exp(-i g \sum_x |x,x\rangle\langle x,x| \otimes (X_1 \otimes X_2) \otimes I_{E_8})$) AND a label-changing $(10,6)$ / CRY-647 fusion contact ($e_1 + e_2 \to e_1' + e_2'$ or fusion $(e_1, e_2) \to e_1 + e_2$).
   - Identify any invariant subspaces where commutation holds (e.g. $k = 0$, $e \cdot b = 0$, or fixed common $e \cdot b$).

## Predictions (written BEFORE running any code)

- **P1 (Direct-sum claim):** The claim in `sims/run1789` item (f) is **TRUE** and admits **no counterexample** among linear or affine isometries of $(\mathbb{R}^{12}, G)$ keeping $H$ (or $H \cup (-H)$).
  - $D_j$ keeps $28$ of $960$ hops in $H$ ($e \cdot b = 0$ on link $j$) and $58$ in $H \cup (-H)$ ($28$ with $e \cdot b = 0$ plus $30$ with $e \cdot b = -2$ on link $j$).
  - Inner products on $(H \cup (-H))^2$ lie in $\{-3,-2,-1,0,1,2,3\}$; $-3$ occurs exclusively for pairs $s(n_j + e), s(n_k - e)$ with $j \ne k$, $s \in \{+1,-1\}$, whose sums $\pm(n_j + n_k)$ span the 4-dimensional space $M$. Hence any isometry keeping $H$ (or $H \cup (-H)$) keeps $M$ and $E_8 = M^\perp$, and splits as $T|_{E_8} \oplus T|_M$ with exact stabiliser $W(E_8) \times S_4$ on $H$ (and $W(E_8) \times (S_4 \times \mathbb{Z}_2)$ on $H \cup (-H)$). Any affine isometry $x \mapsto A x + v$ keeping $H$ or $H \cup (-H)$ must have $v = 0$.
- **P2 (Free step):** $T_j(\theta) = \exp(-i\theta (e\cdot b) P_j)$ commutes identically with the free walk $U_0$ (and $T_j^{(2)}(\theta)$ with $U_0 \otimes U_0$), symbolically and numerically ($0$ to machine precision).
- **P3 (1-walker interacting step with CRY-644 / CRY-647 label-changing meeting):**
  $[T_j(\theta), U_{\text{int}}^{(1)}] \ne 0$ symbolically and numerically for generic $\theta$ and $k_j \ne 0$. Specifically:
  - In CRY-644's neutral $(10,6)$ meeting $B_0$, 10 of the 12 neutral joining roots $h$ have $h \cdot b \ne 0$ ($\pm 1, \pm 2, \pm 3$), so $f \cdot b \ne e_1 \cdot b$ across 5 of 6 copy pairs; only $\pm(\tau_1 + \tau_3)$ has $h \cdot b = 0$.
  - In CRY-647's same-copy neutral coupling $N_0$, copies with $\tau_c \cdot b \ne 0$ (copies 1, 3, 4) have $(e_1 + e_2) \cdot b \ne 0$, breaking commutation; only copy 2 ($\tau_2 \cdot b = 0$) can have $(e_1 + e_2)\cdot b = 0$.
- **P4 (2-walker contact interacting step with run 1684's $X$ or CRY-647's fusion):**
  $[T_j^{(2)}(\theta), U_{\text{int}}^{(2)}] \ne 0$ symbolically and numerically whenever two walkers have $e_1 \cdot b \ne e_2 \cdot b$ and interact at a site ($g \ne 0$, $N \ge 2$), **even when the contact operator $X$ preserves each walker's $E_8$ label**. Because $T_j^{(2)}(\theta)$ translates the two labels by different displacements $\theta (e_1\cdot b)$ and $\theta (e_2 \cdot b)$, a coinciding pair $(x, x)$ is shifted to $(x + \theta(e_1\cdot b),\, x + \theta(e_2\cdot b))$, which is no longer on-site. Commutation fails even for integer shifts $\theta = 1$ whenever $(e_1 - e_2)\cdot b \not\equiv 0 \pmod N$. Commutation holds only on sectors where $e_1 \cdot b = e_2 \cdot b$ is preserved (in particular on the 28-root subspace $e \cdot b = 0$, where $T_j(\theta) = I$).

## Results

### 1. Direct-sum claim for hop-preserving isometries (`verify_isometries.py`, `results_isometries.json`; exact integer & SymPy arithmetic)

- **$E_{12}$ and days $D_j$**: Independently verified $\det(A_8) = 1$, $\det(G) = \det(1 - J) = -3$, $|R_8| = 240$, $b \cdot b = 30$, and $e \cdot b$ distribution on $R_8$: $\{0: 28,\ \pm 1: 30,\ \pm 2: 30,\ \pm 3: 20,\ \pm 4: 15,\ \pm 5: 6,\ \pm 6: 5\}$. Each $D_j$ ($j = 1,\dots,4$) satisfies $D_j^T G D_j = G$, $\det(D_j) = 1$, and exact formulas $D_j n_j = n_j$, $D_j n_k = n_k + 15 n_j + b$ ($k \ne j$), $D_j e = e + (e\cdot b) n_j$. Each $D_j$ keeps **28** of the 960 hops in $H$ (those on link $j$ with $e \cdot b = 0$) and maps **30** more (those on link $j$ with $e \cdot b = -2$) into $-H$, for **58** in $H \cup (-H)$. Note on wording in `CRY-856`: on the other 212 hops of link $j$ ($e \cdot b \ne 0$), the $E_8$ part stays $e$ (norm 2) and only the link part changes to $(1 + e\cdot b) n_j \ne n_j$; it is the 720 hops on the other three links $k \ne j$ that get $E_8$ part $e + b$ of norm $32 + 2(e\cdot b) \ge 20$.
- **Proof of the direct-sum claim (no counterexample)**:
  - Pairwise inner products on $H \times H$ lie in $\{-3, -2, -1, 0, 1, 2\}$ and on $(H \cup (-H))^2$ in $\{-3, -2, -1, 0, 1, 2, 3\}$.
  - Exhaustive check over all $1920 \times 1920$ pairs confirms that $\langle h_1, h_2 \rangle = -3$ occurs ONLY (5760 ordered pairs in $H \cup (-H)$, 2880 in $H$) when $h_1 = s(n_j + e)$ and $h_2 = s(n_k - e)$ with $j \ne k$, $s \in \{+1, -1\}$, $e \in R_8$.
  - Their sums $h_1 + h_2$ are the 6 vectors $n_j + n_k$ ($j < k$) in $H$ (12 vectors $\pm(n_j + n_k)$ in $H \cup (-H)$), all lying in $M$ (zero $E_8$ part) and spanning $M$ (**rank 4**).
  - Since $\mathrm{span}_\mathbb{R}(H) = \mathbb{R}^{12}$ (rank 12) and $G|_M = 1 - J$ is nondegenerate ($\det = -3$), any linear isometry $T \in O(\mathbb{R}^{12}, G)$ keeping $H$ (hence $-H$ and $H \cup (-H)$) or $H \cup (-H)$ permutes those sums, so $T(M) = M$ and $T(E_8) = T(M^\perp) = M^\perp = E_8$, giving $T = T|_{E_8} \oplus T|_M$ directly.
  - Exhaustive check of signed link permutations confirms $\mathrm{Stab}_{O}(H)$ acts on $M$ as $S_4$ (24 elements, generated by the reflections in $n_j - n_k$) and on $E_8$ as $W(E_8)$, so the linear stabiliser is $\mathrm{Stab}_{O}(H) = W(E_8) \times S_4$; on $H \cup (-H)$ it acts on $M$ as $S_4 \times \mathbb{Z}_2$ (48 elements: one global sign $\pm 1$ times $S_4$), so $\mathrm{Stab}_{O}(H \cup (-H)) = W(E_8) \times (S_4 \times \mathbb{Z}_2)$.
  - **Affine isometries $T(x) = A x + v$ ($A^T G A = G$)**:
    - For $H \cup (-H)$, the centroid is $0$ (and $\mathrm{aff}(H \cup (-H)) = \mathbb{R}^{12}$), forcing $v = 0$, so the affine stabiliser equals the linear stabiliser $W(E_8) \times (S_4 \times \mathbb{Z}_2)$.
    - For $H$ alone, every $h \in H$ lies in the hyperplane $\Pi = \{x : \langle x, w \rangle = -3\}$ ($w = \sum_j n_j = (0^8; 1,1,1,1)$, $\langle w, w \rangle = -12$). From $\langle A(h_1 - h_2), v \rangle = 0$ we get $v = c\, A w$, and $2 - 6c - 12c^2 = 2 \implies c \in \{0, -1/2\}$. Preserving the centroid $\frac{1}{4} w$ gives either $(c = 0,\ A w = w,\ v = 0)$ or $(c = -1/2,\ A w = -w,\ v = \frac{1}{2} w \ne 0)$. Indeed, the affine reflection across $\Pi$,
      $$S(x) = R_w(x) + \frac{1}{2} w, \qquad R_w(x) = x + \frac{1}{6}\langle x, w \rangle w,$$
      satisfies $R_w^T G R_w = G$ ($\det R_w = -1$), fixes all 960 hops of $H$ pointwise ($S(h) = h\ \forall h \in H$, verified in SymPy), and generates the second coset: the full affine stabiliser of $H$ is $(W(E_8) \times S_4) \times \mathbb{Z}_2$. The direct-sum splitting across $E_8 \oplus M$ still holds because $R_w = I_{E_8} \oplus R_w|_M$ (direct sum) and $v \in \{0, \frac{1}{2}w\} \subset M$ (with $S$ shifting $E_8$ as a subset by $\frac{1}{2}w \in M$ while its linear part fixes $E_8$ and $M$).

### 2. Deciding calculation: `[exp(-i theta (e.b) P_j), U_int]` (`deciding_commutator.py`, `results_commutator.json`)

**Answer: NO, $\exp(-i\theta (e\cdot b) P_j)$ does NOT commute with $U_{\text{int}}$**, both symbolically and numerically, under both CRY-644 / run 1684's meeting $X$ and CRY-647's fusion.

- **Symbolic (`sympy`)**:
  1. **1-walker step** $U_{\text{int}}^{(1)}(k) = e^{-i m X} U_0(k)$ coupling two labels $(e_1, f)$ with $c_1 = e_1 \cdot b$, $c_2 = f \cdot b$:
     - Free step: $[T_j(\theta), U_0(k)] = 0_{2\times 2}$ identically.
     - Interacting step:
       $$[T_j(\theta), U_{\text{int}}^{(1)}(k)]_{1,0} = i\,e^{-i\phi}\sin(m)\,\big(e^{-i\theta c_1 k} - e^{-i\theta c_2 k}\big) \ne 0$$
       and generator commutator $[(e\cdot b) P_j, U_{\text{int}}^{(1)}(k)]_{1,0} = i k (c_1 - c_2) e^{-i\phi}\sin(m) \ne 0$ whenever $c_1 \ne c_2$, $k \ne 0$, and $\sin m \ne 0$.
  2. **2-walker on-site contact step** on an $N = 3$ ring ($k \in \{-2\pi/3, 0, 2\pi/3\}$) with **label-preserving** contact $V_{\text{contact}} = I + (e^{-i g} - 1) \sum_x |x,x\rangle\langle x,x|$ and additive generator $G^{(2)} = c_1 P_{j,1} + c_2 P_{j,2}$:
     - Free step: $[T_j^{(2)}(\theta), U_0^{(2)}] = 0_{9\times 9}$ identically.
     - Non-Umklapp transition $(0,0) \to (2\pi/3, -2\pi/3)$ (matrix entry $(6, 4)$):
       $$[T_j^{(2)}(\theta), U_{\text{int}}^{(2)}]_{6,4} = -\frac{u_2^2}{3}\,e^{-i g}(e^{i g} - 1)\,\Big(e^{\frac{2\pi i}{3}(c_2 - c_1)\theta} - 1\Big) \ne 0,$$
       $$[G^{(2)}, V_{\text{contact}}]_{6,4} = -\frac{2\pi}{9}(c_1 - c_2)\,e^{-i g}(e^{i g} - 1) \ne 0$$
       whenever $c_1 \ne c_2$ and $g \notin 2\pi \mathbb{Z}$.
     - When $c_1 = c_2$: the non-Umklapp entries vanish for ALL $\theta \in \mathbb{R}$, and the full $9 \times 9$ commutator vanishes identically for integer lattice translations ($\theta = 1$, $c_1 = c_2 \in \mathbb{Z}$). For non-integer $\theta$, Umklapp transitions ($k_1 + k_2$ jumping by $\pm 2\pi$) make $[T_j^{(2)}(\theta), V_{\text{contact}}] \ne 0$ on a discrete ring unless $\theta c_1 \in \mathbb{Z}$.

- **Numeric on the 16-component 1D lattice walk ($N = 5$ ring, $m = 0.25$, $g = 0.30$, $\theta = 0.37$ and $\theta = 1$)**:
  1. **1-walker full 64-pair space ($1024 \times 5 = 5120$ dims)**:

     | Coupling | $\|[T, U_0]\|_F$ | $\|[T(0.37), U_{\text{int}}]\|_F$ | $\|[T(1), U_{\text{int}}]\|_F$ | $\|[G, U_{\text{int}}]\|_F$ |
     |---|---|---|---|---|
     | CRY-644 all 60 $(10,6)$ (`B_all/15`) | `0.00e+00` | `5.0825` | `5.8346` | `21.1855` |
     | CRY-644 neutral 12 (`B0/3`) | `0.00e+00` | `9.1853` | `13.2810` | `29.8603` |
     | CRY-647 all orth (`O_fus/35`) | `0.00e+00` | `3.7270` | `3.8187` | `21.2642` |
     | CRY-647 neutral (`N0`) | `0.00e+00` | `20.1793` | `21.6814` | `77.0623` |

     Edge distribution of $(f - e_1) \cdot b = -(e_1 + e_2) \cdot b$:
     - `B0` (192 edges): `{-3: 16, -2: 16, -1: 48, 0: 32, 1: 48, 2: 16, 3: 16}` (160 of 192 edges break $e\cdot b$).
     - `N0` (64 edges): `{-4: 8, -2: 16, 0: 16, 2: 16, 4: 8}` (48 of 64 edges break $e\cdot b$); per copy: copy 1 `{2: 8, 4: 8}`, copy 2 `{-4: 8, -2: 8}`, copy 3 `{0: 8, 2: 8}`, copy 4 `{-2: 8, 0: 8}`. All four copies fail to commute (`copy_1,2`: `12.2772` at $\theta = 0.37$; `copy_3,4`: `7.2713`).
  2. **2-walker contact meeting $X_{16}$ of run 1684 ($N = 5$ ring, label-preserving $V_{\text{contact}} = \exp(-i g \sum_x |x,x\rangle\langle x,x| \otimes X_{16}\otimes X_{16})$, 5 total-momentum blocks of dim 1280)**:

     | $(c_1, c_2) = (e_1\cdot b, e_2\cdot b)$ | $\|[T^{(2)}, U_0^{(2)}]\|_F$ | $\|[T^{(2)}(0.37), U_{\text{int}}^{(2)}]\|_F$ | $\|[T^{(2)}(1), U_{\text{int}}^{(2)}]\|_F$ | $\|[G^{(2)}, U_{\text{int}}^{(2)}]\|_F$ |
     |---|---|---|---|---|
     | `(0, 0)` | `0.00e+00` | `0.0000` | `0.0000` | `0.0000` |
     | `(1, 1)` | `0.00e+00` | `11.1027` | `1.55e-15` | `38.0059` |
     | `(1, 0)` | `0.00e+00` | `9.1394` | `15.1221` | `26.8742` |
     | `(1, -1)` | `0.00e+00` | `11.3912` | `15.1221` | `38.0059` |
     | `(2, -1)` | `0.00e+00` | `14.1638` | `15.1221` | `60.0926` |
     | `(6, -6)` | `0.00e+00` | `14.1274` | `15.1221` | `228.0355` |

  3. **2-to-1 CRY-647 fusion vertex** (`e1 = (0,0,1,1,1,1,0,0)` with $c_1 = -1$, `e2 = (0,1,0,1,1,1,0,0)` with $c_2 = -2$, $e_1 \cdot e_2 = 0$, fused $c_{\text{sum}} = -3$): intertwiner defect $\|T_{\text{fus}}(\theta) F_{\text{fus}} - F_{\text{fus}} T^{(2)}(\theta)\|_F$ is `2.4542` ($\theta = 0.37$), `3.1623` ($\theta = 1$), and `14.8687` for the generator $G$.

## Failed predictions and slips

- **Failed sub-prediction in P1 (`$v = 0$` for affine isometries keeping $H$)**: P1 claimed any affine isometry $x \mapsto A x + v$ keeping $H$ must have $v = 0$ (which holds for $H \cup (-H)$). That sub-claim **failed** for $H$ alone: my first proof assumed $A w = w$ circularly before ruling out $v \ne 0$. Because $H$ lies in the hyperplane $\langle x, w \rangle = -3$, the affine reflection $S(x) = R_w(x) + \frac{1}{2}w$ ($v = \frac{1}{2}w \ne 0$, $A w = -w$) fixes all 960 hops of $H$ pointwise, making the affine stabiliser of $H$ equal to $(W(E_8) \times S_4) \times \mathbb{Z}_2$ (while the direct-sum conclusion across $E_8 \oplus M$ still holds because $R_w = I_{E_8} \oplus R_w|_M$ and $\frac{1}{2}w \in M$). Caught by the independent audit and fixed in `verify_isometries.py`.
- **Failed sub-prediction in P3 (CRY-647 $N_0$ copy 2)**: I predicted that in CRY-647's same-copy neutral coupling $N_0$, copy 2 ($\tau_2 \cdot b = 0$) might have $(e_1 + e_2) \cdot b = 0$ and commute. This **failed**: in `N0` every copy splits equally between the up-type neutral Higgs component ($T_3 = +1/2, Y = -1/2$) and the down-type component ($T_3 = -1/2, Y = +1/2$), which have different $h \cdot b$ differing by $2$ (and copy ordering in `TR_PLUS` differs from `tau_1..tau_4`), so copies 1 and 2 have zero commuting edges (`{2,4}` and `{-4,-2}`), while copies 3 and 4 each have 8 commuting edges and 8 non-commuting (`{0,2}` and `{-2,0}`). All four copies fail to commute (`12.28` and `7.27`).
- **Umklapp subtlety in P4 / script development**: On a finite $N$-site ring with momentum eigenvalues $k_m \in (-\pi, \pi]$, even when $c_1 = c_2 \ne 0$, a continuous parameter $\theta \notin \mathbb{Z}$ fails to commute with an on-site contact interaction because Umklapp processes shift $k_1 + k_2$ by $\pm 2\pi$ (`11.1027` at $(1,1)$, $\theta = 0.37$). Only integer lattice shifts ($\theta \in \mathbb{Z}$, giving `1.55e-15` at $\theta = 1$) or non-Umklapp transitions preserve $c (P_1 + P_2)$ on the discrete ring.
- **Script slips fixed during run**: (1) Solving for the intertwiner $T_1$ along the 1D $x$-axis alone yielded an 11-dimensional nullspace; fixed to solve over 3D momenta $k = (k_x, k_y, k_z)$, giving the unique 1D intertwiner. (2) SymPy's `subs({c2_s: c1_s, c1_s: n_int_s})` performed parallel substitution leaving `c1_s` in `c2_s`, and `(-1)**(1/3)` needed `expand_complex` to simplify `P_contact_k` cleanly; both fixed.

## Limits

- The spatial walk tests use the 1D reduction along the $x$-axis on an $N = 5$ periodic ring (exact per total momentum block; $N = 3$ in SymPy) rather than the full 3D BCC lattice of links; the mechanism ($e_1\cdot b \ne e_2\cdot b$ and $(f - e_1)\cdot b \ne 0$) depends only on $P_j$ and $b$, so it holds identically in 3D.
- The 2-walker contact test evaluates each fixed pair $(c_1, c_2)$ separately for the label-preserving $X_{16}$ contact (dimension $6400$ per pair) and a representative orthogonal pair for 2-to-1 fusion, rather than the full $64^2 \times 16^2 \times N^2$ Hilbert space at once.
- Not Lean.

