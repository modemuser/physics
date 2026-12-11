# E16SubStages (J3): 7 quaternion sub-stages, octonion compatibility, and the 11-row in $E_{16}$

**Status:** **Exploration: leads, not results** (`notes/batch4/QUEUE.md` line 200). Exact arithmetic (`fractions`, `sympy`, finite group enumerations); not Lean, not second-read.

## Searched first

Ran `.venv/bin/python scripts/registry.py find` and `.venv/bin/python scripts/seen.py` twice with different queries, plus follow-up lookups:
1. `CRY-532 E16 octonion Fano` -> `registry.py find`: 0 hits (threshold 2/4); `seen.py`: 0 hits.
2. `CRY-852 11 orthonormal row` -> `registry.py find`: 521 records (`CRY-852` [4/4], `CRY-461` [3/4], ...); `seen.py`: 14 lines (`MAP.md`, `notes/BOXES.md`, `registry/results/crystal.jsonl`, `paper/core.tex`, `paper/spine.tex`).
3. `CRY-532` alone -> `registry.py find`: `CRY-531` (proven $d=3$ in `Physics/SpaceTime/FourNullLinks.lean`), `CRY-532` (computed $d=1..8$ in `sims/run1612`), `CRY-533`, `CRY-534`, `CRY-540`, `CRY-541` (`Physics/SpaceTime/NullLinksAllStoreys.lean`), `CRY-544`; `seen.py`: includes `Physics/SpaceTime/SpaceTimeNullLinks.lean` and `notes/batch4/SpaceTimeNullLinks.md`.
4. `ls sims/batch4/ notes/batch4/` -> neither `sims/batch4/E16SubStages/` nor `notes/batch4/E16SubStages.md` existed; both target paths free.

Read:
- `the working rules`, `notes/HANDOVER.md`, `notes/ATLAS-STACK-WEB.md`, `notes/batch4/QUEUE.md` (Part J3, lines 187–200)
- `sims/run1788/row.py`, `sims/run1788/extra.py`, `sims/run1788/lab_notes.md`, `sims/run1780/base.py`
- `notes/batch4/RowOfSeven.md`, `notes/batch4/SpaceTimeNullLinks.md`

## What is tested and why

In $E_{16}$ ($9 + d$ with $d = 7$), the lattice $M_7 = E_8^\perp$ has rank $8$, signature $(7,1)$, determinant $-7$, and a $\mathbb{Z}$-basis of $8$ forward null links $\{n_0,\dots,n_7\}$ with Gram matrix $1 - J_8$ (`CRY-532`). Part J3 probes three exact structural questions on $E_{16}$:
1. **7 quaternion sub-stages:** Indexing $\{n_0,\dots,n_7\}$ by $\{1, e_1,\dots,e_7\}$ with a Fano plane on $\{1,\dots,7\}$, test the 7 four-link subsets $S_\alpha = \{1, e_a, e_b, e_c\}$ (Gram matrix, signature, saturation/primitivity, pairwise intersections, and the relation between the 3 $(2,2)$ space axes of a sub-stage $S_\alpha$ and the 7 $(4,4)$ octonion space axes of $E_{16}$).
2. **Compatibility with $S_8$ and Weyl reflections:** Count exactly how many unsigned Fano-plane sub-stage systems and how many signed octonion multiplication tables (alternative / normed composition algebras) exist on $\{n_0,\dots,n_7\}$; determine the exact action and stabilizer of the tail reflections $s_{10}\dots s_{16}$ ($W(A_7) \cong S_8$) and $s_{11}\dots s_{16}$ ($W(A_6) \cong S_7$) in Bourbaki numbering (and note 0-based indices `9..15`, `10..15`).
3. **The 11-row ($3 + 1 + 7$) in $E_{16}$:** Construct the explicit 16-dimensional orthonormal vectors $E_1,\dots,E_{11}$ (and check the node-6 extension $E_{\text{ext}}$), verify $\alpha_{6+a} = E_{a+1} - E_a$ for nodes $7..16$, verify the decomposition $E_{16}\otimes\mathbb{Q} = A_3 \oplus \mathbb{R}^{12} \oplus \langle\nu\rangle$ with $\nu = w - 7\tau_4$, and compute the day vector $b$ along the row.

## Predictions (written BEFORE running any code)

- **P1 (7 quaternion sub-stages):**
  - Each $S_\alpha = \{n_0, n_a, n_b, n_c\}$ has $4\times 4$ Gram matrix $1 - J_4$ with eigenvalues $+1$ (multiplicity $3$) and $-3$ (multiplicity $1$), signature $(3,1)$, determinant $-3$, and is a primitive sublattice of $E_{16}$ isomorphic to $M_3 = E_8^\perp \subset E_{12}$.
  - Any two distinct sub-stages $S_\alpha \cap S_\beta$ share **exactly 2 links** $\{n_0, n_c\}$ (where $\{c\} = L_\alpha \cap L_\beta$), with $2\times 2$ Gram matrix $\begin{pmatrix}0 & -1\\ -1 & 0\end{pmatrix} = 1 - J_2$, eigenvalues $+1, -1$, signature $(1,1)$, determinant $-1$ (a $1+1$ stage isomorphic to $M_1 \subset E_{10}$).

- **P2 (3 space axes of $S_\alpha$ vs 7 octonion space axes of $E_{16}$):**
  - Inside $S_\alpha = \{1, e_a, e_b, e_c\}$, the 3 space axes are the three $(2,2)$ splits $\{1, e_i\} \sqcup \{e_j, e_k\}$ ($i \in \{a,b,c\}$), represented by $u_{\alpha,i} = (n_0 + n_i) - (n_j + n_k)$ with $u_{\alpha,i}\cdot u_{\alpha,j} = 4\delta_{ij}$ and $u_{\alpha,i}\cdot w_\alpha = 0$.
  - Each split singles out the $1+1$ subset $\{1, e_i\}$, which is shared with **exactly 2 other** sub-stages $S_{\beta_1}, S_{\beta_2}$ (the other two Fano lines through $e_i$, since $3 - 1 = 2$).
  - Globally in $E_{16}$, the 7 Fano $(4,4)$ splits $S_\alpha \sqcup S_\alpha^c$ ($\alpha = 1..7$) give 7 vectors $v_\alpha = \sum_{u\in S_\alpha} n_u - \sum_{v\notin S_\alpha} n_v$ orthogonal to $w = \sum_{j=0}^7 n_j$ and mutually orthogonal with $v_\alpha \cdot v_\beta = 8\delta_{\alpha\beta}$, spanning the 7D space complement $w^\perp \subset M_7$.
  - Restriction to $S_\alpha$: $v_\alpha|_{S_\alpha} = (+1,+1,+1,+1)$, while for $\beta \neq \alpha$ meeting $S_\alpha$ at $\{1, e_i\}$, $v_\beta|_{S_\alpha}$ is $+1$ on $\{1, e_i\}$ and $-1$ on $\{e_j, e_k\}$, matching $u_{\alpha,i}$. Moreover $u_{\alpha,i} = \frac{1}{2}(v_{\beta_1} + v_{\beta_2})$ exactly.

- **P3 (Counts of Fano planes and signed octonion tables):**
  - Fixing $1 = n_0$: $S_7$ acts transitively on Fano planes with stabilizer $GL(3,2) = PSL(3,2)$ of order $168$, giving $5040/168 = 30$ distinct unsigned Fano planes. Across all $8$ choices of identity link in $\{n_0..n_7\}$, there are $8 \times 30 = 240$ distinct 7-sub-stage families $\{S_\alpha\}$.
  - Fixing $1 = n_0$ and a Fano plane $F$: of the $2^7 = 128$ cyclic sign assignments $(e_a e_b = \pm e_c)$ that make every sub-stage $S_\alpha$ a quaternion algebra, **only $16$** satisfy norm multiplicativity $|xy|^2 = |x|^2|y|^2$ and alternativity (forming valid octonion algebras): precisely the orbit of one octonion table under coordinate sign flips $e_i \mapsto s_i e_i$ ($(\mathbb{Z}/2)^7$ modulo its $8$-element kernel of diagonal automorphisms in $G_2$, which equals the line-complement simplex code). The opposite algebra $\mathbb{O}^{\mathrm{op}}$ is already inside this $16$-element orbit (via $s_i = -1$ for all $i$). The remaining $112$ sign tables fail alternativity / composition.
  - Hence there are $30 \times 16 = 480$ signed octonion multiplication tables fixing $1 = n_0$, and $8 \times 480 = 3840$ across all 8 choices of identity link; the signed-permutation automorphism group of one octonion table in $S_7 \ltimes (\mathbb{Z}/2)^7$ has order $168 \times 8 = 1344$.

- **P4 (Reflections of nodes $10..16$ and $11..16$):**
  - In Bourbaki 1-based numbering of $E_{16}$ (`1..8` = $E_8$, `9..16` = tail; 0-based `0..15`), $n_j - n_{j+1} = \alpha_{10+j}$ ($j = 0..6$). So $W(A_7) = \langle s_{10}..s_{16}\rangle \cong S_8$ (order $40320$) permutes $\{n_0..n_7\}$, while $W(A_6) = \langle s_{11}..s_{16}\rangle \cong S_7$ (order $5040$) fixes $n_0$ and permutes $\{n_1..n_7\}$. (Node $9$, 0-based `8`, mixes $E_8$ and $M_7$ and does not preserve $E_8^\perp$.)
  - Neither $\langle s_{10}..s_{16}\rangle$ nor $\langle s_{11}..s_{16}\rangle$ preserves a fixed Fano sub-stage family $\{S_\alpha\}$: none of the simple reflections $s_{10}..s_{16}$ preserves $F$ ($s_{10}$ swaps $n_0 \leftrightarrow n_1$, and any single transposition in $S_7$ breaks Fano incidence).
  - The stabilizer of $\{S_\alpha\}$ inside $S_8$ is $GL(3,2) < S_7 = \langle s_{11}..s_{16}\rangle$ of order $168$ (index $30$ in $S_7$, index $240$ in $S_8$). This stabilizer $GL(3,2)$ permutes the $7$ sub-stages $\{S_\alpha\}$ **transitively** (in fact flag-transitively of order $168 = 7 \times 3 \times 8$). Meanwhile $\langle s_{11}..s_{16}\rangle$ as a whole moves $F$ transitively across the $30$ Fano planes, and $\langle s_{10}..s_{16}\rangle$ moves $\{S_\alpha\}$ transitively across all $240$ families.

- **P5 (The 11-row of orthonormal vectors $3+1+7$ in $E_{16}$):**
  - Defining $E_1, E_2, E_3 = \tau_1, \tau_2, \tau_3$ and $E_{4+j} = \tau_4 - n_j$ ($j = 0..7$; 11 vectors total, $16 - 5 = 11 = 3 + 1 + 7$, indexed `0..10` in 0-based numbering), we get $\langle E_a, E_b\rangle = \delta_{ab}$ and $\alpha_{6+a} = E_{a+1} - E_a$ for $a = 1..10$ (nodes $7..16$). Thus $s_{6+a}$ swaps $E_a \leftrightarrow E_{a+1}$, and $\langle s_7..s_{16}\rangle = W(A_{10}) \cong S_{11}$ (order $11! = 39{,}916{,}800$).
  - Extending down by $E_{\text{ext}} = \tau_1 - \alpha_6$ gives a 12th orthonormal vector with $\alpha_6 = E_1 - E_{\text{ext}}$ (so nodes $6..16$ form $W(A_{11}) \cong S_{12}$), breaking at node $5$ with $\langle E_{\text{ext}}, \alpha_5\rangle = 1/2$.
  - With $\nu = w - 7\tau_4$ (not $w - 3\tau_4$): $\langle\nu,\nu\rangle = -7$, $\nu \perp E_{\text{ext}}, E_1..E_{11}$, $\tau_4 = \sum_{a=4}^{11} E_a + \nu$, $n_j = \sum_{a=4}^{11} E_a - E_{4+j} + \nu$, $w = 7\sum_{a=4}^{11} E_a + 8\nu$, $u = \frac{1}{2}(\sum_{a=1}^{11} E_a + \nu)$, and $E_{16}\otimes\mathbb{Q} = A_3(\text{nodes }1,3,4) \oplus \mathbb{R}^{12}(E_{\text{ext}}, E_1..E_{11}) \oplus \langle\nu\rangle$.

- **P6 (The day vector $b$ along the 11-row):**
  - Since $b \in E_8$ is orthogonal to all $n_0..n_7$, $\langle b, E_{4+j}\rangle = \langle b, \tau_4\rangle = -2$ for $j = 0..7$. Hence $\langle b, E_{\text{ext}}, E_1..E_{11}\rangle = (2, 1, 0, -1, -2, -2, -2, -2, -2, -2, -2, -2)$, i.e. $(1, 0, -1, -2, -2, -2, -2, -2, -2, -2, -2)$ along the 11-row.


## Results (exact arithmetic; all predictions P1–P6 confirmed)

Scripts and outputs in `sims/batch4/E16SubStages/`:
- `sub_stages.py` -> `sub_stages.json`
- `octonion_symmetries.py` -> `octonion_symmetries.json`
- `row_of_eleven.py` -> `row_of_eleven.json`

1. **7 quaternion sub-stages inside $E_{16}$ (`sub_stages.py`):**
   - $M_7 = E_8^\perp$ has 8 forward null links $n_0,\dots,n_7$ with Gram $1 - J_8$ ($\det = -7$, eigenvalues $+1$ [mult. 7], $-7$ [mult. 1]), $w = \sum_{j=0}^7 n_j$ with $w^2 = -56$.
   - Using the standard Cayley-Dickson Fano plane $F_0 = \{(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)\}$, each $S_\alpha = \{n_0, n_a, n_b, n_c\}$ has Gram $1 - J_4$, eigenvalues $+1$ (mult. 3) and $-3$ (mult. 1), signature $(3,1)$, $\det = -3$, and is primitive in $E_{16}$ ($\gcd$ of $4\times 4$ minors on tail coords $9..16$ is $1$).
   - All $\binom{7}{2} = 21$ pairwise intersections $S_\alpha \cap S_\beta$ have size $2$ ($\{n_0, n_c\}$), Gram $\begin{pmatrix}0 & -1\\ -1 & 0\end{pmatrix} = 1 - J_2$, eigenvalues $+1,-1$, signature $(1,1)$, $\det = -1$ (a $1+1$ stage).
   - For each $S_\alpha$, its 3 space axes $u_{\alpha,i} = (n_0 + n_i) - (n_j + n_k)$ ($i\in L_\alpha$) satisfy $u_{\alpha,i}\cdot u_{\alpha,j} = 4\delta_{ij}$, $u_{\alpha,i}\cdot w_\alpha = 0$, and correspond to the $1+1$ stages $\{n_0, n_i\}$ shared with **exactly 2 other** sub-stages $S_{\beta_1}, S_{\beta_2}$. Globally, the 7 Fano $(4,4)$ splits $v_\alpha = \sum_{u\in S_\alpha} n_u - \sum_{v\notin S_\alpha} n_v$ satisfy $v_\alpha \cdot w = 0$ and $v_\alpha \cdot v_\beta = 8\delta_{\alpha\beta}$; on all 21 axes, $u_{\alpha,i} = \frac{1}{2}(v_{\beta_1} + v_{\beta_2})$ holds identically.

2. **Counts and $W(A_7) = \langle s_{10}..s_{16}\rangle$ action (`octonion_symmetries.py`):**
   - Exhaustive backtracking over $\{1..7\}$ finds **30** unsigned Fano planes, acted on transitively by $S_7$ with stabilizer $GL(3,2) = PSL(3,2)$ of order **168**. Across all 8 choices of identity link in $\{n_0..n_7\}$, there are **$8 \times 30 = 240$** distinct 7-sub-stage families $\{S_\alpha\}$ (the family uniquely recovers both $1$ and $F$).
   - Exhaustive test of all $2^7 = 128$ cyclic sign assignments on $F_0$: **16** satisfy basis alternativity and full symbolic norm multiplicativity $|xy|^2 = |x|^2|y|^2$ and $x(xy) = x^2 y$; **112** fail alternativity and have explicit norm-multiplicativity counterexamples. The 16 valid tables form the $(\mathbb{Z}/2)^7$-sign-flip orbit of $T_0 = (+1)^7$ (kernel of order $8$ = diagonal $G_2$ automorphisms / $[7,3,4]$ simplex code), which includes $\mathbb{O}^{\mathrm{op}} = (-1)^7$. Thus there are **$30 \times 16 = 480$** signed octonion tables fixing $1 = n_0$ and **$240 \times 16 = 3840$** across all 8 links; $|\mathrm{Aut}(\mathbb{O}) \cap (S_7 \ltimes (\mathbb{Z}/2)^7)| = 168 \times 8 = 1344$.
   - In Bourbaki 1-based numbering of $E_{16}$ (0-based `0..15`): $s_{10}..s_{16}$ (`9..15`) generate $W(A_7) \cong S_8$ (order $40320$) permuting $\{n_0..n_7\}$; $s_{11}..s_{16}$ (`10..15`) generate $W(A_6) \cong S_7$ (order $5040$) fixing $n_0$. $s_9$ (`8`) fixes $n_0 = -\delta_0$ and maps $n_j \mapsto n_j - \alpha_9$ for $j = 1..7$, leaving $E_8^\perp$ ($\langle s_9(n_j), \alpha_8\rangle = +1$).
   - Inside $S_8 = \langle s_{10}..s_{16}\rangle$, the stabilizer of a fixed sub-stage family $\{S_\alpha\}$ has order **168** and lies wholly inside $S_7 = \langle s_{11}..s_{16}\rangle$ (isomorphic to $GL(3,2)$). **0 of 7** simple reflections $s_{10}..s_{16}$ preserve $\{S_\alpha\}$. On $\{S_\alpha\}$, $GL(3,2)$ acts **transitively** (orbit size 7; flag-transitive on all 21 pairs $(S_\alpha, e_i)$; single-sub-stage stabilizer order $24 \cong S_4$). Explicit generators in $\langle s_{11}..s_{16}\rangle$: order-7 word `(16, 13, 14, 15, 12, 13, 12, 11)` and order-2 word `(15, 11)` (rightmost first). Under all of $S_7 = \langle s_{11}..s_{16}\rangle$, $\{S_\alpha\}$ sweeps all **30** Fano planes on $\{n_1..n_7\}$; under $S_8 = \langle s_{10}..s_{16}\rangle$, it sweeps all **240** families.

3. **The 11-row ($3 + 1 + 7$) in $E_{16}$ (`row_of_eleven.py`):**
   - $E_1..E_3 = \tau_1..\tau_3$, $E_{4+j} = \tau_4 - n_j$ ($j = 0..7$; 11 vectors, $16 - 5 = 11 = 3 + 1 + 7$) are orthonormal ($\langle E_a, E_b\rangle = \delta_{ab}$) with $\alpha_{6+a} = E_{a+1} - E_a$ for $a = 1..10$ (nodes $7..16$). Each $s_{6+a}$ swaps $E_a \leftrightarrow E_{a+1}$ and fixes the other nine, generating $W(A_{10}) \cong S_{11}$ (order $11! = 39{,}916{,}800$). $\langle s_{10}..s_{16}\rangle$ fixes $E_1..E_3$ and $\tau_4$ and permutes $E_4..E_{11}$ in lockstep with $n_0..n_7$.
   - $E_{\text{ext}} = \tau_1 - \alpha_6 = (\tfrac{1}{2}, 1, 1, \tfrac{3}{2}, 1, 0^{11})$ extends the row to 12 orthonormal vectors (nodes $6..16 = A_{11}$, $S_{12}$), breaking at node $5$ with $\langle E_{\text{ext}}, \alpha_5\rangle = 1/2$.
   - With $\nu = w - 7\tau_4 = (-\tfrac{11}{2}, -10, -11, -\tfrac{33}{2}, -12, -11, \dots, -1)$: $\langle\nu,\nu\rangle = -7$, $\nu \perp E_{\text{ext}}, E_1..E_{11}$, and $E_{16}\otimes\mathbb{Q} = A_3(\text{nodes }1,3,4) \oplus \mathbb{R}^{12}(E_{\text{ext}}, E_1..E_{11}) \oplus \langle\nu\rangle$ (rank $16$). Exact identities: $\tau_4 = \sum_{a=4}^{11} E_a + \nu$, $n_j = \sum_{a=4}^{11} E_a - E_{4+j} + \nu$, $w = 7\sum_{a=4}^{11} E_a + 8\nu$, $u = \frac{1}{2}(\sum_{a=1}^{11} E_a + \nu)$, $\langle u, E_a\rangle = \tfrac{1}{2}$, $\langle w, E_a\rangle = (0,0,0,7^8)$.
   - Day vector $b = \mathrm{ext}(3,6,8,15,10,6,3,1)$: $\langle b, E_{\text{ext}}, E_1..E_{11}\rangle = (2, 1, 0, -1, -2, -2, -2, -2, -2, -2, -2, -2)$. Node-6 coefficient of $E_1..E_{11}$ is $(1^{11})$.

## Slips

- In the initial draft of `octonion_symmetries.py`, I asserted that $s_9(n_0) = -\theta$ and $s_9(n_j) = n_j$ for $j \ge 1$. That was backwards: $n_0 = -\delta_0$ is the affine null vector orthogonal to all of $E_9$ (so $s_9(n_0) = n_0$), whereas for $j = 1..7$, $\langle n_j, \alpha_9\rangle = +1$ so $s_9(n_j) = n_j - \alpha_9$ (with $\langle s_9(n_j), \alpha_8\rangle = +1$, leaving $E_8^\perp$). I also initially wrote `-1` instead of `+1` for $\langle n_j - \alpha_9, \alpha_8\rangle$ before fixing the assertion.

## Limits

- Exploration only (leads, not results); not in Lean; not second-read.
- The identification of $\{n_0..n_7\}$ with $\{1, e_1..e_7\}$ and the choice among the $240$ Fano-plane families ($3840$ signed octonion tables) is NOT forced by $E_{16}$'s lattice form or its Weyl group $W(A_7) \cong S_8$: no element of $S_8$ preserves all structures simultaneously, and the stabilizer $GL(3,2)$ of one Fano sub-stage family has index $240$ in $S_8$ ($30$ in $S_7$).
