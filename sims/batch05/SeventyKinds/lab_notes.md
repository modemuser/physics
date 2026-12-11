# Lab Notes: A1 `SeventyKinds`

**Status:** Exploration (leads, not results).

## Searched first
- `.venv/bin/python scripts/registry.py find "seventy sub-stages E16"` -> 0 hits; `"70 sub-stages"` -> 1 hit (`CRY-899`).
- `.venv/bin/python scripts/seen.py "seventy sub-stages"` -> 0 hits; `"70 sub-stages"` -> 3 lines (`MAP.md`, `notes/seven-plus-one-sketch.md`, `registry/results/crystal.jsonl`).
- `.venv/bin/python scripts/registry.py find "Fano bridges parallel copies"` -> 0 hits; `"E16 links Gram"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "Fano bridges"` -> 0 hits; `"E16 links"` -> 0 hits.
- `ls -la sims/batch5/SeventyKinds notes/batch5/SeventyKinds.md` -> both free.

## Predictions (written BEFORE running any script)
1. **Links & Gram matrix:** Constructing the 8 forward null links $n_1,\dots,n_8 \in \mathbb{Z}^{16}$ orthogonal to Bourbaki $E_8$ in $E_{16}$ gives exact Gram matrix $I_8 - J_8$ ($\det = -7$, eigenvalues $\{1^{(7)}, -7^{(1)}\}$, signature $(7,1)$), and every 4-element subset $S \subset \{1,\dots,8\}$ has Gram matrix $I_4 - J_4$ ($\det = -3$, signature $(3,1)$).
2. **Overlap counts with ours $S_0 = \{1,2,3,4\}$:** Across the 69 other kinds, the number of kinds sharing $k = 3, 2, 1, 0$ links with $S_0$ will be exactly $16, 36, 16, 1$ (and $1$ for $k=4$, summing to $70$).
3. **Intersection sublattices:** Because $\{n_1,\dots,n_8\}$ is a $\mathbb{Z}$-basis of $M_7 = E_8^\perp$, $\operatorname{span}_{\mathbb{Z}}(S_0) \cap \operatorname{span}_{\mathbb{Z}}(S) = \operatorname{span}_{\mathbb{Z}}(S_0 \cap S)$ for every kind $S$, giving:
   - $k = 3$: rank $3$, Gram $I_3 - J_3$, $\det = -2$, eigenvalues $\{1, 1, -2\}$, signature $(2, 1)$ ($2 + 1$ stage).
   - $k = 2$: rank $2$, Gram $I_2 - J_2$, $\det = -1$, eigenvalues $\{1, -1\}$, signature $(1, 1)$ ($1 + 1$ stage).
   - $k = 1$: rank $1$, Gram $(0)$, $\det = 0$, eigenvalue $\{0\}$, signature $(0, 0, 1)$ (one null line).
   - $k = 0$: rank $0$, point $\{0\}$.
4. **Place incidence & bridging:**
   - Every place $p \in M_7 \cong \mathbb{Z}^8$ lies in **exactly $1$ copy of each of the $70$ kinds** ($70$ copies total at $p$), because a copy of kind $S$ is fixed uniquely by its four coordinates on $S^c$.
   - Consequently, at the kind level, every pair of the $70$ kinds meets at every place ($\binom{70}{2} = 2415$ pairs of kinds). At the copy level, a copy $v_a + \operatorname{span}(S_a)$ and a copy $v_b + \operatorname{span}(S_b)$ intersect iff $(v_a - v_b)|_{(S_a \cup S_b)^c} = 0$, in an affine translate of $\operatorname{span}(S_a \cap S_b)$.
   - For bridging two parallel copies of $S_0$ displaced by $\Delta v \in \mathbb{Z}^{\{5,6,7,8\}}$ with support size $h = |\operatorname{supp}(\Delta v)| \in \{1,2,3,4\}$, a kind $S$ bridges them iff $\operatorname{supp}(\Delta v) \subseteq S$, giving $\binom{8-h}{4-h}$ bridging kinds:
     - $h = 1$ (nearest parallel stack along e.g. $n_5$): $35$ kinds ($4$ of $k=3$, $18$ of $k=2$, $12$ of $k=1$, $1$ of $k=0$).
     - $h = 2$: $15$ kinds ($0, 6, 8, 1$).
     - $h = 3$: $5$ kinds ($0, 0, 4, 1$).
     - $h = 4$: $1$ kind ($0, 0, 0, 1$).

## Results (computed exactly in SymPy via `analyze.py`)
- **8 links & Gram matrix:** Verified $n_1,\dots,n_8 \perp E_8$ in $E_{16}$, Gram matrix $I_8 - J_8$ ($\det = -7$, eigenvalues $\{1^{(7)}, -7^{(1)}\}$), unimodular on tail coordinates $9..16$ ($|\det| = 1$). Every one of the $\binom{8}{4} = 70$ four-link subsets has Gram $I_4 - J_4$, $\det = -3$.
- **Overlap classes against $S_0 = \{1,2,3,4\}$:**
  - $k = 4$: $1$ kind ($S_0$ itself).
  - $k = 3$: $16$ kinds; intersection rank $3$, Gram $I_3 - J_3$, $\det = -2$, eigenvalues $\{1^{(2)}, -2^{(1)}\}$, signature $(2, 1)$ ($2+1$ stage).
  - $k = 2$: $36$ kinds; intersection rank $2$, Gram $I_2 - J_2$, $\det = -1$, eigenvalues $\{1^{(1)}, -1^{(1)}\}$, signature $(1, 1)$ ($1+1$ stage).
  - $k = 1$: $16$ kinds; intersection rank $1$, Gram $I_1 - J_1 = (0)$, $\det = 0$, eigenvalue $\{0\}$, signature $(0,0,1)$ (one null line).
  - $k = 0$: $1$ kind ($\{5,6,7,8\}$); intersection rank $0$, point $\{0\}$.
- **Place incidence:** Every place $p \in \mathbb{Z}^8$ lies in **70 copies, 1 of each of the 70 kinds**. Every pair among the 70 kinds ($\binom{70}{2} = 2415$ pairs) meets at every place; two specific copies $v_a + \operatorname{span}_{\mathbb{Z}}(S_a)$ and $v_b + \operatorname{span}_{\mathbb{Z}}(S_b)$ intersect iff $(v_a - v_b)|_{(S_a \cup S_b)^c} = 0$, verified exhaustively against SymPy matrix ranks for $S_a = S_0$, all 70 $S_b$, and all 256 displacements in $\{0,1\}^8$.
- **Bridging parallel copies of $S_0$:** Displaced by $\Delta v \in \mathbb{Z}^{\{5..8\}}$ with support size $h = 1, 2, 3, 4$: $35$ kinds for $h=1$ ($4$ of $k=3$, $18$ of $k=2$, $12$ of $k=1$, $1$ of $k=0$); $15$ for $h=2$ ($0,6,8,1$); $5$ for $h=3$ ($0,0,4,1$); $1$ for $h=4$ ($0,0,0,1$).

## Slips and limits
- **Status:** Exploration: leads, not results.
- All predictions held with zero discrepancies.
- Formalization in Lean is deferred to Part B1 (`Physics/SpaceTime/SeventySubStages.lean`).
