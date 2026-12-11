# Predictions for Run 2017 (Multi-clock overlap patches: E21, E29, E54, E61, E69)

Written **before** creating or running `run.py`.

## Searched first
- `.venv/bin/python scripts/registry.py find pocket overlap clock` and `scripts/seen.py pocket overlap clock`
- `.venv/bin/python scripts/registry.py find projector cyclotomic gram` and `scripts/seen.py projector cyclotomic gram`
- Inspected `SPINE-INDEX.md` (`coxeter-above-e8`, `turn-above-e8`), `registry/headlines.json`, `sims/run2006/run.py` & `lab_notes.md` (`CRY-1769`), `sims/run2011/run.py` (`CRY-1773`), `sims/run2013/out.txt` (`CRY-1775`), `sims/run2005/run.py` (`CRY-1768`), `sims/run1997/run.py` & `lab_notes.md` (`CRY-1759`), and `src/python/physics/{e8,labels,spacetime}.py`.

## Targets
Storeys $N \in \{21, 29, 54, 61, 69\}$:
- `E21`: $\Phi_2 \Phi_3 \Phi_8$
- `E29`: $\Phi_2 \Phi_5 \Phi_8$
- `E54`: $\Phi_3 \Phi_5 \Phi_{12}$ (maximal $E_6$ patch)
- `E61`: $\Phi_2 \Phi_8 \Phi_{18}$ (first $D_5 + E_7$ patch)
- `E69`: $\Phi_2 \Phi_3 \Phi_5 \Phi_8$ (maximal 4-clock colour patch)

Tested in both `standard` and `bipartite` reflection orders, using exact rational / integer / `sympy` arithmetic (with `phi` for $\sqrt{5}$).

## Explicit predictions

### P1. Full $N \times N$ pocket projectors $\Pi_m$ vs $E_8$-restricted operators
- **P1a (Full-$E_N$ orthogonality):** On $\mathbb{Q}^N$, each $\Pi_m = B_m^T G_m^{-1} B_m C_N$ has rank $\varphi(m) \in \{1, 2, 4, 4, 4, 6\}$ for $m \in \{2, 3, 5, 8, 12, 18\}$, satisfies $\Pi_m^2 = \Pi_m$, $C_N \Pi_m = \Pi_m^T C_N$, and is **strictly orthogonal** to every coexisting pocket: $\Pi_{m_1} \Pi_{m_2} = 0$ ($m_1 \neq m_2$) identically in $\mathbb{Q}^N$.
- **P1b (Node-9 non-vanishing & slice vs $C_N$-projection difference):** Unlike $E_{38}$ ($\Phi_{30}$), none of $\Phi_2, \Phi_3, \Phi_5, \Phi_8, \Phi_{12}, \Phi_{18}$ vanishes on node $9$, so the literal $8 \times 8$ coordinate truncation $\Pi_m[:8,:8]$ and $Q_{N,m} = (c_N \Pi_m)[:8,:8]$ will **differ** from the $C_8$-self-adjoint $C_N$-orthogonal projection $\tilde{\Pi}_{N,m} = C_8^{-1}(C_N \Pi_m)[:8,:8]$ and $\tilde{Q}_{N,m} = C_8^{-1}(C_N c_N \Pi_m)[:8,:8]$ in column/row 8 couplings.

### P2. Non-trivial $E_8$ Gram overlaps and non-commuting $Q_{N,m}$
- **P2a (Non-orthogonality on $E_8$):** Coexisting pockets on the same overlap storey will **not** stay orthogonal after restriction to $E_8$: for all pairs $(m_1, m_2)$ at $E_{21}, E_{29}, E_{54}, E_{61}, E_{69}$, we predict $\operatorname{Tr}(\Pi_{m_1}|_{E_8} \Pi_{m_2}|_{E_8}) \neq 0$ in general (strictly positive for $\tilde{\Pi}_{N,m}$ unless a pair's $E_8$-supports decouple completely — specifically we flag $(\Phi_2, \Phi_3)$ at $E_{21}$ and $E_{69}$ as the one uncertain case where node supports `{2,5,7}` vs `{1,3,5,6,8}` might give either a small nonzero overlap through node 5 / $C_8$ or an accidental cancellation).
- **P2b (Scaling with $N$):** Because $\kappa_m(j) = 1 + j(\kappa_m(1) - 1) \sim N/h$, each pocket's $E_8$ trace $\operatorname{Tr}(\tilde{\Pi}_{N,m}) = \sum \kappa_m^{-1}$ scales as $O(1/N)$, so pairwise Gram overlaps $\operatorname{Tr}(\tilde{\Pi}_{N,m_1}\tilde{\Pi}_{N,m_2})$ will scale as $O(1/N^2)$ and decrease monotonically across $E_{21} > E_{29} > E_{54} > E_{61} > E_{69}$.
- **P2c (Non-zero commutators):** All pairs $(m_1, m_2)$ will have **non-zero** commutators $[Q_{N,m_1}, Q_{N,m_2}] \neq 0$ and $[\tilde{\Pi}_{N,m_1}, \tilde{\Pi}_{N,m_2}] \neq 0$ (with the possible exception of $(\Phi_2, \Phi_3)$ if their $E_8$ restrictions happen to be mutually orthogonal; we do not know a priori whether $(\Phi_2, \Phi_3)$ commutes or not).
- **P2d (Standard vs Bipartite invariance of scalar invariants):** Just as in `CRY-1769` and `CRY-1771`, all trace overlaps $\operatorname{Tr}(\tilde{\Pi}_{N,m_1}\tilde{\Pi}_{N,m_2})$, commutator Hilbert-Schmidt norms, and eigenvalues of coupled operators will be **identical** between `standard` and `bipartite` reflection orders (because $c_{N,\text{std}}$ and $c_{N,\text{bip}}$ are conjugate via a sign-flip on $E_N$'s tree that maps $E_8$ to $E_8$ by a $W(E_8)$ element — though for literal coordinate slices $[:8,:8]$ we check whether non-zero node-9 entries preserve the trace/commutator norm).

### P3. Action on the 240 roots (copies `1..4`, tick's `5` places, quarks vs leptons)
- **P3a (No clean separation of copies `1..4` as multisets):** Based on `CRY-1759` (where single-pocket projections gave the same copy means $(5,5,5,11)/7$ at $E_{13}$ and $(41,51,47,93)/104$ at $E_{18}$, and failed to separate copies 1..4 cleanly by kind, with copy 4 differing only via its root count coordinates), we predict that coupled overlap operators ($n_{m_1} + n_{m_2}$, anticommutator $\{\tilde{\Pi}_1, \tilde{\Pi}_2\}$, commutator norm $\|[Q_1, Q_2] r\|^2$) will give **distinct values on individual roots** (and may give different copy means, especially separating copy 4 from copies 1..3), **but will NOT cleanly separate all 4 generations `1, 2, 3, 4` into 4 disjoint mass/value bands** and **will NOT be a pure function of generation alone** (values will depend on colour/kind/root).
- **P3b (Quarks vs leptons — uncertain / probably mixed):** Since `CRY-1759` showed single mirrors mix quarks and leptons (`lepton and down differ by charges only`, no clean quark-lepton gap except at $E_9$ in tick's labels where $E_9$'s $E_3$ pocket separates colour/weak), we predict that at `E21, E29, E54, E61, E69` in old labels, quarks and leptons will **not** separate into clean disjoint gaps under single or coupled pocket operators; in tick's-frame labels (`1, 2, 3, 4, X` places and `Q, u^c, d^c, L, e^c`), we do **not** know whether the $\Phi_2/\Phi_3/\Phi_5$ pockets inside $E_{21}, E_{29}, E_{54}, E_{69}$ retain any kind-dependent or place-dependent regularity (like the $e^c$ single-value property of `CRY-1759` in standard order) or whether the higher-$j$ tail scrambles it. We expect standard-order `e^c` to stay distinguished or partially structured, while `bipartite` scrambles root-by-root place labels.
- **P3c (No blind-root intersection anomaly):** On single pockets (`CRY-1759`), $\Phi_3$ ($E_3$) has 30 blind roots (all at storeys $4 \dots 8$), $\Phi_5$ ($E_4$) has 20 blind roots (storeys $5 \dots 8$), $\Phi_8$ ($E_5$) has 6 blind roots (storeys $6 \dots 8$), $\Phi_{12}$ ($E_6$) has 4 (storeys $7, 8$), $\Phi_{18}$ ($E_7$) has 2 (storey $8$). We predict that **coupled product/anticommutator operators** will vanish on the union of blind roots of $m_1$ and $m_2$, while **coupled sum operators** will vanish only on their intersection (fewer zeros, none when $\Phi_2$ or $\Phi_8$ is combined with a complementary clock? Wait: we predict $\Phi_2$ alone has MANY blind roots because $\dim V_2 = 1$ — in fact a rank-1 form vanishes on a 7D hyperplane in $E_8$, which contains many roots! Let's check exact zero counts in `run.py`).
