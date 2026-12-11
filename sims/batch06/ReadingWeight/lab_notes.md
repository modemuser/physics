# B3 `ReadingWeight` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "reading weight shared links parity Fano octonion"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "ReadingWeight"` -> 0 hits.
- Inspected `notes/batch4/E16SubStages.md` (`CRY-899`), `CRY-640`, `CRY-649`, `CRY-662`, `CRY-825`, `CRY-901`, `CRY-918`, `CRY-919`.
- `ls sims/batch6/ReadingWeight notes/batch6/ReadingWeight.md`: both free.

## Tested, and why
Determine whether the walk / lattice itself supplies a reading weight between kinds:
(a) Fraction of kind $B$'s count acting on a 4-link walker of kind $A$ at a shared place for $k = 3, 2, 1, 0$ shared links under each recorded way a count enters the step (`clock`, `ruler`, `mass coupling`, kinematic overlap);
(b) Visibility of the swap-parity split (`even 8` vs `odd 8`) of the 16 pairing kinds to the walker, and exact combinatorial relation of the even half to the 7 four-link sets of an octonion table (`CRY-899`);
(c) Two-step reading of a parallel copy of our own kind through crossing kinds and its relative weight.

## Predictions (written BEFORE computing)
1. **Coupling fractions (a):**
   - *Place-based clock / scalar mass coupling ($N = \alpha/\omega$ on the tick or rest phase $\nu N$, `CRY-640`, `CRY-825`):* acts on the vertex/place as a whole, so all $k \in \{3,2,1,0\}$ share the place identically -> **`(1, 1, 1, 1)`**.
   - *Link-based ruler ($L = (2\omega)^2$ places per link, `CRY-640`, `CRY-662`):* if kind $B$'s count sits on its 4 links and only shared links in $S_A \cap S_B$ couple, the fraction of our 4 links affected is $k/4$ -> **`(3/4, 1/2, 1/4, 0)`** (anisotropic for $k=3,2,1$!).
   - *Kinematic rest-vector overlap (`CRY-918`):* $|\langle w_A, w_B\rangle| / 12 = (16 - k)/12$ -> `(13/12, 7/6, 5/4, 4/3)`.
2. **Swap parity & octonion relation (b):**
   - Swapping an odd number of pairs ($k=3, 1$) maps the 4 tetrahedral space axes $s_1..s_4$ by an odd permutation ($\det = -1$, spatial reflection / chiral hand flip $L \leftrightarrow R$); swapping an even number ($k=4, 2, 0$) gives a proper rotation ($\det = +1 \in A_4 \subset SO(3)$). However, a 4-link walker sees zero amplitude onto outside links (`CRY-905`), so it cannot tell parity from local scalar counts unless it resolves the orientation of `B`'s 3D space.
   - *Relation of the even-8 pairing kinds to the 240 Fano-plane 7-families (`CRY-899`):* Neither the same family nor unrelated! Because the even-8 set includes the disjoint complement (`k=0`) and has no single link in all 7 of the remaining kinds, the maximum overlap with any of the 240 Fano families is **4 kinds**: specifically, fixing any link $i \in \{0,1,2,3\}$ as the identity $1$, the 4 kinds in the even-8 set containing $i$ are **exact 4 Fano lines (a quadrangle avoiding one point) of an octonion table**, and the other 4 even-8 kinds are their exact link complements!
3. **Two-step parallel copy reading (c):** Zero at first order (pure static reading with no transport and no back-reaction); if crossing kinds respond dynamically with susceptibility/weight $w$, a parallel copy shifted on $s \in \{1,2,3,4\}$ outside links is bridged by $(35, 15, 5, 1)$ kinds (`CRY-901`) at second order $O(w^2)$ relative to (a).

## Results, slips, and limits
- Exact couplings (`k = 3, 2, 1, 0`): place-based clock/scalar mass `(1, 1, 1, 1)`; link-based ruler/hop `(3/4, 1/2, 1/4, 0)`; `CRY-918` kinematic `gamma = (16-k)/12 = (13/12, 7/6, 5/4, 4/3)`.
- **FAILED PREDICTION on (b.1) spatial swap parity:** Prediction 2 claimed that swapping an odd number of pairs (`k=3, 1`) induces a spatial reflection ($\det = -1$) on $s_1..s_4$ while even swaps (`k=4, 2, 0`) induce $A_4 \subset SO(3)$ ($\det = +1$). Both the naive label check and exact 3D projection refute this:
  - Sorting the 4 links ascending in `{0..7}` gives `det_sorted = -1` for only `4/8` odd kinds (`(0,1,3,6)` and `(1,2,3,4)` have `-1`, while `(0,1,2,7)` and `(0,2,3,5)` have `+1`) and also gives `-1` for `2/8` even kinds (`(0,2,5,7)` and `(1,3,4,6)`).
  - Exact 3D projection $P_{\rm pair}$ of $B$'s spatial vectors onto $V_A$ (since outside links have $\langle n_{i+4}, s_j \rangle = 0$) gives $\det(P_{\rm pair}) = +1$ for $k=4$, **`+1/4` (NOT negative) for all four $k=3$ odd kinds**, and `0` (degenerate rank $2, 1, 0$) for $k=2, 1, 0$.
  - Replacing $s_i \to -s_i$ breaks the regular tetrahedron ($\sum s'_i \neq 0$) for $n_{\rm swaps} = 1, 2, 3$, and for $n_{\rm swaps} = 4$ (**even**) gives $-I_3$ with $\det = -1$.
  - Thus swap parity $(-1)^{n_{\rm swaps}}$ is an 8-link combinatorial sign in $S_8$ (or in 4D link space $\mathbb{R}^4$), NOT a 3D spatial reflection visible to our 4-link walker.
- Even-8 pairing kinds (`k in {4, 2, 0}`): `24` pairs intersect in `k=2` and `4` pairs are disjoint (`k=0`). Across all `240` Fano-plane 7-families (`CRY-899`), maximum overlap is **4** (achieved by 8 families; e.g. identity link `0` with `(0,1,2,3), (0,1,6,7), (0,2,5,7), (0,3,5,6)`, the 4 Fano lines avoiding `4`), and the remaining 4 even-8 kinds are their exact link complements.
- Two-step bridges to parallel copies with $s \in \{1, 2, 3, 4\}$ nonzero outside shifts: `35 (4,18,12,1)`, `15 (0,6,8,1)`, `5 (0,0,4,1)`, `1 (0,0,0,1)` bridging kinds; weight is `0` at first order without transport, $O(w^2)$ at second order if crossing matter responds.
- Limits: structural/kinematic enumeration only; dynamic back-reaction susceptibility $w$ is not fixed.
