# Run 2017: Multi-clock overlap patches in $E_8$ (`E21`, `E29`, `E54`, `E61`, `E69`)

## Searched first
- `.venv/bin/python scripts/registry.py find pocket overlap clock` (25 records) and `.venv/bin/python scripts/seen.py pocket overlap clock`.
- `.venv/bin/python scripts/registry.py find projector cyclotomic gram` (17 records) and `.venv/bin/python scripts/seen.py projector cyclotomic gram`.
- Inspected `SPINE-INDEX.md` (`coxeter-above-e8`, `turn-above-e8`), `registry/headlines.json`, `sims/run2006/run.py` & `lab_notes.md` (`CRY-1769`), `sims/run2011/run.py` (`CRY-1773`), `sims/run2013/out.txt` (`CRY-1775`), `sims/run2005/run.py` (`CRY-1768`), `sims/run1997/run.py` & `lab_notes.md` (`CRY-1759`), and `src/python/physics/{e8,labels,spacetime}.py`.
- On file: `CRY-1775` mapped all 14 multi-clock overlap patches over $E_9 \dots E_{368}$; `CRY-1769` gave exact $\kappa_m(j)$ laws down to $E_3$ and up to $E_{39}$; `CRY-1759` tested single-pocket root projections at $E_9, E_{13}, E_{18}, E_{25}, E_{38}$. Not on file: how coexisting mirror pockets on the *same* overlap storey (`E21, E29, E54, E61, E69`) restrict into $E_8$, whether they interfere or stay orthogonal, and whether coupled operators separate copies `1..4`, tick's `5` places, or quarks vs leptons.

## Tested
- Script: `sims/run2017/run.py` (100% exact arithmetic: integer matrices, `sympy` Rationals, `Z[x]`, `DomainMatrix` over `QQ`; `mpmath` 70 dps used only for display floats; `src/python/physics/` read-only; runtime 10.88s total).
- Probed all five multi-clock patches in **both** `standard` and `bipartite` reflection orders:
  - `E21`: $\Phi_2 \Phi_3 \Phi_8$
  - `E29`: $\Phi_2 \Phi_5 \Phi_8$
  - `E54`: $\Phi_3 \Phi_5 \Phi_{12}$ (maximal $E_6$ patch)
  - `E61`: $\Phi_2 \Phi_8 \Phi_{18}$ (first $D_5 + E_7$ patch)
  - `E69`: $\Phi_2 \Phi_3 \Phi_5 \Phi_8$ (maximal 4-clock colour patch)
- Constructed two exact $E_8$-restriction conventions at each storey:
  1. **Literal coordinate slice (`[:8,:8]`):** $\Pi_m^{\text{slice}} = \Pi_m[:8,:8]$ and $Q_{N,m} = (c_N \Pi_m)[:8,:8]$.
  2. **$C_N$-orthogonal $E_8$-projection (`E8`):** $F_{N,m} = (C_N \Pi_m)[:8,:8]$ (symmetric bilinear form on $E_8$, matching `run1997` line 170), $\tilde{\Pi}_{N,m} = C_8^{-1} F_{N,m}$ ($C_8$-self-adjoint), and $\tilde{Q}_{N,m} = C_8^{-1} (C_N c_N \Pi_m)[:8,:8]$.
- Evaluated single-clock forms $n_m(r) = r^T F_{N,m} r$, pairwise anticommutators $\{\tilde{\Pi}_{N,m_1}, \tilde{\Pi}_{N,m_2}\}$, commutator norms $\|[Q_{N,m_1}, Q_{N,m_2}]r\|_{C_8}^2$, coupled Coxeter sums $\|(Q_{N,m_1}+Q_{N,m_2})r\|_{C_8}^2$, and full-patch sums across all 240 roots in **both** `old_label` (copies `1..4`, quarks vs leptons) and `tick_frame_label` (5 single places `1,2,3,4,X`, `e^c` ring, quarks vs leptons).

## Predicted (`sims/run2017/predictions.md`, written before `run.py`)
- **P1:** Full $E_N$ projectors satisfy $\Pi_{m_1}\Pi_{m_2} = 0$, while node $9 \neq 0$ makes literal `[:8,:8]` slices differ from $C_N$-orthogonal $E_8$ projections $\tilde{\Pi}_{N,m}$.
- **P2:** Coexisting pockets lose orthogonality in $E_8$ with non-zero overlaps and non-zero commutators (except possibly $(\Phi_2, \Phi_3)$), shrinking as $O(1/N^2)$; scalar invariants match between `standard` and `bipartite`.
- **P3:** Coupled operators do not cleanly separate copies `1..4` into disjoint bands, and do not cleanly separate quarks from leptons in `old_label` (uncertain for `tick_frame_label`).

---

## Failed predictions first

1. **P2a & P2c FAILED on all $E_9$-clock pairs $(\Phi_2, \Phi_3)$, $(\Phi_2, \Phi_5)$, $(\Phi_3, \Phi_5)$ under $\tilde{\Pi}_{N,m}$ (and on $(\Phi_2, \Phi_{18})$ under literal slice `[:8,:8]`):**
   - Under the $C_8$-self-adjoint projection $\tilde{\Pi}_{N,m} = C_8^{-1}(C_N \Pi_m)[:8,:8]$, ALL pairs among $\{\Phi_2, \Phi_3, \Phi_5\}$ stay **strictly orthogonal and commuting** inside $E_8$ at every overlap storey (`E21`, `E29`, `E54`, `E69`): $\operatorname{Tr}(\tilde{\Pi}_{m_1}\tilde{\Pi}_{m_2}) = 0$, $[\tilde{\Pi}_{m_1}, \tilde{\Pi}_{m_2}] = 0$, $[\tilde{Q}_{m_1}, \tilde{Q}_{m_2}] = 0$, and $\{\tilde{\Pi}_{m_1}, \tilde{\Pi}_{m_2}\} = 0$ identically!
   - Conversely, under the literal coordinate slice `[:8,:8]`, $(\Phi_2, \Phi_{18})$ at `E61` has $\operatorname{Tr}(\Pi_2^{\text{slice}} \Pi_{18}^{\text{slice}}) = 0$ and $[Q_{61,2}, Q_{61,18}] = 0$ identically (while its true $C_N$-orthogonal projection has $\operatorname{Tr}(\tilde{\Pi}_2 \tilde{\Pi}_{18}) = \frac{292}{45405} \neq 0$ and $\|[\tilde{Q}_{61,2}, \tilde{Q}_{61,18}]\|_{HS,C_8}^2 = \frac{47984}{229068225} \neq 0$).
2. **P2d FAILED for literal coordinate slices $Q_{N,m} = (c_N \Pi_m)[:8,:8]$ and Euclidean Frobenius norms:**
   - While all $C_N$-projected invariants ($\operatorname{Tr}(\tilde{\Pi}_{m_1}\tilde{\Pi}_{m_2})$, $\|[\tilde{\Pi}_{m_1},\tilde{\Pi}_{m_2}]\|_{HS,C_8}^2$, $\|[\tilde{Q}_{m_1},\tilde{Q}_{m_2}]\|_{HS,C_8}^2$, and 240-root multisets of $n_m(r)$) are **100% identical** between `standard` and `bipartite`, the literal-slice commutator norm $\|[Q_{N,m_1}, Q_{N,m_2}]\|_{HS,C_8}^2$ **differs** between `standard` and `bipartite` whenever higher clocks act (e.g. `E21 (3,8)`: `928/14161` std vs `904/14161` bip; `E29 (5,8)`: `77290/1615441` std vs `78932/1615441` bip; `E61 (8,18)`: `341960098/147785656041` std vs `400898542/147785656041` bip). Euclidean Frobenius norms also differ across orders.
3. **P3b FAILED for $\Phi_3$ (and coupled $(2,3)$ sums) in `tick_frame_label` (`standard` order):**
   - At `E21`, `E54`, and `E69`, `n_3(r)` in `standard` order gives a **sharp quark-lepton gap** in `tick_frame_label`: identically `0` on all leptons (`L, Lbar, e^c, ebar`) and constant nonzero (`2/7` at `E21`, `1/9` at `E54`, `2/23` at `E69`) on all quarks (`Q, Qbar, u^c, ubar(u), d^c, dbar`)! The coupled `(2,3)` sum $n_2(r) + n_3(r)$ also stays disjoint (`tk_L` in `[0, 1/5]` vs `tk_Q` in `[2/7, 17/35]` at `E21`; `[0, 1/17]` vs `[2/23, 57/391]` at `E69`). This disappears in `bipartite` order because `tick_frame_label` is fixed to `STANDARD_ORDER`.

---

## Results (STRUCTURE first, READING after)

### 1. STRUCTURE: Why $E_9$-clocks stay orthogonal while higher clocks ($\Phi_8, \Phi_{12}, \Phi_{18}$) interfere
In $\mathbb{Q}^N$, all coexisting pockets satisfy $\Pi_m^2 = \Pi_m$, $C_N \Pi_m = \Pi_m^T C_N$, and $\Pi_{m_1}\Pi_{m_2} = 0$ ($m_1 \neq m_2$). None vanishes on node $9$, so $\Pi_m^{\text{slice}} \neq \tilde{\Pi}_{N,m}$ in every case.

Under the $C_N$-orthogonal projection $\tilde{\Pi}_{N,m} = C_8^{-1}(C_N \Pi_m)[:8,:8]$ into $E_8$ (with `W` the $E_9$ tick matrix in `STANDARD_ORDER` and $\Pi_m^{(W)}$ its `CRY-1633` projectors):
- **Exact $E_9$-eigenspace alignment:** At every tested overlap storey, the $E_9$ clocks project **strictly inside** the mutually $C_8$-orthogonal $W$-eigenspaces of $b^\perp \subset E_8$:
  - $\Phi_2$: $\tilde{\Pi}_{N,2} = \frac{8}{N-1}\,\Pi_2^{(W)}$ ($\frac{2}{5}$ at `E21`, $\frac{2}{7}$ at `E29`, $\frac{2}{15}$ at `E61`, $\frac{2}{17}$ at `E69`).
  - $\Phi_3$: $\tilde{\Pi}_{N,3} = \frac{9}{N}\,\Pi_3^{(W)}$ ($\frac{3}{7}$ at `E21`, $\frac{1}{6}$ at `E54`, $\frac{3}{23}$ at `E69`).
  - $\Phi_5$: $\tilde{\Pi}_{N,5} \Pi_5^{(W)} = \tilde{\Pi}_{N,5}$ and $[\tilde{\Pi}_{N,5}, W] = 0$, with $\operatorname{charpoly}(\tilde{\Pi}_{N,5}) = x^4\big((j^2+3j+1)x^2 - 5(j+1)x + 5\big)^2 / (j^2+3j+1)^4$ for $N = 4 + 5j$ ($j = 5, 10, 13$ at `E29, E54, E69`). Writing $\sqrt{5} = 2\varphi - 1$ ($\varphi^2 = \varphi + 1$), the two eigenvalues on the 2D planes of $\Pi_5^{(W)}$ are
    $$\mu_{\pm}(j) = \frac{5(j+1) \pm (j-1)(2\varphi - 1)}{2(j^2 + 3j + 1)} = \frac{(2j+3) + (j-1)\varphi}{j^2 + 3j + 1},\;\frac{(3j+2) - (j-1)\varphi}{j^2 + 3j + 1}.$$
- **Consequence:** Because $\Pi_2^{(W)}, \Pi_3^{(W)}, \Pi_5^{(W)}$ are mutually $C_8$-orthogonal, any two clocks from $\{2, 3, 5\}$ remain orthogonal and commuting in $\tilde{\Pi}_{N,m}$ and $\tilde{Q}_{N,m}$ at `E21, E29, E54, E69`.
- **Higher-clock interference ($\Phi_8, \Phi_{12}, \Phi_{18}$):** Every pair containing a higher clock $\Phi_8, \Phi_{12}, \Phi_{18}$ fails to commute with $W$ and interferes non-trivially in $E_8$ (strictly positive $\operatorname{Tr}(\tilde{\Pi}_{m_1}\tilde{\Pi}_{m_2})$, non-zero $[\tilde{\Pi}_{m_1},\tilde{\Pi}_{m_2}]$ and $[\tilde{Q}_{m_1},\tilde{Q}_{m_2}]$), identical in `standard` and `bipartite` orders:

| Patch | Pair $(m_1, m_2)$ | $\operatorname{Tr}(\tilde{\Pi}_1 \tilde{\Pi}_2)$ | $\operatorname{Tr}(\Pi_1^{\text{sl}} \Pi_2^{\text{sl}})$ | $\|[\tilde{\Pi}_1,\tilde{\Pi}_2]\|_{HS,C_8}^2$ | $\|[\tilde{Q}_1,\tilde{Q}_2]\|_{HS,C_8}^2$ | $\|[Q_1^{\text{sl}}, Q_2^{\text{sl}}]\|_{HS,C_8}^2$ (std / bip) |
|---|---|---:|---:|---:|---:|---|
| `E21` | `(2, 3)` | `0` | `1/70` | `0` | `0` | `6/1225` / `6/1225` |
| `E21` | `(2, 8)` | `6/85` | `1/68` | `304/7225` | `206/7225` | `73/7225` / `73/7225` |
| `E21` | `(3, 8)` | `32/119` | `3/14` | `1132/14161` | `1740/14161` | `928/14161` / `904/14161` |
| `E29` | `(2, 5)` | `0` | `3/287` | `0` | `0` | `215/82369` / `215/82369` |
| `E29` | `(2, 8)` | `8/217` | `1/124` | `528/47089` | `366/47089` | `134/47089` / `134/47089` |
| `E29` | `(5, 8)` | `524/1271` | `335/1271` | `88348/1615441` | `117212/1615441` | `77290/1615441` / `78932/1615441` |
| `E54` | `(3, 5)` | `0` | `11/2358` | `0` | `0` | `80/154449` / `80/154449` |
| `E54` | `(3, 12)` | `37/2178` | `17/4356` | `1420/1185921` | `1372/1185921` | `53/107811` / `335/1185921` |
| `E54` | `(5, 12)` | `2026/15851` | `2919/31702` | `670016/251254201` | `1210558/251254201` | `451472/251254201` / `530087/251254201` |
| `E61` | `(2, 8)` | `16/1905` | `1/508` | `688/1209675` | `1486/3629025` | `568/3629025` / `568/3629025` |
| `E61` | `(2, 18)` | `292/45405` | `0` | `20912/45813645` | `47984/229068225` | `0` / `0` |
| `E61` | `(8, 18)` | `66148/384429` | `14441/128143` | `200795420/49261885347` | `531874540/147785656041` | `341960098/147785656041` / `400898542/147785656041` |
| `E69` | `(2, 3)` | `0` | `1/782` | `0` | `0` | `6/152881` / `6/152881` |
| `E69` | `(2, 5)` | `0` | `7/3553` | `0` | `0` | `1167/12623809` / `1167/12623809` |
| `E69` | `(3, 5)` | `0` | `14/4807` | `0` | `0` | `4668/23107249` / `4668/23107249` |
| `E69` | `(2, 8)` | `18/2737` | `1/644` | `2608/7491169` | `82/325703` | `724/7491169` / `724/7491169` |
| `E69` | `(3, 8)` | `104/3703` | `183/7406` | `10924/13712209` | `17580/13712209` | `11002/13712209` / `10978/13712209` |
| `E69` | `(5, 8)` | `152/1771` | `1963/33649` | `2962812/1132255201` | `199876/59592379` | `375726/161750743` / `2868042/1132255201` |

*(Note the full-patch sums $F_{\text{tot}} = \sum_{m} F_{N,m}$ reach rank `7` at `E21` and full rank `8` at `E29, E54, E61, E69`, with zero blind roots across all 240 roots.)*

### 2. STRUCTURE: Action on the 240 roots (both labellings)
- **Old labels (`physics.labels.old_label`) — copies `1..4` and quarks vs leptons:**
  - **No disjoint copy separation:** Across all 5 patches, all single clocks, all pairwise coupled sums/anticommutators/commutators, and full sums, `old_copies_disjoint = False` and `old_ql_disjoint = False`.
  - Copy 4 separates in **mean** from copies `1..3` on $\Phi_8, \Phi_{12}, \Phi_{18}$ and their coupled operators (e.g. at `E21` $n_8$: means `8/17, 8/17, 8/17, 16/17`; at `E29` $n_8$: `11/31, 11/31, 11/31, 21/31`; at `E61` $n_8$: `23/127, 23/127, 23/127, 41/127`). On $\Phi_2$, all 4 copies have identical multisets; on $\Phi_3, \Phi_5$, copies pair `(1,4) == (2,3)` in `standard` vs `(1,2) == (3,4)` in `bipartite`.
- **Tick's-frame labels (`physics.labels.tick_frame_label`) — places `1..X` and quarks vs leptons:**
  - **Clean quark-lepton gap in `standard` order via $\Phi_3$:** At `E21, E54, E69` in `standard` order, $n_3(r) = \frac{9}{N}\langle r, \Pi_3^{(W)} r\rangle_{C_8}$ is identically `0` on all leptons (colour singlets) and constant (`2/7` at `E21`, `1/9` at `E54`, `2/23` at `E69`) on all quarks; coupled `(2,3)` sums $n_2 + n_3$ and $\|(Q_{N,2}^{\text{sl}}+Q_{N,3}^{\text{sl}})r\|_{C_8}^2$ preserve this disjoint gap.
  - **5 places (`1, 2, 3, 4, X`) and $e^c$:** In `standard` order, all five $e^c$ roots (one per place `1..X`) take one common constant value under every single pocket $n_m(r)$ and under the full-patch sum $n_{\text{tot}}(r)$ (`6/17` at `E21`, `700/1271` at `E29`, `5020/15851` at `E54`, `39258/128143` at `E61`, `8270/33649` at `E69`). In `bipartite` order, those five $e^c$ values split across the 5 places.

### 3. READING
Overlap patches do **not** act as arbitrary mixed bags in $E_8$: the $E_9$ sub-clocks ($\Phi_2, \Phi_3, \Phi_5$) remain clean, mutually orthogonal $W$-eigenspace projections scaled by $1/N$, carrying `tick_frame_label`'s colour/weak selection (giving the exact $\Phi_3$ quark-lepton gap in standard order), while every interference term comes strictly from coupling to a higher clock ($\Phi_8, \Phi_{12}, \Phi_{18}$). None of the single or pairwise overlap operators separates the 4 generations `1..4` into disjoint bands.

---

## Slips and Limits
- **Slips:** None in `run2017`; the first full run passed all projector, orthogonality, trace-identity, and cross-order checks cleanly in 10.88s. (Two short read-only `python -c` checks verified the exact proportionality constants to $\Pi_2^{(W)}, \Pi_3^{(W)}$, the `charpoly` of $\tilde{\Pi}_{N,5}$, and the existence of cited `CRY-*` ids.)
- **Limits:** Tested on 5 maximal/key overlap storeys (`E21, E29, E54, E61, E69`) in `standard` and `bipartite` orders only (not `E79` or `E349`, and not all $2^{N-1}$ orientations); not proved in Lean; `E_{12}` null-link projections of coexisting overlap pockets were not computed here.

## New relative to which record
- Relative to `CRY-1775` (run 2013): computes for the first time the internal $E_8$ geometry of coexisting mirror pockets on the overlap storeys `E21, E29, E54, E61, E69`, proving why the $E_9$ sub-clocks stay orthogonal in $E_8$ while higher clocks interfere.
- Relative to `CRY-1768` (run 2005) and `CRY-1769` (run 2006): extends the exact $E_9$-vs-pocket algebra from `E38` ($\Phi_{30}$) to multi-clock overlap storeys and derives the exact $\frac{8}{N-1}\Pi_2^{(W)}$, $\frac{9}{N}\Pi_3^{(W)}$, and $\mu_\pm(j)$ ($\Phi_5$) scaling laws.
- Relative to `CRY-1759` (run 1997): tests coupled overlap operators across all 240 roots in both `old_label` and `tick_frame_label`, showing that higher-clock interference does not separate generations `1..4` cleanly while $\Phi_3$ preserves the exact `tick_frame_label` quark-lepton gap.

## Next computation
Project the final brand-new 4-clock overlap storey **`E349`** ($\Phi_2 \Phi_5 \Phi_8 \Phi_{18}$) and **`E21`/`E29`/`E69`** back onto $E_{12}$'s four null links $n_1 \dots n_4$ (as in `CRY-1773`) to test whether the non-commuting higher-clock interference terms ($\Phi_8$ vs $\Phi_2, \Phi_3, \Phi_5, \Phi_{18}$) produce new link-frame mass gaps or mixed-period DFT modes on $E_{12}$.
