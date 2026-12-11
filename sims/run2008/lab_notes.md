# Run 2008 Lab Notes: Mass Triangles $a + b + h = 0$ Through $E_{38}$'s Modem and the Mirror Tower

**Date:** 2026-12-06  
**Folder:** `sims/run2008/` (`predictions.md`, `run.py`, `out.txt`, `results.json`, `lab_notes.md`, `draft_record.json`)  
**Script:** `PYTHONPATH=. .venv/bin/python sims/run2008/run.py` (`92.1 s`, exact arithmetic in `sympy` Rationals, $\mathbb{Q}(\varphi)$ modulo $\varphi^2 - \varphi - 1 = 0$, $\mathbb{Q}[t]/\langle t^4 + t^3 - 4t^2 - 4t + 1\rangle$, and $8\times 8$ integer matrices; $70$-dps `mpmath` only for display, root eigenvalues of $M M^\dagger$, and Class C / radical Mercator weights).

---

## 1. Searched First

1. **Registry & text searches (twice with different words):**
   - `.venv/bin/python scripts/registry.py find "K_8 pocket"`, `"E38 pocket"`, `"CRY-1761"`, and `"up type"` (found `CRY-684`, `CRY-1751`, `CRY-1755`, `CRY-1758`, `CRY-1759`, `CRY-1761`, `CRY-1764`, `CRY-1766`, `CRY-1767`, `CRY-1768`, `CRY-1771`, `CRY-1626`, `CRY-1632`, `CRY-1704`).
   - `.venv/bin/python scripts/seen.py "up type" "rank 3"` and `.venv/bin/python scripts/seen.py "Mercator" "E38"` (inspected `MAP.md`, `paper/spine.tex`, `notes/BOXES.md`, `registry/results/crystal.jsonl`).
   - Inspected `SPINE-INDEX.md`, `registry/headlines.json` (`HL-76` `'A mass joins left to right'`, `HL-77` `'Three is five minus two'`, `HL-79` `'The up type'`), and read `sims/run1993/lab_notes.md` (`CRY-1755`), `sims/run1995/run.py` (`CRY-1758`), `sims/run2001/run.py` (`CRY-1764` Section C3), `sims/run2003/run.py` (`CRY-1767`), `sims/run1987/run.py` (`CRY-1751`), `sims/run1997/run.py` (`CRY-1759`), `sims/run2005/run.py` (`CRY-1768`), and `sims/run1968/run.py`.

---

## 2. What Was Tested

Both **`standard`** and **`bipartite`** Coxeter reflection orders, across **both** root labellings:
1. **Tick's five places `[1, 2, 3, 4, X]` (`tick_frame_label`):**
   - **Plain 5-2 (no mirrors):** all $10$ joining pairs $P \in \binom{\{1,2,3,4,X\}}{2}$: `up` ($3\times 3$ on $P^c$, three colours separately `U_c` and colour trace $\sum_c U_c U_c^\dagger$), `down` (strict $3\times 3$ on $P^c$ and wide $3\times 4$ with $(P, 1, 2, 3)$, three colours separately and colour trace), and charged `lepton` (strict $3\times 3$ and wide $3\times 4$). Plus exact symbolic determinants $\det(U_{c0})(a, b, c)$ on $P = 4X$.
   - **Class C (two disjoint mirrors $P_1, P_2$ + joining root $J$, all $60$ placements including the $5$ canonical placements):** `lepton` ($3\times 4$), `down` (all $3$ colours $3\times 4$ + colour trace), `up` (all $3$ colours $3\times 3$ + colour trace), pattern preservation (`1+2` Class C block structure), $\Delta = S_{22} S_{55} - |S_{25}|^2$, and exact/numeric $(a, b, v)$ PDG comparison.
2. **Older $4$ copies (`old_label`, copies $1..4$):**
   - Full $4\times 4$ tables and all $\binom{4}{3} = 4$ copies' $3\times 3$ subtables for `e`, `d` ($3$ colours + colour trace), and `u` ($3$ colours + colour trace), including tower-matched pairings (`copy 1 -> E18`, `copy 2 -> E25`, `copies 3,4 -> E38`).

**Weight catalog ($113$ weights in plain 5-2 / Class C; $+4$ tower-matched weights $= 117$ in older $4$ copies):**
- **Bilinear pocket pairings:** `base` ($1$), $E_{38}$ pocket inner product $\langle a, K_8^{-1} b\rangle$ (`K8inv`), chain inner product $\langle a, (I - K_8^{-1}) b\rangle$ (`chain_ImK8inv`), $\langle a, K_8 b\rangle$ (`K8`), $\langle a, (K_8 - I) b\rangle$ (`K8mI`), single-plane channels $\langle a, \Pi_m b\rangle$ and $\langle a, \Pi_m b\rangle / \kappa_m$ ($m \in \{1, 7, 11, 13\}$), $\mathbb{Q}(\varphi)$ halves $\langle a, \Pi_A b\rangle, \langle a, \Pi_B b\rangle$, $c_8$ antisymmetric $\langle a, (c_8 - c_8^{-1}) b\rangle$ (`c8_asym`) and `K8inv_c8_asym`, plus mirror-tower pocket projections $\langle \Pi_P a, \Pi_P b\rangle_P$ at $E_{13}$ (`Phi8`, `[2,8]`), $E_{18}$ (`Phi12`, `[3,12]`), $E_{25}$ (`Phi18`, `[2,18]`), and $E_9$ (`Phi5` and `E3 = [2,3]` null controls).
- **Leg, non-separable leg, $h$-only, cosine-normalized, and hybrid Mercator weights:** separable single/product/ratio weights of $n(r) = \langle r, K_8^{-1} r\rangle$, $2 - n(r)$, $N_{38}(r) = (2 - n)/n$, $N_{38}^{-1}$, $1/\kappa_{\text{eff}} = 2/\langle r, K_8 r\rangle$, $\langle r, K_8 r\rangle$, $\exp(\pm \phi_{38}(r))$ (carrying both $(L, R)$ and $(\text{ten}, \text{five})$ assignments!); non-separable sums/differences $f(L)\pm f(R)$ and $\cosh/\sinh(\phi_{38}(L) - \phi_{38}(R))$; $h$-only $f(h)$; cosine-normalized pairings $\langle a, O b\rangle / \sqrt{\langle a, O a\rangle \langle b, O b\rangle}$; and hybrids $\langle a, K_8^{-1} b\rangle \cdot N_{38}, \kappa^{-1}, e^{\pm\phi_{38}}$ etc.

---

## 3. Failed Predictions Plainly First

Pre-committed predictions were written in `sims/run2008/predictions.md` before `run.py` was written or run. Several failed:

1. **P3 FAILED (Mass hierarchies $m_3/m_1$ on down and lepton at unit amounts):**
   - *Predicted:* Down and lepton unit-amount hierarchies $m_3/m_1$ would stay $O(1)$ to $O(10)$ (uncertainty noted only for plain 5-2 up and single-plane $\Pi_m$).
   - *Failed:* Even without $\Pi_m$, down and lepton unit-amount hierarchies reached $10^2$ to $2.77 \times 10^4$:
     - **Older $3\times 3$ (`standard`):** `chain_norm(L)+chain_norm(R)` gives lepton $m_3/m_1 = 27,701.6$ ($24,208.7$ `bipartite`) and down $125.5$ ($218.2$ `bipartite`); `chain_ImK8inv` gives lepton $6,203.5$ (`standard`, $5,220.9$ `bipartite`); `E25_Phi18` gives lepton $1,641.4$ (`bipartite`, $392.0$ `standard`); `cosh(phi38(L)-phi38(R))` gives lepton $623.4$ and down $233.6$ (`bipartite`, $238.0$ `standard`).
     - **Class C (`a=b=v=1`):** `K8inv_c8_asym` gives lepton $522.7$ (`standard`, $164.8$ `bipartite`), `N38_inv(L)-N38_inv(R)` gives lepton $104.5$ (`bipartite`), `E25_Phi18` gives lepton $74.5$ (`standard`), and `E13_full` gives lepton $44.0$ (`bipartite`) (`Pi_m13` reaches $325.9$ `bipartite`, $255.2$ `standard`).
     - **Plain 5-2 (`standard` & `bipartite`):** Lepton reaches $105.0$ (`E25_Phi18`, `bipartite`; $67.5$ `standard`). (Up reaches $8.97\times 10^4$ on `chain_ImK8inv` `standard`.)

2. **P2 FAILED in part (`lepton = down` and `lepton = c * down` NOT broken on all non-separable pairings, and already broken on `base` colour traces):**
   - *Predicted:* Every non-separable pairing and Mercator leg weight breaks `lepton = down` across all labels, and none leaves `lepton = c * down`.
   - *Failed:* In Plain 5-2 strict $3\times 3$, `Pi_A` and `Pi_B` keep `lepton = down` (and `c * down`) on `1/10` pairs in `standard` (`lep_eq_dn = 4/10` in `bipartite`); `E13_Phi8` and `E13_full` keep `1/10` in `standard`; `c8_asym` keeps `4/10` (`standard`) / `1/10` (`bipartite`); `E9_Phi5` in `standard` keeps `lep = c * down` on all `10/10` pairs (homogeneously scaling `D/L` by $2/5$). Conversely, the colour trace $\sum_c M_{D,c} M_{D,c}^\dagger$ already breaks `lepton = c * down` even at `base` ($W = 1$) on `48/60` Class C placements (`lep=c*dn = 12/60`, $\Delta > 0$ on `48/60`).
   - *Unexpected bipartite $U=D$ symmetry in Older $4\times 4$:* In `bipartite` order, `106/117` weights (all except `E13`, `E18`, `E25`, `c8_asym`, `K8inv_c8_asym`, and `tower_{L,R,mean}_mir`) give identical $4\times 4$ colour-trace spectra for up and down (`sv4_U_tr == sv4_D_tr`), vs only `10/117` (`base`, `E9_E3`, $8$ `h`-only) in `standard`.

3. **P1 nuance (Base plain 5-2 up colour trace is ALREADY rank 3):**
   - *Predicted:* Without bilinear pairings, plain 5-2 up stays rank $\le 2$.
   - *Observed nuance:* True for every individual colour $U_c$ (`0/10` rank 3 for `base`, all separable leg weights, and all `h`-only weights), **false for the colour trace $\sum_c U_c U_c^\dagger$**, which is already **rank 3 on $10/10$ pairs at $W = 1$** (`P=4X` `U_tr` singular value squares $(9 - \sqrt{17})/2,\, (9 + \sqrt{17})/2,\, 9$, because the three antisymmetric $3\times 3$ matrices $U_0, U_1, U_2$ have linearly independent null vectors).

4. **P4 nuance (Even unordered multisets fail `standard` vs `bipartite` invariance):**
   - Across all $10$ joining pairs $P$ in Plain 5-2, the unordered multiset of spectra matches between `standard` and `bipartite` on **only `1/113` weights (`base`)**, and rank-3 up lifting counts themselves differ on $46$ weights (`K8inv`: $10/10$ std vs $9/10$ bip; `E13_Phi8`: $4/10$ std vs $10/10$ bip; `E25_Phi18`: $10/10$ std vs $4/10$ bip; `K8`: $7/10$ std vs $8/10$ bip). Only the full $240$-root / $13{,}440$-triangle multisets in Part 0 are order-invariant.

5. **P5 nuance (Older `3x3` single-colour down `D_c0` and `E9` null controls):**
   - In Older $3\times 3$, `K8inv`, `chain_ImK8inv`, `K8`, `E25_Phi18` (`standard`), and all `Pi_m` give $4/4$ rank 3 for `L, D_tr, U_c0, U_tr`, **yet leave one of the $4$ subtables at rank 2 for single-colour down `D_c0` ($3/4$)**; only `E18_Phi12` (`standard`), `K8inv_c8_asym`, `tower_L_mir`, `tower_R_mir`, and `tower_mean_mir` give $(4,4,4,4,4)/4$. Meanwhile in `bipartite`, `Pi_A` and `Pi_B` leave all `4/4` Older $3\times 3$ lepton subtables at rank 2 (`L = 0/4`). And $E_9/E_3$ in Class C breaks the `1+2` pattern `0/60` and kills the lepton sector completely in `standard` (`zero_L = 60/60`).

---

## 4. Results — STRUCTURE First

### Part 0: Exact $E_{38}$ and Tower Operators (both `standard` and `bipartite`)
- Exact pocket projection operators $Q_N = (C_N \Pi_P)|_{8\times 8}$ verify identical Gram denominators in both Coxeter orders:
  - $E_9/E_4$ ($\Phi_5$): denom $5$; $E_9/E_3$ ($\Phi_2\Phi_3$): denom $6$;
  - $E_{13}$ ($\Phi_8$): matrix denom $7$;
  - $E_{18}$ ($\Phi_{12}$): matrix denom $26 = 2 \times 13$ (root norm denominators $13$);
  - $E_{25}$ ($\Phi_{18}$): matrix denom $219 = 3 \times 73$ (root norm denominators $73$);
  - $E_{38}$ ($\Phi_{30}$): $Q_{38} = C_8 K_8^{-1}$, matrix denom $1711 = 29 \times 59$, integer $K_8$, and exact spectral identity $\sum_{m\in\{1,7,11,13\}} \Pi_m/\kappa_m = K_8^{-1}$ verified to $< 10^{-55}$.
- **Exact polarization law:** On all $13{,}440$ root pairs $(a, b)$ with $a + b + h = 0$, $2\langle a, O b\rangle = \langle h, O h\rangle - \langle a, O a\rangle - \langle b, O b\rangle$ holds identically for every $C_8$-self-adjoint $O \in \{K_8^{-1}, I-K_8^{-1}, K_8, Q_{E13}, Q_{E18}, Q_{E25}, \Pi_A, \Pi_B, \Pi_t\}$.
- Across all $13{,}440$ triangles, in both orders: $\langle a, K_8^{-1} b\rangle$ takes $56$ distinct rationals in $[-619/1711, 17/1711]$; $\langle a, K_8 b\rangle$ takes $14$ odd integers $\{-25, -23, \dots, 1\}$; and $\langle a, \Pi_A b\rangle$ takes $4$ values in $\mathbb{Q}(\varphi)$: $\{-\frac{1}{5}-\frac{3}{5}\varphi,\; -\frac{2}{5}-\frac{1}{5}\varphi,\; -\frac{3}{5}+\frac{1}{5}\varphi,\; -\frac{4}{5}+\frac{3}{5}\varphi\}$ with $\langle a, \Pi_A b\rangle + \langle a, \Pi_B b\rangle = -1$.

### Part 1: Plain 5-2 (Tick's five places, no mirrors)
1. **Separable leg weights vs non-separable bilinear pairings:** Every separable leg weight and $h$-only weight gives `up_r3(c0/all3) = (0, 0)/10` (rank $2$ per colour) in both orders. Non-separable pairings and non-separable leg sums/differences lift single-colour up-type matrices to **rank 3** without mirrors:
   - `K8inv` & `chain_ImK8inv`: `(10, 10, 10)/10` in `standard`, `(9, 9, 10)/10` in `bipartite` ($P=12$ stays rank $2$).
   - `K8inv_c8_asym`: `(10, 10, 10)/10` in **both** orders.
   - `E18_full`: `(10, 10, 10)/10` `standard`, `(10, 9, 10)/10` `bipartite`.
   - `E25_Phi18`: `(10, 10, 10)/10` `standard`, `(4, 4, 10)/10` `bipartite`.
   - `E13_Phi8`: `(4, 0, 10)/10` `standard`, `(10, 3, 10)/10` `bipartite`.
   - `Pi_m` ($m=1,7,11,13$): `(9, 9, 10)/10` in both orders ($P=4X$ is the rank-$2$ pair in `standard`, whereas all $4$ planes are rank $3$ on $P=4X$ in `bipartite`).
   - `K8`: `(7, 7, 10)/10` `standard` ($P=4X$ rank $2$), `(8, 7, 10)/10` `bipartite` ($P=4X$ rank $3$).
   - `Pi_A, Pi_B`: `(4, 0, 10)/10` `standard`, `(6, 2, 10)/10` `bipartite`.
   - `E9_Phi5, E9_E3`: `(0, 0, 10)/10` in both orders (`E13` is the lowest storey lifting single-colour up).
2. **Exact symbolic determinants $\det(U_{c0})(a, b, c)$ on $P = 4X$:**
   - **Standard:** `base` $= 0$; `K8inv` $= -\frac{1464}{2927521} abc$ ($2927521 = 1711^2$); `chain_ImK8inv` $= -\frac{3888}{2927521} abc$; `K8` $= 0$; `Pi_A` $= \frac{\varphi - 3}{25} abc$; `Pi_B` $= -\frac{\varphi + 2}{25} abc$; `E13_Phi8` $= 0$; `E18_Phi12` $= 0$; `E25_Phi18` $= \frac{2418}{389017} abc$ ($389017 = 73^3$); `Pi_t` $= 0$.
   - **Bipartite:** `base` $= 0$; `K8inv` $= \frac{3962200}{5008988431} abc$ ($5008988431 = 1711^3$); `chain_ImK8inv` $= \frac{10916656}{5008988431} abc$; `K8` $= 24 abc$; `Pi_A` $= 0$; `Pi_B` $= 0$; `E13_Phi8` $= \frac{2}{343} abc$; `E18_Phi12` $= \frac{37}{4394} abc$; `E25_Phi18` $= \frac{400}{389017} abc$; `Pi_t` $= \bigl(\frac{16}{1125}t^3 - \frac{8}{1125}t^2 - \frac{19}{375}t + \frac{19}{1125}\bigr) abc$.
   - Exact singular-value duality on strict $3\times 3$ down/lepton (`standard`, $P=4X$): $s_i(I - K_8^{-1}) = 1 - s_{2-i}(K_8^{-1})$ (`Ls`: $0.108124 + 0.891876 = 1$, $0.130333 + 0.869667 = 1$, $0.151373 + 0.848627 = 1$).
3. **Breaking `lepton = down` and hierarchies:** `K8inv`, `chain_ImK8inv`, `K8`, `E18_Phi12`, `E25_Phi18`, `Pi_m`, `n(L)+n(R)`, `cosh(phi38(L)-phi38(R))`, and hybrids break `lepton = down` and `lepton = c * down` on all `10/10` pairs in both orders. Smallest eigenvalues yield large up hierarchies (`chain_ImK8inv`: $8.97\times 10^4$ std, `K8inv`: $4.70\times 10^3$ std), while down stays $O(2\text{--}13)$ except $\Pi_m$ ($123.6$) and lepton reaches $105.0$ (`E25_Phi18` bip).

### Part 2: Class C (Tick's five places with $2$ mirrors + $J$, all $60$ placements)
- All $E_{38}$ exact pairings (`K8inv`, `chain_ImK8inv`, `K8`, `Pi_A`, `Pi_B`, `Pi_m`, `n(L)+n(R)`, `N38(L)+N38(R)`, `cosh(phi38(L)-phi38(R))`) preserve the `1+2` zero pattern on `60/60` placements in both orders, give $\Delta > 0$ on `60/60`, break `lepton = c * down` on `60/60` (`lep=c*dn = 0/60`), and keep all three sectors at rank $3$ (`zero = (0,0,0)`).
- Tower projections and antisymmetric leg differences break the Class C `1+2` pattern on subsets of placements: `E13` (`54/60` std, `45/60` bip), `E18_Phi12` (`42/60` std, `38/60` bip), `E25` (`54/60`), `n(L)-n(R)` (`48/60` std, `37/60` bip), `E9_E3` (`0/60`).
- Canonical `frame 14,23 J=1X` unit-amount `L/D` scale lies near $O(0.25\text{--}0.73)$ for `K8inv`/`chain_ImK8inv` and $1.37\text{--}1.69$ for `K8`/`K8mI`, vs $0.10\text{--}3.64$ on individual planes $\Pi_m$.

### Part 3 & 3B: Older $4$ Copies and Order Invariance
- In Older $4\times 4$, all non-separable bilinear and tower weights break the `base` equal-pair $(m_1, m_1, m_2, m_2)$ spectrum into four distinct singular values in `standard` order. In `3\times 3` copy subtables, tower-matched pairings (`tower_L_mir`, `tower_R_mir`, `tower_mean_mir`), `K8inv_c8_asym`, and `E18_Phi12` (`standard`) lift all `4/4` subtables across `L, D_c0, D_tr, U_c0, U_tr` to rank 3.
- **Order invariance (`standard` vs `bipartite`):** Only `base` matches on fixed `P=4X` or canonical Class C (`1/113`) and plain 5-2 unordered multisets (`1/113`); only `10/117` (`base, E9_E3, 8 h_only`) match in Older $4\times 4$. Thus none of the $E_{38}$ / tower spectra computed against fixed `TL`/`OL` labellings are order-invariant under `standard <-> bipartite`.

---

## 5. Results — GUIDE Last (`sims/run1926/pdg/*.json`)

Measured (`MeV`): $u=2.16, c=1272.9, t=1.726\times 10^5$; $d=4.7, s=92.9, b=4186$; $e=0.511, \mu=105.66, \tau=1776.9$. Ratios $(m_2/m_1, m_3/m_2)$: up $(589.31, 135.60)$, down $(19.77, 45.06)$, lepton $(206.77, 16.82)$.

1. **Gate G1 (unit-amount rank-3 within-kind ratios $\le 1.3$):** **0 / 56,828** pass. Best ratio errors: up `26.69x` (`standard` Plain 5-2 `Pi_m11` `4X_c1`: `(55.94, 5.08)`), down `8.18x` (`bipartite` Older `3x3` `E18_full` `(1,2,3)`: `(2.44, 5.51)`), lepton `4.28x` (`standard` Class C `Pi_m13` `P=2X,34 J=13`: `(64.98, 3.93)`).
2. **Gate G2 (`down -> lepton` and tied `up -> down`, free amounts):**
   - **Class C ($13{,}315$ rank-3 candidates out of $13{,}560$):**
     - **Literal trace ($\sum_c M_c M_c^\dagger$):** **1 pass** (`0` canonical; `0` pure bilinear pairings!): `('bipartite', 'N38(L)-N38(R)', 'P=12,4X J=13')`, pattern kept (`True`), `pred/meas = [0.9571, 0.8258, 0.8495]`, ratio factors `[1.1589, 1.0286]`.
     - **Colour mean ($\frac{1}{3}\sum_c M_c M_c^\dagger$):** **5 passes** (`0` canonical): `standard` `Pi_m7` and `Pi_m7_divk` on `'P=12,4X J=13'` (`[0.814, 0.9686, 0.8787]`), `bipartite` `Pi_A` on `'P=13,24 J=3X'` and `'P=13,2X J=34'` (`[1.186, 1.0369, 0.8033]`), and `bipartite` `N38(L)-N38(R)` on `'P=12,4X J=13'` (`[1.6577, 1.4304, 1.4713]`). Within-kind ratios $\le 1.3$ at any scale: `15`.
     - **Survive BOTH `standard` AND `bipartite`:** **0** (`trace=0`, `mean=0`).
     - **Tied `up -> down`:** **0** passes.
   - **Older `3x3` ($413$ rank-3 candidates):** **0** passes (`trace=0, mean=0, within<=1.3=0`).

---

## 6. STRUCTURE vs READING & What Is New

- **STRUCTURE (strictly mathematical):** Passing mass triangles $a + b + h = 0$ through $C_8$-self-adjoint pocket operators $O \in \{K_8^{-1}, I-K_8^{-1}, K_8, Q_{13}, Q_{18}, Q_{25}, \Pi_A, \Pi_B, \Pi_m\}$ breaks the polarization antisymmetry $\langle Q_i, O u^c_j\rangle - \langle Q_j, O u^c_i\rangle = -\frac{1}{2}[(Q(Q_i)-Q(u^c_i)) - (Q(Q_j)-Q(u^c_j))]$ whenever $Q(Q_i) - Q(u^c_i)$ varies over $P^c$, lifting single-colour plain 5-2 up to rank $3$ without mirrors (`10/10` for `K8inv, chain_ImK8inv, E18_full, E25_Phi18` in `standard`, $0/10$ at $E_9$), breaking Class C `lepton = c * down` `60/60`, lifting older $3\times 3$ subtables to rank $3$ while breaking older $4\times 4$ equal pairs, and producing occasional $10^2\text{--}10^4$ hierarchies by near-cancellation on $(m_1 \ll m_2 \approx m_3)$. Yet under fixed `TL`/`OL` labellings, $112/113$ plain 5-2 weights are NOT invariant between `standard` and `bipartite` orders, unit-amount PDG fits fail `0/56,828`, and free-amount Class C G2 passes drop to `1/13,315` (`0` in both orders, `0` pure bilinear trace hits).
- **READING (interpretation):** Non-separable pocket pairings act as a symmetry-breaking geometry on five-minus-two (lifting up-type rank and splitting lepton from down without extra mirrors), **not** as a ready-made generator of the $(10^5, 10^3, 10^3)$ fermion hierarchies at unit Higgs amounts. Moreover, because fixed-label spectra jump between `standard` and `bipartite` orders (`46` weights change rank counts; `0` G2 hits survive both orders), any genuine mass spectrum from $E_{38}$'s modem must either use matched $g_8$-conjugated root labellings (`CRY-1771`) or depend only on conjugation-invariant pocket quantities.
- **New relative to:** `CRY-1751` (plain 5-2 up was rank $2$ at $W=1$; lifted to rank $3$ on single colours here without mirrors, and colour trace was already rank $3$), `CRY-1755` (`lepton = down` on shared $h$; broken `10/10` / `60/60` by $K_8^{-1}, \Pi_m$), `CRY-1758` / `CRY-1767` (Class C `1+2` pattern and G2 PDG benchmark extended to $113$ $E_{38}$ and mirror-tower weights in both orders), `CRY-1759` / `CRY-1764` / `CRY-1766` / `CRY-1768` / `CRY-1771` ($E_{13..38}$ pocket norms, $\Pi_{A,B}$, $\Pi_m$, Mercator leg quantities applied directly as triangle bilinear pairings), `CRY-1626` (older $4\times 4$ pair degeneracy lifted and $3\times 3$ subtables lifted to rank $3$).

---

## 7. Slips & Limits

- **Slips caught and corrected before the final clean run (`task-142`):**
  1. Initial `run.py` asserted pocket matrix denominators `13` (`E18`) and `73` (`E25`), which are the *root-norm* denominators; the $8\times 8$ matrices $Q_N$ have denominators `26 = 2*13` and `219 = 3*73` (fixed to assert `7, 26, 219, 5`).
  2. Initial 70-dps eigenvalue tolerances (`1e-45`/`1e-40`) mistook $\sqrt{10^{-70}} \sim 10^{-35}$ numerical noise on rank-$2$ `M M^H` matrices for nonzero singular values, and `mpmath.det` raised `TypeError` on identically null rows; fixed with relative `1e-25` tolerance, direct $3\times 3$ determinant / `try..except` guard, and `mp.eighe` dispatch for complex Hermitian Class C matrices.
  3. Added symbolic `red_phi_sym` and `red_t_sym` for $Q(\varphi)[a,b,c]$ and $Q[t][a,b,c]$ determinants, bound `qmap=Q_BY_MIR` cleanly inside `pair_q_mir`, and unified `act_h` across `e` and `d` in `older_3mats`.
- **Limits:** Two Coxeter orders (`standard`, `bipartite`) rather than all $256$ $E_9$ orientations (`CRY-1771`); fixed `TL`/`OL` labellings rather than $g_8$-matched matter labellings under `bipartite`; numerical `least_squares` fallback only on broken-pattern Class C and Older $3\times 3$ G2 candidates; not formalized in Lean.

---

## 8. Next Computation

Test **`g_8`-matched labellings** (`CRY-1771`: conjugate `(TL, OL)` by the $W(E_8)$ element $g_8$ mapping `(c_{8,std}, W_{std})` to `(c_{8,bip}, W_{bip})`) to isolate which of the rank-3 liftings (`K8inv`, `E18`, `E25`, `Pi_m`) and the $1$ Class C G2 hit are genuine $E_8$-invariant modem effects versus artifacts of holding `TL`/`OL` fixed across Coxeter orders.
