# Run 2015 Lab Notes: Canonical Complex Structures ($J$, $J_{13}$, $E_9$ $\Phi_3$ & $e^{2\pi i/3}$) on Plain `5 - 2` and Older `3x3 / 4x4`

**Date:** 2026-12-06  
**Folder:** `sims/run2015/` (`predictions.md`, `run.py`, `out.txt`, `results.json`, `lab_notes.md`, `draft_record.json`)  
**Script:** `PYTHONPATH=. .venv/bin/python sims/run2015/run.py` (`93.43 s`, exit `0`, zero failed assertions). Exact arithmetic in $\mathbb{Q}[u]/\langle u^8 - 7u^6 + 14u^4 - 8u^2 + 1\rangle$ ($u = 2\cos(\pi/30)$, $u^2 - 2 = t$), $\mathbb{Q}(\varphi)$ ($\varphi^2 = \varphi + 1$, $\sqrt{5} = 2\varphi - 1$), $\mathbb{Q}(\lambda_n)$, and `sympy` Rationals; $70$-dps `mpmath` for complex Hermitian eigensystems, SVD, CKM $V = U_L^\dagger D_L$, and Jarlskog $J_{\text{CKM}}$.

---

## 1. Searched First
- `.venv/bin/python scripts/registry.py find CKM Jarlskog Coxeter complex` (`25` records, notably `CRY-465`, `CRY-1193`, `CRY-1774`) and `.venv/bin/python scripts/seen.py CKM Jarlskog Coxeter complex`.
- `.venv/bin/python scripts/registry.py find "5 - 2" Yukawa Hermitian mass` (`55` records, notably `CRY-1162`, `CRY-1167`, `CRY-1187`, `CRY-1674`) and `.venv/bin/python scripts/seen.py "5 - 2" Yukawa Hermitian mass`.
- Inspected `SPINE-INDEX.md` (`A mass joins left to right`, `The up type`, `Mixing between generations`), `registry/headlines.json`, `sims/run2007/run.py` & `lab_notes.md` (`CRY-1771`), `sims/run2008/run.py` & `lab_notes.md` (`CRY-1772`), `sims/run2010/run.py` & `lab_notes.md` (`CRY-1774`), `sims/run1926/pdg/*.json`, `notes/literature/pdg-ckm-2026.md`, and `sims/run1875/run.py` (`MZ_MEM`).

---

## 2. What Was Tested
Both **`standard`** and **`bipartite`** reflection orders, carrying:
- **Fixed labels vs $g_8$-conjugated labels:** `std`, `bip_fixed` (fixed `TL`/`OL`, `EPS0`), `bip_g8` ($g_8$-conjugated roots $r \mapsto g_8 r$ with transported Chevalley cocycle $\epsilon_{g_8}(g_8 a, g_8 b) = \epsilon_0(a, b)$), and `bip_g8_eps0` ($g_8$-conjugated roots with fixed `EPS0`).
- **Both root labellings:**
  1. **Tick's five places `[1, 2, 3, 4, X]` (`physics.labels.tick_frame_label`), plain `5 - 2` (all $10$ joining pairs $P$):** up ($3\times 3$), down strict ($3\times 3$) and wide ($3\times 4$), charged lepton strict ($3\times 3$) and wide ($3\times 4$), with weak-doublet row alignment $Q_d = E_W Q_u$ (verified unique $W^-$ root across all $3$ colours and $5$ places) and $W^{10}$ colour cycle `0 -> 1 -> 2 -> 0`.
  2. **Older $4$ copies (`physics.labels.old_label`):** full $4\times 4$ tables and all $4$ `3x3` copy subtables for `e`, `d`, `u`, with $-\alpha_2$ weak-doublet row alignment $Q_d = E_{-\alpha_2} Q_u$ and `s1 s3` colour cycle.
- **$23$ bilinear pairings** (real baselines `base`, `K8inv_real`, `ImK8inv_real`, `PiA_real`, `PiB_real`, `Q13_real`, `Q18_real`, `Q25_real`; canonical Hermitian $h_O(a, b) = \langle a, O b\rangle + i\langle a, O J b\rangle$ for $O \in \{I, K_8^{-1}, I-K_8^{-1}, \Pi_A, \Pi_B, Q_{13}, Q_{18}, Q_{25}\}$ plus skew-symmetrized `Q13_skew, Q18_skew, Q25_skew`; $E_{13}$'s quarter turn $J_{13} = c_{13}^2$ (`13_J13`, `I_plus_13J13`, `K8inv_plus_13J13`); and $E_9$'s $\Phi_3$ pocket `9_Phi3`), across $4$ colour contractions (single colour $c_0$, incoherent trace $\sum_c M_c M_c^\dagger$, coherent $e^{2\pi i/3}$ sum $\sum_c \omega^c M_c$) and $5$ multi-storey $\lambda_N$ growth weights (`dist_prod_{ten,root,min}`, `dist_sqrt_ten`, `lampow_prod_ten` in plain `5 - 2`; `dist_{18_25_38, 13_18_25_38}`, `lampow_18_25_38` in older `3x3/4x4`). Total evaluated records: `10,862`.

---

## 3. Failed Predictions Plainly First

Pre-committed predictions were written in `sims/run2015/predictions.md` before `run.py` was written or run:

1. **P1b FAILED in part ($N > 8$ and multi-storey invariance under $g_8$):**
   - *Predicted:* Only $E_8$-level operators ($I, K_8^{-1}, I-K_8^{-1}, \Pi_A, \Pi_B$) would be invariant between `standard` and `bipartite` under $g_8$-conjugation (`bip_g8`), while $N > 8$ operators ($Q_{13}, Q_{18}, Q_{25}, J_{13}$) and multi-storey $\lambda_N$ weights would NOT stay invariant.
   - *Failed:* Exact matrix checks show $g_8^T Q_{N,\text{bip}} g_8 = Q_{N,\text{std}}$ identically for $N = 9, 13, 18, 25$ (and for $Q_{13, J_{13}}$ and $Q_{9, 3J}$)! Consequently, **all $23/23$ baseline operators, all $55/55$ multi-storey plain `5 - 2` combinations, and all older `3x3/4x4` combinations** give **100% identical** spectra and CKM invariants between `standard` and `bip_g8`. (Holding `TL`/`OL` fixed in `bip_fixed` breaks invariance on `22/23` operators, and `bip_g8_eps0` without transporting $\epsilon$ also breaks invariance.)

2. **P2a FAILED in part (`9_Phi3` and `13_J13` rank-3 lifting):**
   - *Predicted:* $h_{13, J_{13}}$ and the tested complex pairings lift single-colour plain `5 - 2` up to rank $3$ on a majority ($\ge 6/10$) of pairs and older `3x3` subtables.
   - *Failed:* `9_Phi3` fails completely to lift single-colour plain `5 - 2` up (`0/10` on $c_0$, `0/10` on `omega`) or older `3x3` (`0/4` on $c_0$, `0/4` on lepton), and kills the colour-singlet lepton sector identically ($M_L = 0$); `13_J13` lifts single-colour plain `5 - 2` up on only `4/10` pairs (`all3 = 0/10`) and older `3x3` lepton on only `1/4` subtables (though its colour trace is `10/10` and `4/4`).

3. **P3a nuance (`9_Phi3` gives $J_{\text{CKM}} = 0$, while real operators + $e^{2\pi i/3}$ already turn on $J_{\text{CKM}} \neq 0$):**
   - `9_Phi3` gives $J_{\text{CKM}} = 0$ on `10/10` plain `5 - 2` and `4/4` older `3x3` (`tr`). Coherent $e^{2\pi i/3}$ colour summation (`omega`) vanishes on `base` (`up_r3_om = 0/10`), yet turns on $J_{\text{CKM}} \neq 0$ on `10/10` plain `5 - 2` pairs and `4/4` older `3x3` subtables even for **real** pairings (`K8inv_real, ImK8inv_real, Q13..25_real`)!

4. **P3b unknowns resolved (`0` simultaneous 9-fermion / up / lepton mass hits; `1.59x` CKM):**
   - Even with multi-storey $\lambda_N$ growth weights, up-quark (`0`) and lepton (`0`) within-kind ratios miss $\le 1.3\times$ at both PDG (`best up = 1.392x`, `best lep = 1.315x`) and $M_Z$ (`best up = 1.438x`, `best lep = 1.330x`), giving `0` simultaneous `(U, D, L)` hits (only down quarks hit `120` PDG / `129` $M_Z$ passes, tightest `1.012x` at $M_Z$ and `1.068x` at PDG). However, $\lambda_N$ weights pull $J_{\text{CKM}}$ from $O(10^{-2})$ down to $O(10^{-5})$, producing `444` hierarchical CKM cases (`maxF = 1.59x`).

---

## 4. Results — STRUCTURE First

### Part 0 & 1: Exact Algebraic Construction of $J$, $J_{13}$, $E_9\;\Phi_3$, and Proof of $J_{\text{CKM}} \neq 0$
1. **Canonical complex structure $J$ on $\mathbb{R}^8$:** Over the irreducible degree-$8$ totally real field $\mathbb{Q}[u]/\langle u^8 - 7u^6 + 14u^4 - 8u^2 + 1\rangle$ ($u = 2\cos(\pi/30)$, $t_1 = u^2 - 2$, $\varphi = t_1^3 - 3t_1$):
   $$J = \sum_{m \in \{1, 7, 11, 13\}} \frac{c_8 - c_8^{-1}}{s_m(u)} \Pi_m(t_m(u)),$$
   with $s_1 = -u^7 + 7u^5 - 13u^3 + 4u$, $s_7 = u$, $s_{11} = u^7 - 7u^5 + 14u^3 - 7u$, $s_{13} = 2u^7 - 13u^5 + 22u^3 - 7u$. Verified **identically**: $J^2 = -I_8$, $c_8 J = J c_8$, $J^T C_8 J = C_8$, and $C_8 J = -(C_8 J)^T$.
   - For $O \in \{I, K_8^{-1}, I-K_8^{-1}, \Pi_A, \Pi_B\}$, $C_8 O J$ is strictly skew-symmetric, so $h_O(a, b) = \langle a, O b\rangle + i \langle a, O J b\rangle$ is strictly Hermitian ($h_O(b, a) = \overline{h_O(a, b)}$).
   - For $O_N = C_8^{-1} Q_N$ ($N \in \{13, 18, 25\}$), $Q_N J$ is NOT skew-symmetric ($O_N$ does not commute with $c_8$); we tested both raw $Q_N J$ and skew-symmetrized $\frac{1}{2}(Q_N J - (Q_N J)^T)$.
2. **$E_{13}$ quarter turn $J_{13} = c_{13}^2$:** On $\Phi_8(c_{13})$, $J_{13}^2 = -I$ identically, and $Q_{13, J_{13}} = (C_{13} c_{13}^2 \Pi_{P_{13}})_{8\times 8}$ is an exact skew-symmetric rational matrix of denominator $7$, making $h_{13, J_{13}}(a, b) \in \frac{1}{7}\mathbb{Z}[i]$ Hermitian.
3. **$E_9$ $\Phi_3$ and $e^{2\pi i/3}$:** $Q_{9, \Phi_3}$ has denominator $3$, and $Q_{9, 3J} = (C_9 (c_9 - c_9^{-1}) \Pi_{\Phi_3})_{8\times 8}$ is an integer skew-symmetric matrix, giving $h_{9, \Phi_3}(a, b) = a^T Q_{9,3} b + \frac{i}{\sqrt{3}} a^T Q_{9,3J} b$. $W^{10}$ cycles tick's $3$ colours `0 -> 1 -> 2 -> 0`; `s1 s3` cycles old-label colours `0 -> 1 -> 2 -> 0`.
4. **Exact $g_8$-invariance:** For the unique $g_8 \in W(E_8)$ ($\det g_8 = -1$) conjugating $(c_{8,\text{std}}, W_{\text{std}}, b_{\text{std}}) \mapsto (c_{8,\text{bip}}, W_{\text{bip}}, +b_{\text{bip}})$:
   $$g_8 J_{\text{std}} g_8^{-1} = J_{\text{bip}}, \qquad g_8^T Q_{N,\text{bip}} g_8 = Q_{N,\text{std}} \quad (N = 9, 13, 18, 25), \qquad g_8^T Q_{13,J_{13},\text{bip}} g_8 = Q_{13,J_{13},\text{std}}.$$
5. **Exact algebraic proof of $J_{\text{CKM}} \neq 0$ (Plain `5 - 2`, $P = 4X$, colour trace, `standard`):**
   Using $\det(-i [G_U, G_D]) = 2 J_{\text{CKM}} \prod_{i<j}(m_{u,i}^2 - m_{u,j}^2)\prod_{a<b}(m_{d,a}^2 - m_{d,b}^2)$:
   - $h_I$: $\det(-i[G_U, G_D]) = \frac{20774912}{3796875} u^7 - \frac{2485977088}{94921875} u^5 + \frac{1770692608}{94921875} u^3 - \frac{100114432}{94921875} u = +3.2740183 \neq 0$;
   - $h_{K_8^{-1}}$: exact degree-7 odd polynomial in $\mathbb{Q}[u] = -2.682108\times 10^{-8} \neq 0$;
   - $h_{13, J_{13}}$: $\det(-i[G_U, G_D]) = \frac{9316270080}{13841287201} = +0.6730783 \neq 0$ (exact rational!).

### Part 2: Plain `5 - 2` (Tick's Five Places, All $10$ Pairs $P$)
- **Up-type rank-3 lifting (`up_r3(c0, all3, trace, omega)` out of $10$, invariant in `std` & `bip_g8`):**
  - `base`: `(0, 0, 10, 0)`; `PiA_real, PiB_real`: `(4, 0, 10, 7)`; `Q13_real`: `(4, 0, 10, 10)`; `Q18_real`: `(7, 6, 10, 10)`.
  - **`h_I`, `h_K8inv`, `h_ImK8inv`, `h_PiB`, `h_Q13..25`, `h_Q13..25_skew`, `I+13J13`, `K8inv+13J13`:** **`(10, 10, 10, 10)`**! Every single colour lifts to rank $3$ across all $10$ pairs (including $h_I$, where $\operatorname{Re} h_I = -1$ is constant!).
  - `h_PiA`: `(9, 9, 10, 10)`; `13_J13`: `(4, 0, 10, 10)`; `9_Phi3`: `(0, 0, 10, 0)`.
- **Lepton-vs-down splitting (`lep_eq_dn(strict, wide, prop)` out of $10$):**
  - `base`: `(10, 0, 10)`.
  - `I, PiA, PiB`: `(1, 0, 0)` (broken on $9/10$ pairs, equal only on `1` pair).
  - `K8inv, ImK8inv, Q13..25, Q13..25_skew, 13_J13, I+13J13, K8inv+13J13`: **`(0, 0, 0)`** (broken on all $10/10$ pairs!).
- **Jarlskog CP violation $J_{\text{CKM}} \neq 0$ (`J!=0(tr, c0, om)` out of $10$):**
  - Real baselines (`base, K8inv_real, ImK8inv_real, Q13..25_real`): `(0, 0, 10)` (strictly $0$ for `trace` and `c0`, turned on `10/10` by `omega` except `base` `0/10` and `PiA/B_real` `1/10`).
  - Complex $h_O$ (`trace`): `I, K8inv, ImK8inv, Q13..25, Q13..25_skew, I+13J13, K8inv+13J13` give **`10/10`** with $|J_{\text{CKM}}| \in [3.31\times 10^{-4}, 6.97\times 10^{-2}]$ at unit amounts; `13_J13` gives `9/10` (`[2.63e-4, 6.78e-2]`); `PiA` `5/10`; `PiB` `7/10`; `9_Phi3` `0/10`.
  - With multi-storey $\lambda_N$ growth weights (`dist_prod_ten`, `dist_sqrt_ten`, `lampow_prod_ten`, etc.), $J_{\text{CKM}}$ drops into $10^{-6}\text{--}10^{-4}$ (e.g. `I dist_prod_ten`: `7/10` non-degenerate, $\max|J| = 4.998\times 10^{-5}$; `K8inv dist_prod_ten`: `7/10`, $\max|J| = 5.430\times 10^{-6}$).

### Part 3: Older `4x4` and `3x3` Copy Subtables (`old_label`)
- **`base`:** `4x4` has equal pairs `(True, True)`; `3x3` rank-3 is `(0, 0, 0, 0)/4`; `J!=0 = (0, 0)`.
- **Complex $h_O$ (`I, K8inv, ImK8inv, PiA, PiB, Q18, Q25, Q13..25_skew, I+13J13, K8inv+13J13`):** breaks `4x4` equal-pair degeneracy (`(False, False)`), lifts `3x3` rank-3 to **`(4, 4, 4, 4)/4`**, keeps `lep = dn = 0/4`, and turns on $J_{\text{CKM}} \neq 0$ on **`4/4` subtables** for both `trace` and `omega` ($|J| \in [3.28\times 10^{-3}, 5.55\times 10^{-2}]$ at unit amounts, dropping to $6\times 10^{-6}\text{--}2.5\times 10^{-5}$ with $\lambda_N$ leg weights). `13_J13` gives `(1, 4, 4, 4)/4` (`J!=0 = (4, 4)`), and `9_Phi3` gives `(0, 4, 4, 0)/4` (`J!=0 = (0, 2)`).

---

## 5. Results — GUIDE Last (`sims/run1926/pdg/*.json`, `notes/literature/pdg-ckm-2026.md`, `MZ_MEM`)

- **Mass ratios ($\le 1.3\times$ within-kind across all `10,862` records):**
  - **PDG:** `up = 0` (closest `1.392x`: `plain52 std K8inv dist_prod_root P=12 c0_strict`, `(451.3, 97.4)` vs `(589.3, 135.6)`), `down = 120` (closest `1.068x`: `plain52 bip_fixed K8inv dist_prod_ten P=34 trace_wide`, `(19.46, 48.13)` vs `(19.77, 45.06)`), `lep = 0` (closest `1.315x`: `old_3x3 std Q18 lampow_18_25_38 (2,3,4) trace`, `(197.0, 12.79)` vs `(206.8, 16.82)`). `simultaneous_ratios = 0` (best `2.802x`), `full9_pass = 0`.
  - **$M_Z$ (`MZ_MEM`):** `up = 0` (closest `1.438x`), `down = 129` (closest `1.012x`: `plain52 bip_fixed I dist_prod_ten P=34 omega_wide`, `(18.73, 52.96)` vs `(18.97, 52.55)`), `lep = 0` (closest `1.330x`), `simultaneous_ratios = 0`, `full9_pass = 0`.
- **CKM & Jarlskog (`|V_us|=0.22517, |V_cb|=0.04189, |V_ub|=0.003763, J=3.16e-5`):**
  - Of `9,297` valid non-degenerate CKM evaluations, **`8,087` have $J_{\text{CKM}} \neq 0$** and **`444` are hierarchical** ($|V_{ub}| < |V_{cb}| < |V_{us}|$, $|J| \in [10^{-6}, 10^{-3}]$).
  - Closest overall CKM (`maxF` across all 4 quantities, invariant under `std` & `bip_g8`):
    1. **`1.59x`**: `plain52 std/bip_g8 Q18 dist_sqrt_ten P=34 trace_wide` $\to$ $(|V_{us}|, |V_{cb}|, |V_{ub}|) = (0.1417, 0.0667, 0.00427)$, $J = +3.842\times 10^{-5}$ (mass ratios `U=(4.51, 4.07), D=(5.79, 8.25), L=(4.46, 4.23)`).
    2. **`1.77x`**: `plain52 std/bip_g8 Q25 dist_prod_min P=34 trace_wide` $\to$ $(0.3490, 0.0264, 0.00665)$, $J = -2.603\times 10^{-5}$.
    3. **`1.84x`**: `plain52 std/bip_g8 Q18 dist_sqrt_ten P=34 trace_strict` $\to$ $(0.1574, 0.0584, 0.00693)$, $J = +1.958\times 10^{-5}$.
    4. **`1.91x` ($E_9$ $e^{2\pi i/3}$)**: `plain52 std/bip_g8 PiB lampow_prod_ten P=4X omega_strict` $\to$ $(0.3834, 0.0219, 0.00717)$, $J = -5.462\times 10^{-5}$.
    5. Best `old_3x3`: **`2.26x`** on `I lampow_18_25_38 (1,2,4) omega` $\to$ $(0.0997, 0.0940, 0.00317)$, $J = +2.027\times 10^{-5}$.

---

## 6. STRUCTURE vs READING & What Is New

- **STRUCTURE:** (1) The canonical $c_8$ complex structure $J \in M_8(\mathbb{Q}[u]/\langle u^8 - 7u^6 + 14u^4 - 8u^2 + 1\rangle)$ ($J^2 = -I$, $c_8 J = J c_8$, $C_8 J$ skew-symmetric) and $E_{13}$'s quarter turn $J_{13} = c_{13}^2 \in M_{13}(\mathbb{Z})$ ($J_{13}^2 = -I$ on $\Phi_8$, $Q_{13, J_{13}}$ skew-symmetric of denom $7$) turn the real Chevalley triangle pairing into a Hermitian pairing $h_O(a, b) = \langle a, O b\rangle + i \langle a, O J b\rangle$. (2) $h_I$ alone lifts single-colour plain `5 - 2` up to rank $3$ on `10/10` pairs, breaks `lepton = down` on `9/10` pairs, lifts older `3x3` subtables `4/4`, and makes $\det(-i[G_U, G_D]) \neq 0$ (proved exactly in $\mathbb{Q}[u]$ for $h_I, h_{K_8^{-1}}$ and in $\mathbb{Q}$ for $h_{13, J_{13}}$), turning on full $3\times 3$ CKM and $J_{\text{CKM}} \neq 0$ (`8,087/9,297` valid evaluations). (3) Under $g_8$-conjugation (`std` vs `bip_g8`), all $23$ operators and all multi-storey $\lambda_N$ weights are $100\%$ order-invariant because $g_8^T Q_{N,\text{bip}} g_8 = Q_{N,\text{std}}$ for $N = 9, 13, 18, 25$.
- **READING:** Complex symplectic area $\langle a, O J b\rangle$ (and $J_{13} = c_{13}^2$, and $E_9$'s $e^{2\pi i/3}$ colour phase on real $O$) provides the missing algebraic CP-violating and rank-lifting mechanism on plain `5 - 2` and older `3x3` **without mirrors**. Multi-storey $\lambda_N$ leg weights suppress $J_{\text{CKM}}$ from $O(10^{-2})$ to the physical $10^{-5}$ scale and hit down-quark ratios within `1.01x–1.07x`, yet leave up-quark (`>= 1.39x`) and lepton (`>= 1.32x`) ratios short of simultaneous 9-fermion fits, and the `1.59x` CKM case (`Q18 dist_sqrt_ten P=34`) does not simultaneously carry PDG mass hierarchies (`U=(4.51, 4.07)`).
- **New relative to:** `CRY-1774` (`run2010`: Class C forced $1\oplus(2\times 2)$ CKM and $J_{\text{CKM}} = 0$ identically; here plain `5 - 2` + $J$ / $J_{13}$ / $e^{2\pi i/3}$ turns on full $3\times 3$ CKM and $J_{\text{CKM}} \neq 0$), `CRY-1772` (`run2008`: real pairings gave $J_{\text{CKM}} = 0$ and `bip_fixed` broke order-invariance; here $h_I$ lifts up rank without $K_8^{-1}$, $J_{\text{CKM}} \neq 0$ turns on, and `bip_g8` restores $100\%$ order-invariance even for $Q_{13..25}$), `CRY-1771` (`run2007`: extends $g_8$ conjugacy to $Q_{N,\text{bip}} \leftrightarrow Q_{N,\text{std}}$ for $N=9,13,18,25$), `CRY-1193` (first nonzero $J_{\text{CKM}}$ from E8 root pairings).

---

## 7. Slips & Limits

- **Slips caught and fixed during development:** (1) Initial `compute_ckm_mp` checked `abs(mp.im(det_c)) < 1e-45 * max(1, abs(det_c))`, which failed when `LAMPOW_SCALE` made $[G_U, G_D] \sim O(\lambda^{72})$ with tiny $J$; fixed by normalizing $H_U, H_D$ by their top eigenvalues before taking the commutator. (2) Initial line 424 checked `g8.inv().T * Q_bip * g8.inv() == Q_std` (`False`) instead of the correct bilinear transformation `g8.T * Q_bip * g8 == Q_std` (`True`); fixed and re-run cleanly. Zero slips in the final `93.43 s` run.
- **Limits:** Tested two Coxeter orders (`standard`, `bipartite`) rather than all $256$ $E_9$ orientations; `Q13..Q25` raw imaginary parts $Q_N J$ are not skew-symmetric (skew-symmetrized versions `Q13..25_skew` were tested separately and give similar $J_{\text{CKM}} \neq 0$); plain `5 - 2` uses unit Higgs amounts (`a=b=c=v=1`) scaled by leg $\lambda_N$ factors rather than fitting free Higgs VEVs; `MZ_MEM` is an external memory reference from `sims/run1875/run.py`; not formalized in Lean.

---

## 8. Next Computation

Test **Class C (`1+2` mirror placements) combined with $h_O(a, b) = \langle a, O b\rangle + i \langle a, O J b\rangle$** (or test whether $Q_{18}/K_8^{-1}$ with free joining-root amounts $(a, b, c, v)$ in plain `5 - 2` / Class C can hit **both** the `run2010` quark/lepton mass ratios **and** the $10^{-5}$ hierarchical CKM / $J_{\text{CKM}}$ window simultaneously).
