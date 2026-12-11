# Run 2014 Predictions (Closed Before Writing or Running `run.py`)

**Date:** 2026-12-06  
**Task:** Test **Plain 5-2** (all 10 joining pairs $P \in \binom{\{1,2,3,4,X\}}{2}$, NO mirror zero-block; both strict $3 \times 3$ and wide $3 \times 4$ for down/lepton) combining `CRY-1772`'s non-separable bilinear pairings ($1, K_8^{-1}, I-K_8^{-1}, \Pi_A, \Pi_B, Q_{13}, Q_{18}, Q_{25}$) with multi-storey exponential scale weights across $(3, 2, 1, X, 4) \to (1/E_9/E_{12}, E_{13}, E_{18}, E_{25}, E_{38})$ ($\lambda_N^{N-9}, \lambda_N^{N-12}, \kappa$, mirror-distance products, and multi-storey root quantities `kp_sym`, `kp_L*km_R+km_L*kp_R`, `mu2`) plus $E_9$'s exact $\kappa \in \{\varphi+2, 3-\varphi\}$ norms on place `3`. Evaluate BOTH `standard` and `bipartite` Coxeter orders under BOTH fixed `tick_frame_label` and `g_8`-conjugated labels (`CRY-1771`).

---

## Searched First

- `.venv/bin/python scripts/registry.py find CKM bilinear non-separable` and `.venv/bin/python scripts/seen.py CKM bilinear non-separable` -> found `CRY-1774` (run 2010: multi-storey Class C preserves $1 \oplus (2 \times 2)$ CKM and $J_{\text{CKM}} = 0$ across all 60 placements and 39,960 cases), `CRY-1772` (run 2008: bilinear $E_{38}$/tower pairings lift plain 5-2 up to rank 3 without mirrors and break lepton = down).
- `.venv/bin/python scripts/registry.py find multi-storey 5-2 kappa` and `.venv/bin/python scripts/seen.py multi-storey 5-2 kappa` -> found `CRY-1770` (run 2009), `CRY-1772`, `CRY-1774`.
- Inspected `SPINE-INDEX.md` (`HL-76: A mass joins left to right`, `HL-77: Three is five minus two`, `HL-79: The up type`), `CRY-1761`, `CRY-1771` (`sims/run2007/run.py`, `lab_notes.md`), `sims/run2008/run.py`, `lab_notes.md`, `sims/run2009/run.py`, `sims/run2010/run.py`, `lab_notes.md`, `sims/run1987/run.py`, `sims/run1926/pdg/*.json`, `notes/literature/pdg-ckm-2026.md`, and `sims/run1875/run.py` (`MZ_MEM`).

---

## Pre-Registered Predictions

### P1. Orders and `g_8`-Conjugated Labels (`CRY-1771`)
- **P1a (Pure $E_8$ / $E_{38}$ invariance under `g_8`):** For all operators defined solely from $c_8$ ($1, K_8^{-1}, I-K_8^{-1}, \Pi_A, \Pi_B$) combined with pure place-indexed exponential scales ($\lambda_N^{N-9}, \lambda_N^{N-12}, \kappa_{\max}(N), \prod \lambda_n$, with `p3` $\in \{1, E_{12}\}$), **`g_8`-conjugated `bipartite` labels will match `standard` fixed `tick_frame_label` spectra and $|V|$ identically** (up to row/col sign flips from the Lie-algebra lift $\tilde{g}_8$), whereas fixed `tick_frame_label` in `bipartite` order will differ on almost every non-`base` pairing (consistent with `CRY-1772`'s `112/113` non-invariance).
- **P1b (Mirror-tower & $E_9$ non-invariance under `g_8`):** Because $g_8 \in W(E_8)$ moves node 8 (the attachment point of nodes $9..38$), I predict that $Q_{13}, Q_{18}, Q_{25}$, $E_9$ place-3 norms ($n_{E9,E4}, \kappa_{E4} n$), and root-dependent `kp/km/mu2` values at $E_{12..38}$ will **NOT** all match between `std_TL` and `g8_bip` (expecting discrepancies in `Q_13, Q_18, Q_25` and `E9` under `g8_bip`). *Do not know:* whether `Q_{E9,E4}` is preserved or broken by `g_8` (since $g_8$ conjugates $W_{\text{std}} \to W_{\text{bip}}$, it preserves $(c_8, W)$, yet $c_9 = s_0^{\text{aff}} c_8$ vs $c_9$ of $E_9$ differs from $W$).

### P2. Exact Ranks and Lepton-vs-Down Splitting in Plain 5-2
- **P2a (Up-type ranks):**
  - With `base` ($B = 1$) + any purely separable exponential scale (e.g. `lam_pow_9(ten)` or `prod_13(L)*prod_13(R)` under `ten_mirror`), single-colour up $U_c$ will stay **rank $\le 2$ (`0/10` rank 3)** because scaling rows/columns cannot lift $\det U_c = 0$, while the colour trace $U_{\text{tr}} = \sum_c U_c U_c^\dagger$ stays **rank 3 (`10/10`)**.
  - Combining **non-separable bilinear pairings** ($K_8^{-1}, I-K_8^{-1}, Q_{18}, Q_{25}$) with multi-storey exponential scale weights will preserve **rank 3 (`10/10` in `std_TL` and `g8_bip`)** on both individual colours $U_c$ and colour trace $U_{\text{tr}}$ (except where an `E_9` or scale factor hits zero on a root, e.g., $E_9/E_3(e^c) = 0$ would kill lepton rank if used).
- **P2b (Down and Lepton ranks):** Strict $3 \times 3$ (`D_s, L_s`) and wide $3 \times 4$ (`D_w, L_w`) will be **rank 3** on `10/10` pairs for $K_8^{-1}, I-K_8^{-1}, Q_{13}, Q_{18}, Q_{25}$ with positive exponential scales and `E9_E4` / `E9_kapE4` norms; `Pi_A` and `Pi_B` may drop below rank 3 on a subset of pairs if matrix entries cancel.
- **P2c (Lepton-vs-down splitting):** `base` ($B=1$) with pure `ten`-indexed scale gives `lepton = down` on $3 \times 3$ and $3 \times 4$ per colour (`D_c = L`), broken only weakly by colour traces; adding $K_8^{-1}, I-K_8^{-1}, Q_{18}, Q_{25}$ (and multi-storey `kp/km/mu2` or `min_place`/`max_place`/`root_storey` scales) will **break `lepton = c * down` on `10/10` pairs**.

### P3. Simultaneous 9-Fermion Fits (`u, c, t, d, s, b, e, mu, tau`) Against PDG and `MZ_MEM`
*(Pre-committed tolerances from `run1987`: $\le 2.0\times$ absolute on every mass and $\le 1.3\times$ on all 6 within-kind step ratios $m_2/m_1, m_3/m_2$.)*
- **P3a (Unit amounts `a = b = c = v = 1`):** I predict **`0` unit-amount 9-fermion passes** across the entire catalog (both PDG and `MZ_MEM`). While joining pairs $P$ whose complement $P^c$ includes `X` and `4` (such as $P = (1, 2) \Rightarrow P^c = (3, X, 4)$ and $P = (2, 3) \Rightarrow P^c = (1, X, 4)$) with `prod_13` / `lam_pow_9` / `kmax_prod_13` scales will reach $O(10^3)$ hierarchies on $D$ and $L$, the scales along $P^c$ have increasing step ratios ($s_2 > s_1$, matching down quarks `19.8 < 45.1` rather than leptons `206.8 > 16.8` or up quarks `589 > 135.6`), and $U$ with symmetric $S(L) S(R)$ will tend to keep two heavy masses too close unless broken.
- **P3b (Tied Higgs amounts `(a, b, c, v)`):**
  - In **strict $3 \times 3$** (where $D_s, L_s$ depend only on a single overall scale $v$), I predict **`0` tied 9-fermion passes** (at PDG or `MZ_MEM`), because $D_s$ and $L_s$ have opposite within-kind curvature (`19.8 < 45.1` vs `206.8 > 16.8`) with zero free shape parameters.
  - In **wide $3 \times 4$** (where 4 amounts $(v, a, b, c)$ fit 9 masses: 5 overdetermined constraints), *do not know* whether any combination passes all 9 masses simultaneously at PDG or `MZ_MEM`; my prior guess is **`0` (or at most very few)** simultaneous tied 9-fermion passes, because the 4th column of $D_w$ and $L_w$ is rank 1 per colour and tends to lift only the heaviest state rather than reversing lepton vs down step curvatures (`206.8 > 16.8` vs `19.8 < 45.1`).
- **P3c (Sector-wise Higgs amounts):**
  - Freeing $(a_u, b_u, c_u)$ for $U$ will allow exact 3-mass up fits (`u, c, t`) on a substantial fraction of rank-3 `U` configurations (`> 20%`).
  - Freeing $(v_d, a_d, b_d, c_d)$ for $D_w$ and $(v_l, a_l, b_l, c_l)$ for $L_w$ separately (4 parameters for 3 masses each!) will yield **exact sector-wise fits** for $U$, $D$, and $L$ individually (so simultaneous sector-wise 9-fermion fits will exist in `wide 3x4`), whereas sharing $(v, a_d, b_d, c_d)$ between $D_w$ and $L_w$ (`D=L` tied, $U$ free) will still likely yield `0` (or rare accidental) passes due to the opposite `d/s/b` vs `e/mu/tau` step curvatures.

### P4. Full $3 \times 3$ CKM Matrix $V = U_L^\dagger D_L$
- **P4a (Breaking Class C's unmixed-generation wall):** I predict that **Plain 5-2 with non-separable bilinear pairings COMPLETELY BREAKS Class C's `1 + (2x2)` unmixed-generation wall**: across generic rank-3 pairings and multi-storey weights, **`0` generations will remain unmixed** (`0` exact zeros in $|V|$, all 9 entries $|V_{ij}| > 0$) in BOTH `strict 3x3` (via full $3 \times 3$ mixing in $U_L$ even though $D_{\text{strict}}$ is diagonal) and `wide 3x4` (via full $3 \times 3$ mixing in BOTH $U_L$ and $D_L$).
- **P4b ($J_{\text{CKM}}$ for real vs complex Higgs amounts):**
  - For **real** Higgs amounts $(a, b, c, v) \in \mathbb{R}^4$ and all real pairings/weights, $U_c$ and $D_c$ are strictly real matrices, so $V = U_L^T D_L \in O(3)$ and **$J_{\text{CKM}} = 0$ identically** even though all 9 $|V_{ij}| > 0$.
  - For **complex** tied Higgs amounts $(a, b, c, v) \in \mathbb{C}^4$ (with $L_0$ getting conjugate amounts of $LB_0$), I predict **even tied complex amounts STILL preserve $J_{\text{CKM}} = 0$ identically**! *Reason (to test):* rephasing the 3 $Q$ rows by $(e^{-i\phi_a}, e^{-i\phi_b}, e^{-i\phi_c})$ simultaneously removes the complex phases of $(a, b, c)$ from ALL off-diagonals of both $G_U = \sum_c U_c U_c^\dagger$ and $G_D = \sum_c D_c D_c^\dagger$, making both simultaneously real symmetric!
  - Only **sector-wise complex amounts** (where the phases of $(a_u, b_u, c_u)$ and $(a_d, b_d, c_d)$ are independent) will turn on **$J_{\text{CKM}} \neq 0$** in Plain 5-2!
- **P4c (CKM magnitudes vs PDG):** *Do not know* whether any unit-amount, tied, or sector-wise real fit simultaneously hits `(|V_us|, |V_cb|, |V_ub|) \approx (0.225, 0.0419, 0.00376)` within $1.3\times$–$2.0\times$; my guess is that unit-amount and `strict 3x3` CKM matrices will miss `(0.225, 0.042, 0.0038)` (e.g. giving large or mismatched `|V_cb|`/`|V_ub|`), while `wide 3x4` sector-wise fits may get closer or provide solutions scanning $|V_{ij}|$.

---

## Measured Reference Values (Guide Only, Never Fitted Before Computation)

- **PDG masses (`sims/run1926/pdg/*.json`, MeV):** $u = 2.16, c = 1272.9, t = 172603.6$; $d = 4.7, s = 92.9, b = 4186$; $e = 0.51100, \mu = 105.658, \tau = 1776.93$. Ratios $(m_2/m_1, m_3/m_2)$: up $(589.31, 135.60)$, down $(19.77, 45.06)$, lepton $(206.77, 16.82)$.
- **`MZ_MEM` (`sims/run1875/run.py`, MeV):** $u = 1.27, c = 619.0, t = 171700$; $d = 2.90, s = 55.0, b = 2890$; $e = 0.48657, \mu = 102.718, \tau = 1746.24$. Ratios $(m_2/m_1, m_3/m_2)$: up $(487.40, 277.38)$, down $(18.97, 52.55)$, lepton $(211.11, 17.00)$.
- **CKM (`notes/literature/pdg-ckm-2026.md`):** $|V_{ud}| = 0.97431, |V_{us}| = 0.22517, |V_{ub}| = 0.003763$; $|V_{cd}| = 0.22503, |V_{cs}| = 0.97345, |V_{cb}| = 0.04189$; $|V_{td}| = 0.00863, |V_{ts}| = 0.04117, |V_{tb}| = 0.999115$; $J = 3.16 \times 10^{-5}$.
