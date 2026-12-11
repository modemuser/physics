# Run 2012 Lab Notes: Canonical Synthesis — Mass Triangles, Boost $(k_+, k_-)$, Mirrors & Coxeter Turns

**Date:** 2026-12-06  
**Folder:** `sims/run2012/`  
**Scope:** Exact arithmetic across storeys $n \in \{12, 13, 18, 25, 38\}$ (plus $E_9$ for finite modes), testing the canonical synthesis of mass triangles $a + b + h = 0$ (`CRY-1755`), boost coordinates $(k_+, k_-)$ and $\mu^2 = 2 k_+ k_-$ (`CRY-1760`, `CRY-1761`), the mirror/modem cut $E_9 \leftrightarrow E_{38}$ (`CRY-1768`, `CRY-1769`, `CRY-1771`), and the triangle polarization identity (`CRY-1772`), across two Coxeter reflection orders (`standard`, `bipartite`), four conjugation modes (`std`, `bip_fixed`, `bip_g8_roots_only`, `bip_g8_matched`), and both root labellings (`tick_frame_label` and `old_label`).

---

## 1. Searched First
- `.venv/bin/python scripts/registry.py find boost mirror triangle` and `.venv/bin/python scripts/seen.py boost mirror triangle`
- `.venv/bin/python scripts/registry.py find Class C CKM conjugacy` and `.venv/bin/python scripts/seen.py Class C CKM conjugacy`
- Inspected `SPINE-INDEX.md` sections `HL-32..38` and `HL-74..81`; read `CRY-1755`, `CRY-1760`, `CRY-1761`, `CRY-1762`, `CRY-1768`, `CRY-1769`, `CRY-1770`, `CRY-1771`, `CRY-1772`, `CRY-1774`; read `sims/run2007/run.py`, `sims/run2008/run.py`, `sims/run2009/run.py`, `sims/run1998/run.py`, `sims/run1875/run.py` (`MZ_MEM`), `sims/run1926/pdg/*.json`, and `notes/literature/pdg-ckm-2026.md`.
- Note on notation: $\varphi > 1$ satisfies $\varphi^2 = \varphi + 1$ ($2\varphi - 1$ is the golden radical).

---

## 2. Failed Predictions First (Compared Against `sims/run2012/predictions.md`)
1. **P3b (`g_8(b_std) = +b_bip`) FAILED:** The unique node-9-fixed conjugator $g_8 = s_8 s_6 s_7 s_4 s_5 s_6 s_1 s_3 s_2 s_4 s_5 s_1 s_3 s_2 s_4$ (`[4,2,3,1,5,4,2,3,1,6,5,4,7,6,8]` applied left-to-right, $\det g_8 = -1$) satisfying $g_9 W_{9,\text{std}} g_9^{-1} = W_{9,\text{bip}}$ and $(g_8 g_L) c_{n,\text{std}} (g_8 g_L)^{-1} = c_{n,\text{bip}}$ across all $n \in \{12,13,18,25,38\}$ gives **$g_8(b_{\text{std}}) = -b_{\text{bip}}$** (sign flip!), because `tick.day_vector` fixes $\langle \alpha_8, b_{\text{bip}} \rangle = +2$ whereas $W_{9,\text{bip}}^{30}(\alpha_8) - \alpha_8 = +2\delta_9$ has opposite sign to $W_{9,\text{std}}^{30}(\alpha_8) - \alpha_8 = -2\delta_9$.
2. **P4a ($T_n(m)$ ($m \neq 0$) lifts single-colour Plain 5-2 up-type to rank 3 on `8..10/10` pairs) FAILED:** Integer Coxeter-turn pairings $T_n(m; a, b) = \langle a, c_n^m b \rangle$ reach $10/10$ single-colour rank 3 on only `2/31` values of $m \in [-15, 15]$ at $E_{12}$, `1/31` at $E_{13}$, `2/31` at $E_{18}$, and **`0/31` at $E_{25}$ and $E_{38}$** (giving $0/10$ at $m \in \{-5,-1,0,1,2,3,5,6\}$ and $1/10$ at $T_{38}(29)$). Meanwhile the irrational boost/rest spectral pieces (`Pi_boost`, `Omega_boost`, `Pi_rest`, `B_n(m)`, `Bm_rule`) lift **`10/10`** pairs on all 3 colours across every storey!
3. **P4a open question on $\Pi_{\text{mirror}, n}$:** $\Pi_{\text{mirror},12}$ ($\Phi_3$) gives `0/10` single-colour rank 3 (just like $E_9$'s $E_3$), $\Pi_{\text{mirror},13}$ ($\Phi_2 \Phi_8$) gives `(4, 0, 10)/10`, while $\Pi_{\text{mirror},n}$ at $n \in \{18, 25, 38\}$ lifts **`(10, 10, 10)/10`**!
4. **P4c (`0/60` broken unmixed generation in Class C) NUANCED / PARTIAL FAILURE:** Zero of `3,240` Class C tests break the `1 + (2x2)` matrix zero-pattern (`pattern_broken = 0/3240`), yet `500/3240` cases fall below 4 zeros in $|V|$ purely because `rank(G_U) <= 2` or `rank(G_D) <= 2` (`zero(L,D,U) > 0`, e.g., $T_{38}(1)$ kills $U$ on `56/60` placements, leaving `15/60` with 4 zeros + 1 one). Whenever both $G_U$ and $G_D$ are non-degenerate rank 3, `100%` keep the unmixed generation ($J_{\text{CKM}} = 0$ on `3240/3240`).
5. **P4d open questions (unit-amount simultaneous G1 and Class C `tied_up` G2):** Simultaneous 3-sector unit-amount G1 pass count is **`0`** (closest Plain 5-2 `E38_Bm_rule(mir_diff_min)` at $P=23$ has worst step factor `4.911`), and Class C `tied_up -> down` G2 pass count is **`0`** (closest is `15.403x` at $M_Z$ for `E38_Bm_rule(mir_sum12)`), even though individual sectors pass G1 (`13` PDG / `12` $M_Z$) and Plain 5-2 `E38_Bm_rule(mir_diff_min)` at $P=2X$ (`ckm_c0`, unit amounts) matches PDG $|V_{\text{CKM}}|$ to `max|dV| = 0.0113` (`rms = 0.0081`).
6. **Basis-gauge subtlety in Class C (`bip_g8_matched` vs `bip_g8_roots_only`):** Rebuilding `sector_basis` freshly on $g_8$-permuted roots drops the $\tilde{g}_8$ cocycle sign $\eta(r_{\text{seed}})$ per orbit and colour, turning destructive `(+i, -i, +i)` interference across colours into constructive `(+i, +i, +i)` on `frame 14,23 J=2X, 3X` (`28/146` spectra match in `bip_g8_roots_only`); transporting `std`'s eigenvectors directly by $\tilde{g}_8$ (`bip_g8_matched`) restores exact **`146/146`** spectra and CKM invariance.

---

## 3. Exact Arithmetic Results (STRUCTURE)

### Part 1: Spectral Decomposition of $-1 = \langle a, b \rangle$ on All 13,440 Triangles $a + b + h = 0$
- **Dual-normalized boost basis:** Starting from `run1998`'s link-1 gauge ($u_+^{(0)}[n_1] = 1$, $u_-^{(0)} = \sigma(u_+^{(0)})$), $\Delta = \langle u_+^{(0)}, u_-^{(0)} \rangle < 0$ takes exact negative values (`-12.20054177, -20.3326543, -135.6662661, -1138.418979, -45635.37164` for $n=12, 13, 18, 25, 38$). Setting $u_+ = u_+^{(0)}$, $u_- = u_-^{(0)}/\Delta \in \mathbb{Q}(\lambda_n)^n$ makes $\langle u_+, u_- \rangle = +1$, $k_+(v) = \langle v, u_- \rangle$, $k_-(v) = \langle v, u_+ \rangle$, $\Pi_{\text{boost},n} v = k_+(v) u_+ + k_-(v) u_-$, and $\mu^2(r) = 2 k_+(r) k_-(r)$ without square roots.
- **Verified identities on ALL 13,440 $E_8$ triangles in both orders (`standard`, `bipartite`) and all $n \in \{12, 13, 18, 25, 38\}$:**
  1. Orthogonal projector decomposition $I_n = \Pi_{\text{boost},n} + \Pi_{\text{mirror},n} + \Pi_{\text{rest},n}$ with ranks `(2,2,8), (2,5,6), (2,6,10), (2,7,16), (2,8,28)` and:
     $$-1 = \langle a, \Pi_{\text{boost},n} b \rangle + \langle a, \Pi_{\text{mirror},n} b \rangle + \langle a, \Pi_{\text{rest},n} b \rangle.$$
  2. Exact boost triangle identity and $\sigma$-anti-invariant partner:
     $$\langle a, \Pi_{\text{boost},n} b \rangle = \frac{\mu^2(h) - \mu^2(a) - \mu^2(b)}{2} = k_+(a)k_-(b) + k_-(a)k_+(b) \in \mathbb{Q}(\lambda_n + \lambda_n^{-1}),$$
     $$\Omega_{\text{boost},n}(a, b) = k_+(a)k_-(b) - k_-(a)k_+(b), \qquad \sigma(\Omega_{\text{boost},n}) = -\Omega_{\text{boost},n}.$$
  3. Polarization $2\langle a, \Pi_X b \rangle = \langle h, \Pi_X h \rangle - \langle a, \Pi_X a \rangle - \langle b, \Pi_X b \rangle$ holds identically on $\Pi_{\text{mirror},n} \in \mathbb{Q}$ and $\Pi_{\text{rest},n} \in \mathbb{Q}(\lambda_n + \lambda_n^{-1})$, and at $E_9$ on $\Pi_b + \Pi_2 + \Pi_3 + \Pi_5$ (with $\Pi_5 = \Pi_{5,72} + \Pi_{5,144}$ over $\mathbb{Q}(\varphi)$, $\varphi^2 = \varphi + 1$).
- **Distinct values & signs (`13,440` triangles):**
  - $E_9$: $\Pi_b$ takes `27` rational values in `[-6/5, 3/10]`; $\Pi_2$ takes `4` (`-1, -1/2, 0, 1/2`); $\Pi_3$ takes `5`; $\Pi_5$ takes `8`.
  - $E_{12}$: `Pi_boost` has `624` values in `[-1.48645, 1.50065]` with signs `(-,0,+) = (6576, 0, 6864)`; `Omega_boost` `412` in `[-1.22146, 1.22146]`; `Pi_mir` `5` in `[-3/4, 1/4]`.
  - $E_{13}$: `Pi_boost` `452` (`6416, 80, 6944`), `Omega_boost` `373`, `Pi_mir` `51` in `[-52/21, 4/7]`.
  - $E_{18}$: `Pi_boost` `770` (`6376, 0, 7064`), `Omega_boost` `446`, `Pi_mir` `59` in `[-64/39, 3/13]`.
  - $E_{25}$: `Pi_boost` `781` (`6376, 0, 7064`), `Omega_boost` `446`, `Pi_mir` `130` in `[-163/146, 10/73]`.
  - $E_{38}$: `Pi_boost` `781` in `[-1.40164, 1.84595]` (`6376, 0, 7064`), `Omega_boost` `446` in `[-1.26791, 1.26791]`, `Pi_mir` `56` in `[-619/1711, 17/1711]`.
  - Both `tick_frame_label` and `old_label` triangle matter classes show wide, overlapping nonzero $\Pi_{\text{boost}}$ and $\Pi_{\text{rest}}$ support (and at $E_{12}$, `Pi_mir = 0` identically on tick leptons and `-1/2` identically on tick quarks, while `old_label` quarks/leptons vary in `[-3/4, 0]`).

### Part 2: Canonical Coxeter-Turn Triangle Pairing $T_n(m; a, b) = \langle a, c_n^m b \rangle$
- **Exact spectral expansion verified on 8x8 operators and triangles ($m \in [-15, 15]$, $\pm(n-12)$, $\pm(n-9)$):**
  $$T_n(m; a, b) = \langle a, c_n^m b \rangle = \lambda_n^m k_-(a) k_+(b) + \lambda_n^{-m} k_+(a) k_-(b) + \langle a_\perp, c_n^m b_\perp \rangle \in \mathbb{Z},$$
  whereas $\lambda_n^m k_+(a) k_-(b) + \lambda_n^{-m} k_-(a) k_+(b)$ is $\langle c_n^m a, b \rangle = T_n(-m; a, b)$. The symmetric and antisymmetric boost parts satisfy:
  $$\tfrac{1}{2}(B_n(m) + B_n(-m)) = \frac{\lambda_n^m + \lambda_n^{-m}}{2} \langle a, \Pi_{\text{boost},n} b \rangle, \qquad \tfrac{1}{2}(B_n(m) - B_n(-m)) = -\frac{\lambda_n^m - \lambda_n^{-m}}{2} \Omega_{\text{boost},n}(a, b).$$
- **Exact $n - 7$ horizon law across storeys (`standard` order):**
  - $|m| \le 1$: $T_n(m; a, b) = \langle a, W^m b \rangle$ ($E_9$) for all $n$.
  - $2 \le |m| \le 4$: $T_n(m) \neq \langle a, W^m b \rangle$ ($E_9$), yet $T_{12}(m) = T_{13}(m) = T_{18}(m) = T_{25}(m) = T_{38}(m)$ identically!
  - $|m| = 5 = 12 - 7$: $E_{12}$ breaks away, while $T_{13} = T_{18} = T_{25} = T_{38}$.
  - $6 \le |m| \le 10$ ($6 = 13 - 7$): $E_{12}, E_{13}$ break away, while $T_{18} = T_{25} = T_{38}$.
  - $11 \le |m| \le 15$ ($11 = 18 - 7$): $E_{12}, E_{13}, E_{18}$ break away, while $T_{25} = T_{38}$.

### Part 3: Order Invariance via $g_8$-Conjugation (`standard` vs `bipartite`, 146 core weights)
- Under fixed root labels (`bip_fixed`): `Plain 5-2` `rank_match=78/146`, `P4X_sv=1/146`, `all10_c0_sv=1/146`; `Older 4x4/3x3` `sv4=9/146`; `Class C 5-canon` `spectra=1/146`, `CKM=1/146`.
- Under $g_8$ on roots only with fixed `EPS0` and fresh `sector_basis` (`bip_g8_roots_only`): `Plain 5-2` `all10_c0_sv=146/146` (single-colour singular values depend only on root triangle geometry!), yet `rank_match=136/146` and `all10_tr_sv=9/146` (3-colour Gram trace $\sum_c M_c M_c^\dagger$ depends on relative colour cocycles); `Older 4x4/3x3` `sv4=2/146`; `Class C` `spectra=28/146`, `CKM=18/146`.
- Under exact $E_8$ Lie-algebra automorphism $\tilde{g}_8$ (`bip_g8_matched`, transporting root labels, $\eta$ bracket/Tits signs, $E_W$, Higgs phases, and Class C kept eigenvectors): **`146/146` EXACT match across Plain 5-2 (`rank_match, P4X_sv, all10_c0_sv, all10_tr_sv`), Older 4x4/3x3 (`sv4, r3`), AND Class C 5-canon (`spectra, CKM`)!**
  - **Crucial insight:** Even inside fixed `std` Class C (`run1968`/`run2010`), `sector_basis` selects per-orbit per-colour `+-1` signs independently; relative colour sign flips between colours `(0,1,2)` affect $\sum_c S_{14,c}$ and $\sum_c S_{25,c}$ directly.

### Part 4: Mass Matrices & Mixing (Plain 5-2 Without Mirrors, Class C, Older 3x3/4x4)
- **Plain 5-2 (`10` pairs):**
  - `base`: `up_r3(c0/all3/tr) = (0, 0, 10)/10`, `lep=dn: 10/10`, `lep=c*dn: 10/10`.
  - Continuous spectral weights `Pi_boost`, `Omega_boost`, `Pi_rest`, `B_n(m)` ($m=1..15$, $75/75$ cases), and `Bm_rule(mir_diff_min)` at ALL 5 storeys give **`up_r3(c0/all3/tr) = (10, 10, 10)/10`** without mirrors (`P4X det(U_{c0}) != 0` explicitly in $\mathbb{Q}(\lambda_n)$), break `lep = c * dn` on `10/10` (`Omega_boost` keeps `lep = dn` on `1/10`), and give **`0/10` unmixed pairs** (full $3 \times 3$ CKM mixing, $J_{\text{CKM}} = 0$ for real weights).
  - Integer $T_n(m)$ collapses frequently on single-colour $3 \times 3$ $U_c$ (`r3_c0 == 0` at $m \in \{-5,-1,0,1,2,3,5,6\}$ for $E_{18..38}$; `r3_c0 == 10` on `0/31` at $E_{25}, E_{38}$), though `r3_tr` is `9..10/10` for most $|m| \ge 2$; `lep = c * dn` recurs at `m = 0` (`10/10`), $T_{12}(5)$ (`1/10`), $T_{13}(-6)$ (`1/10`).
- **Class C (`60` placements $\times$ `54` weights = `3,240` tests):** `0/3240` broken zero-patterns; `100%` of rank-3 non-degenerate cases keep 1 unmixed generation and $J_{\text{CKM}} = 0$; all non-trivial weights break `lep = c * dn` on `60/60` (vs `12/60` on `base`).
- **Older 4x4/3x3:** `Pi_boost`, `Omega_boost`, `Pi_rest`, `B_n(m)`, `Bm_rule(mir_diff_min)` break 4x4 equal pairs `(False, False, False)`, yield `(4,4,4,4,4)/4` rank-3 across all 3x3 subtables, and break `lep = dn` on `4/4`.

---

## 4. Guide Last (PDG, `MZ_MEM`, and PDG CKM 2026 — Never Fitted During Structure)
- **Gate G1 (unit amounts, within-kind $\le 1.3$ across `50,257` rank-3 spectra):** `13` PDG hits and `12` $M_Z$ hits, zero simultaneous 3-sector hits (best simultaneous unit-amount Plain 5-2 match is `E38_Bm_rule(mir_diff_min)` at $P=23$, worst step factor `4.911`, giving `(U, D, L) = ((2894, 72.7), (13.05, 67.1), (155.1, 6.09))`). Best single-sector hits:
  - Older 3x3 leptons `(1,2,4)` at `E13_B_rev(12)`: `(230.25, 16.955)` (`1.091x` to $M_Z$, `1.114x` to PDG).
  - Class C `dn_tr` at `P=1X,34 J=12`: `E25_Tm_rule(mir_diff_min)` gives `(18.23, 58.37)` (`1.111x` to $M_Z$); `E18` gives `1.229x` to PDG.
  - Class C `lep` (`frame 14,23 J=1X..4X`): `E13_Bm_rule(mir_sum12)` gives `(187.48, 14.42)` (`1.166x` to PDG, `1.179x` to $M_Z$).
- **Plain 5-2 CKM $V = U_L^\dagger D_L$ (sorted rising mass, `12,079` pairs vs PDG 2026 $|V|$):** Top match `E38_Bm_rule(mir_diff_min)` at $P=2X$ (`ckm_c0`, zero fitted parameters, no mirrors) gives **`max|dV| = 0.0113` (`rms = 0.0081`)**:
  $$|V| = \begin{pmatrix} 0.9719 & 0.2352 & 0.0124 \\ 0.2356 & 0.9705 & 0.0510 \\ 0.0000 & 0.0525 & 0.9986 \end{pmatrix}$$
  with sector ratios `(U, D, L) = ((1.201, 803.7), (1.463, 514.4), (32.21, 142.7))` (note $m_2/m_1$ in quarks is too flat there while $m_3/m_2$ is large).
- **Gate G2 Class C (`4,990` candidates):**
  - **PDG:** `18` `literal_trace` passes (`E12..E38 Omega_boost` at `P=1X,34 J=12,2X` down to `[1.615, 1.610, 1.614]` and `w=(1.0028, 1.0024)`; `E13 B(-4)/B_rev(4)` at canonical `frame 14,23 J=2X,3X`; `E18, E25 Bm_rule(mir_diff_min)` at canonical `frame 14,23 J=2X`) and `9` `mean` passes (including `E38_Bm_rule(mir_diff_min)` canonical `frame 14,23 J=2X`).
  - **$M_Z$:** `15` `literal_trace` passes (`E13..E38 Omega_boost`, `E12 B(3)`, `E13 B(4)`, `E18 T(6)`, canonical `E13_Bm_rule(mir_diff_min) J=2X,3X`) and `14` `mean` passes.
  - **`tied_up -> down`:** `0` passes (`closest = 15.403x` at $M_Z$ for `E38_Bm_rule(mir_sum12)`) without $E_9$ place-3 norms (`CRY-1774`).

---

## 5. Slips, Limits & What Is New
- **Slips resolved during development:** `sp.gcdex(pf, pc)` unpacking order `(u, v, g)`; `mp.findroot` polynomial evaluation; upgrading `FieldQ` from `Fraction` tuples to canonical `(int_tuple, den_int)` (~29x speedup); adding `KQ, KU` from post-banner `run1968`; discovering and fixing fresh-`sector_basis` drop of $\eta(r_{\text{seed}})$ in `bip_g8_matched` Class C.
- **Limits:** Only two Coxeter reflection orders (`standard`, `bipartite`) are exhaustively run across all 5 storeys (though the node-9-fixed $g_8 g_L$ construction applies generally); real bilinear weights and real amounts enforce $J_{\text{CKM}} = 0$ everywhere; Plain 5-2 single-colour and 3-colour CKM/mass hierarchies are not yet simultaneously both below `1.3x` and `0.01` without mirrors/E9-place-3 factors or complex phase.
- **New relative to prior records (`CRY-1755, 1760, 1761, 1762, 1768, 1770, 1771, 1772, 1774`):**
  - Unifies `CRY-1755`, `CRY-1761`, `CRY-1768/1771`, and `CRY-1772` into an exact $\mathbb{Q}(\lambda_n)$ triangle identity across all 5 storeys (`E12..E38`), proves the exact $n-7$ Coxeter-turn horizon law on $T_n(m; a, b)$, discovers the `g_8(b_std) = -b_bip` sign flip under node-9-fixed conjugation and proves `146/146` $\tilde{g}_8$-invariance across Plain 5-2, Older 4x4/3x3, AND Class C (exposing colour-phase sensitivity in `sum_c M_c M_c^+`), proves that continuous boost parts lift Plain 5-2 single-colour $U_c$ `10/10` while integer $T_n(m)$ mostly fails single-colour `10/10`, and discovers unit-amount Plain 5-2 `E38_Bm_rule(mir_diff_min)` reaching `max|dV| = 0.0113` against PDG $|V_{\text{CKM}}|$ alongside `Omega_boost`/`Bm_rule` Class C G2 lepton passes.

---

## 6. STRUCTURE vs READING
- **STRUCTURE:** Exact dual boost normalization $\langle u_+, u_- \rangle = +1$; exact orthogonal $C_n$-splitting $I_n = \Pi_{\text{boost},n} + \Pi_{\text{mirror},n} + \Pi_{\text{rest},n}$; exact triangle decomposition $-1 = \langle a, \Pi_{\text{boost},n} b \rangle + \langle a, \Pi_{\text{mirror},n} b \rangle + \langle a, \Pi_{\text{rest},n} b \rangle$ and $\langle a, \Pi_{\text{boost},n} b \rangle = (\mu^2(h)-\mu^2(a)-\mu^2(b))/2 = k_+(a)k_-(b) + k_-(a)k_+(b)$; spectral expansion of $T_n(m; a, b)$ and $n-7$ storey horizon; unique node-9-fixed $g_8$ with $\det = -1$, $g_8(b_{\text{std}}) = -b_{\text{bip}}$, and `146/146` $\tilde{g}_8$-invariance across Plain 5-2, Older, and Class C; `10/10` up-type rank-3 lifting under boost operators vs `0..2/31` under $T_n(m)$; `0/3240` Class C pattern breaking and non-degenerate $J_{\text{CKM}} = 0$.
- **READING:** Interpreting singular values as fermion mass ratios, $m(a,b)$ rules (`mir_diff_min`, `mir_sum12`, `sto_LR`) as Yukawa turn offsets, comparing $V = U_L^\dagger D_L$ against PDG 2026 CKM magnitudes (`max|dV| = 0.0113`), and Gate G1/G2 proximity checks against PDG/`MZ_MEM`.

---

## 7. Next Computation
Combine complex phase on a mirror/boost-turn weight (or $\Omega_{\text{boost},n}$ + $\Pi_{\text{boost},n}$ interference, $a + i b$ or $\lambda_n^m$ vs $\lambda_n^{-m}$ asymmetric coupling) with Plain 5-2 (`E38_Bm_rule(mir_diff_min)` / $E_9$ place-3 norms `CRY-1774`) to test whether $J_{\text{CKM}} \neq 0$ turns on while lifting the degenerate $m_1 \approx m_2$ quark gap in `E38_Bm_rule(mir_diff_min)`. Also formalize the `(k+, k-)` triangle identity and $n-7$ horizon law in Lean.
