# Run 2016 Lab Notes: Intrinsic Triangle Distances & Older $4\times 4$ Copy-4 Seesaw

**Date:** 2026-12-06  
**Folder:** `sims/run2016/` (`predictions.md`, `run.py`, `out.txt`, `results.json`, `lab_notes.md`, `draft_record.json`)  
**Script:** `PYTHONPATH=. .venv/bin/python sims/run2016/run.py` (`34.4 s`, exact `sympy` Rationals, integer matrices, Salem polynomials; $70$-dps `mpmath` for `eigsy`/SVD/Salem root evaluation and display; `src/python/physics/` strictly read-only).

---

## 1. Searched First

1. **Registry & seen searches (twice with different words):**
   - `.venv/bin/python scripts/registry.py find E38 lambda turns mass` (241 hits; inspected `CRY-691`, `CRY-1760`, `CRY-1761`, `CRY-1771`).
   - `.venv/bin/python scripts/seen.py E38 lambda turns mass` (inspected `MAP-old.md`, `notes/BOXES.md`, `paper/spine.tex`).
   - `.venv/bin/python scripts/registry.py find "Schur" "seesaw" "5 - 2" "copy 4"` (4 hits; inspected `CRY-470`, `CRY-710`, `CRY-1771`, `CRY-1772`), plus follow-up searches `"fourth copy" "diagonal" "same-copy" "seesaw"` (`CRY-647`, `CRY-1007`, `CRY-1772`) and `"E18" "E25" "E38" "pocket ladder"` (`CRY-299`, `CRY-310`, `CRY-681`).
   - `.venv/bin/python scripts/seen.py seesaw Schur "5 - 2" "older"` (0 lines).
2. **Files read before computing:** `notes/wave-2026-12-07-brief.md`, `the working rules`, `SPINE-INDEX.md`, `registry/headlines.json`, `sims/run1996/run.py` (`CRY-1760`), `sims/run1998/run.py` (`CRY-1761`), `sims/run2007/run.py` (`CRY-1771`), `sims/run2008/run.py` (`CRY-1772`), `sims/run1926/pdg/*.json`, `sims/run1875/run.py`, `sims/run1968/run.py`, `sims/run1673/c.py,d.py`, `sims/batch9/ScorecardBothReadings/run.py`.
3. `sims/run2016/predictions.md` was written and closed **before** `run.py` was written or executed.

---

## 2. Failed Predictions Plainly First

Pre-committed predictions in `sims/run2016/predictions.md` had four explicit failures / surprises:

1. **P1.1 FAILED on `d_weyl8` (simple-reflection distance):** Predicted `d_weyl8` $\le 20$ (never hitting $29$). Actual `max d_weyl8` across all $240\times 240$ roots is **$57$** ($[2, 56]$ on all $13{,}440$ triangles), hitting **$29$** on `196/13,440` triangles (`2/180` Plain `5-2`, `2/84` Older `4x4`). Only *affine* `d_weyl9` (with $s_0 = s_\theta$) is bounded below $29$ (max `17`, `[2, 16]` on triangles, `0` hits of $29$).
2. **P1.2 FAILED on six distances in `standard`:** Predicted non-separable distances would lift single-colour Plain `5-2` `up` to rank 3 on most/all $10$ pairs and break `lepton = c * down`. Instead, `d_W_pos1`, `d_W_peak`, `d_c8_aug`, `d_sto`, `d_mir`, and `d_f` all give `up_r3(c0) = 0/10` in `standard`, and `d_W_peak` and `d_f` preserve `lepton = c * down` on **`10/10`** pairs (`d_c8_aug` `7/10`, `d_W_dir_peak` `5/10`).
3. **P1.4 FAILED on two invariance details (`d_weyl8` and Higgs Tits signs):**
   - Predicted `d_weyl8` was $W(E_8)$-conjugation-invariant under $g_8$. Actually `d_weyl8` is defined with respect to the **fixed** simple generators $\{s_1..s_8\}$, which $g_8$ does not fix as a set: `d_weyl8` agrees on only `628/13,440` pairs between `standard` and `bipartite_g8`. Only the $12$ $(c_8, W, b)$-intrinsic distances match `13,440/13,440`.
   - Under `bipartite_g8` (rotating root labels by $g_8$ while keeping bipartite cocycle signs `+1` on Higgs roots without the Tits-lift signs $\eta(h)$), Plain `5-2` matches `standard` on all `36/36` $(c_8, W, b)$-intrinsic weights, **but** Older `4x4` `svL` matches only `4/56` and Probe 2 matches `0/280`. Only when applying the **full Tits lift** $\tilde{g}_8 \in \text{Aut}(\mathfrak{e}_8)$ (`bipartite_g8_tits`, where $\eta(a)\eta(b)\varepsilon(g_8 a, g_8 b)\sigma(g_8 h) = \eta(h)\varepsilon(a, b)\sigma(h)$ holds on all $13{,}440$ triangles) do Older `4x4` (`36/56`) and Probe 2 (`280/280`) match `standard` identically.
4. **P1.3 & P2.3 (PDG Gate G1):** Both probes scored **`0 / 11,948`** (Probe 1) and **`0 / 5,544`** (Probe 2) passes within $1.3\times$ of PDG $(m_2/m_1, m_3/m_2)$. Moreover, in `standard` (= `bipartite_g8_tits`), **`0 / 280`** Probe-2 Copy-4 seesaw models produce BOTH $m_2/m_1 \ge 10$ and $m_3/m_2 \ge 10$ simultaneously (the `5/14/3` apparent hits in `bipartite_g8` came solely from the un-conjugated $\eta(h)$ Higgs sign flips!).

---

## 3. What Was Tested (Both Labellings & Four Order Regimes)

- **Labellings:**
  1. Tick's five places `1, 2, 3, 4, X` (`physics.labels.tick_frame_label`, plain `5-2` across all $10$ joining pairs $P$: `up` $3\times 3$ per colour + colour trace, `down` strict $3\times 3$ colour trace, `lepton` strict $3\times 3$);
  2. Older $4$ copies `1, 2, 3, 4` at storeys `6, 7, 8, 8`, mirrors `E18, E25, E38, E38` (`physics.labels.old_label`, $4\times 4$ and all four $3\times 3$ subtables for `e`, `d` $3$ colours + trace, `u` $3$ colours + trace).
- **Coxeter reflection order regimes:**
  - `standard` (`(4,2,3,5,1,6,7,8)` / `(4,2,3,5,1,6,7,8,0)`),
  - `bipartite_fixed` (`(2,3,5,7,1,4,6,8)` / `(2,3,5,7,0,1,4,6,8)` with fixed root labels),
  - `bipartite_g8` (root labels conjugated by $g_8 \in W(E_8)$ with $g_8 c_{8,\text{std}} g_8^{-1} = c_{8,\text{bip}}$, $g_8 W_{\text{std}} g_8^{-1} = W_{\text{bip}}$, $g_8(b_{\text{std}}) = b_{\text{bip}}$, without Higgs Tits sign $\eta(h)$),
  - `bipartite_g8_tits` (full Lie-algebra automorphism $\tilde{g}_8 \in \text{Aut}(\mathfrak{e}_8)$ including $\eta(a)\eta(b)\eta(h)$).
- **Probe 1:** $18$ canonical distances on all $13{,}440$ triangles $a + b + h = 0$, and $\lambda_n^{\pm d(a,b)}$ ($n \in \{12, 38\}$) across $14$ total distances ($56$ weight laws).
- **Probe 2:** Exact $E_{12}$ same-copy orthogonal fusion signs ($\langle a_i, b_i\rangle = 0$), $5$ off-diagonal pairings (`base`, `K8inv`, `chain_ImK8inv`, `K8`, `tower_mean_mir`), $4$ diagonal modes (`only4_pos`, `only4_E12sgn`, `TH_3p1_E12`, `T_day_E12`), $8$ structural Copy-4 scales ($370/1711$, $1711/370$, $\kappa_{\max} \approx 20.479$, $34$, $\lambda_{38}^{15} \approx 67.875$, $\kappa_{\max}^2 \approx 419.40$, $1711$, $\lambda_{38}^{29} \approx 3477.79$), and Copy-4 leg boosts $w_4 \in \{1, \kappa_{\max}, \lambda_{38}^{15}\}$ ($280$ models per regime), computing exact $M_{\text{eff}} = M_{3\times 3} - M_{31} M_{44}^{-1} M_{13}$, full $4\times 4$ light-3 singular values, and $V_{\text{CKM}} = (U_L^{(u)})^\dagger U_L^{(d)}$.

---

## 4. Results — STRUCTURE First

### Exact Constants & Conjugacy
- Salem growth factors: $\lambda_{12} = 1.2612309611$, $\lambda_{13} = 1.2806381563$, $\lambda_{18} = 1.3159144319$, $\lambda_{25} = 1.3235762016$, $\lambda_{38} = 1.3246889511$; $\kappa_{\max} = \kappa_1 = 2t_1^2 + 4t_1 + 5 = 20.4793626364$; $\lambda_{38}^{29} = 3477.79120856$.
- Exact lemma: $d_{\text{ip}=+1}(a, b) = 2$ identically on all $13{,}440$ triangles (via $a \to -h \to b$).
- Weak doublet alignment in Older labels: $u_i - d_i = \alpha_2$ identically for all $4$ copies and $3$ colours.
- All $12$ $(c_8, W, b)$-intrinsic distances match `13,440/13,440` between `standard` and `bipartite_g8_tits`. Under $\tilde{g}_8$, `36/56` Probe-1 weights (all $(c_8, W, b)$-intrinsic ones) and `280/280` Probe-2 models match `standard` identically.

### Probe 1: Intrinsic Distances & $\lambda_n^{\pm d(a,b)}$
1. **Census (`standard`):**
   - `d_c8_in` $\in [1, 14]$ (`0` hits of $29$); `d_c8_pos1` $\in [1, 10]$ (`0`); `d_c8_peak` $\in [1, 14]$ (`0`); `d_c8_aug` $\in [1, 2]$ (`0`); `d_W_in` $\in [1, 13]$ (`0` in Plain `5-2` and Older `4x4`); `d_W_pos1` $\in [1, 4]$ (`0`); `d_W_peak` $\in [0, 13]$ (`0`); `d_weyl9` $\in [2, 16]$ (`0`); `d_sto` $\in [0, 7]$ (`0`); `d_f` $\in [0, 12]$ (`0`); `d_y38` $\in [0, 40]$ (`0` hits of $29$).
   - **Hits of `29`:** `d_mir` ($|N(s(a))-N(s(b))|$, $N \in \{3,4,6,9,13,18,25,38\}$) hits $29 = 38 - 9$ on `576/13,440` triangles (`10/180` Plain `5-2`, `0` Older `4x4`); `d_weyl8` hits $29$ on `196/13,440` (`2` Plain `5-2`, `2` Older `4x4`); `d_ht` hits $29$ on `272/13,440` (`5` Plain `5-2`, `4` Older `4x4`); directed cyclic `d_c8_in_dir`, `d_c8_dir_peak`, `d_W_in_dir`, `d_W_dir_peak` hit $29 = 30 - 1$ on `90`/`60` of `13,440` (`0` in `standard` Plain `5-2`/Older).
2. **Mass tables $\lambda_n^{\pm d(a,b)}$ (`standard` at $n = 38$):**
   - `d_c8_dir_peak` and `d_weyl9` lift Plain `5-2` `up` to rank 3 on `(10, 10, 10)/10` and break `lep = c * dn` `10/10` (`up` max $445.5$, `dn` $261.6$, `old3 lep` $2637.4$ on `d_c8_dir_peak`; $55.9, 2.99, 12.6$ on `d_weyl9`).
   - `d_c8_pos1` (`7/6/10`) and `d_c8_peak` (`8/7/10`) lift most Plain `5-2` `up` pairs and break `lep = c * dn` `10/10`, with modest ratios (`max <= 157.9` in Plain `5-2`, `<= 63.2` in Older `3x3`).
   - Basis-dependent wide distances reach $10^3\text{--}10^6$ (`lam38^-d_weyl8`: `up` $8.11\times 10^4$; `lam38^+d_mir`: `up` $1.80\times 10^5$, `lep` $366.8$; `lam38^-d_ht`: `old3 dn` $2.24\times 10^6$, `old3 lep` $2.36\times 10^5$), and `d_y38` reaches `up` $8.24\times 10^4$, `dn` $7.02\times 10^3$, `lep` $209.0$.

### Probe 2: Older $4\times 4$ Copy-4 Seesaw
1. **Exact $E_{12}$ orthogonal-fusion diagonal:** $\langle a_i, b_i\rangle = 0$ on all $4$ copies across `e, d[0..2], u[0..2]`; exact $(n_1, n_2)$ bracket signs `e=[-1,-1,-1,1]`, `d=[[1,1,1,-1], [-1,-1,-1,1], [-1,-1,-1,1]]`, `u=[[-1,-1,-1,1], [1,1,1,-1], [1,1,1,-1]]`.
2. **Exact symbolic $\det(M_{\text{eff}})$ (`standard`, $M_{44} = \Lambda_4$):**
   - `base`: $\det(M_{\text{eff}}) = -9/\Lambda_4$ identically for `e, d0, u0` (lifting $M_{3\times 3}$'s zero mode to $O(1/\Lambda_4)$: singular values $(O(1/\Lambda_4), \sqrt{3}, \sqrt{3})$ $\implies m_3/m_1 = 2007.90$ at $\Lambda_4 = \lambda_{38}^{29}$, with $m_3/m_2 = 1.00$).
   - `K8inv`: $\det(M_{\text{eff}})(e) = \frac{7(458821760\Lambda_4 - 1020226999)}{8570379205441\Lambda_4}$, $\det(d_0) = \frac{47045(253228\Lambda_4 - 6779637)}{8570379205441\Lambda_4}$, $\det(u_0) = \frac{-5(564725816\Lambda_4 + 44262166529)}{8570379205441\Lambda_4}$.
   - `K8`: $\det(M_{\text{eff}})(e) = (144\Lambda_4 - 431081)/\Lambda_4$, $\det(d_0) = 3(4\Lambda_4 - 1419)/\Lambda_4$, $\det(u_0) = -3(8\Lambda_4 + 5743)/\Lambda_4$.
3. **Schur vs full $4\times 4$ & hierarchies:** Relative difference $\le 1.44\times 10^{-9}$ (`K8inv`, $\lambda_{38}^{29}$) and $\le 2.48\times 10^{-7}$ (`base`, $\lambda_{38}^{29}$). In `standard`, **0 / 280** models achieve BOTH $m_2/m_1 \ge 10$ and $m_3/m_2 \ge 10$; Copy-4 seesaw creates at most ONE large gap (e.g. `chain_ImK8inv|only4_E12sgn|det_K8|w4=1`: `L=(6495.33, 1.06)`, `Dtr=(32.39, 1.03)`, `Utr=(34.56, 1.02)`).
4. **Lepton vs down splitting & CKM (`standard`, $\Lambda_4 = \lambda_{38}^{29}$, $w_4=1$):**
   - `base`: `lep = dn(c0)` holds (`[0.00086, 1.73205, 1.73205]` vs `Dtr = [0.00149, 3, 3]`), $V_{\text{CKM}} = I_3$.
   - `K8inv`: splits `L = [0.00741, 0.1829, 0.2764]` vs `Dtr = [0.0632, 0.7037, 0.7937]`, near-identity $|V_{\text{CKM}}|$ diagonal `[0.9969, 0.9924, 0.9921]` (off-diagonals `0.049..0.113`).
   - `K8`: `L = [0.04055, 17.683, 27.956]` vs `Dtr = [2.787, 16.221, 17.294]`, $|V_{\text{CKM}}|$ diagonal `[0.9934, 0.9978, 0.9915]`.
   - `tower_mean_mir`: `L = [0.04344, 0.2023, 0.2934]` vs `Dtr = [0.2041, 0.7443, 0.9066]`, large $2\text{--}3$ mixing $|V_{\text{CKM}}|$ diagonal `[0.9768, 0.7805, 0.7747]` (`|V_{23}| \approx 0.621`).

---

## 5. Results — GUIDE Last (`sims/run1926/pdg/*.json`, no fitting)

- PDG targets $(m_2/m_1, m_3/m_2)$: `up = (589.31, 135.60)`, `dn = (19.77, 45.06)`, `lep = (206.77, 16.82)`.
- **Probe 1 Gate G1 ($\le 1.3\times$):** **0 / 11,948** pass. Closest: `up` `1.685x` (`lam12^-d_weyl8`, `1X_c1`: `(817.2, 80.5)`), `dn` `1.543x` (`lam38^+d_weyl8`, `2X`: `(16.55, 29.20)`), `lep` `1.774x` (`bipartite_fixed`, `lam38^-d_ht`, `14`: `(276.87, 9.48)`).
- **Probe 2 Gate G1 ($\le 1.3\times$):** **0 / 5,544** pass. Closest: `up` `11.48x`, `dn` `2.12x`, `lep` `5.84x`.

---

## 6. Slips, Limits, STRUCTURE vs READING, and Next Computation

- **Slips:** (1) Initial assertion included `d_weyl8` among $g_8$-invariant distances; failed (`628/13,440`) because $\{s_1..s_8\}$ is not preserved as a set by $g_8$, corrected by separating $(c_8, W, b)$-intrinsic distances from basis-dependent ones. (2) First Tits-lift word order reversed `h_plus` and `c8_std^k`; caught by assertion and fixed.
- **Limits:** Probe 1 tested single-distance powers $\lambda_n^{\pm d(a,b)}$ on unit-amount `base` tables rather than combining distances with pocket bilinear pairings or Class C placements. Probe 2 tested Copy-4 decoupling at fixed $E_{12}$ link pair $(n_1, n_2)$ without solving $E_{12}$ vacuum moduli or testing $3$-scale FN weights $(w_1, w_2, w_3, w_4)$ across all $4$ storeys `6, 7, 8, 8`.
- **New relative to:** `CRY-1760` (`tau/e = 29.000` at $E_{38}$ tested against $18$ canonical triangle distances: `d_mir` hits $29 = 38 - 9$ and `d_weyl8`/`d_ht` hit $29$, whereas $(c_8, W, b)$-intrinsic undirected distances never exceed $14$ and `d_y38` skips $29$); `CRY-1771` & `CRY-1772` (demonstrates that **full Tits-lift $\tilde{g}_8 \in \text{Aut}(\mathfrak{e}_8)$** restores `100%` order invariance on Older `4x4` and Probe 2, whereas $g_8$ without $\eta(h)$ leaves multi-$h$ tables non-invariant); `CRY-647` & `CRY-1007` (exact rational Schur complements of $4\times 4$ Copy-4 seesaw evaluated with structural scales).
- **STRUCTURE:** Intrinsic $(c_8, W, b)$ triangle separations are bounded ($\le 14$ undirected) and do not reach $29$ unless directed cyclic shifts ($29 = 30-1$) or simple-root-basis quantities (`d_mir = 38 - 9 = 29`, `d_weyl8`, `d_ht`) are used; $\tilde{g}_8 \in \text{Aut}(\mathfrak{e}_8)$ restores exact order invariance on all $(c_8, W, b)$-intrinsic spectra and Older $4\times 4$ Schur complements; integrating out Copy 4 via $M_{3\times 3} - M_{31} M_{44}^{-1} M_{13}$ lifts $M_{3\times 3}$'s zero mode on `base` ($\det = -9/\Lambda_4$), splits `lepton` from `down` and generates non-trivial $V_{\text{CKM}}$ when combined with $K_8^{-1}$ / mirror pairings, but generates **at most one** large hierarchy gap (`0/280` with both $m_2/m_1 \ge 10$ and $m_3/m_2 \ge 10$ in `standard`).
- **READING:** Neither a single intrinsic $c_8$/$W$ distance $\lambda_n^{\pm d(a,b)}$ nor single heavy Copy-4 decoupling alone accounts for the two simultaneous exponential jumps $(m_1 \ll m_2 \ll m_3)$ of `u, d, e`; two distinct mechanisms or a multi-storey scale ladder (such as the $E_{18}, E_{25}, E_{38}$ mirror hierarchy across Copies $1, 2, 3$ combined with $E_{38}$'s $\lambda_{38}^{29}$, or Class C with pocket-projected Higgs amounts) is needed.
- **Next computation:** Test hierarchical multi-storey copy/place leg scales $(S_1, S_2, S_3, S_4)$ across `(E18, E25, E38, E38)` (e.g. $\lambda_{N(s)}^{-k}$ or $\tilde{g}_8$-invariant Class C placements with `K8inv` / `Pi_m` pairings) to check whether two independent exponential jumps ($m_1 \ll m_2 \ll m_3$) + hierarchical $V_{\text{CKM}}$ emerge simultaneously.
