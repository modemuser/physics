# Run 2018 Predictions — Pinning Down Part 3 ($G_{\text{storey}}$) on $\tilde{g}_8$-Invariant Plain `5 - 2`

**Date:** 2026-12-06  
**Closed before writing or running `sims/run2018/run.py`.**

## Searched First
- `.venv/bin/python scripts/registry.py find storey mass Yukawa CKM` (`164` records; inspected `CRY-403`, `CRY-1774`, `CRY-1777`, `CRY-1778`) and `.venv/bin/python scripts/seen.py storey mass Yukawa CKM`.
- `.venv/bin/python scripts/registry.py find Tits Salem E13 E18 E25` (`30` records; inspected `CRY-310`, `CRY-1762`, `CRY-1766`, `CRY-1777`) and `.venv/bin/python scripts/seen.py Tits Salem E13 E18 E25`.
- Inspected `SPINE-INDEX.md` (`A mass joins left to right`, `The up type`, `Mixing between generations`), `registry/headlines.json`, `src/python/physics/labels.py`, `src/python/physics/tick.py`, `src/python/physics/e8.py`, `sims/run2015/run.py` & `lab_notes.md` (`CRY-1778`), `sims/run2016/run.py` & `lab_notes.md` (`CRY-1777`), `sims/run1968/run.py` & `lab_notes.md`, `sims/run1996/lab_notes.md` (`CRY-1760`), `sims/run1997/lab_notes.md` (`CRY-1759`), `sims/run1998/lab_notes.md` (`CRY-1761`), `sims/run2004/lab_notes.md` (`CRY-1766`), `sims/run2007/lab_notes.md` (`CRY-1771`), `sims/run2008/lab_notes.md` (`CRY-1772`), `sims/run2009/lab_notes.md` (`CRY-1770`), `sims/run2010/lab_notes.md` (`CRY-1774`), `sims/run1926/pdg/*.json`, `notes/literature/pdg-ckm-2026.md`, and `sims/run1875/run.py` (`MZ_MEM`).

## What Is Tested
Inside the full $\tilde{g}_8$-invariant 4-part combined identity on **Plain `5 - 2`** (all $10$ joining pairs $P \in \binom{\{1,2,3,4,X\}}{2}$, no Class C mirror blocks):
$$M_{ab} = \varepsilon(a,b)\sigma(h) \times (\langle a, O b\rangle + i \langle a, O J b\rangle) \times G_{\text{storey}}(a,b,h) \times v(h),$$
with $O \in \{I, K_8^{-1}, Q_{13}, Q_{18}, Q_{25}, J_{13}\}$ (plus `base` control), both **colour trace** ($\sum_c M_c M_c^\dagger$) and **coherent $e^{2\pi i/3}$** (`omega`, $\sum_c \omega^c M_c$), both `strict` ($3\times 3$) and `wide` ($3\times 4$) `down`/`lepton`, and both `standard` and `bipartite` ($\tilde{g}_8$-lifted `bip_g8_tits` and un-lifted `bip_g8_nococy`):
1. **Part (A) Deductive inversion:**
   - **Tier 1 (Strict SU(5) symmetric `10`-vs-`5bar`):** One 5-place vector $S^{(10)}_p$ shared by $(Q, u^c, e^c)$ and one 5-place vector $S^{(\bar{5})}_p$ shared by $(d^c, L^-, L^0, \bar{L}^0)$ (product $B_q B_r$, plus general symmetric pair matrix $B_{qr} = B_{rq}$). Prove the exact algebraic ceiling on $m_t / m_c$ and test whether `(d,s,b, e,mu,tau) + CKM` alone is achievable.
   - **Tier 2 (Minimal symmetry breaking inside `10` while keeping `5bar / L^0` tied to one $S^{(\bar{5})}_p$):**
     - **2a:** Two-vector L/R-power ansatz using ONE $S^{(10)}_p$ and ONE $S^{(\bar{5})}_p$ with Left/Right powers $(p_L, p_R)$ on `10` (and $(q_L, q_R)$ on `5bar`);
     - **2b:** Three-vector ansatz $(S^{(Q)}_p, S^{(R)}_p, S^{(\bar{5})}_p)$ where `R = {u^c, e^c}` share $S^{(R)}_p$ (12 measured targets from 7 independent scale ratios);
     - **2c:** Four-vector ansatz $(S^{(Q)}_p, S^{(u^c)}_p, S^{(e^c)}_p, S^{(\bar{5})}_p)$ with `5bar / L^0` still tied to ONE $S^{(\bar{5})}_p$.
   - Express the solved log-ratios $\ln(S_{p_i}/S_{p_j})$ in natural units of $\ln \lambda_N$ ($N \in \{10,12,13,18,25,38\}$) and $\ln \kappa_m$.
2. **Part (B) Forward canonical `10`-vs-`5bar` rules (no free fitting):**
   - Symmetric pair/place rules (`Family B1`/`B3`: mirror-distance products `D13`, `D10`, storey powers $\lambda_N^{N-12}, \lambda_N^{N-9}$, $\kappa_{\max}$, $\sqrt{D_{13}}$ on `10` vs weaker/different powers on `5bar`/`L^0`);
   - Asymmetric L-vs-R power rules, `e^c` one-turn ladder powers, and intrinsic $(c_8, W, b)$ root invariants ($y_N, k_+, n_N, \phi_{38}$, $g_8$-transported `ROOT_STOREY`) (`Family B2`);
   - Checking simultaneous 9-fermion masses (`PDG` and `MZ_MEM`) + CKM (`|V_us|, |V_cb|, |V_ub|, J_CKM`) and exact `std == bip_g8_tits` invariance.

## Explicit Predictions (Closed Before Running)
- **P0 ($\tilde{g}_8$ invariance):**
  - `std == bip_g8_tits` will hold **identically (`10/10` pairs, `100%` of entries, masses, and CKM)** for all $(c_8, W, b)$-intrinsic operators $O \in \{I, K_8^{-1}, Q_{13}, Q_{18}, Q_{25}, J_{13}\}$ and all $(c_8, W, b)$-intrinsic Part-3 rules (including place vectors $S^{(10)}_p, S^{(\bar{5})}_p$).
  - `bip_g8_nococy` (using fixed `EPS0` on $g_8$-conjugated roots without $\eta(a)\eta(b)\eta(h)$) will break invariance on multi-$h$ sectors (`up`, `dn_wide`, `lep_wide`) while agreeing on single-$h$ sectors (`dn_strict`, `lep_strict`) up to global matrix sign.
  - Fixed-basis `ROOT_STOREY` (evaluated against fixed simple nodes `1..8` in bipartite) will break `std == bip_g8_tits`, whereas transported `ROOT_STOREY` is invariant.

- **P1 (Part A Tier 1 — Strict symmetric `10` vs `5bar` obstruction):**
  - Under ANY shared $S^{(10)}_p$ on $(Q, u^c)$ and ANY symmetric pair scale $v(h_{ij}) = v(h_{ji})$, `up` has zero diagonal (`M_{U,ii} = 0`) and `M_{U,ij}/M_{U,ji} = U_{0,ij}/U_{0,ji}`, which caps $m_t / m_c$ at `<= 5.031` (`trace`) and `<= 17.196` (`omega`) across all 10 pairs and 6 operators — yielding **0 / all combinations** passing 9-fermion masses at PDG (`m_t/m_c = 135.6`) or $M_Z$ (`277.4`).
  - **Do not know:** Whether strict Tier 1 can simultaneously fit `(d,s,b, e,mu,tau) + CKM` alone (`6` masses + `4` CKM targets); I expect it will also miss `(dn + lep)` simultaneously by $\ge 2\times$ because `O(1)` matrix entries in `dn` vs `lep` cannot generate both `e/d ~ 0.11 vs mu/s ~ 1.14` and inverted curvature `s/d < b/s` vs `mu/e > tau/mu`.

- **P2 (Part A Tier 2 — Asymmetric `10` inversion & tower exponents):**
  - Breaking $Q = u^c$ symmetry inside `10` (via Tier 2a L/R powers $(p_L, p_R)$ on one $S^{(10)}_p$, Tier 2b $(S^{(Q)}, S^{(R=\{u^c,e^c\})}, S^{(\bar{5})})$, or Tier 2c $(S^{(Q)}, S^{(u^c)}, S^{(e^c)}, S^{(\bar{5})})$) removes the $m_t/m_c$ ceiling ($m_t/m_c \sim |(X_3/X_2)/(Y_3/Y_2)|^{\pm 1}$) while CKM constrains $X_1/X_2 \sim |V_{us}|$, $X_2/X_3 \sim |V_{cb}|$.
  - **Do not know:** I do not know whether the overconstrained Tier 2a (`L/R` powers on two 5-vectors) or Tier 2b (`7` continuous ratios for `12` observables) achieves a simultaneous $\le 1.3\times$ fit on all 9 masses + CKM, or whether Tier 2c is needed; and I do not know whether the inverted log-ratios land on clean integer/half-integer multiples of $\ln \lambda_N$ or $\ln \kappa_m$.

- **P3 (Part B — Forward canonical `10`-vs-`5bar` test, no free fitting):**
  - All symmetric `Family B1`/`B3` rules (`S^{(Q)} = S^{(u^c)}`) will score **0** simultaneous 9-fermion passes (by P1), though some will hit `down` alone or CKM alone.
  - **Do not know:** For asymmetric `Family B2` rules (different L/R tower powers, `e^c` one-turn ladder $\lambda_N^{-k}$, intrinsic $y_N/k_+/n_N$ rules), I do not know whether any zero-parameter forward rule in our canonical library hits all 9 charged fermion masses AND CKM within $\le 1.3\times$; I guess very few or **0** hit all 13 targets simultaneously without fitting, while down + CKM or CKM + partial mass hierarchies will appear.
