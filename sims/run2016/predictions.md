# Run 2016 Predictions (Closed Before Writing or Running `run.py`)

**Date:** 2026-12-06  
**Scope:** Two clean exact probes on where the $10^2\text{--}10^5$ fermion generation jump comes from, building on `CRY-1760` (`run1996`), `CRY-1761` (`run1998`), `CRY-1771` (`run2007`), `CRY-1772` (`run2008`), and `run1875`:
1. **Probe 1:** Intrinsic turn-count and canonical integer distances $d(a, b)$ on mass triangles $a + b + h = 0$, checking for $\approx 29$-turn distances and testing $\lambda_n^{\pm d(a,b)}$ on plain `5 - 2` and older tables across `standard`, `bipartite`, and $g_8$-conjugated `bipartite`.
2. **Probe 2:** Older-label $4 \times 4$ Copy-4 seesaw / heavy-state decoupling across copies `1, 2, 3, 4` (storeys `6, 7, 8, 8`, mirrors `E18, E25, E38, E38`) with Copy 4 weighted by structural scales ($E_{38}$ norm, $\lambda_{38}^{29}$, $\kappa_{\max}$, etc.), computing exact Schur complements $M_{\text{eff}} = M_{3\times 3} - M_{31} M_{44}^{-1} M_{13}$, light $3$ singular values of the full $4 \times 4$, lepton vs down splitting, and CKM across `u, d, e`.

---

## Probe 1 Predictions (Intrinsic Distances $d(a, b)$ and $\lambda_n^{\pm d(a,b)}$)

- **P1.1 (Distances hitting $\approx 29$):**
  - Undirected $c_8$-tick and $W$-tick separations *inside* an orbit satisfy $d \le 15$ because $c_8^{15} r = -r$ and $W^{30} = I$, so neither can reach $29$ (only *directed* cyclic separations $k \in \{1..29\}$ reach $29$).
  - Across all roots, the mirror-storey jump $|N(s(a)) - N(s(b))|$ with $N(s) = h(E_s) + s$ (`{4:9, 5:13, 6:18, 7:25, 8:38}`) hits **$38 - 9 = 29$ exactly** when a storey-4 root meets a storey-8 root. We do NOT know prior to running whether any mass triangle in plain `5 - 2` pairs a storey-4 leg with a storey-8 leg (older copies sit only at storeys $6, 7, 8$, so older mirror jumps are at most $38 - 18 = 20$).
  - Root-height difference $|ht(a) - ht(b)|$ can reach $\ge 29$ across opposite-sign roots; we do NOT know its exact maximum on the $13{,}440$ triangles or on plain `5 - 2` / older tables.
  - Coxeter reflection word distance $d_{\text{Weyl}}(a, b)$ in $W(E_8)$ and inner-product hop length $d_{\text{ip}+1}(a, b)$: we expect $d_{\text{Weyl}}$ on mass triangles to be smaller than $29$ (probably $\le 20$) and $d_{\text{ip}+1}$ to be small ($\le 4$), so neither hits $29$.

- **P1.2 (Plain `5 - 2` up rank-3 lifting and lepton = down breaking):**
  - Non-separable distances $d(a, b)$ (such as across-orbit $c_8$/$W$ alignment, $d_{\text{Weyl}}$, $d_{\text{ip}+1}$, $|ht(a)-ht(b)|$, $|s(a)-s(b)|$, $|N(a)-N(b)|$) will break the antisymmetry of $U_c$ on plain `5 - 2` and lift single-colour `up` to **rank 3** on most or all $10$ joining pairs $P$ whenever $d(a,b)$ is non-constant across $P^c$, and will break `lepton = c * down` (consistent with `CRY-1772`).
  - Conversely, signed/separable differences like $s(a) - s(b)$ (without absolute value) will stay rank $\le 2$ on single-colour `up`.

- **P1.3 (Exponential $10^2\text{--}10^5$ ratios from $\lambda_n^{\pm d(a,b)}$):**
  - Since $\lambda_{12} \approx 1.261$ and $\lambda_{38} \approx 1.325$, weights $\lambda_n^{\pm d}$ with bounded $d \le 10$ give entry dynamic ranges $\lesssim \lambda_{38}^{10} \approx 16.7$, so we predict typical singular-value ratios $m_3/m_1$ will stay $O(1)\text{--}O(10^2)$ and **fail** to generate both $O(10^3)$ (`lepton`, `down`) and $O(10^5)$ (`up`) simultaneously without either a $d \approx 25\text{--}40$ distance (like `d_mir` $= 29$ or `d_ht`) or accidental rank cancellation. We do NOT know whether any single distance hits PDG ratios across `u, d, e` within factor $1.3$.

- **P1.4 (`g_8`-conjugation vs fixed labellings):**
  - Under **fixed** `TL`/`OL`, `standard` and `bipartite` will produce different spectra for $c_8$- and $W$-dependent distances (as in `CRY-1772`).
  - Under **$g_8$-conjugated** `TL`/`OL` in `bipartite` (where $g_8 c_{8,\text{std}} g_8^{-1} = c_{8,\text{bip}}$ and $g_8 W_{\text{std}} g_8^{-1} = W_{\text{bip}}$), all $W(E_8)$-intrinsic distances ($d_{c_8}, d_W, d_{\text{Weyl}}, d_{\text{ip}}, d_f$) are exact invariants; we predict the resulting singular-value multisets will match `standard` identically (assuming Chevalley sign cocycle equivalence under $g_8$).
  - By contrast, simple-root-basis quantities (`sto`, `d_mir`, `d_ht`) are NOT $W(E_8)$-invariant and will **fail** to match under $g_8$-conjugation.

---

## Probe 2 Predictions (Older-Label $4 \times 4$ Copy-4 Seesaw)

- **P2.1 (Vanishing $E_8$ diagonal and need for $M_{44}$ source):**
  - In pure $E_8$ (`OLD_ENTRIES`), $M_{ii} = 0$ identically for all 4 copies across `u, d, e`, so $M_{44}^{-1}$ requires either the $E_{12}$ orthogonal-fusion same-copy diagonal (`CRY-647`) or an explicit Copy-4 structural scale $M_{44} = \Lambda_4 \neq 0$.

- **P2.2 (Schur complement vs full $4 \times 4$ light singular values):**
  - For any invertible $M_{44}$ with $|M_{44}| \gg \|M_{31}\|, \|M_{13}\|$, the $3$ singular values of $M_{\text{eff}} = M_{3\times 3} - M_{31} M_{44}^{-1} M_{13}$ will agree with the $3$ lightest singular values of the full $4 \times 4$ matrix to relative order $O(1/|M_{44}|^2)$.

- **P2.3 (3-generation mass ratios from Copy-4 decoupling):**
  - On `base` ($W = 1$), $M_{3\times 3}$ has **rank 2** (singular values $(0, \sqrt{3}, \sqrt{3})$). Integrating out Copy 4 with $M_{44} = \Lambda_4 \gg 1$ and $O(1)$ off-diagonals lifts the zero mode to $O(1/\Lambda_4)$, giving $(O(1/\Lambda_4), \sqrt{3}, \sqrt{3})$: one large ratio $m_3/m_1 \sim \Lambda_4$ (reaching $10^3\text{--}10^4$ for $\Lambda_4 = \lambda_{38}^{29} \approx 3511$ or $1711$), **but $m_3/m_2 \approx 1$** — failing to produce a realistic 3-generation cascade $m_1 \ll m_2 \ll m_3$.
  - On `K8inv` / `tower_mean_mir`, $M_{3\times 3}$ already has rank 3; if $M_{31}, M_{13} \sim O(1)$ and $M_{44} = \Lambda_4 \gg 1$, the seesaw term is $O(1/\Lambda_4)$ and barely perturbs $M_{3\times 3}$ (no new exponential hierarchy). Even when Copy 4's row/column are weighted by a scale $w_4$ alongside $M_{44}$, we predict a rank-1 seesaw shift $-M_{31} M_{44}^{-1} M_{13}$ can create **at most one** large hierarchy gap (either lifting one zero mode or pushing one eigenvalue heavy if $w_4^2/\Lambda_4 \gg 1$), NOT two independent exponential jumps $m_1 \ll m_2 \ll m_3$ from an unhierarchical $M_{3\times 3}$.

- **P2.4 (Lepton vs down splitting and CKM):**
  - On `base` with identical $M_{44}$ for `e` and `d`, `lepton = down` holds identically (`sv(e) == sv(d)`).
  - On `E12` diagonal with `K8inv` or mirror-tower weights (`E18, E25, E38`), `lepton` and `down` split (`sv(e) != sv(d)`), and `u` vs `d` produce non-trivial $V_{\text{CKM}} \neq I_3$. We do NOT know whether $|V_{\text{CKM}}|$ will be near-diagonal or strongly mixed ($O(1)$).
