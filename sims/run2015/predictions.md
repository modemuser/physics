# Predictions for Run 2015 (closed before writing or running `run.py`)

## Searched first
- `.venv/bin/python scripts/registry.py find CKM Jarlskog Coxeter complex` (25 records, notably `CRY-465`, `CRY-1193`, `CRY-1774`) and `.venv/bin/python scripts/seen.py CKM Jarlskog Coxeter complex`.
- `.venv/bin/python scripts/registry.py find "5 - 2" Yukawa Hermitian mass` (55 records, notably `CRY-1162`, `CRY-1167`, `CRY-1187`, `CRY-1674`) and `.venv/bin/python scripts/seen.py "5 - 2" Yukawa Hermitian mass`.
- Inspected `SPINE-INDEX.md` (`A mass joins left to right`, `The up type`, `Mixing between generations`), `sims/run2007/run.py` & `lab_notes.md` (`CRY-1771`), `sims/run2008/run.py` & `lab_notes.md` (`CRY-1772`), `sims/run2010/run.py` & `lab_notes.md` (`CRY-1774`), `sims/run1926/pdg/*.json`, `notes/literature/pdg-ckm-2026.md`, and `sims/run1875/run.py` (`MZ_MEM`).

## Pre-committed predictions

1. **P1a — Exact algebraic structure of $J$, $J_{13}$, $E_9$'s $\Phi_3$ phase, and Hermiticity:**
   - The canonical complex structure $J$ on $\mathbb{R}^8$ rotating by $+90^\circ$ on each of the four 2D $c_8$ Coxeter planes $m \in \{1, 7, 11, 13\}$ lives in the exact degree-8 totally real field $\mathbb{Q}(u) = \mathbb{Q}[u]/\langle P_8(u)\rangle$ ($u = 2\cos(\pi/30)$, $u^2 - 2 = t$), and satisfies $J^2 = -I_8$, $c_8 J = J c_8$, $J^T C_8 J = C_8$, and $C_8 J = -(C_8 J)^T$.
   - For $O \in \{I, K_8^{-1}, I-K_8^{-1}, \Pi_A, \Pi_B\}$ (all $C_8$-self-adjoint and commuting with $c_8$), $h_O(a, b) = \langle a, O b\rangle + i \langle a, O J b\rangle$ is strictly Hermitian ($h_O(b, a) = \overline{h_O(a, b)}$). For $O \in \{O_{13}, O_{18}, O_{25}\}$ ($O_N = C_8^{-1} Q_N$), $O_N$ does not commute with $c_8$, so $C_8 O_N J$ will not be purely skew-symmetric (we test both raw $Q_N J$ and its skew-symmetrized part). Meanwhile $E_{13}$'s quarter turn $J_{13} = c_{13}^2$ on $\Phi_8$ satisfies $J_{13}^2 = -I$ on $\Phi_8$, giving an exact $\mathbb{Q}[i]$ Hermitian pairing $h_{13, J_{13}}(a, b)$.

2. **P1b — $g_8$-conjugated vs fixed labels (`standard` vs `bipartite`):**
   - Conjugating `(TL, OL)` by the unique $g_8 \in W(E_8)$ ($\det g_8 = -1$) sending $(c_{8,\text{std}}, W_{\text{std}}, b_{\text{std}}) \mapsto (c_{8,\text{bip}}, W_{\text{bip}}, +b_{\text{bip}})$ with transported Chevalley signs will render **all** $E_8$-level spectra and CKM invariants ($O \in \{I, K_8^{-1}, I-K_8^{-1}, \Pi_A, \Pi_B\}$) **identically invariant** between `standard` and `bipartite`.
   - Fixed labels (`TL`, `OL` unchanged) will **not** be order-invariant, and $N > 8$ operators ($Q_{13}, Q_{18}, Q_{25}, J_{13}$, and multi-storey $\lambda_N$ root weights) will **not** be strictly invariant even under $g_8$-conjugation because $g_8$ does not lift to conjugate $c_{N,\text{std}}$ to $c_{N,\text{bip}}$ for $N \ge 13$.

3. **P2a — Up-type rank-3 lifting:**
   - Even for $O = I$ (where $\operatorname{Re} h_I(a, b) = -1$ is constant on all triangles $a+b+h=0$), the complex area $+i\langle a, J b\rangle$ breaks the real antisymmetry of plain `5 - 2` up ($Q_i \neq u^c_i$). I predict $h_I$ lifts single-colour plain `5 - 2` up to **rank 3** on at least $6/10$ pairs $P$ in both orders, and similarly $h_O$ ($O \in \{K_8^{-1}, I-K_8^{-1}, Q_{13}, Q_{18}, Q_{25}\}$ and $h_{13, J_{13}}$) lifts single-colour plain `5 - 2` up and older `3x3` copy subtables to rank 3 on a majority of pairs/subtables.

4. **P2b — Lepton-vs-down splitting:**
   - I predict $h_O$ splits `lepton = down` and `lepton = c * down` on most ($\ge 7/10$) plain `5 - 2` pairs and older `3x3`/`4x4` tables for $O \in \{I, K_8^{-1}, I-K_8^{-1}, Q_{13}, Q_{18}, Q_{25}\}$ and $h_{13, J_{13}}$, while `Pi_A`/`Pi_B` may preserve equality on a small subset (as in `run2008`). I do **not** know whether $h_I$ breaks `lepton = down` on all $10/10$ pairs or leaves a small subset equal.

5. **P3a — Jarlskog CP-violation invariant $J_{\text{CKM}} \neq 0$ and full $3\times 3$ CKM:**
   - Because $h_O(a, b)$ introduces non-factorizable complex phases via $\langle a, O J b\rangle$ (and $J_{13}$, and $E_9$'s colour cube-root phase $e^{2\pi i/3}$ in coherent colour sums), I predict **full $3\times 3$ CKM mixing (no forced zeros) and $J_{\text{CKM}} \neq 0$** turns on for $h_O$ across plain `5 - 2` (using $E_W$-aligned weak doublets $Q_d = E_W Q_u$) and older `3x3` (using $-\alpha_2$-aligned $Q_d = E_{-\alpha_2} Q_u$).

6. **P3b — Mass ratios and CKM magnitudes against PDG and $M_Z$ (honest unknowns):**
   - Without multi-storey growth weights $\lambda_N$, I expect mass hierarchies in plain `5 - 2` to stay mostly modest ($O(1)\text{--}O(10^2)$, aside from accidental cancellations), yielding **0** simultaneous 9-fermion (`up, down, lepton`) mass passes within `run1987` tolerances ($\le 2.0\times$ abs, $\le 1.3\times$ within-kind), and I expect $|V_{us}|, |V_{cb}|, |V_{ub}|$ to be mostly $O(0.1)\text{--}O(0.7)$ rather than sharply hierarchical.
   - **Do not know:** I do not know whether adding multi-storey growth weights $\lambda_N$ (which span $1$ to $1324.5$) or $E_9$'s $e^{2\pi i/3}$ phase produces simultaneous quark+lepton mass-ratio hits or brings $(|V_{us}|, |V_{cb}|, |V_{ub}|, J_{\text{CKM}})$ close to PDG (`0.225, 0.0419, 0.00376, 3.16e-5`).
   - Pre-committed tolerances (from `run1987`, `run2008`, `run2010`, used ONLY as a guide after computation): mass ratios within-kind $\le 1.3\times$; full mass spectra $\le 2.0\times$ abs and $\le 1.3\times$ within-kind; CKM benchmark against `notes/literature/pdg-ckm-2026.md` (`|V_us|=0.22517, |V_cb|=0.04189, |V_ub|=0.003763, J_CKM=3.16e-5`), flagging any candidate with $|V_{ub}| < |V_{cb}| < |V_{us}|$ and $|J_{\text{CKM}}| \in [10^{-6}, 10^{-3}]$.
