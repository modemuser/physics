# Lab Notes: `E16TwoQuaternions` (Addition to J2(c)/J3)

**Status:** Exploration: leads, not results (`LEAD`).
**Task:** `notes/batch4/QUEUE.md` lines 214–225.

---

## 1. Searched First (before any prediction or code)

1. `.venv/bin/python scripts/registry.py find octonion two quaternions E16` and `.venv/bin/python scripts/seen.py octonion two quaternions E16`:
   - `registry.py find` returned 37 records (top 25 displayed, including `BOT-092`, `BOT-103`, `BOT-339`, `BOT-393`, `BOT-399`, `BOD-044`, `QUA-114`, `CRY-202`, `BOT-102`, `BOT-105`, `BOT-108`, `BOT-112`, `BOT-396`, `BOD-038`, `BOD-040`, `QUA-098`, `MAT-064`, `MAT-067`, `MAT-153`, `MAT-164`).
   - `seen.py` hit 26 lines across `MAP-old.md`, `MAP.md` (`CRY-202`), `TopDown/Dynamics/Body/MassLaw.lean`, `notes/BOXES.md`, `notes/adoptions-audit-2026-11-28.md` (noting `DiracWalk.step` uses $2 \times 2$ quaternion matrices rather than octonion multiplication), `paper/chi.tex`, `registry/results/{bottom,crystal,quantum}.jsonl`, `sims/run1051`, and `sims/run1341`.
2. `.venv/bin/python scripts/registry.py find Dirac left right forward backward links E12` and `.venv/bin/python scripts/seen.py Dirac left right forward backward links E12`:
   - `registry.py find` returned 40 records (top 25 displayed, including `CRY-668`, `CRY-064`, `CRY-611`, `CRY-633`, `CRY-663`, `CRY-673`, `CRY-675`, `CRY-676`, `CRY-832`; `CRY-617` is among hits 26–40).
   - `seen.py` hit 16 lines across `MAP.md` and `registry/results/crystal.jsonl` (`CRY-668`, `CRY-064`, `CRY-611`, `CRY-633`, `CRY-663`, `CRY-673`, `CRY-675`, `CRY-676`, `CRY-832`).
3. Checked `ls -la sims/batch4/ notes/batch4/`: confirmed `sims/batch4/E16TwoQuaternions/` and `notes/batch4/E16TwoQuaternions.md` were both free.
4. Read separately as instructed: `the working rules`, `notes/batch3/the reviewer-PROMPT.md`, `notes/batch4/the reviewer-PROMPT.md`, `notes/batch4/QUEUE.md`, `notes/batch4/WalkersByStorey.md`, `notes/batch4/E16SubStages.md`, `spine/mass-shell.md`, `notes/batch4/CRY846.md`, underlying registry records via `rg` on `registry/results/crystal.jsonl` (`CRY-013`, `CRY-531`, `CRY-532`, `CRY-540`, `CRY-617`, `CRY-619`, `CRY-623`, `CRY-726`, `CRY-734`, `CRY-846`), and Lean files `Physics/SpaceTime/CombinedTick.lean`, `Physics/Matter/RightHandIsBackward.lean`, `Physics/SpaceTime/DiracOnThePair.lean`, `Physics/SpaceTime/NullLinksAllStoreys.lean`, and `Physics/SpaceTime/MirrorLinks.lean`.

---

## 2. Pre-Run Predictions (written BEFORE running any calculation code)

Using the exact Cayley–Dickson convention of `WalkersByStorey` (`part3_d7_octonions.py`) and `E16SubStages` (`sub_stages.py`): basis $\{1, e_1,\dots,e_7\}$ indexed $0..7$, Fano lines $(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)$, even sub-stage $E = \{1, e_1, e_2, e_3\}$ ($0..3$) and odd complement $O_{\mathrm{odd}} = \{e_4, e_5, e_6, e_7\}$ ($4..7$) identified with $\mathbb{H}$ via $e_4 = l, e_5 = e_1 l, e_6 = e_2 l, e_7 = e_3 l$:

1. **Part (i) — Block form of $L_{e_a}$ on $\mathbb{O} = \mathbb{H} \oplus \mathbb{H} l$:**
   - $(a, b)(c, d) = (ac - \bar{d}b,\, da + b\bar{c})$ will reproduce the exact `FANO_LINES` multiplication table of `WalkersByStorey`.
   - For $a \in \{1, 2, 3\}$: $(e_a, 0)(c, d) = (e_a c,\, d e_a)$, so $L_{e_a}$ is strictly $4 \oplus 4$ block-diagonal:
     $$L_{e_a} = \begin{pmatrix} L_a^{\mathbb{H}} & 0 \\ 0 & R_a^{\mathbb{H}} \end{pmatrix},$$
     where $L_a^{\mathbb{H}}$ is left quaternion multiplication (`CombinedTick.Lx/Ly/Lz`, $[L_a, L_b] = +2\varepsilon_{abc} L_c$) and $R_a^{\mathbb{H}}$ is right quaternion multiplication (`RightHandIsBackward.Rx/Ry/Rz`, $[R_a, R_b] = -2\varepsilon_{abc} R_c$). Thus the two halves carry **opposite-chirality** quaternion actions (one left-turning, one right-turning).
   - For $a \in \{4, 5, 6, 7\}$ (writing $e_a = (0, b_a)$ with $b_4=1, b_5=e_1, b_6=e_2, b_7=e_3$): $(0, b_a)(c, d) = (-\bar{d} b_a,\, b_a \bar{c})$, so $L_{e_a}$ is strictly $4 \oplus 4$ block off-diagonal:
     $$L_{e_a} = \begin{pmatrix} 0 & -D_a^{\mathsf T} \\ D_a & 0 \end{pmatrix}, \qquad D_a = L_{b_a}^{\mathbb{H}} C,$$
     where $C = \mathrm{diag}(1, -1, -1, -1)$ is quaternion conjugation and $D_a^{\mathsf T} D_a = I_4$.
   - The Grover coins $S_8 = \frac{1}{4} J_8 - I_8$ and $S_{16} = \frac{1}{8} J_{16} - I_{16}$ do **not** commute with the even projector $P_{\mathrm{even}}$ ($[S_8, P_{\mathrm{even}}] \neq 0$, $[S_{16}, P_{\mathrm{even}}] \neq 0$), because their off-diagonal even–odd blocks are $\frac{1}{4} J_4$ and $\frac{1}{8} J_4$ respectively, coupling all forward (and backward) links uniformly.

2. **Part (ii) — Block form of $F_a(k_a)$ and $V_7^*(k)$:**
   - For $a = 1, 2, 3$: $F_a(k_a) = c_a I_8 - s_a L_{e_a} = F_a^L(k_a) \oplus F_a^R(k_a)$ is strictly $4 \oplus 4$ block-diagonal (with $F_a^L = c_a I_4 - s_a L_a^{\mathbb{H}}$ on even, $F_a^R = c_a I_4 - s_a R_a^{\mathbb{H}}$ on odd).
   - For $a = 4, 5, 6, 7$: $F_a(k_a) = \begin{pmatrix} c_a I_4 & s_a D_a^{\mathsf T} \\ -s_a D_a & c_a I_4 \end{pmatrix}$ exchanges even and odd whenever $k_a \neq 0$.
   - Along the pure directional transport $A_\pi(k) = \prod_{i=7}^1 F_{\pi(i)}(k_{\pi(i)})$ (and $B_\pi(k) = A_\pi(-k)^{\mathsf T}$), the even and odd halves decouple completely into $A_L^{\mathbb{H}} \oplus A_R^{\mathbb{H}}$ (and $B_L^{\mathbb{H}} \oplus B_R^{\mathbb{H}}$) **if and only if** $k_4 = k_5 = k_6 = k_7 = 0$ (motion confined to our 3 axes).
   - Inside the full walk step $V_7^*(k) = \mathrm{Rev}\,\mathrm{diag}(A_\pi(k), B_\pi(k))\,S_{16}$: $\mathrm{Rev}$ preserves `(even, odd)` (swapping $\mathrm{even}_+ \leftrightarrow \mathrm{even}_-$ and $\mathrm{odd}_+ \leftrightarrow \mathrm{odd}_-$), while $S_{16}$ **still mixes even and odd even when $k_4..k_7 = 0$**. Moreover, if one turns on $k_4 = 2m$ (with $k_5=k_6=k_7=0$), $V_7^*$ keeps two exact flat bands $(0, \pi)$ (unlike $E_{12}$'s Dirac mass coupling where the flat pair moves to $\pm m$), and its characteristic polynomial has $\cos 2\theta = \cos(2m)\cos k_1\cos k_2\cos k_3$ and $\cos\alpha = \cos m \cos(k_1/2)\cos(k_2/2)\cos(k_3/2)$.

3. **Part (iii) — $E_{16}$ `(even, odd)` vs $E_{12}$ `(forward, backward)`:**
   - These are **genuinely different pairs**, not related by any linear map of $M_7$ or any element of $W(E_{16})$:
     - $E_{12}$ `(forward, backward)` has ambient lattice rank $4$ ($\mathrm{rank}\{n_0..n_3, -n_0..-n_3\} = 4$), mutual Gram $\langle +n_i, -n_j\rangle = 1 - \delta_{ij}$, and opposite time vectors $w_{\mathrm{fwd}} \cdot w_{\mathrm{bwd}} = +12$ ($w_{\mathrm{fwd}} + w_{\mathrm{bwd}} = 0$).
     - $E_{16}$ `(even, odd)` has ambient lattice rank $8$ ($\mathrm{rank}\{n_0..n_7\} = 8$), mutual Gram $\langle n_i^{\mathrm{even}}, n_j^{\mathrm{odd}}\rangle = -1$ ($-J_{4\times 4}$), and same-sign time vectors $w_{\mathrm{even}} \cdot w_{\mathrm{odd}} = -16$ ($w_{\mathrm{even}} + w_{\mathrm{odd}} = w_7$, $w_7^2 = -56$).
     - Any linear map sending $(n_0..n_3, n_4..n_7) \mapsto (n_0..n_3, -n_0..-n_3)$ has rank $4 < 8$, hence is singular (not invertible, not in $O(M_7)$, not in $W(E_{16})$).
     - The symmetries of $M_7$ in $W(A_7) = \langle s_{10}..s_{16}\rangle \cong S_8$ that exchange $\mathrm{even} \leftrightarrow \mathrm{odd}$ are the $(4!)^2 = 576$ permutations swapping $\{0..3\} \leftrightarrow \{4..7\}$, which leave forward links forward; $\mathrm{Rev}$ ($-I$ on $M_7$) independently swaps forward $\leftrightarrow$ backward.
     - $E_{16}$ actually has **both** splits: forward/backward (unique, $8+8=16$) and `(even, odd)` inside forward links ($4+4=8$, 7 Fano choices per identity link, 240 overall).

4. **Part (iv) — Verdict on the loosened old picture (`the working rules`, "The model", 28 Nov):**
   - `E16` does **not** force or uniquely deliver the octonion product for a pair of $\chi$: there are $480$ valid signed octonion tables per identity link ($3840$ over all 8 links); `even` and `odd` live on 8 linearly independent forward links with $-1$ cross-pairings rather than two $4+4$ copies of $M_3$ or forward/backward links; the coin $S_{16}$ couples all 16 links rather than leaving `(even, odd)` decoupled at $k_4..k_7=0$; and turning on $k_4$ does not reproduce $E_{12}$'s mass shell $\cos\omega = \cos m\cos\phi_j$ across all bands.

---

## 3. Execution Log & Exact Results

### Scripts Run
- `.venv/bin/python sims/batch4/E16TwoQuaternions/part1_blocks_and_walk.py` -> output [part1_results.json](file://<local-path>) (all assertions passed).
- `.venv/bin/python sims/batch4/E16TwoQuaternions/part2_e16_vs_e12_lattice.py` -> output [part2_results.json](file://<local-path>) (all assertions passed).

### Summary of Exact SymPy Results

1. **Part (i) — $4 \oplus 4$ Block Structure of $\mathbb{O} = \mathbb{H} \oplus \mathbb{H}l$:**
   - The Cayley–Dickson product $(a,b)(c,d) = (ac - \bar{d}b,\, da + b\bar{c})$ with $e_0..e_3 = (1,i,j,k)$ and $e_4..e_7 = (l, il, jl, kl)$ matches `WalkersByStorey` / `E16SubStages` `FANO_LINES` identically on all $64$ basis products.
   - For $a \in \{1, 2, 3\}$:
     $$L_{e_a} = \begin{pmatrix} L_a^{\mathbb{H}} & 0 \\ 0 & R_a^{\mathbb{H}} \end{pmatrix}, \qquad [L_a^{\mathbb{H}}, L_b^{\mathbb{H}}] = +2\varepsilon_{abc} L_c^{\mathbb{H}}, \qquad [R_a^{\mathbb{H}}, R_b^{\mathbb{H}}] = -2\varepsilon_{abc} R_c^{\mathbb{H}},$$
     matching `CombinedTick.Lx/Ly/Lz` on the even block and `RightHandIsBackward.Rx/Ry/Rz` on the odd block (opposite handedness). By contrast, right multiplication $R_{e_a}$ satisfies $R_{e_a} = \mathrm{diag}(R_a^{\mathbb{H}}, -R_a^{\mathbb{H}})$.
   - For $a \in \{4, 5, 6, 7\}$ ($b_4 = 1, b_5 = i, b_6 = j, b_7 = k$, $C = \mathrm{diag}(1,-1,-1,-1)$):
     $$L_{e_a} = \begin{pmatrix} 0 & -D_a^{\mathsf T} \\ D_a & 0 \end{pmatrix}, \qquad D_a = L_{b_a}^{\mathbb{H}} C, \qquad D_a^{\mathsf T} D_a = I_4.$$
   - Coins $S_8 = \frac{1}{4}J_8 - I_8$ and $S_{16} = \frac{1}{8}J_{16} - I_{16}$ do **not** preserve the `(even, odd)` splitting: $[S_8, P_{\mathrm{even}}] \neq 0$, $[S_8, L_{e_a}] \neq 0$ (Frobenius norm squared $8$ for every $a = 1..7$), and in `(even_+, even_-, odd_+, odd_-)`, $S_{16} = \begin{pmatrix} J_8/8 - I_8 & J_8/8 \\ J_8/8 & J_8/8 - I_8 \end{pmatrix}$ while $\mathrm{Rev}_{16} = \mathrm{diag}(\mathrm{Rev}_8, \mathrm{Rev}_8)$.

2. **Part (ii) — Block Form of $F_a(k_a)$ and $V_7^*(k)$:**
   - $F_a(k_a) = c_a I_8 - s_a L_{e_a} = F_a^L(k_a) \oplus F_a^R(k_a)$ for $a = 1,2,3$, and $\begin{pmatrix} c_a I_4 & s_a D_a^{\mathsf T} \\ -s_a D_a & c_a I_4 \end{pmatrix}$ for $a = 4..7$.
   - On the directional transport $A_\pi(k)$ and $B_\pi(k) = A_\pi(-k)^{\mathsf T}$, at $k_4 = k_5 = k_6 = k_7 = 0$:
     $$A_\pi = A_L^{\mathbb{H}}(k_1, k_2, k_3) \oplus A_R^{\mathbb{H}}(k_1, k_2, k_3), \qquad B_\pi = B_L^{\mathbb{H}}(k_1, k_2, k_3) \oplus B_R^{\mathbb{H}}(k_1, k_2, k_3).$$
     - **True decoupling characterization (verified by Groebner bases over all $24$ orders of $F_4..F_7$ with $t_a = \tan(k_a/2)$):** When $\{4, 5, 6, 7\}$ are **contiguous** in $\pi$, $A_\pi(k)$ is $4 \oplus 4$ block-diagonal on $|k_4..k_7| < \pi$ **if and only if** $k_4 = k_5 = k_6 = k_7 = 0$ (and globally on $[-\pi, \pi]^4$ iff an even number of $k_4..k_7$ equal $\pm\pi$ and the rest equal $0$, verified across all $16$ boundary sign masks $\times$ $24$ orders). Likewise, for **any** $\pi \in S_7$, $A_\pi(k)$ decouples **identically for all $(k_1, k_2, k_3)$** on $|k_4..k_7| < \pi$ iff $k_4 = k_5 = k_6 = k_7 = 0$ (setting $k_1=k_2=k_3=0$ reduces to the contiguous product).
     - **Interleaved counterexample (caught by independent reviewer, verified in `part1_blocks_and_walk.py`):** For the interleaved order $\pi = (4, 1, 5, 2, 6, 3, 7)$ ($A_\pi = F_7 F_3 F_6 F_2 F_5 F_1 F_4$) at $k = (\frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2}, -\frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2})$, all four $|k_4..k_7| = \frac{\pi}{2} < \pi$ are nonzero yet $A_\pi(k)$ is strictly $4 \oplus 4$ block-diagonal (`A_ce[4:, :4] == 0` and `A_ce[:4, 4:] == 0`), while $B_\pi(k) = A_\pi(-k)^{\mathsf T}$ remains coupled (`B_ce[4:, :4] != 0`).
   - In the full walk $V_7^*(k) = \mathrm{Rev}_{16}\,\mathrm{diag}(A, B)\,S_{16}$: $S_{16}$ mixes even and odd even when $k_4..k_7 = 0$ (replacing $S_{16}$ by $S_8 \oplus S_8$ yields $V_L^{\mathbb{H}} \oplus V_R^{\mathbb{H}}$).
   - Testing rational momenta $(c_1,s_1)=(3/5,4/5)$, $(c_2,s_2)=(5/13,12/13)$, $(c_3,s_3)=(8/17,15/17)$ with $k_4 = 2m$ ($(c_4,s_4)=(7/25,24/25)$) and $k_5=k_6=k_7=0$:
     - $V_7^*$ has exact characteristic polynomial $(\lambda-1)(\lambda+1)(85\lambda^2+48\lambda+85)(2640625\lambda^4-489118\lambda^2+2640625)^3 / 5^{30}$, keeping two flat bands $\pm 1$ and quartic law $\cos 2\theta = \cos(2m)\Pi_3$, with $\cos\alpha = c_1 c_2 c_3 c_4 - \frac{1}{2}s_1 s_2 s_3 s_4 = -24/85 \neq c_1 c_2 c_3 c_4 = 168/5525$ (the $\pm\frac{1}{2}$ sign of the quartic term depends on factor order $\pi$: $-1/2$ for $(4,3,2,1)$, $+1/2$ for $(2,1,3,4)$).
     - $E_{12}$'s massive pair $W_R = (\cos m - \sin m\,K)\mathrm{diag}(V_L, V_R)$ has $(25\lambda^2 - 14\lambda + 25)(25\lambda^2 + 14\lambda + 25)(5525\lambda^2 - 336\lambda + 5525)^2(44890625\lambda^4 + 83515522\lambda^2 + 44890625)^2 / 5^{36}$ (no flat bands; $\cos\omega = \cos m\cos\phi_j$ across all bands $\phi_j$ of $V_L$). Even at rest ($k_1=k_2=k_3=0, k_4=2m$), $V_7^*$ has $(\lambda-1)(\lambda+1)(25\lambda^2-14\lambda+25)^4(25\lambda^2+14\lambda+25)^3 / 25^7$ vs $W_R$'s $(25\lambda^2-14\lambda+25)^5(25\lambda^2+14\lambda+25)^3 / 25^8$.

3. **Part (iii) — $E_{16}$ `(even, odd)` vs $E_{12}$ `(forward, backward)` and `(V_L, V_R)`:**
   - $E_{12}$ `(forward, backward)` ($\{n_0..n_3, -n_0..-n_3\} \subset M_3$): rank $4$, $\det = 0$, spectrum $\{0^{(4)}, 2^{(3)}, -6^{(1)}\}$, cross-Gram $J_4 - I_4$, $w_{\mathrm{fwd}} \cdot w_{\mathrm{bwd}} = +12$, $w_{\mathrm{fwd}} - w_{\mathrm{bwd}} = 2w_3$ timelike (norm $-48$).
   - $E_{16}$ `(even, odd)` ($\{n_0..n_3, n_4..n_7\} \subset M_7$): rank $8$, $\det = -7$, spectrum $\{1^{(7)}, -7^{(1)}\}$, cross-Gram $-J_{4\times 4}$, $w_{\mathrm{even}} \cdot w_{\mathrm{odd}} = -16$, $w_{\mathrm{even}} - w_{\mathrm{odd}} = v_0$ spacelike (norm $+8$).
   - $E_{12}$ `(left hand, right hand)` ($M_3 \oplus M_3$): rank $8$, $\det = +9$, spectrum $\{1^{(6)}, -3^{(2)}\}$, cross-Gram $0$.
   - No linear map of $M_7$ (or $W(E_{16})$ element or isometry) sends $(n_0..n_3, n_4..n_7) \mapsto (n_0..n_3, -n_0..-n_3)$, since the former has rank $8$ and the latter rank $4$ (the unique linear map on $M_7$ doing so has rank $4$ and $\det = 0$).
   - Inside $W(A_7) = \langle s_{10}..s_{16}\rangle \cong S_8 \subset W(E_{16})$, exactly $(4!)^2 = 576$ permutations swap $\{0..3\} \leftrightarrow \{4..7\}$ while preserving forward links (e.g. a length-28 word in $s_{10}..s_{16}$ realizing $(0\,4)(1\,5)(2\,6)(3\,7)$).

---

## 4. Failed Predictions, Slips, and Limits

1. **Failed predictions:**
   - In Section 2 item 2, I predicted that $V_7^*(k_1, k_2, k_3, 2m, 0, 0, 0)$ has $\cos\alpha = c_1 c_2 c_3 c_4$. That failed: $\{1, 2, 3\}$ is a Fano line, so its complement is $\{4, 5, 6, 7\}$, not $\{1, 2, 3, 4\}$. Consequently $u_8^{\mathsf T} L_4 L_3 L_2 L_1 u_8 = -1/2 \neq 0$, adding the quartic term $-\frac{1}{2} s_1 s_2 s_3 s_4$ and changing $\cos\alpha$ from $168/5525$ to $-24/85$.
   - In Section 2 item 2 (and initially in Section 3), I also claimed that for general factor order $\pi$, $A_\pi(k)$ decouples on $|k_4..k_7| < \pi$ iff $k_4 = k_5 = k_6 = k_7 = 0$. The independent reviewer found an explicit interleaved counterexample: $\pi = (4, 1, 5, 2, 6, 3, 7)$ at $k = (\frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2}, -\frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2}, \frac{\pi}{2})$ decouples $A_\pi$ despite nonzero $k_4..k_7$. Repaired above via Groebner bases across all $24$ orders of $F_4..F_7$: the pointwise "iff" on $|k_4..k_7| < \pi$ holds when $\{4, 5, 6, 7\}$ is contiguous in $\pi$ (or for arbitrary $\pi$ if decoupling is required identically for all $(k_1, k_2, k_3)$), and globally on $[-\pi, \pi]^4$ an even nonzero count of $k_a = \pm\pi$ with the rest $0$ also leaves contiguous products block-diagonal.
2. **Slip caught during coding:** In `part1_blocks_and_walk.py`, I initially asserted $R_{e_a}[4:, 4:] = L_a^{\mathbb{H}}$ for $a = 1..3$. In fact $(0, d)(e_a, 0) = (0, d\bar{e}_a) = (0, -d e_a)$, so $R_{e_a} = \mathrm{diag}(R_a^{\mathbb{H}}, -R_a^{\mathbb{H}})$ (corrected and verified; `La` was as predicted).
3. **Limits:** Everything is exact SymPy algebra on the algebraic matrices and lattices (`E12`, `E16`); nothing is in Lean, no dynamical position-space packet simulation was run, and the entire inquiry is **Exploration: leads, not results** (`LEAD`).
