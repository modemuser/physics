# Lab Notes: A5 `CrossingWalkers`

**Status:** Exploration (leads, not results).

## Searched first
- `.venv/bin/python scripts/registry.py find "crossing walker octonion four-link"` -> 0 hits; `"run 1684 contact mass coupling"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "eight-link walker"` -> 4 lines (`notes/seven-plus-one-sketch.md`); `"run 1684"` -> 23 lines (`MAP.md`, `CRY-666`, `sims/run1684/lab_notes.md`, `sims/run1789/lab_notes.md`).
- Inspected `CRY-644`, `CRY-647` in `registry/results/crystal.jsonl`, `sims/run1684/lab_notes.md`, `t4b.py`, `t4c.py`, `t5.py`, `Physics/SpaceTime/CombinedTick.lean`, and `sims/batch4/WalkersByStorey/{part3_d7_octonions.py,part3b_d7_deep.py}`.
- `ls -la sims/batch5/CrossingWalkers notes/batch5/CrossingWalkers.md` -> both free.

## Predictions (initial pre-run, preserved before running scripts)
1. **(a) Four-link walker $V_3^*$ at a shared place:**
   - $V_3^*(k) = \mathrm{Rev}_8\,\mathrm{diag}(A_3, B_3)\,S_8$ is supported strictly on our 8 wires ($\pm n_1..\pm n_4$). Embedded in $\mathbb{R}^{16}$, its amplitude onto outside wires ($\pm n_5..\pm n_8$) is **identically zero** (`0`).
   - Initially expected no subspace on $k=2$ or $k=3$ shared links to stay invariant under $V_3^*$, with energy $\omega(k)$ and momentum $(k_1,k_2,k_3)$ conserved inside $S_0$.
2. **(b) Eight-link octonion walker $V_7^*(k_1..k_7)$ restricted to our 4 links:**
   - $M_{\text{ours}}(k) = P_{\text{ours}} V_7^*(k) P_{\text{ours}}^{\mathsf T}$ is **nothing unitary**:
     - At $k_{\text{out}} = 0$, $M_{\text{ours}} = \mathrm{Rev}_8\,\mathrm{diag}(A_3, B_3)\,(\frac{1}{8}J_8 - I_8)$ annihilates $u_8$, rank 7, singular values $\{1^{(7)}, 0^{(1)}\}$.
     - At generic $k_{\text{out}} \neq 0$, singular values drop below $1$.
   - At $k=0$ Fourier mode, $1/8$ of a single outside wire's weight transfers into $S_0$ on one step via $S_{16}$; at $k_{1..3}=0, k_4 = 2m$, the gap seen inside is $m = k_4/2$.
3. **(c) Conversion under recorded meeting rules (`CRY-644`, `CRY-647`, `run 1684` contact):**
   - **None** converts $8 \leftrightarrow 4$ links; conversion would require a **new put-in**.

## Results (computed via `analyze.py`, saved in `results.json`)
- **(a) Four-link walker $V_3^*$ at a shared place:**
  - SymPy exact: $P_{\text{out}} V_{3,\text{emb}}^* P_{\text{ours}}^{\mathsf T} = 0_{8\times 8}$ identically. Energy and momentum in $S_0$ are conserved.
  - Shared-link subspace invariance: coordinate wire subsets (all $k$) and general subspaces at generic $k$ (`k_generic`) have invariant subspace dimension **0**. Zero-sum linear combinations satisfy $S_8 v = -v$ and yield invariant subspaces at `k_zero` (`[1, 3, 5]` for $r=1,2,3$), single axis `k_axis1` (`[2, 0, 0, 0, 0, 2]` for $r=2$, `[2,2,2,2]` for $r=3$), `k_pi_pi_0` (`[0,0,2,2,0,0]` for $r=2$, `[2,2,2,2]` for $r=3$), and `k_pi_pi_pi` (`[2]*6` for $r=2$, `[4]*4` for $r=3$). At `k_pi_0_0 = (pi, 0, 0)`, $r=2$ dimensions are `[2, 1, 0, 0, 1, 2]` (`r=3`: `[3]*4`): the 1D subspaces on `(0,2)` and `(1,3)` are **non-zero-sum** (unit-norm $\pm \frac{1}{2}(1,0,1,0,1,0,1,0)^{\mathsf T}$ and $\pm \frac{1}{2}(0,1,0,1,0,1,0,1)^{\mathsf T}$ of wire sum $\pm 2$, satisfying $S_8 v = \pm \frac{1}{2}\mathbf{1}_8 - v \neq -v$; or unnormalized sum-$4$ vector satisfying $S_8 w = \mathbf{1}_8 - w$), while each 3D `r=3` subspace splits into a 2D zero-sum space plus one such 1D non-zero-sum invariant vector.
- **(b) Eight-link octonion walker $V_7^*$ restricted to our 4 links:**
  - **Never unitary on $\mathbb{R}^8$ (unconditional):** Defining $S_0^{(0)}$ as the 8-wire coordinate subspace supported on $\{+e_0..+e_3, -e_0..-e_3\}$ ($a_5..a_8 = 0$), unitarity of $M_{\text{ours}}$ would require $\|M_{\text{ours}}\|_F^2 = 8$. However $G_+ = S_{16}[:8, :] P_{\text{ours}}^{\mathsf T}$ has exact SymPy Gram matrix $G_+^{\mathsf T} G_+ = \mathrm{diag}(I_4 - \frac{1}{8}J_4, \frac{1}{8}J_4)$ with spectrum $\{1^{(3)}, \frac{1}{2}^{(2)}, 0^{(3)}\}$, so by Ky Fan's inequality $\|M_{\text{ours}}\|_F^2 \le \frac{7}{2} + \frac{7}{2} = 7 < 8$ for **all** $A, B \in O(8)$ (and across all `5040` permutations at `k_generic`, `max_sv_min = 0.05488 < 1`).
  - At exact $k_{\text{out}} = 0$: $M_{\text{ours}} = \mathrm{Rev}_8\,\mathrm{diag}(A_3, B_3)\,(\frac{1}{8}J_8 - I_8)$ identically in SymPy (annihilates $u_8$, rank 7), $M_{\text{cross}} u_{8,\text{out}} = \mathrm{Rev}_8 \mathrm{diag}(A_3, B_3) u_{8,\text{ours}}$, and $V_7^*(k_{\text{in}}, 0)$ preserves the **4D invariant unitary quartet subspace** $K^\perp \subset u_8^\perp \subset S_0^{(0)}$ (the orthogonal complement of the 4D Krylov space $\operatorname{span}\{(V_3^{*\mathsf T})^m u_8 : m = 0,1,2,3\}$ generated under $V_3^{*\mathsf T} = S_8\,\mathrm{diag}(A_3^{\mathsf T}, B_3^{\mathsf T})\,\mathrm{Rev}_8$) matching $V_3^*$'s eigenvalues ($\pm e^{\pm i\theta_2}$), enlarging to **6D** on single-axis `k_in` AND at `k_in in {(pi,0,0), (pi,pi,0), (pi,pi,pi)}`, and **7D** at $k=0$.
  - **At $k_{\text{out}} \neq 0$:** Generically (`k_out_small_m0.3`, `k_generic` across all `5040` $\pi$), all 8 singular values $< 1$ and the $V_7^*$-invariant subspace inside $S_0^{(0)}$ has dimension `0` (across all 5040 $\pi$ and all 8 wires at `k_generic`, single-wire stay prob spans `0.3408` to `0.9318`, and `4464` of `5040` perms split the 6-fold sv degeneracy). However, special $k_{\text{out}} \neq 0$ loci still preserve rank $\le 7$ or unitary subspaces: SymPy exact checks prove `(k1, k2, k3, pi, pi, 0, 0)` gives $M_{\text{ours}}^{\mathsf T} M_{\text{ours}} = I_8 - \frac{1}{8}J_8$ (rank 7, while keeping a **4D unitary invariant subspace** verified at `[0.4, 0.7, -0.3]`); `(k1, k2, k3, pi, 0, 0, 0)` gives $M_{\text{ours}}^{\mathsf T} M_{\text{ours}} = \frac{1}{8}J_8$ (rank 1); and `(0, 0, 0, k4, k4, 0, 0)` gives $\det M_{\text{ours}} = 0$ identically in SymPy (`rank 7` with `sigma_1 = 1, sigma_8 = 0` at `0.5`).
  - At $k_{1..3} = 0, k_4 = 2m = 0.6$, absolute eigenangles are $0^{(1)}, 0.3^{(8)}, (\pi - 0.3)^{(6)}, \pi^{(1)}$ (with $V_7^*$ gapped states hybridized between `ours` and `out`, while $0$ and $\pi$ remain gapless); at Fourier mode $k=0$, $1/8$ of one outside wire's weight enters $S_0$ on one step.
- **(c) Meeting rules on record (`CRY-644`, `CRY-647`, `run 1684` contact):**
  - Inspected in full (`V_L \oplus V_R` on $E_{12}$'s 4 links in `CRY-644`, `CRY-647`, `t4b.py`, `t4c.py`, `t5.py`): none couples $4$-link and $8$-link sectors or touches $n_5..n_8$.

## Slips and limits (recorded after review)
- **Status:** Exploration: leads, not results.
- **Pre-run overstatements corrected:**
  1. Initial predictions claimed unconditionally that no shared-link subspace stays $V_3^*$-invariant and that $k_{\text{out}} \neq 0$ drops all singular values $< 1$ with `dim = 0`: testing uncovered special-$k$ zero-sum subspaces under $V_3^*$ (`k = 0`, axes, $\pi$-loci), the 4D/6D unitary quartet sub-sector under $V_7^*$ at $k_{\text{out}} = 0$, and special $k_{\text{out}} \neq 0$ loci like `(k1,k2,k3,pi,pi,0,0)` (rank 7 + 4D unitary) and `(0,0,0,k4,k4,0,0)` (rank 7).
  2. Fixed an earlier prose error (`two 8-link chiral copies` -> `two 4-link (8-wire) chiral copies`), `M_cross u_{8,out}` formula at $k_{\text{in}} \neq 0$, `V_L \oplus V_R` notation, and `t4b/t4c/t5` citations.
