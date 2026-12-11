# Lab Notes: A6 `OrderOfSevenMoves`

**Status:** Exploration (leads, not results).

## Searched first
- `.venv/bin/python scripts/registry.py find "2520 orders seven moves octonion"` -> 0 hits; `"three identical four-band sets E16"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "2520"` -> 14 lines (`CRY-898`, `notes/seven-plus-one-sketch.md`, `Physics/Stack/Nine.lean`, etc.); `"four-band"` -> 2 lines (`notes/seven-plus-one-sketch.md` lines 82, 108).
- Inspected `sims/batch4/WalkersByStorey/part3b_d7_octonions.py` and `notes/batch4/WalkersByStorey.md` for exact conventions.
- `ls -la sims/batch5/OrderOfSevenMoves notes/batch5/OrderOfSevenMoves.md` -> both free.

## Predictions (initial pre-run, preserved verbatim before running scripts)
1. **(a) Average over all 5040 orders:**
   - Because $L_a L_b = -L_b L_a$ for $a \neq b$, every product of $m \ge 2$ distinct $L$'s cancels identically over $S_7$, leaving $\bar{A}(k) = (\prod c_a) I_8 - \sum_a s_a (\prod_{b\neq a} c_b) L_a$ and $\bar{B}(k) = \bar{A}(k)$.
   - Off the 7 coordinate axes, $r(k) < 1$ so $\bar{V}(k)$ is **not unitary**, with eigenvalues $r(k)\cdot\{+1, -1, (e^{\pm i\tilde{\phi}/2})^4, (-e^{\pm i\tilde{\phi}/2})^3\}$.
   - Initially expected the 5040-average to be equivalent to averaging all 2520 reversal-paired classes (see Slips below: only true for the pair-symmetrized operators $\frac{1}{2}(V_\pi^* + V_{\pi^{\mathrm{rev}}}^*)$, not 2520 single representatives).
2. **(a) Product over a cycle of orders:**
   - Any finite product of orthogonal steps $V_\pi^*(k)$ is **exact unitary (orthogonal)** (`det = (-1)^m`). Tested `P2`, `P_cyc7`, `P_singer7`, `P_2520_lex`, `P_5040_lex`.
3. **(b) Structural selection of an order:**
   - No unique order is singled out by row $E_4..E_{11}$, Fano Singer cycles ($|GL(3,2)| = 168$ has 48 cycles), or reflection orders.
4. **(c) Three identical four-band sets vs $E_8$'s three 16s:**
   - Initially guessed the 3 four-band sets came from 3 transverse planes in $k^\perp \subset \mathbb{R}^7$ and carried single-axis $\mathrm{Stab}_{G_2}(e_1) = SU(3)$ walk symmetry.
   - Predicted **only the count 3 matches $E_8$'s three 16s; no exact map links them**.

## Results (computed via `analyze.py`, saved in `results.json`)
- **Symbolic & exact $S_7$ checks:** `sympy` proves $L_a L_b + L_b L_a = -2\delta_{ab}I_8$ for all $a,b$ and exact $S_3$ 3-move average cancellation; exact integer `int64` checks across all `5040` $S_7$ permutations verify cancellation of all degree $m \in \{2, 3, 4, 5, 6, 7\}$ products.
- **(a.1) 5040-average $\bar{V}_{5040}$ vs 2520-averages (at `k1` and `k2`):**
  - $\bar{V}_{5040}$ (= average of the 2520 pair-symmetrized operators $\frac{1}{2}(V_\pi^* + V_{\pi^{\mathrm{rev}}}^*)$) matches the single-$L$ formula to `1e-14`, gives $\bar{V}^{\mathsf T}\bar{V} = r^2 I_{16}$ with singularity-free $r^2 = \prod c_a^2 + \sum_a s_a^2 \prod_{b\neq a} c_b^2$ ($r(k_1)=0.951679$, $r(k_2)=0.969627$, $r(\pi/2,\dots,\pi/2)=1/4$; and $\bar{V}_{5040} = 0$ whenever $\ge 2$ components have $k_a \equiv \pi \pmod{2\pi}$).
  - Unitary iff at most one $k_a \not\equiv 0 \pmod{2\pi}$. Bands match $r\cdot\{0, \pi, \pm(\tilde{\phi}/2)^{(4)}, \pm(\pi-\tilde{\phi}/2)^{(3)}\}$ to `7.8e-16` at both `k1` and `k2`.
  - Averaging 2520 single representatives breaks $\bar{V}_{5040}$: at `k1`, `V_2520_lex` differs by `6.593e-2` (singular values `[0.954342, 0.955220]`), `V_2520_rand` by `6.081e-3`, and `V_2520_A7` by `6.525e-5` (`0.088388 = 2^{-7/2}` at $k_a = \pi/2$, where $V_{A_7}$ keeps scalar orthogonality `0.26726 = 1/sqrt(14)` vs `0.25`).
- **(a.2) Cycle products across `k1` and `k2`:**
  - All products are exact orthogonal (`O(16)`) and all nontrivial bands move between `k1` and `k2`:
  - `P2` ($V_{\pi_0} V_{\pi_0^{\mathrm{rev}}} = (V_{\pi_0}\mathrm{Rev}_{16})^2$): `{0, 0}` (forced because $P_2$ is the square of a single $\det=-1$ orthogonal matrix $V_{\pi_0}\mathrm{Rev}_{16}$) + 7 pairs; breaks $k_1 \to -k_1$ (`0.06139`).
  - `P_cyc7` and `P_singer7`: `{0, \pi}` (generic determinant parity artifact of multiplying 7 $\det = -1$ orthogonal matrices) + 7 distinct moving pairs.
  - `P_2520_lex` and `P_5040_lex`: 8 distinct $\pm\omega_j$ pairs (no `0` or `\pi`); strongly order-dependent (lex vs rev-lex max diff `0.2977`/`0.3033` for `P_2520`, `0.3553`/`0.4076` for `P_5040`).
- **(b) Structural orders (all 336 Singer cyclic shifts):**
  - `|GL(3,2)| = 168`, `48` Singer 7-cycles, `336` cyclic shifts yielding `168` reversal-distinct `cos(alpha)` values at `k1` (`0.72171` to `0.77245`). Linear: `0.76750`, bipartite: `0.75438`. No order singled out.
- **(c) The three 4-band sets & comparison with $E_8$:**
  - `A0(k1)` has 4 distinct $|\omega|$ pairs (`0.5159, 0.5928, 0.7985, 0.9245`); the 12D subspace carrying $(\pm\theta, \pm(\pi-\theta))^3$ in $V_\pi^*(k)$ is $C_4^\perp = \mathrm{span}(u_{16}, R u_{16}, R^2 u_{16}, R^3 u_{16})^\perp \subset \mathbb{R}^{16}$ (leakage `1.45e-15`, $V_0 + R = 0$ on $C_4^\perp$ to `7.0e-16`), where $R = \mathrm{Rev}_{16}\mathrm{diag}(A_\pi, B_\pi)$.
  - Real commutant dim `40` and orthogonal centralizer Lie algebra dim `19` (`Z2 x Z2 x U(1) x U(3) x U(3)`) are generic for `(1,1,2,6,6)` multiplicities.
  - Along single axis $k_{\mathrm{ax}} = (0.5, 0..0)$, all 8 generators of $\mathfrak{su}(3) = \mathrm{Stab}_{\mathfrak{g}_2}(e_1)$ commute with $A_{\mathrm{ax}}$, **but** $S_{16}$ breaks this down to a **3-dimensional $\mathfrak{su}(2) = \mathrm{Stab}_{\mathfrak{su}(3)}(u_8)$** on the walk $V_{\mathrm{ax}}$.
  - Explicit `C_E16` verification: `C_E16[:8, 9:] == 0`, $\det(C_{E_8}) = 1$, $\det(C_{E_{16}}) = -7$, `n_links @ C_E16[:, :8] == 0`, and `n_links @ C_E16 @ n_links^T == I_8 - J_8`: $W(E_8)$ fixes $M_7$ pointwise and $W(A_7)$ fixes $E_8$ pointwise; **only the count 3 matches; no exact map links them**.

## Slips and limits (explicitly recorded after review)
- **Status:** Exploration: leads, not results.
- **Pre-run / early-analysis slips corrected cleanly:**
  1. Conflated the 5040-average with 2520 single-rep averages (it equals only the average of 2520 pair-symmetrized operators).
  2. Falsely assumed single-axis $SU(3)$ symmetry of $A_{\mathrm{ax}}$ survived on $V_{\mathrm{ax}}$ ($S_{16}$ reduces it to $\mathfrak{su}(2)$, dim 3).
  3. Attributed the 12D 3-fold degeneracy first to $k^\perp \subset \mathbb{R}^7$ and then to $P_2^\perp \oplus P_2^\perp$ (which is invariant only when $A = B$); the actual invariant 12D subspace of generic $V_\pi^*$ is $C_4^\perp = \mathrm{span}(u_{16}, R u_{16}, R^2 u_{16}, R^3 u_{16})^\perp \subset \mathbb{R}^{16}$.
  4. Misattributed `P2`'s `{0, 0}` eigenvalues to `(det=-1)^2` generically rather than $(V_{\pi_0}\mathrm{Rev}_{16})^2$ being a square.
