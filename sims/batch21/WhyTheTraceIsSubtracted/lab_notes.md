# X2 `WhyTheTraceIsSubtracted`: Lab Notes

**New relative to:** `X1 ThePairOfChiInLean`, `CRY-1334` (`sims/batch20/TheMissingPower/chi_pair_test.py`), `ChiAsATable.lean`.
**Spine section:** `Gravity waves from a pair of chi / the trace constraint`.

## Hypothesis Under Test (Owner, `QUEUE.md` X2)
Our foundation: one $\chi$ has trace $1$ ($\alpha + \omega = 1$: the One).
Hypothesis: the trace of a pair is fixed by that constraint and does not propagate, and removing that non-propagating trace from the quadratic form yields $2\operatorname{Tr}(\eta\,d\Psi\,\eta\,d\Psi) - 1\,(\operatorname{Tr}(\eta\,d\Psi))^2$ (coefficient $-1$).

## Predictions (Written Before Running SymPy)
1. **What the $\alpha + \omega = 1$ constraint actually fixes:**
   - If each $\chi$ is a trace-1 $2\times 2$ table $\rho_1, \rho_2$ ($\operatorname{Tr}\rho_a = 1$), the symmetric tensor product $\rho_{\text{sym}} = \frac{1}{2}(\rho_1\otimes\rho_2 + \rho_2\otimes\rho_1)$ has trace $\operatorname{Tr}(\rho_1)\operatorname{Tr}(\rho_2) = 1$, which fixes the **Euclidean `(0,0)` entry $\Psi_{00} = 1$** (`dPsi_{00} = 0`, leaving `9` of `10` symmetric entries free) — **NOT** the Lorentz trace $\operatorname{Tr}(\eta\,\Psi) = \Psi_{00} - \sum_i \Psi_{ii}$!
   - Alternatively, if each $\chi$ is a lightlike/null vector $v_j$ (`v_j^T eta v_j = 0`) and $\Psi = v_1 \odot v_2$, then $\operatorname{Tr}(\eta\,\Psi) = v_1^T \eta v_2$ is NOT zero unless $v_1 \propto v_2$, nor fixed by $\alpha+\omega=1$.
2. **What removing a non-propagating trace gives vs `-1 (Tr)^2`:**
   - **Removing the 4D Lorentz trace** ($\widehat{d\Psi} = d\Psi - \frac{1}{4}\eta \operatorname{Tr}(\eta\,d\Psi)$, leaving 9 traceless components) inside $2\operatorname{Tr}(\eta\,\widehat{d\Psi}\,\eta\,\widehat{d\Psi})$ gives coefficient **`-1/2`**, NOT **`-1`**, yielding `(13/60)(A:A) - (1/60)T^2`, NOT GR's `(1/5)(A:A - T^2/3)`.
   - **Removing Euclidean `dPsi_{00} = 0`** (`9` components free): kills BOTH `d00^2` terms, yielding `(1/2 - 1/3)(A:A) = (1/6)(A:A)` (`0*T^2`), which misses GR even at $T=0$ (`1/6` vs `1/5`, because in GR $2\,d_{00}^2 - d_{00}^2 = +d_{00}^2$ retains `1/30 A:A`, which is `1/6` of `1/5 A:A`!).
   - **What actually gives `-1 (Tr)^2`:** Pairing $d\Psi$ with its **trace-reversed** partner $d\bar\Psi = d\Psi - \frac{1}{2}\eta\,\operatorname{Tr}(\eta\,d\Psi)$ (`2 Tr(η dΨ η dΨ̄) = 2 Tr(η dΨ η dΨ) - 1 (Tr(η dΨ))^2`), which is linearized GR's Fierz–Pauli action.

## Actual Outcomes (Plain SymPy Output)
- **Constraint check:** $\operatorname{Tr}(\rho_1) = 1, \operatorname{Tr}(\rho_2) = 1 \implies \operatorname{Tr}(\rho_{\text{sym}}) = 1 \implies \Psi_{00} = 1$ (Euclidean entry fixed, leaving `9` components free), while Lorentz trace $\operatorname{Tr}(\eta\Psi) = 1 - x_1 x_2 - y_1 y_2 - z_1 z_2$ remains unconstrained and non-zero.
- **Identity checks (exact residual `0`):**
  - 4D traceless projection ($\widehat{M} = M - \frac{1}{4}\eta\operatorname{Tr}(\eta M)$): $2\operatorname{Tr}(\eta\widehat{M}\eta\widehat{M}) = 2\operatorname{Tr}(\eta M\eta M) - \frac{1}{2}(\operatorname{Tr}(\eta M))^2$ (`-1/2`, **not** `-1`).
  - Trace-reversal pairing ($\bar{M} = M - \frac{1}{2}\eta\operatorname{Tr}(\eta M)$): $2\operatorname{Tr}(\eta M\eta\bar{M}) = 2\operatorname{Tr}(\eta M\eta M) - (\operatorname{Tr}(\eta M))^2$ (`-1`).
- **Quadrupole power in $(A:A, T^2)$:**
  - GR / Fierz–Pauli (`c = 1`): `(1/5)(A:A) + (-1/15) T^2`.
  - Raw contraction (`c = 0`, 10 free): `(7/30)(A:A) + (1/30) T^2`.
  - Drop 4D Lorentz trace (`c = 1/2`, 9 free): `(13/60)(A:A) + (-1/60) T^2` (**refutes `-1` trace-removal derivation**).
  - Drop Euclidean $\Psi_{00}$ (`d00 = 0`, 9 free): `(1/6)(A:A) + (0) T^2` (**fails even at $T = 0$**, `1/6 ≠ 1/5`, and gives wrong $T^2$ coefficient).
