# X3 Lab Notes (`sims/batch28/X3/run.py`)

**Aim:** Test `QUEUE.md` `X3` (`WhatMakesTheProjection`): does anything in the structure (handedness, the tick $W$, its parity $W^{15}$, any of the $512$ lifted ticks, or the hypercharge phase $\exp(i\pi\cdot 6Y)$ of `M5`) pick the kept eigen-sectors $(Q: +i,\; u^c: -i)$ in run 1966 (`CRY-1632`) over $(Q: -i,\; u^c: +i)$?

## Pre-run predictions vs observed outputs (`sims/batch28/X3/out.txt`)

1. **Prediction 1 (why opposite sectors `(+i, -i)` or `(-i, +i)` rather than same sectors):**
   - **Predicted:** Because $n(h) = +h$ on the neutral doublet root $h$ on $\{i, j\}$, equivariance of the bracket forces $\lambda \mu = +1$ for $(Q_\lambda, u^c_\mu)$, allowing ONLY opposite sectors `(+i, -i)` and `(-i, +i)`.
   - **Observed (`out.txt` section 1 & 4):** **CONFIRMED.** For all $10$ pairs $\{i, j\}$ and all $4$ cocycle classes (`std`, `shuf_order`, `even_flips`, `any_flips`), $n(e_{-h}) = +1\, e_{-h}$, $Q$ and $u^c$ split into dimensions `(1: 9, -1: 0, i: 3, -i: 3)`, the $3\times 3$ colour Yukawa matrix has rank `3` for `(+i, -i)` and `(-i, +i)` and rank `0` for `(+i, +i)` and `(-i, -i)`.

2. **Prediction 2 (hypercharge phase $\exp(i\pi\cdot 6Y)$ and the 512 lifted ticks):**
   - **Predicted:** $6Y \equiv 1 \pmod 2$ on doublets (`Q`, `L`) and $6Y \equiv 0 \pmod 2$ on singlets (`u^c`, `d^c`, `e^c`), so $\exp(i\pi\cdot 6Y) = -1$ on $Q, L$ and $+1$ on $u^c, d^c, e^c$. It commutes with $n$ and acts as the same scalar on $+i$ and $-i$ inside $Q$ or $u^c$.
   - **Observed (`out.txt` section 3):** **CONFIRMED.** All $512$ lifted ticks split cleanly into `256` of order `30` (`L^30 = +1` on `Q, u^c, L`) and `256` of order `60` (`L^30 = (-1, +1, -1)` on `(Q, u^c, L)`). The ratio `rep_60 * rep_30^-1` fixes all $240$ roots in place, $\exp(i\pi\cdot 6Y)$ is an exact Lie-algebra automorphism (`is_auto = True`), and it commutes identically with $n_{12}$ and $n_{34}$.

3. **Prediction 3 (tick $W$, $W^{15}$, $n \leftrightarrow n^{-1}$, and complex conjugation symmetry):**
   - **Predicted (with explicit check flagged in `predictions.md`):** Check whether $W$, $W^{15}$, or $1 \to 2$ vs $2 \to 1$ breaks `(+i, -i) <-> (-i, +i)`.
   - **Observed (`out.txt` sections 2, 4, 5 + exact-lift check of `W15`):**
     - **Correction / nuance owned up to:** First, in naive prediction text we had loosely wondered whether `n(-m12)` equalled `n(m12)^-1`; `out.txt` showed `n(m12)^-1 == n(-m12)` is `False`! Why: $\exp(e_{-m})\exp(-f_{-m})\exp(e_{-m})$ exchanges $e_m \leftrightarrow -\sigma f_m$ rather than reversing $(e_m, f_m) \mapsto (-e_m, -f_m)$, whereas $n(m)^{-1} = n(m)^3$ DOES negate the eigenvalue ($+i \leftrightarrow -i$).
     - Second, `LW^15` (the parity element) maps `Q(+2/3) <-> Q(-1/3)` inside `Q` (with signs $\pm 1$) rather than keeping the `QU` charge-$2/3$ sector setwise fixed, while fixing `u^c` places pointwise (`keeps UC: True`) — and as an exact lift `(W15 * n12).img == (n12 * W15).img` is `True`: $W^{15}$ commutes with $n_{12}$ and preserves each $\pm i$ eigenspace inside $Q$ and $u^c$, so it cannot prefer $+i$ over $-i$.
     - Third, `LW^6` moves $\{1, 2\} \to \{2, 3\}$, so it does not keep the $\{1, 2\}$ pair fixed (`LW^{10}` and `LW^{20}` have zero diagonal on `QU` and commute with $n_{12}$!).
     - Fourth, **decisively:** every operator $n_{ij}$ acts with real entries ($\pm 1, 0$) in the Chevalley basis $\{e_r\}$. Complex conjugation of scalars ($i \leftrightarrow -i$) commutes with every real Lie-algebra operator ($n_{ij}, \tilde W, \exp(i\pi\cdot 6Y), W^{15}$) and swaps $(Q_{+i}, u^c_{-i})$ bijectively with $(Q_{-i}, u^c_{+i})$ across all $10$ pairs and all $4$ cocycle classes with identical $3\times 3$ rank and $M M^\dagger$ characteristic polynomials.

**Outcome:** Negative / obstruction confirmed cleanly: the opposite-eigenvalue condition $\lambda_Q \lambda_{u^c} = +1$ comes from the bracket equivariance on $n(h) = +h$, while picking $(Q:+i, u^c:-i)$ over $(Q:-i, u^c:+i)$ is NOT picked by handedness, $W$, $W^{15}$, any of the $512$ lifted ticks, or $\exp(i\pi\cdot 6Y)$; the two choices are exchanged by complex conjugation (or $n \mapsto n^{-1} = n^3$).
