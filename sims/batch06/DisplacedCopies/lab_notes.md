# B2 `DisplacedCopies` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "parallel copies displaced stack"` -> 0 hits.
- `.venv/bin/python scripts/registry.py find "steady counts body-centred cube"` -> 0 hits; `.venv/bin/python scripts/registry.py find "BCC_3 spatial coordinate"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "DisplacedCopies"` -> 1 hit (comment in `StillShadow.lean`).
- `.venv/bin/python scripts/seen.py "m = (k, k, k, k)"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "X(w) = sum w_i s_i"` -> 2 hits (`CRY-829` in `MAP.md` and `registry/results/crystal.jsonl`).
- Inspected `Physics/Gravity/SteadyCountsOnTheNet.lean` (lines 1-90) and `sims/run1795/run.py` (`CRY-919`).
- `ls sims/batch6/DisplacedCopies notes/batch6/DisplacedCopies.md`: both free.

## Tested, and why
For the pairing object $\mathbb{R}\,w_A + V_\sigma$ of run 1795 (`CRY-919`), determine exactly where the clump sits inside copy $m = (a_5, a_6, a_7, a_8) \in \mathbb{Z}^4$ of our own kind ($S_A = \{1,2,3,4\}$):
1. Its position and time shift in copy $m$'s own space and time (`X(a) = (1/2)\sum_{i=1}^4 a_i s_i`, `T(a) = \sum_{i=1}^4 a_i` from `CRY-829` and `CRY-919`'s metric $|x|^2 = \frac{1}{4}(3\sum a_i^2 - 2\sum_{i<j} a_i a_j)$).
2. The set of all spatial displacements $\{\Delta x(m) : m \in \mathbb{Z}^4\}$ and the diagonal fiber $m = (k, k, k, k)$.
3. The displacement norm law $d(m)$ and the radial density of copies $dN/dd$ as the lattice's candidate for A2's $d_n$.

## Predictions (written BEFORE computing)
1. **Cut of the pairing object in copy $m$:** For $\sigma = \mathrm{id}$ ($V_{\mathrm{id}} = \operatorname{span}\{n_i - n_{i+4}\}_{i=1}^4$), setting the outside coordinates $(a_5, a_6, a_7, a_8) = m$ forces $\mu_i = -m_{i+4}$ for $i=1..4$, so the object cuts copy $m$ in the line $a_i(\lambda) = \lambda - m_{i+4}$ ($i=1..4$). For a general pairing $\sigma \in S_4$, $a_{\sigma(i)}(\lambda) = \lambda - m_{i+4}$ (equivalently $a_j(\lambda) = \lambda - m_{\sigma^{-1}(j)+4}$).
2. **Space and time decomposition:** Writing $a(\lambda) = \lambda w_A - m_A$ (where $(m_A)_j = m_{\sigma^{-1}(j)+4}$), copy $m$'s own space coordinate of the clump at $\lambda=0$ is $\Delta x(m) = -\frac{1}{2}\sum_{j=1}^4 (m_A)_j s_j$ (so $\|\Delta x(m)\|^2 = \frac{1}{4}(3\sum m_i^2 - 2\sum_{i<j} m_i m_j)$), and the coordinate-time offset along $w_A$ is $\Delta t(m) = -\sum_{i=1}^4 m_{i+4}$ (proper-time offset $\Delta \tau = \Delta t / 4$ in units of $w_A$). For a strictly time-translation-invariant line $\mathbb{R} w_A$, $\Delta t$ merely shifts the parameter $\lambda$; for an evolving galaxy, copy $m$ is sampled at epoch offset $\Delta t(m)$ as well as spatial offset $\Delta x(m)$.
3. **Lattice of displacements & diagonal:** Because $(s_1, s_2, s_3, s_4) = ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1))$ (up to sign convention, each has parity $(1,1,1)$ mod 2 and $\sum_{j=1}^4 s_j = 0$), the integer span $\{\sum_{j=1}^4 n_j s_j : n \in \mathbb{Z}^4\}$ is the **body-centred cubic (BCC) lattice** of integer triples $(X, Y, Z) \in \mathbb{Z}^3$ with $X \equiv Y \equiv Z \pmod 2$, scaled by $1/2$ in cube-side units (i.e. $A_3^*$, with minimum nonzero distance $\sqrt{3}/2$). The kernel of $m \mapsto \Delta x(m)$ is precisely the diagonal $m = (k, k, k, k)$, which gives **zero spatial displacement** ($\Delta x = 0$) and a pure time shift $\Delta t = -4k$ ($\lambda$-shift by $+k$ ticks/frames along $w_A$).
4. **Displacement law $d(m)$:** $d(m) = \frac{1}{2}\sqrt{3\sum_{i=1}^4 m_i^2 - 2\sum_{i<j} m_i m_j} = \frac{1}{2}\sqrt{\sum_{i=1}^4 (4 m_i - \sum_k m_k)^2 / 4}$... wait: let's check the exact coefficient! $\sum_{i=1}^4 (m_i - \bar{m})^2 = \frac{3}{4}\sum m_i^2 - \frac{1}{2}\sum_{i<j} m_i m_j$, which IS $|\Delta x(m)|^2$! Let's predict $d(m) = \sqrt{\sum_{i=1}^4 (m_i - \bar{m})^2}$ where $\bar{m} = \frac{1}{4}\sum_{i=1}^4 m_i$! (Check in sympy!) And the number of distinct spatial BCC lattice sites inside radius $d$ grows as $N_{\mathrm{spatial}}(<d) \propto d^3$ ($dN_{\mathrm{spatial}}/dd \propto d^2$), while along a 1D straight stack ray $m = k v$ ($v$ not proportional to $(1,1,1,1)$) $d(k) = |k|\,d(v)$ grows linearly in $k$.

## Results, slips, and limits
- Exact SymPy result: $a(\lambda) = \lambda w_A - m_A$, $\Delta x(m) = \frac{1}{2}(X,Y,Z)$ spanning the exact BCC lattice $A_3^*$, kernel $\Delta x = 0$ on $m=(k,k,k,k)$ with $\Delta t = -4k$, norm $d(m) = \sqrt{\sum_{i=5}^8 (m_i - \bar{m})^2}$ invariant across all $24$ pairings.
- Slip: none; `d(m)^2 = sum (m_i - \bar{m})^2` matched prediction.
- Limits: geometric cuts only; no dynamical reading weight.
