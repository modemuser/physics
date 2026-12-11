# A7 `SamplingAlongTheStack` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "sampling along stack ticks crossing kind"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "every four ticks"` -> 2 lines (`sims/run1222/lab_notes.md`, unrelated wavepacket speed).
- Inspected `Physics/SpaceTime/SeventySubStages.lean` (`Copy`, `InCopy`, `place_in_unique_copy_per_kind`) and `Physics/Gravity/SteadyCountsOnTheNet.lean` (`Tm w = ∑ w_i`).
- `ls sims/batch6/SamplingAlongTheStack notes/batch6/SamplingAlongTheStack.md`: both free.

## Tested, and why
1. **Exact lattice check:** Verify on `Z^8` that a fixed spatial point of our world (`S_A = {0,1,2,3}`, advancing by `w_A = (1,1,1,1,0,0,0,0)` every 4 ticks) enters a strictly new copy of every crossing kind `B` (`k = |S_A ∩ B| ∈ {0,1,2,3}`) every 4 ticks and never revisits any copy twice. Compute the sample count per second if 1 tick is near the Planck time (`from memory`).
2. **Sampling kernel $K(d; t)$:** With $M(t) \propto t$ copies sampled evenly along the stack (step $\ell$ or drift $s$ between copy $m$ and copy $m+1$, total weight $W$ fixed), compute $K(d; t)$ for (a) an independent 3D random walk, (b) a persistent walk (correlation length $L_p$), and (c) straight drift (B2's lattice law); check steadiness in time, which law gives $1/d^2$ over a decade+, and how halo size $R(t)$ evolves.

## Predictions (written BEFORE computing)
1. **Lattice copy traversal:** Along `p(n) = p_0 + n · w_A`, the coordinates in `S_A` increment by `+n` while outside coordinates stay fixed. Every crossing kind `B ≠ S_A` omits at least $4 - k \ge 1$ indices `j ∈ S_A \ B`, and `Copy B` is labelled by transverse coordinates `i ∉ B`. Since `p_j(n) = p_j(0) + n` is strictly injective in `n`, `copyOfPlace B (p_0 + n · w_A)` is **injective on `ℤ`** for every single one of the 69 crossing kinds! At 1 tick $\sim t_P = 5.39\times 10^{-44}\,\mathrm{s}$ (from memory), a new copy is crossed every $4 t_P$, giving $\sim 4.64\times 10^{42}\,\mathrm{s}^{-1}$ ($\sim 10^{43}\,\mathrm{s}^{-1}$).
2. **Random walk (a)(i):** Sampling $M(t)$ steps of a 3D random walk with equal weight $W/M(t)$ gives
   $$K_{\rm RW}(d; t) = \frac{3 W}{2\pi \ell^2 M(t)\,d}\,\operatorname{erfc}\!\left(\sqrt{\frac{3}{2}}\,\frac{d}{\ell\sqrt{M(t)}}\right).$$
   Inside $d \ll \ell\sqrt{M(t)}$, **$K_{\rm RW} \propto 1/d$** (NOT $1/d^2$!), and its amplitude dilutes as $1/t$ while $R_{\rm RW}(t) \propto \sqrt{t}$ grows without bound (not steady).
3. **Persistent walk (a)(ii):** Ballistic for $d \ll L_p$ (if isotropized across directions, $K \propto 1/d^2$ inside $d \lesssim L_p$), diffusive $1/d$ for $L_p \ll d \ll \sqrt{L_p M \ell}$: gives $1/d^2$ over a decade+ only if $L_p \ge 10\,d_{\min}$ AND the total travel stays inside $L_p$ (or weight cuts off at $L_p$).
4. **Straight drift (a)(iii) & (b):** A single fixed vector drift $\vec{d}_m = m\,\vec{s}$ (B2 1D ray) produces a **1D line** ($\vec{d} \parallel \vec{s}$), NOT an isotropic halo; if isotropized over 3D directions, $d_m = m s$ with equal weights gives **$K(d; t) = \frac{W}{4\pi R(t) d^2}\Theta(R(t) - d)$** (exact $1/d^2$ over arbitrarily many decades!) with outer cutoff **$R(t) = M(t) s \propto t$**.
5. **Time evolution (c):** Whenever $M(t) \propto t$ keeps increasing with constant total weight $W$:
   - Under ballistic straight drift, $R(t) \propto t$, so $V_{\rm flat}^2(t) = \frac{W G M_b}{R(t)} \propto t^{-1}$ (halos expand and weaken with cosmic time, opposite to A8's static-$R$ or early-compact picture at late times if $R$ overshoots!).
   - Under random walk, $R(t) \propto t^{1/2}$, and $K \propto 1/(t\,d)$ gives $M_{\rm dark}(<r) \propto r^2 / t$, so $V_{\rm dark}^2(r) \propto r/t$ (rising rotation curve, not flat).
   - Stationary halos in A2/A6 require the stack sum to have a finite range $n_{\max}$ (so $R$ freezes rather than growing with $t$ forever!).

## Results, slips, and limits
- Exact lattice check (`run.py`): `all_69_crossing_kinds_non_revisiting = True` (for every $B \neq S_A$, $S_A \setminus B$ has $4 - k \ge 1$ coordinates incrementing by $+1$ per 4 ticks, so `copyOfPlace` is strictly injective on $\mathbb{Z}$). At $t_P = 5.391\times 10^{-44}\,\mathrm{s}$ (from memory), traversal rate is $4.637\times 10^{42}\,\mathrm{s}^{-1}$.
- Monte Carlo vs analytic checks ($W=5.4$):
  - Independent 3D random walk ($M=200, \ell=1$): inner log-slope `-1.185` (near $-1$, matching exact $\frac{3 W}{2\pi \ell^2 M d}\operatorname{erfc}(\sqrt{3/2}d/(\ell\sqrt{M}))$ to max rel error `0.140` in $[0.5, 5.0]$); spreads as $R \propto \sqrt{t}$ and dilutes as $1/t$.
  - Persistent walk ($L_p = 20.0$, $s=0.2, \alpha=0.99$): inner slope `-1.804` ($d \in [0.5, 6]$), approaching $-2$ (`-1.985` across $[8, 25]$ before diffusive crossover).
  - Isotropized straight drift: $K = \frac{W}{4\pi R(t) d^2}\Theta(R(t) - d)$ with $R(t) = M(t) s \propto t$.
- Slip: none in exact lattice check; in the persistent walk MC, the radial window $[8, 25]$ with $L_p = 20$ still sat in the $1/d^2$ ballistic transition (`-1.985`) rather than deep in the $d \gg L_p$ diffusive $1/d$ tail.
- Limits: Planck time scale from memory; continuum Gaussian walk approximation at large $M$.
