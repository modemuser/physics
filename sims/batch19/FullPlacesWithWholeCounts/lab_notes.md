# Lab Notes — B1 `FullPlacesWithWholeCounts`

**Goal:** Test our 5 Dec seed ("the tick is binary: at the limit it just stops", whole counts `Q(x) in 0..B` on the 3D BCC lattice) and answer B1's five questions:
1. Set of full places (`Q = B`, `N = 0`): shell or ball, area or volume in `M`?
2. Does a full place accept a hop (`refuse`, `reflect`, `pass_on`) and what happens to `M_far`?
3. Whole-count stochastic fill time for `Q = B - 1 -> B` across `B` against `T2`'s chart `4M ln B`.
4. Whether a full place can ever lose a bit under `N = 0` without un-marking (`T5`'s reverse).

**Predictions (written BEFORE running):**
- **P1 (Shell vs Ball):** With a steady central injection and `pass_on` forwarding excess off full sites, full places form a **solid filled ball** (`volume ~ M^3`, interior count scaling faster than surface area `~ M^2`, e.g., effective exponent `~ 2.4..3.0` in finite box vs `~ 1.8..2.0` for boundary shell) rather than an empty-interior hollow shell. With `refuse` / `reflect` on a full core, a full center blocks further central injection (`M_far` drops/caps once `Q(0) = B`).
- **P2 (Far mass):** Under `pass_on`, total steady flux through concentric outer spheres matches the injection rate so `M_far` scales linearly with injection `S` (no mass lost to the full core). Under `refuse`, once full sites reject hops and central injection stalls, `M_far` decays/saturates below the unobstructed value.
- **P3 (Last-bit time vs T2):** In `[whole counts]`, every `Q_0 -> B` trajectory finishes in finite ticks; the penultimate step `Q = B - 1 -> B` takes `O(B)` geometric ticks while cumulative approach from `Q = B/2` to `B - 1` scales as `~ ln B` (matching T2's `phi = (1/2) ln(B-1)` chart value `4M ln(B-1)` smoothly up to `Q = B - 1`, before stopping in finite steps at `Q = B`).
- **P4 (Bit loss):** A full site has `N = 0`, so outgoing hop probability is strictly zero (`0` bits lost over arbitrary ticks) unless an explicit `-1` unmarking channel is turned on.

**Refinement predictions (controls added after observing clock-slowed `m N(m)` jamming in `L=20`):**
- In `pass_on` with clock-slowing `p_hop = N(x)`, outgoing flux per site `m (m_max-m)/(m_max+m)` peaks at `u = sqrt(2)-1 = 0.414` (`~2.57` bits/tick), causing early jamming (`n_full = 166..1880` across `S=20..220`, invading `r_shell_fit` and lowering finite-box exponent to `M^1.05`).
- **P5 (Unslowed harmonic whole-counts control, `p_hop = 1`, `L = 22`, `r_shell_fit = [6.5, 9.0]`):** Removing the `N(x)` outgoing bottleneck leaves clean harmonic diffusion outside the filled core, yielding `r_full ~ M/2`, volume scaling `n_full ~ M^3` (finite-box ~2.5–3.0), shell scaling `n_shell ~ M^2` (finite-box ~1.7–2.1), and linear `M_far ~ S`.
- **P6 (Spill-around-center `refuse` control vs strict center `refuse`):** When central injection is allowed to spill onto the nearest unsaturated site around the core while full sites strictly refuse incoming hops, a larger jammed core builds up while exterior flux `M_far` remains reduced relative to `pass_on` because outgoing interior bits remain trapped at `N = 0` inside full sites and surface reflections choke diffusion.
