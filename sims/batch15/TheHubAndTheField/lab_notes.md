# Lab notes — B7 `TheHubAndTheField`

**Date:** 2026-12-04  
**Question:** Interpreting the tick-walk's hop multiplier `exp(i g θ_j)` (`CRY-1139`, `CRY-1141`): (a) `θ_j` as a spatially varying link potential vs `spine/charged-body.md`'s construction (minimal coupling, plaquette field strength, Landau levels, continuum Dirac limit); (b) `θ_j` as momentum (drift per day, and exact observable distinguishing potential vs momentum); (c) colour-blindness from cycling the three colour-Weyl images of the closing root (`-Q` net bit across the 240 roots and effect on walk dispersion).

**Reads & searches run first:**
1. Read `spine/charged-body.md` in full (`CRY-859`, `CRY-865`, `CRY-872`, `CRY-895`, `CRY-915`): link phase `e^{i q a}` with `q = ⟨α, w_Q⟩`, lattice balance, Landau levels `~ √(2 n β)`, lowest-level order split.
2. `scripts/registry.py find link potential Dirac gauge charged body` -> `CRY-582`, `STA-015`, `EIN-020`, `QUA-005`.
3. `scripts/seen.py minimal coupling plaquette theta_j` -> `sims/run1645/lab_notes.md` (`A` on edges, `div a = 0`).

**Pre-registered predictions (before running):**
1. **(a) Link potential:** Replacing uniform `θ_j` by a spatially varying link phase `a_j(x)` in the lagged walk `Wlag` gives exact lattice gauge covariance under `ψ(x) → e^{i g χ(x)} ψ(x)`, `a_j(x) → a_j(x) + χ(x+j) - χ(x)`, gauge-invariant plaquette phases `Φ_{jk} = Δ_j a_k - Δ_k a_j`, Landau levels in uniform flux `β` scaling as `√(2 n |g| β)`, and continuum Dirac limit `i ∂_t ψ = [c α · (-i ∇ - g A) + m β] ψ` (with `g = ⟨α, α_4⟩`, NOT `q`, unless coupled only via colour-singlet bit).
2. **(b) Momentum vs potential:** Under `θ_j` as uniform momentum (`k_j = g θ_j`), a rest wavepacket experiences a nonzero group velocity drift `v ∝ g θ / m_eff`, whereas under `(a)` a spatially uniform `a_j = const` has zero field strength `Φ = 0` and can be gauged away locally (producing zero force / zero Landau curvature and only an Aharonov–Bohm holonomy around a closed loop, whereas `∇ × a ≠ 0` curves trajectories without changing `k`).
3. **(c) Colour-blindness:** Summing the three colour Weyl images of `α_4` (Reading B) gives net bit `(1/3)(g_0 + g_1 + g_2) = -Q(r)` on all `240` roots. Over a 3-subtick (or 3-axis) step `v = (g_0, g_1, g_2)` inside `W_lag`, at linear order the effective charge/flux is `-Q`, **but at quadratic order `O(|q|^2)`**, quarks (`Q`) carry `g_0^2 + g_1^2 + g_2^2 ≠ 3 Q^2` unless all 3 hops sit on a single axis (`∑ g_a` linear, NOT `∑ g_a^2`!), giving different speeds/gaps for `(g_0, g_1, g_2)` triplets (`Q_red` vs singlet). Let's test both 3-consecutive-ticks along one axis and 3-axis `F_a(g_a q_a)`.
