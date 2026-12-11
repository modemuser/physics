# Run 225 — (F) is exact: the merge factorization under type-blind motion

(F): E[n·P] = E[n]·E[P] in each cell. Here n = node count (one axis) at merge time, P = C(walkers, 2), H = C(heat, 2).

## Why product-Poisson alone does not settle it
At equal times the walkers are product-Poisson across cells (textbook, Doob: independent walkers fed by a Poisson reservoir).
Run 225 measures this: factorial moments 1 ± 10⁻³, tick·heat factorizes, neighbour covariance 0 ± 10⁻³.

But (F) is not an equal-time statement. n_t is built from the pair counts *before* t, and pair counts in one cell are correlated in time, because walkers return.
- For lag j, the pair counts form a bivariate Poisson pair with a common part c = σ·p_j, where p_j is the return probability of the 6-neighbour walk (p₂ = 1/6, p₄ = 5/72).
- This gives Cov(P_s, P_{s+j}) = σ²c + c²/2.
- Measured: 10.87–10.99 vs 10.89 at j = 2, and 4.39–4.58 vs 4.48 at j = 4.

So n and P *are* correlated through time. Something has to make the correlation cancel exactly.

## The argument (new to us; ingredients textbook)
Let 𝒲 be everything about the walkers: trajectories, types, conversion coins. Walkers never feel nodes, and the split and merge coins are independent of 𝒲.

1. **Conditional recursion (exact, given (B)).** Per axis, E[splits | n, 𝒲] = H/3 and E[merges | n, 𝒲] = β·n·P, with β = q/(3n₀). So e_t := E[n_t | 𝒲] obeys

   e_{t+1} = (1 − βP_t)·e_t + H_t/3.

2. **Deviation from n*.** Put n* = θ²/(3β), where θ = η/σ is the cell's heat fraction, and Z_t = (H_t − θ²P_t)/3. Then d_t = e_t − n* obeys d_{t+1} = (1 − βP_t)d_t + Z_t, so

   d_t = W(0,t)·d_0 + Σ_{s<t} W(s+1,t)·Z_s,  with W(a,b) = Π_{a≤i<b}(1 − βP_i).

   A pure fluctuation in the total pair rate does not move n*, because n* does not depend on P.
3. **Type blindness.** Let 𝒢_s be the σ-algebra of all walker positions at times ≥ s. Assume:
   - (W) walkers are independent;
   - (E) their motion ignores their type;
   - (S) the walker system is stationary.

   By the Markov property, the types at time s are independent of the future positions given the positions at s.
   By independence and Poisson marking, the walkers in the cell at s are heat independently, each with probability θ.
   Hence E[C(h_s,2) | 𝒢_s] = θ²·C(a_s,2), i.e. **E[Z_s | 𝒢_s] = 0**.
4. **Every memory term vanishes.** Each W(s+1,t)·P_t and each W(s+1,t) is 𝒢_s-measurable. By the tower property:
   - E[n_t·P_t] = n*·E[P_t] + E[P_t·W(0,t)·d_0];
   - E[n_t] = n* + E[W(0,t)·d_0].
5. **Transient.** In run 205, n_0 = n₀ (start value 20 everywhere), so d_0 = n₀ − n*. The factor W(0,t) decays like (1 − βP̄)^t = (29/30)^t, which is e⁻¹⁰⁰ by step 3,000.
   For a stationary start (d_0 = 0 a.s.) the result is exact for every t.

So **E[n] = n* = n₀θ²/q = n₀·(2θ)² = n₀·H(U)² and f = 1 exactly**, with no mean-field step. The ruler is H(U)² exactly.

## Where it breaks, and the leading correction
| what breaks | size of the effect | leading correction |
|---|---|---|
| Type-dependent motion (heat speed s ≠ 1) | A slow heat walker is more likely to stay, so types at s inform the future positions and E[Z_s \| 𝒢_s] ≠ 0. Measured at s = ½: Cov(Z_s, P_{s+2}) = +2.1 ± 0.04 (≈ 25% of θ²·Cov(P,P)); f = 0.9824 ± 0.00005 globally, f − 1 = −0.0191 at r = 10, −0.0099 at r = 2 (U = 1.1); run 205: 0.98. | in (1 − s); present at U = 0, and \|f − 1\| shrinks as U grows |
| Node floor n ≥ 1 and merge cap (B) | Break the linear recursion in step 1. Floor hits: 37–205 per 1.4·10⁹ cell-axis updates (≈ 10⁻⁷). The cap Σ_a q·n_a/(3n₀) ≤ 1 would need Σn > 240 and was never reached. | O(P(n ≤ 1)), exponentially small in n* = 20; no U dependence |
| Merges themselves | Do **not** break it: they depend on n, but nothing about the walkers depends on n. | none |

**There is no correction in U.** The probe checked up to U = 1.22 (k = 1): f = 1.000003 ± 0.000035 globally.

## Measured (Step 1, 25³, 30,000 steps each, 8.0–8.6 ms/step, about 4.3 min each, 4 in parallel)
| run | U at r = 2 | global f | pull | max \|shell pull\| (r = 2–10) |
|---|---|---|---|---|
| k = 0 | 0 | 0.999988 ± 0.000028 | −0.4σ | 2.0 |
| k = 0.3 | 0.92 | 0.999970 ± 0.000041 | −0.7σ | 1.8 |
| k = 1 | 1.22 | 1.000003 ± 0.000035 | +0.1σ | 2.3 |
| k = 0.3, heat ½ speed | 1.12 | 0.982395 ± 0.000047 | −374σ | — |

At equal speeds, Cov(Z_s, P_{s+j}) is consistent with 0 at the 1% level of θ²Cov(P_s, P_{s+j}). One shell (k = 0.3, r = 4, j = 2) sits at −0.025 ± 0.006, against a pair covariance of 10.9. That is within the look-elsewhere spread of 36 tests, given that jackknife errors from 10 blocks are themselves uncertain.

## Status of the seven assumptions after run 225
| assumption | status |
|---|---|
| (W) independent walkers, which never feel the nodes | exact by construction |
| (E) equal hop rule for ticks and heat | exact in the main run |
| (R) equal reservoir densities | exact by construction |
| (C) every cell drains to the reservoir | exact |
| (S) steady state | reached by settling |
| (F) merge factorization | **now a theorem**, given (W), (E), (S), (B) |
| (B) floor and cap never bind | rule boundaries, effect ≈ 10⁻⁷ |

No approximation remains in the chain from pair events to Schwarzschild. What is left are rule boundaries (B) and stationarity.
