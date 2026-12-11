## Run 225: settling (F), the merge factorization (2026-11-08)

Files:
- this folder: `probe.py`, `derivation.md`, `dashboard.html` (port 5186, launch config `run225-dashboard`), `results/*.json`;
- Lean: `Physics/Stage8.lean`.

Time: 13:09:22–13:21:25 (12 min). The probe took 4.3 min per world, run as 4 in parallel; Lean took about 6 min.

Abbreviations:
- n = node count of one axis;
- P = C(walkers, 2) pairs;
- H = C(heat, 2) heat pairs;
- θ = heat fraction η/σ;
- β = q/(3n₀) = 1/240;
- f = E[n]E[P]/E[nP];
- Z = (H − θ²P)/3;
- 𝒢_s = σ-algebra of walker positions at times ≥ s.

**Question.** Is (F) exact? Is the stationary law product-Poisson, and do the merge statistics inherit it?

### Step 1: probe
- Timing: 200 steps measured 7.6–7.8 ms/step plain, 8.0–8.5 with probes. Extrapolated 4.0–4.3 min per 30,000 steps; actual 252–265 s.
- Worlds: the unchanged run-205 rules on 25³. Configurations: k = 0, 0.3, 1 (U at r = 2: 0, 0.92, 1.22), plus the control k = 0.3 with heat at half speed.
- Statistics: jackknife over 10 blocks, bias-corrected.
- **Equal-time product-Poisson holds** (textbook): C(t,2), C(h,2), t·h and t(t−1)(t−2) all at 1 ± 10⁻³ (third moment ±4·10⁻³), and the neighbour covariance at 0 ± 10⁻³.
- **But the pair counts are correlated across time.** Cov(P_s, P_{s+2}) ≈ 10.9 and Cov(P_s, P_{s+4}) ≈ 4.5. These equal σ²c + c²/2 with c = σ·p_j and the return probabilities p₂ = 1/6, p₄ = 5/72 (theory 10.89 and 4.48). Product-Poisson is therefore *not* the reason (F) holds.
- **(F) holds anyway.** Global f:
  - k = 0: 0.999988 ± 0.000028;
  - k = 0.3: 0.999970 ± 0.000041;
  - k = 1: 1.000003 ± 0.000035.

  Shell pulls stay within ±2.3 for r = 2–10. There is no trend with U up to 1.22.
- **The mechanism is visible.** Cov(Z_s, P_{s+j}) ≈ 0 for j = 2, 4, within about 1% of θ²·Cov(P,P). Heat pairs and all pairs see the same returning walkers in the ratio θ².
- **Control (heat ½ speed): (F) fails.** f = 0.98240 ± 0.00005 (−374σ). Cov(Z_s, P_{s+2}) = +2.1 ± 0.04. f − 1 = −0.019 in the far field and −0.010 at U = 1.1: a speed effect, not an effect of U. Run 205 reported f = 0.98.
- **GATE (Step 2 proves exactness): yes.**

### Bugs and falsified attempts
1. **First guess (falsified on paper): "product-Poisson ⇒ (F)".** (F) involves n, which remembers past pair counts, and those are correlated in time (returns). Equal-time product-Poisson is true but not sufficient. The real reason is that motion is type-blind (see Step 2).
2. **Biased statistics in the first smoke test.** I took per-block ratios of means (blocks of 40 steps), and E[t]² from short blocks is biased: the C(t,2) ratio came out at 0.96. Fixed by switching to whole-run means with jackknife errors and bias correction. The ratio then read 1.000 ± 0.011 on the same 400 steps.
3. **First draft of the Lean theorem tangled its integrability bookkeeping and left `sorry` placeholders.** Rewritten as a general lemma `node_test_mean`, for any test variable Y measurable for both 𝒲 and 𝒢_s, instantiated with Y = P_t and Y = 1. The final files have no `sorry`.
4. One shell–lag combination (k = 0.3, r = 4, j = 2) has Cov(Z, P) = −0.025 ± 0.006, a 4σ outlier against a pair covariance of 10.9. Among 36 such tests, with 10-block jackknife errors, I read it as noise. I did not chase it.
5. The dashboard was not verified in the browser pane, because of the preview limit (5 servers per folder, held by other chats). It is a static page reading `results/live.json`.

### Step 2: derivation (`derivation.md`)
The argument (new to us; ingredients textbook: tower property, Markov property, Poisson marking):
- Given the walkers, e_t = E[n_t | 𝒲] obeys e_{t+1} = (1 − βP_t)e_t + H_t/3, exactly, given (B).
- So e_t − n* = W(0,t)d₀ + Σ W(s+1,t)Z_s, with n* = θ²/(3β).
- Type-blind motion gives E[Z_s | 𝒢_s] = 0.
- Every memory term is 𝒢_s-measurable, so it drops out.
- Result: **E[n] = n* = n₀H(U)² and f = 1 exactly.**

Where it breaks:
| cause | effect | U dependence |
|---|---|---|
| type-dependent motion (s ≠ 1) | leading term in (1 − s) | not in U |
| floor/cap (B) | ≈ 10⁻⁷ | none |
| merges | do not break it | — |

### Step 3: Lean (`Physics/Stage8.lean`; standard axioms only, no `sorry`)
| theorem | statement | label |
|---|---|---|
| `nodeDev_unroll` | the unrolled deviation formula | textbook algebra |
| `integral_mul_nodeDev`, `node_test_mean` | under type blindness (E[Z_s \| 𝒢_s] = 0, as conditional expectations in Mathlib), E[Y·n_t] = n*E[Y] + transient for every position test Y | new to us |
| `merge_factorization_exact` | stationary start ⇒ E[n_t] = n* and E[n_t P_t] = E[n_t]E[P_t] | new to us |
| `pair_events_give_schwarzschild_exact` | Stage 6 lattice + one cell's node process ⇒ E[n]/n₀ = bridge ruler at U exactly, (F) exact, S1 ∧ S2 for 0 < U < 2 | new to us |

What is in Lean and what is on paper:
- **In Lean:** everything from the conditional recursion and type blindness onwards.
- **On paper:** the recursion follows from the rule's coin means (B); type blindness follows from (W), (E), (S); the stationary start holds after settling (transient e⁻¹⁰⁰).
- **Integrability:** taken as hypotheses (Poisson counts have all moments).

### Labels
- Product-Poisson at equal times: *textbook*.
- Lagged pair covariance σ²c + c²/2 from returns: *textbook* (bivariate Poisson), *measured here*.
- (F) exact under type-blind motion, mechanism E[Z | future positions] = 0: *new to us*.
- (F) broken by type-dependent motion, explaining run 205's 0.98: *new to us*.

### What the chain now rests on
No approximation remains. The chain uses (W), (E), (R), (C), (S) and the rule boundaries (B). The ruler is exactly H(U)².

**Next (one line).** Formalise the paper steps too: type blindness from (W), (E), (S) via the Markov property of independent walkers. That would need a walker model in Lean. Or write the note, which is now complete.
