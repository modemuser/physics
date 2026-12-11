# Predictions for X2 (The amount along the day vector)

Written BEFORE writing or running `sims/batch30/X2/run.py`.

## Context & exact definitions to test
- Day vector direction `b`: in `src/python/physics/tick.py` / `CountsOfARoot`, `daySum(r) = -inner(r, b)` where `b` is the unique E8 dual vector (`sum_{t=0}^{29} W^t θ`, `bDual = (-2, -3, -2, 6, -1, -1, -1, -1)` in dual coords, i.e., `⟨r, b⟩ = -day_sum(r)` in `physics.tick`).
- Together with the joining root `LB0[('4','X')]` (or `{1, X}` / `4X`) and mover(s) (`(a, b_c, c)` on `{12, 23, 13}` and/or `MOV[('4','X')]`, let's test the `3 × 3` antisymmetric up-type table `M` of `M1` / `M1b` built on `{1,2,3}` with `LB0[(12),(23),(13)] = (a, c, b)`!).
- Switching on an amount `y` along Cartan direction `H_b` (`[H_b, E_α] = ⟨α, b⟩ E_α`, `[H_b, E_{-α}] = -⟨α, b⟩ E_{-α}`):
  We must test BOTH:
  1. **Adjoint conjugation** `Φ(y) = exp(y ad H_b) Φ₀ = ∑ (yⁿ / n!) (ad H_b)ⁿ Φ₀` to `O(y²)` evaluated in `form(QU, UC, Φ(y))` (`M(y) = M₀ + y M₁ + y² M₂`).
  2. **Asymmetric / sector-projected Cartan shift** `exp(y H_b)` acting on `Q` vs `u^c` (or `y H_b` inside `ad(Φ₀ + y H_b + mover)` to second order, e.g. `[[H_b, Φ₀], ...]` or seesaw/vector-like block `(Q, u^c)` + `(Q̄, ū^c)` mediated by `y H_b` vs mover `v E_{m}`), checking ALL natural E8 Cartan mechanisms that turn `[H_b, E_α] = ⟨α, b⟩ E_α` into an `O(y)`/`O(y²)` term `S` in the `3 × 3` up, down, and lepton tables!

## Specific falsifiable predictions before running
1. **Day vector charges `⟨r, b⟩` on generations `1, 2, 3, 4, X`:**
   - Using `tick.day_sum(r)` (`⟨r, b⟩ = -day_sum(r)`), predict that `Q₁, Q₂, Q₃` and `u^c₁, u^c₂, u^c₃` carry NON-EQUAL day-vector weights `⟨r, b⟩` across `{1, 2, 3}`, while `⟨LB0(12), b⟩`, `⟨LB0(23), b⟩`, `⟨LB0(13), b⟩` satisfy weight conservation `⟨Q_i, b⟩ + ⟨uc_j, b⟩ = -⟨LB0_{ij}, b⟩`!
   - Consequence for pure `Φ(y) = exp(y ad H_b) Φ₀`: since `Φ(y)` only scales the antisymmetric Higgs amplitudes `a ↦ a(1 + y w₁₂ + y² w₁₂²/2)`, etc., the `O(y)` and `O(y²)` corrections in `form(QU, UC, Φ(y))` MUST remain **purely antisymmetric**! Thus `det(M + y A₁) = 0` STILL vanishes identically (`M` remains rank 2)!
2. **Symmetric added term `S` (if `H_b` enters via asymmetric weight/seesaw or commutator `[H_b, Q] × u^c` vs mover):**
   - Wait: if we instead ask what happens when an amount `y` along `H_b` pairs `Q` and `u^c` via a second-order / asymmetric action, `A_{ij} = (⟨Q_i, b⟩ - ⟨uc_j, b⟩) M_{ij}`? Wait: `(w_i - u_j) M_{ij}` with antisymmetric `M_{ij}` CAN have a **symmetric part** `S_{ij} = (w_i + w_j - u_i - u_j)?` No: `(x_i - y_j) M_{ij}` has transpose `(x_j - y_i)(-M_{ij})`, so its symmetric part `(S + Sᵀ)/2` has entries `((x_i - y_j) - (x_j - y_i))/2 * M_{ij} = ((x_i + y_i) - (x_j + y_j))/2 * M_{ij}`! And WAIT: if `x_i + y_i = ⟨Q_i + u^c_i, b⟩` depends on generation `i` (`1, 2, 3`), then **EVEN A DIAGONAL/CARTAN RESCALING OF `Q` vs `u^c` GENERATES A NONZERO SYMMETRIC `S`** (`M(y) = e^{y D_Q} M e^{y D_U}` or `(1 + y D_Q) M (1 + y D_U)`? Wait: let's check BOTH `e^{y D_Q} M e^{y D_U}` — whose `det` is `e^{y tr(D_Q)} det(M) e^{y tr(D_U)} = 0` IDENTICALLY!! — AND linear `M + y(D_Q M + M D_U)` vs `(M₀ + y S_eff)` from the actual 248 bracket!).
   - Specifically predict:
     - **Pure `exp(y ad H_b)` on `Φ`** keeps `M(y)` antisymmetric (`det = 0` to all orders).
     - **If `H_b` acts in `D_Q M + M D_U` only** (`O(y)` of `e^{y D_Q} M e^{y D_U}`), then at `O(y)`: `vᵀ (D_Q M + M D_U) v = vᵀ D_Q (M v) + (vᵀ M) D_U v = 0` ALWAYS because `M v = 0` and `vᵀ M = 0`!! Wait — THAT IS A SHARP ALGEBRAIC THEOREM PREDICTED RIGHT NOW: any first-order term of the form `D_L M + M D_R` AUTOMATICALLY annihilates `vᵀ S v = 0`, so to `O(y)` `det(M + y(D_L M + M D_R)) = 0` AND ONLY AT `O(y²)` OR VIA MIXING OUTSIDE `{Q, u^c}` CAN `det` LIFT (and even `e^{y D_L} M e^{y D_R}` has `det = 0` to all orders!).
     - Therefore, if `H_b` is combined with **the mover AND joining root** (e.g., `Q ↔ Q̄`, `u^c ↔ ū^c` vector-like coupling, OR second-order bracket through the 248 `(N, Q, Q̄, u^c, ū^c, L)` seesaw / `3 × 3` symmetric term from `M_{3} + y [H_b, ...]` / `[y H_b, ...]` on the kept sectors of `n_{4~X}` or `P₃`), predict WHICH mechanism leaves `vᵀ S v ≠ 0` vs `= 0`, and check exact values of `det M(y)` up to `O(y²)` for up, down, and lepton!
