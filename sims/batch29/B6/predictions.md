# Predictions for B6: A place's shares from roots

Written BEFORE `run.py` or any execution.

1. **Two aggregation rules for `u` of a set `S` of roots:**
   - **Rule A (summed counts / mean of classes):** `E_sum = Σ E_i`, `Q_sum = Σ Q_i`, `u_counts = (Q_sum - E_sum) / (Q_sum + E_sum) = (1/|S|) Σ u_i`.
   - **Rule B (summed bits):** `G_t = Σ_{α∈S} g_t(α)`, `E_bits = #{t: G_t = 0}`, `Q_bits = 30 - E_bits`, `u_bits = (Q_bits - E_bits) / 30`.
2. **`u` for every kind's body of four frames (`C_4` orbit of 4 roots):**
   - Under `Rule A`, for `OL` copies `1..4` (each a `C_4` orbit), all 4 copies have DIFFERENT `(E, Q)` in raw `OL`, so `u_counts` is the average of the 4 copies' `u_i`! Under `OLD` (`gN`), copies `1..4` share `(E, Q)`, so `u_counts = u_root`.
   - Under `Rule B` (summed bits `G_t` of the 4 roots), because `Σ_{i=0}^3 C_4^i α` has `|S|^2 ∈ {16, 20, 32}` (nonzero), `G_t` can have fewer zeros (higher `Q_bits` and larger `u_bits`!), potentially `u_bits > 0` even when individual roots have `u < 0`!
3. **`u` for the 16 states of one generation together:**
   - In `OL` copy `k` (`16` roots, `k = 1..4`):
     - Under `Rule A`: `u_counts` will DIFFER across the 4 copies `1..4`, because in raw `OL` copy 1 has `sum(f) = +24` (`e` at `(24,6)` -> `u < 0`!), whereas copy 4 has `sum(f) = -24`, wait: `(E, Q)` depends on `|f|` except for `f = 0`! Wait: `OL` copy 1 has `f ∈ {-3..+6}` (`e` has `f=+6`, `u^c` has `f=+5,+3,+1`!), while copy 4 has `f ∈ {-6..+3}` (`u` has `f=-6,-4,-2`!). Let's check exact `(E, Q)` sums across `OL` copies `1..4` — copies `1` and `4` are negatives up to charge conjugation (`u_counts` symmetric `(1,4)` and `(2,3)`), so copies `1,4` vs `2,3` will differ!
     - Under `Rule B` (summed bits of all 16): `G_t = Σ g_t` for `OL` copies `1..4` has `sum_t G_t = +24, +8, -8, -24`, so `E_bits` and `u_bits` will differ between `(1,4)` and `(2,3)` (or even all 4? Wait: `-r` negates `g_t`!).
   - In `TL` (tick's-frame generations `1, 2, 3` under `{4, X}` Higgs: `Q_k, u^c_k, e^c_k` on `{k}` plus `d^c_{ij}, L_{ij}` on the pair `{i, j}` off `k`, plus `ν^c`? Wait: `TL` has 15 roots per generation `{k}` + `{i, j}`, plus 1 neutrino on `{i, j}` = 16! Wait: `L_{ij}` has 2 roots (`e_L` and `ν_L`), so `Q` (6) + `u^c` (3) + `e^c` (1) + `d^c` (3) + `L` (2) = **15** roots, plus a 16th `ν^c`? Since `u^c` + `d^c` + `L` + `e^c` + `Q` counts `6+3+1+3+2 = 15`, all 3 generations `k = 1, 2, 3` are cycled by `W` except for `{4, X}`, so under `Rule A` all 3 generations `1, 2, 3` (and all 5 places!) MUST have the EXACT SAME `u_counts`! And under `Rule B` (`G_t`), because `W` cycles `k = 1..5`, `u_bits` for the 10-part `{k}` and 5-bar `{i,j}` is ALSO identical across all 3 generations (`1, 2, 3`)!).
