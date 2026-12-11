# X4 Predictions (written before running `sims/batch28/X4/run.py`)

Question (`QUEUE.md` `X4`): *"An amount on $b$ ties every root to its opposite with weight `(number of the five met)/6`: with the counts of CRY-1575, the ordering of the kinds against the measured ordering, as a guide (seed C7). No fit."*

Predictions before running:
1. **Exact weights `w(kind) = (number of the five chi met) / 6`:**
   - Using `CRY-1625` (`F4`: how many of the five each kind meets, `|{k : <r, chi_k> != 0}|`):
     - `W`, `gluon`: `0/6 = 0`
     - `Q`: `1/6`
     - `d^c`: `2/6 = 1/3`
     - `L`: `3/6 = 1/2`
     - `u^c`: `4/6 = 2/3`
     - `X`: `5/6`
     - `e^c`: `5/6` (all 5 `χ_k` have `<χ_j, χ_k> ∈ {2, 1}`, all 5 nonzero! Whereas `<e^c, b_day>/6 = 6/6 = 1`, vs `20` movers `chi_j - chi_k` which meet **`2`** of the five (`+1` and `-1`, signed sum `0`!), so `(number met)/6 = 2/6 = 1/3` if unsigned, or `0/6` if signed `|f|/6`!).
2. **Comparison against `CRY-1575` & measured fermion mass ordering:**
   - **Blind to generation:** all 3 generations sit inside the same multiplet weight, so no inter-generation hierarchy (`1 : 207 : 3477` etc.).
   - **Misordered across L vs R and leptons vs quarks:**
     - Using single-root weight `(number met)/6`: `Q (1/6) < d^c (1/3) = movers (1/3) < L (1/2) < u^c (2/3) < e^c (5/6)` — `e^c` sits ABOVE `u^c` and `d^c`, and left and right partners of the SAME particle get DIFFERENT weights (`Q 1/6 ≠ u^c 2/3, d^c 1/3`; `L 1/2 ≠ e^c 5/6`)!
     - Combining `L × R` pair weight (`w_L * w_R`) or comparing against `CRY-1575`:
       - `ν` (if using `L` × `ν^c` signed `0` vs unsigned `2/6`): `0` (signed `|f|`) or `1/6` (unsigned `L 3/6 * mover 2/6`);
       - `d` (`Q × d^c`): `(1/6) * (2/6) = 1/18 = 0.0556`;
       - `u` (`Q × u^c`): `(1/6) * (4/6) = 1/9 = 0.1111`;
       - `e` (`L × e^c`): `(3/6) * (5/6) = 5/12 = 0.4167` (or `1/2` if `|f|/6`).
       Again `e` (`0.417` or `0.500`) sits **above `u` (`0.111`) and `d` (`0.056`)**, inverting the measured ordering within generations 2 & 3 (`m_u, m_d < m_e` only vs `u, d` generation 1 `2.2, 4.7 MeV` vs `e 0.511 MeV` — ALREADY inverted in Gen 1 too: `m_e = 0.511 MeV < m_u = 2.16 MeV < m_d = 4.67 MeV`, AND `m_mu = 105.7 MeV < m_s, m_c`, `m_tau = 1.777 GeV < m_b, m_t`!! Wait: in EVERY generation, the charged lepton is lighter than the heavier/top quarks, whereas `w(e) > w(u) > w(d)`!). Same with additive `w_L + w_R`: `d (3/6) < u (5/6) = ν_unsigned (5/6) < e (8/6 or 9/6)`.
       So NO fit exists; the weight cleanly fails the measured charged-lepton vs quark ordering (extending `CRY-1575`).
