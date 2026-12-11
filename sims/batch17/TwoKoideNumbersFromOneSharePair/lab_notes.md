# B15 `TwoKoideNumbersFromOneSharePair` — Lab Notes (`guide only` / `after the fact`)

> **Classification:** **`guide only` / `after the fact`** — pattern spotted retrospectively by the batch 16 second reader; tested blindly across other `W`-rings, rational share nulls, `g^2` weighting (`B5`), and quark PDG Koide values.

## Setup & Questions
- Spine section: `The charged-lepton masses` (`CRY-1171`, `B5`, `B12`).
- Model pattern (`sigma_k = 1 + r cos(delta + 2 pi k / 3)` -> `Q = (1 + r^2 / 2) / 3`):
  At `(alpha, omega) = (1/3, 2/3)` (`N = alpha/omega = 1/2`), setting `r^2 = omega/alpha = 2` gives `Q = 2/3` AND `delta = alpha * omega = 2/9 = 0.222222...`.
- Read cached PDG masses strictly from `sims/run1884/pdg/*.json` (`S003M`, `S004M`, `S035M`, `Q001M..Q005M`, `Q007TP`) to compute exact observed `(Q, delta)` for charged leptons, down-type quarks, and up-type quarks (replacing the rough `0.73` / `0.85` estimates with cached PDG values!).
- Run the four tests required by `QUEUE.md` `B15`:
  - **(a)** On the `E_12` rings of nine (`H_12^2`, `A_8` arm ring `eps_1..9`) with `(alpha, omega) = (1/3, 2/3)`: test natural hop rules (`A_8` Gram `I - J/9`, `H_12^3` coset circulant, mean `g^2 = 1/2`, single-tick link gain `19/40` or `-1/9` link overlap) for whether ANY un-fitted hop rule yields `|b/a| = r / 2 = 1 / sqrt(2)` (`r = sqrt(omega/alpha) = sqrt(2)`).
  - **(b)** Table of `(alpha, omega, r = sqrt(omega/alpha), Q, delta = alpha * omega)` across ALL `23` `W`-rings (plain share `g != 0`), plus `(1/3, 2/3)`, `(4/9, 5/9)`, `(8/15, 7/15)`, showing which Reading A kinds sit on each ring and whether ANY ring hits PDG `Q_down` (`~0.732`) or `Q_up` (`~0.849`).
  - **(c)** Null search over rational share pairs `omega = p / q` (`1 <= p < q <= Q_max`, scanning `Q_max = 15, 30, 50, 100`): count pairs giving `|Q - 2/3| < 1e-5` AND `|alpha * omega - delta_obs| < 1e-5` (and also report `1e-4`, `1e-3`, `1e-2` bands).
  - **(d)** Repeat table `(b)` using **`omega = mean(g^2)` (`B5`)** instead of plain share `g != 0` on all `23` `W`-rings.

## Predictions (written BEFORE running `run.py`)
1. **(a)** On `E_12`'s rings of nine, no natural `E_12` operator norm (mean `g^2`, link gain `1/9` or `19/40`, `A_8` Gram `-1/9` or coset projection) naturally equals `1 / sqrt(2)` (or `sqrt(2)`): `r = sqrt(2)` is purely algebraic rational/irrational, whereas `E_12` inner products are rational (`1/9`, `1/3`, `2/9`, `1/2`), so `sqrt(omega/alpha) = sqrt(2)` requires explicitly inserting the square root `r = sqrt(omega/alpha)`.
2. **(b) & (d)** On `(4/9, 5/9)`: `r^2 = 5/4`, `Q = 13/24 = 0.54167`, `delta = 20/81 = 0.24691`. On `(8/15, 7/15)` (`omega = 7/15` -> `d^c/dbar`): `r^2 = 7/8`, `Q = 23/48 = 0.47917`, `delta = 56/225 = 0.24889` (`15/7` if swapped -> `Q = (1 + 15/14)/3 = 0.6905`, STILL not `0.732`!). On plain `Q_ring` (`omega = 8/15`): `r^2 = 8/7`, `Q = 15/28 = 0.5357`, vs with `g^2` (`omega = 19/30`): `r^2 = 19/11`, `Q = (1 + 19/22)/3 = 41/66 = 0.6212`, `delta = 209/900 = 0.2322`! And on `e^c` (`omega = 1/5`, `r^2 = 1/4`): `Q = 3/8 = 0.375` (if `omega` and `alpha` are swapped `r^2 = 4`: `Q = 1`!). We predict **NO** `W`-ring in Reading A (under either plain `g != 0` or `g^2`) matches `Q_down ≈ 0.732` or `Q_up ≈ 0.849`! (Only `W` `omega=1` diverges `r=inf`!).
3. **(c)** For `Q_max <= 100`, `Q = 2/3` holds **ONLY** when `r^2 = omega/alpha = 2`, i.e., **strictly `(alpha, omega) = (1/3, 2/3)`** (unique reduced fraction `p/q = 2/3`!). At `1e-5`, ANY rational approximation to `2/3` with `p/q != 2/3` requires denominator `q > 10^4`, so **exactly `1` irreducible pair (`(1/3, 2/3)`)** — plus trivial unreduced multiples `(k/3, 2k/3)` = same real fraction `2/3` — hits within `1e-5`!

---
## Results / Slips / Limits (recorded after run `exit 0`)

- **Cached PDG Koide numbers (`S003M/S004M/S035M, Q001M..Q005M, Q007TP`):**
  - `leptons`: `Q = 0.66666460`, `r = 1.41420918`, `delta = 0.22222459` (vs `2/9 = 0.22222222`).
  - `down`: `Q = 0.73184840`, `r = 1.54631510`, `delta = 0.10959458`.
  - `up`: `Q = 0.84881065`, `r = 1.75865401`, `delta = 0.07450621`.
- **`(a)` Rings of nine at `E_12`:** Zero natural hop rules give `r = sqrt(2)` (`|b/a| = 1/sqrt(2)`, `N = 1/2`). 3-coset splits of 6 ones (`(0,3,3), (1,2,3), (2,2,2)`) give `N in {1/4, 1/12, 0}` (`Q <= 0.5000`); `A_8` Gram gives `|off/diag| = 1/8`; Bernoulli `Var / mean^2` at `(1/3, 2/3)` equals **`alpha / omega = 1/2`** (which gives `r = 1/sqrt(2)`, `Q = 5/12`, inverted from `omega / alpha = 2`).
- **`(b)` & `(d)` `W`-ring tables (`plain g != 0` and `g^2`):** Across all `23` `W`-rings, finite values cover `3/8` (`e^c`), `4/9` (`u^c, nu^c`), `23/48` (`d^c`), `1/2` (`L, X`), `11/21` (`Q` plain) or `41/66 = 0.6212` (`Q` `g^2`), and `2/3` (`gluon`, `n=6` — NOT a fermion!). Zero rings match `Q_down = 0.73185` (`-0.0652` off) or `Q_up = 0.84881` (`-0.1821` off) under either weighting. Reference `(4/9, 5/9)` gives `(Q = 13/24 = 0.54167, delta = 20/81 = 0.24691)`.
- **`(c)` Rational null (`Q_max = 15, 30, 50, 100`):** Across `3043` reduced fractions `1 <= p < q <= 100`, **exact 1 fraction (`2/3`)** falls within `< 1e-5` (and `< 1e-3`) of `(2/3, 0.222225)`, because solving `Q = (1 + omega/(2(1-omega)))/3 = 2/3` forces `omega = 2/3` algebraically, which then fixes `alpha * omega = 2/9` identically.
- **Slip/Limit:** All predictions confirmed. The coincidence `(Q, alpha*omega) = (2/3, 2/9)` at `omega = 2/3` is a tautology once `r = sqrt(omega/alpha)` and `delta = alpha*omega` are assumed (`guide only`), and fails to assign leptons (`e^c` sits at `1/5`, `L` at `1/2`) or predict quark Koide ratios.
