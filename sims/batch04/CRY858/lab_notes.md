# Batch 4, B5: Second read of CRY-858 (`sims/run1792`)

Aim: independently verify all symbolic, numerical, and combinatorial claims in `CRY-858` and `sims/run1792/` (`run.py`, `lab_notes.md`, `results.json`) using fresh code (without importing `sims/run1792/run.py`), and audit the "two crowds" reconciliation against the verbatim old records `WAL-008`, `WAL-011`, `WAL-013`, `WAL-014`, `WAL-015`, `WAL-212`, and `TopDown/Horizon/HorizonWays.lean`.

## Searched first

- `.venv/bin/python scripts/registry.py find horizon binomial partition`
- `.venv/bin/python scripts/registry.py find Weierstrass Landauer two crowds`
- `.venv/bin/python scripts/seen.py horizon ways WAL-015`
- `.venv/bin/python scripts/seen.py CRY-858 run1792 Landauer`
- `ls -la sims/batch4/CRY858 notes/batch4/CRY858.md notes/batch4/review/CRY858.md sims/run1792 registry/results` (confirmed all three target outputs did not exist)

Found and read verbatim:
- `registry/results/crystal.jsonl`: `CRY-858`, plus cross-referenced `CRY-050`, `CRY-053`, `CRY-739`, `CRY-776`, `CRY-790`, `CRY-791`, `CRY-813`.
- `registry/results/wall.jsonl`: `WAL-008`, `WAL-011`, `WAL-013`, `WAL-014`, `WAL-015`, `WAL-016`, `WAL-050`, `WAL-051`, `WAL-159`, `WAL-212`.
- `sims/run1792/`: `run.py`, `lab_notes.md`, `results.json`.
- Lean files (read only, no `lake` run): `TopDown/Horizon/HorizonWays.lean`, `TopDown/Horizon/BitAndClock.lean`, `TopDown/Horizon/Thermodynamics.lean`, `TopDown/Horizon/HorizonCells.lean`, `TopDown/Horizon/WaysBalance.lean`, `TopDown/Horizon/HorizonTurn.lean`.
- `Physics/Tick/DayClosedForm.lean`, `Physics/Stack/Turn.lean`, `Physics/Tick/DayIsHub.lean` (searched for `Tvec = ![3, 6, 8, 15, 10, 6, 3, 1]` and the histogram `[5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5]`).

## Tested

Independent script `sims/batch4/CRY858/verify.py` (uses `sympy` and `mpmath` at 50 digits, plus exact integer/rational arithmetic; does not import `sims/run1792/run.py`):
1. Tick crowd identities: entropy slope, finite binomial step, Fermi-Dirac share, rapidity $u = \tanh\varphi$, first law $dS = \ln(\alpha/\omega)\,d\eta - \ln\alpha\,dT_{\text{ticks}}$, and the $\omega = 1/3$ point.
2. Multi-bit bath ratio product formula and Weierstrass lower/upper bounds across all $(B, Q, k)$ with $2 \le B \le 40$, $1 \le Q < B$, $0 \le k \le Q$ (explicitly testing $\omega > 1/2$ as well as $\omega \le 1/2$) plus the 12 parameter rows of `run1792`.
3. Small-part hypergeometric vs binomial distribution and $Z = \alpha^{-n}$; geometric (Planck) occupation sum convergence domain ($y < 1$ vs $y \ge 1$).
4. Frame crowd partition function $Z(\beta)$ derived directly by enumerating the 240 roots of $E_8$ from the Bourbaki Cartan matrix and pairing with `Tvec = (3, 6, 8, 15, 10, 6, 3, 1)`, checking all moments, entropies, heat capacity values against `run1792/results.json`, and locating the heat capacity peak.
5. Near-sphere and far-field expansions: $1/T_c(\rho)$ series, $N(x_s)$, $\ell(x_s)$, $\kappa = \lim N/\ell$, $S = A/4$, $a(\rho)\ell(\rho)$ using the exact $R(\rho) = \rho(1 + M/(2\rho))^2$, and Hawking evaporation $P, t_{\text{evap}}$.
6. Finite-bath Landauer bound at $\omega = 1/3$ ($B = 3m, Q = m$) for $m = 1, \dots, 20$ and $m = 100, 1000$.

## Predictions (written BEFORE running `verify.py`)

1. **Tick crowd identities**: All symbolic identities ($dh/d\omega = \ln(\alpha/\omega)$, Fermi-Dirac form $\omega = 1/(e^\beta + 1)$, $\beta = -2\varphi$, tick first law, $\omega=1/3$ values) will hold with residual $0$.
2. **Weierstrass bound**: Contrary to the cautious comment `(for w<=1/2-ish)` in `sims/run1792/run.py`, the bound
   $$1 - \frac{k(k-1)}{2Q} - \frac{k(k+1)}{2(B-Q)} \le \frac{\binom{B}{Q-k}/\binom{B}{Q}}{(\omega/\alpha)^k} \le 1$$
   will hold with **zero violations** for ALL integers $0 < Q < B$ and $0 \le k \le Q$ (including $\omega > 1/2$), because when the sum of error terms is $\ge 1$ the lower bound is $\le 0$ while the ratio is $\ge 0$, and when the sum is $< 1$ every individual error term is $< 1$ so Weierstrass's inequality applies directly.
3. **Planck geometric sum**: Holds only for $y < 1$ ($\omega < \alpha$, i.e., $T_c > 0$); diverges for $\omega \ge \alpha$ ($T_c < 0$ or $\infty$, which applies around any body in the tick crowd).
4. **Frame crowd**: Enumerating the 240 roots of $E_8$ directly and pairing with `Tvec` will reproduce `[5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5]`, hence $Z(\beta) = \chi_{\text{adj}}(e^{-\beta b}) - 8$, $\langle f^2 \rangle_{\beta=0} = 15/2$, $S(\infty) = \ln 5$, and `run1792/results.json`'s table to $> 12$ decimal places; heat capacity $C(\beta)$ will have a single peak near $\beta \approx 1.07$.
5. **Near-sphere & evaporation**: All series coefficients, limits $\kappa = 1/(4M)$, $S = 4\pi M^2 = A/4$, $P = 1/(15360\pi M^2)$, $t_{\text{evap}} = 5120\pi M_0^3$, and $\lim_{x_s\to 0} a(\rho)\ell(\rho) = 1$ (even with full $R(\rho)$ instead of constant $2M$) will confirm exactly.
6. **Landauer at $\omega = 1/3$ (predicted refutation of "at any finite size")**: `CRY-858`'s claim `"two whole ones at any finite size"` will **fail** for $m \in \{1, 2, 3, 4\}$ ($B = 3, 6, 9, 12$): for those sizes, $\max_k \binom{3m}{m+k}/\binom{3m}{m} < 2$, so no number of added bits can double the bath's ways (and `run1792/run.py`'s `while True` loop would hang on them). For all $m \ge 5$ ($B \ge 15$), $k=1$ gives $2m/(m+1) < 2$ and $k=2$ gives $2m(2m-1)/((m+1)(m+2)) \ge 2$ (strictly $>2$), so two whole bits work for $m \ge 5$ and fail for $1 \le m \le 4$.

## Results (from `verify_results.json`)

1. **Tick crowd identities**: Confirmed exact (all residuals $0$): $dh/d\omega = \ln((1-\omega)/\omega)$, $\omega = 1/(e^{\ln(\alpha/\omega)}+1)$, $u = \omega - \alpha = -\tanh(\beta/2)$, $\ln(\alpha/\omega) = -2\varphi$ for $u = \tanh\varphi$, tick first law $\partial S/\partial \eta = \ln(\alpha/\omega)$ and $\partial S/\partial T_{\text{ticks}} = -\ln\alpha$, and at $\omega = 1/3$: $\omega/\alpha = 1/2$, $T_c \ln 2 = 1$.
2. **Binomial ratio and Weierstrass bound**:
   - Exact product $\binom{B}{Q-k}/\binom{B}{Q} = \prod_{j=0}^{k-1} (Q-j)/(B-Q+1+j)$ confirmed symbolically for $k = 1..5$ and numerically on all $11,440$ triples $(B, Q, k)$ with $2 \le B \le 40$, $1 \le Q < B$, $0 \le k \le Q$.
   - Weierstrass lower and upper bounds held with **0 failures** across all $11,440$ triples (including $380$ pairs $(B, Q)$ with $\omega > 1/2$) and on the $15$ large rows in `verify_results.json` (the 12 from `run1792` plus $B=1000, Q=800$).
   - Small part of $n$ ticks: $Z = \alpha^{-n}$ confirmed symbolically for $n = 1..8$; hypergeometric vs binomial at $n=4, B=3000, Q=1000$ has max probability difference $1.976 \times 10^{-4}$.
3. **Planck geometric occupation**: $\bar n = y/(1-y) = \omega^\nu/(\alpha^\nu - \omega^\nu)$ confirmed for $y \in (0, 1)$, i.e., $\omega < \alpha$ ($T_c > 0$); at $\omega = 1/3, \nu = 1$, $\bar n = 1$. Diverges for $\omega \ge \alpha$ ($T_c < 0$ or $\infty$).
4. **Frame crowd ($E_8$)**: BFS from the 8 simple roots using Bourbaki $E_8$'s Cartan matrix generated all $240$ roots; `Tvec = (3,6,8,15,10,6,3,1)` has norm-squared $30$ and exact root-pairing multiplicities $\{-6:5, -5:6, -4:15, -3:20, -2:30, -1:30, 0:28, 1:30, 2:30, 3:20, 4:15, 5:6, 6:5\}$. This confirms $Z(\beta) = \chi_{\text{adj}}(e^{-\beta b}) - 8$, $\langle f^2 \rangle_{\beta=0} = 15/2$, $S(0) = \ln 240 = 5.4806389233419913$, $S(\beta\to\infty) = \ln 5 = 1.60943791243410037$, and matches `run1792/results.json`'s `Aii_frame_table` to $4.01 \times 10^{-16}$. Heat capacity peaks at $\beta \approx 1.105377$, $C_{\max} \approx 2.024658$.
5. **Near-sphere expansions, Hawking, Unruh, Evaporation**:
   - Far expansion: $\beta_c = -M/\rho - M^3/(12\rho^3) - M^5/(80\rho^5) + O(\rho^{-6})$.
   - Near $\rho = M/2 + x_s$: $N = x_s/M - x_s^2/M^2 + x_s^3/M^3 + O(x_s^4)$; exact proper distance $\ell = 4 x_s - 4 x_s^2/M + \frac{20}{3} x_s^3/M^2 + O(x_s^4)$; $\kappa = \lim N/\ell = 1/(4M)$; $\beta_H = 8\pi M$; $S = 4\pi M^2 = A/4$.
   - Using the full $R(\rho) = \rho(1 + M/(2\rho))^2$ (rather than constant $2M$ as in `run1792/run.py`), $\lim_{x_s\to 0} a_{\text{true}}(\rho)\ell(\rho) = 1$ and $\lim_{x_s\to 0} 2\pi \ell(\rho) \Theta_{\text{loc}}(\rho) = 1$.
   - Evaporation: $P = 1/(15360\pi M^2)$, $t_{\text{evap}} = 5120\pi M_0^3$.
6. **Landauer at $\omega = 1/3$**:
   - Infinite bath: $\ln 2 / \ln(\alpha/\omega) = 1.0$ at $\omega=1/3$, $0.63093$ at $1/4$, $3.45415$ at $9/20$, $0.31546$ at $1/10$.
   - Finite bath $B = 3m, Q = m$: for $m = 1, 2, 3, 4$, $\max_k \binom{3m}{m+k}/\binom{3m}{m}$ is $1, 4/3, 3/2, 28/15 < 2$, so **no** integer $k$ doubles the bath's ways. For all $m \in [5, 20]$ and $m = 100, 1000$, $k = 1$ gives $2m/(m+1) < 2$ and $k = 2$ gives $\frac{2m(2m-1)}{(m+1)(m+2)} > 2$ (specifically $15/7$ at $m=5$), so $k_{\min} = 2$ holds iff $m \ge 5$ ($B \ge 15$).

## Predictions against results

- Predictions 1–6 all held. In particular, prediction 2 (Weierstrass bound unconditional for $0 \le k \le Q < B$, even for $\omega > 1/2$) and prediction 6 (refutation of `"two whole ones at any finite size"` for $m \le 4$) both held.

## Slips

- First run of `verify.py` triggered an `AssertionError` at `abs(Z - Z_closed) < 1e-40` for $\beta = 5$ because $Z(5) \approx 5.34 \times 10^{13}$, making absolute floating/50-digit rounding error $\sim 10^{-36} > 10^{-40}$. Fixed to relative tolerance `abs(Z - Z_closed) / Z < 1e-45`.

## Limits

- Purely a second-read audit of `CRY-858` and `sims/run1792/` plus verbatim inspection of `WAL-008`, `011`, `013`, `014`, `015`, `212` and `TopDown/Horizon/HorizonWays.lean`. No Lean files written or run (`lake` not invoked).

