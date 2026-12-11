# B2 `MeetingRule`: lab notes

## Searched first
- `.venv/bin/python scripts/registry.py find "two walkers meeting contact Fock"` and `"contact interaction Fock"`: 0 records.
- `.venv/bin/python scripts/seen.py "emission absorption bracket"` and `"Tamm Dancoff contact"`: 0 lines holding most words.
- Prior records read: `CRY-666` (run 1684 contact vertex), `CRY-945` (run 1802 bracket sums), `CRY-153` (hand-written Fock pair).
- Free name check (`ls`): `sims/batch7/MeetingRule` and `notes/batch7/MeetingRule.md` did not exist.

## What is tested and why
Implement and compare BOTH meeting-rule candidates on a 1D periodic line of $N$ sites using E8's exact structure constants (`lib_hinge.py`):
1. **Candidate (i) — Contact meeting on $\mathcal{F}_2$:** Local on-site unitary $U_{\text{contact}} = \exp(-i g_c\,\delta_{x_1, x_2}\,W_{\text{op}} \otimes \mathcal{O}_{\text{E8}})$ acting on two walkers at the same site, testing E8 Casimir exchange $\mathcal{O}_{\text{Cas}}$ (unifying wire and root exchange), wire-only $\mathcal{O}_{\text{wire}}$, and photon-only $\mathcal{O}_{\text{phot}}$.
2. **Candidate (ii) — Emission & absorption ($1 \leftrightarrow 2$ bracket vertex) on $\mathcal{F}_1 \oplus \mathcal{F}_2 \oplus \mathcal{F}_3$:** Local Hermitian 3-point vertex $H_v$ built directly from E8's bracket, applied unitarily via $U_{\text{step}} = \exp(-i g H_v)\,U_{\text{walk}}$.
3. Cross-check fixed-total-momentum ($P=0$) relative-coordinate evolution against full real-space evolution (`N=8` for (i), `N=6` for (ii)), unitarity, charge conservation, and state-space sizes for $N = 16, 32, 48, 64$.

## Predictions (written BEFORE running)
- **P1 (Unitarity & charge conservation):** Both Candidate (i) and Candidate (ii) are **exact unitary** to $\le 10^{-14}$ for all $g$, and conserve total electric charge $Q_{\text{tot}}$ to $\le 10^{-14}$.
- **P2 (Fixed-$P$ equivalence):** Starting from a $P=0$ state, full real-space evolution and fixed-$P$ relative-coordinate evolution agree to $\le 10^{-13}$.
- **P3 (Structural contrast & cutoffs):** Candidate (i) cuts off at $N_{\max} = 2$ ($O(N)$ fixed-$P$, $O(N^2)$ full) and cannot mediate interactions at $x_1 \neq x_2$ or emit real photons. Candidate (ii) requires $N_{\max} = 3$ ($\mathcal{F}_1 \oplus \mathcal{F}_2 \oplus \mathcal{F}_3$; $O(N^2)$ fixed-$P$, $O(N^3)$ full) to capture $t/u$-channel exchange and $e^-e^+ \to 2\gamma$.

## Results (`sims/batch7/MeetingRule/fock1d.py`, `run.py`, `results.json`)
- **Candidate (i) (`N=8`, `{e_L[1], nu_L[1]}`):**
  - `O_cas_herm_err = 0.0`, `O_cas` diagonal values `[2.0, 1.0, 2.0]` ($e^-e^-$, $e^-\nu$, $\nu\nu$), $W$-exchange off-diagonal `1.0`. `O_phot` diagonal `[0.75, 0.0, 0.0]`.
  - Unitarity error: `4.44e-16` (both fixed-$P$ and full real space).
  - Exact 12-step equivalence between fixed-$P=0$ and full real space: `1.43e-16`.
  - Charge commutator `[U, Q_tot]` error: `0.0`.
- **Candidate (ii) (`N=6`, `{e^-, gamma}`, `g = 0.2`):**
  - `H_v` Hermiticity error `0.0`; `U_walk` unitarity error `2.22e-16`; full `U_step` unitarity error `4.44e-16`.
  - Exact 8-step equivalence between fixed-$P=0$ and full real space (with `0.9577` weight excited into $\mathcal{F}_3$): `1.45e-16`.
  - Charge commutator `[U, Q_tot]` error: `0.0`.
- **State-space sizes (2-wire active chiral sector vs full $16 \times 248$):**
  - $N=32$: Cand (i) active fixed-$P$ = `128` (full `4,096`; all $16\times 248$ = `1.61e10`). Cand (ii) active fixed-$P$ ($\mathcal{F}_1+\mathcal{F}_2+\mathcal{F}_3$) = `8,322` (full `266,304`; all $16\times 248$ = `2.05e15`).
  - $N=48$: Cand (ii) active fixed-$P$ = `18,626` (full `894,048`).
  - $N=64$: Cand (ii) active fixed-$P$ = `33,026` (full `2,113,664`).

## Slips and fixes
- None; first run executed cleanly with `1e-16` precision across all checks.

## Limits
- Exploration only (lead, not a result).
- Active-channel truncation restricts labels to the participating species rather than all 248 labels simultaneously (put-in, counted explicitly).
- Particle statistics (distinguishable vs antisymmetric/symmetric) is an explicit put-in tested in B3.
