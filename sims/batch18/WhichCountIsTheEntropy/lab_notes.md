# Lab notes — B3 `WhichCountIsTheEntropy`

**Spine section:** `Two counts called entropy`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) $B = \beta M/a$ with $\beta = 8/\sqrt{3}$ from B1, (2) BCC lattice constant $P_k \to (2/\beta) A_{\text{lim}}/a^2 = 4\sqrt{3}\pi M^2/a^2$ ($p=2$) from B2, (3) crowd rule $1/T_c = d\ln\binom{B}{Q}/dQ = \ln N$ (`CRY-870`, `CRY-1207`).

## Searched first
- `.venv/bin/python scripts/registry.py find "two counts" "Legendre"`: returned `CRY-1207` (`run 1891`: $B H(Q/B) = Q\ln N - B\ln\alpha$, two Boltzmann weights equal only at $N = W(1) = 0.567143$), `BOT-088`, `BOT-001`, `CRY-211`.
- `.venv/bin/python scripts/seen.py "Boltzmann weight" "mass bookkeeping"`: 0 hits.
- `SPINE-INDEX.md` block `Two counts called entropy`: cites `CRY-858`, `CRY-870`, `BOT-093`, `BOT-091`, `COS-004`.
- Checked `ls sims/batch18/WhichCountIsTheEntropy` and `notes/batch18/WhichCountIsTheEntropy.md` free.

## What is tested and why
Run 1894 (`CRY-1233`) left three debts: (1) which of the five counts on the shell (`places`, `bits present`, `empty ticks`, `arrangements`, `marks written while fed`) obeys $dS = dM/T$ with one $T(M)$ across the family of $M$; (2) why mass bookkeeping failed (`bits * N * eps` did not scale as $M$) when redone with $E_\infty = N E_{\text{loc}}$ for $E_{\text{loc}} \in \{1, 1/B, m\}$; (3) whether $B = \beta M/a$ from B1 reconciles the crowd's Tolman temperature with $dM/dS$, how the Legendre pair behaves on shells $k = 1, 2, 3$, and which Boltzmann weight ($\exp(-fN)$ vs $N^q$) the shell obeys.

All statements below are about `[smooth profile]` combined with `[whole counts]`, and every entropy candidate names what is counted and its $M$-scaling at fixed $a$.

## Predictions (written BEFORE running)
- **P1 (Five counts & $M$-scaling at fixed $a$ with $B = \beta M/a$):**
  1. `places` ($P_k$, $k \ge 0$): $\propto M^2 \implies T = dM/dS \propto 1/M$ (matches $1/(8\pi M)$ form; $a_{\text{eq}} = 1.316\,\ell_P$ at $\beta = 8/\sqrt{3}$).
  2. `bits present` ($P_k (B - k)$): $\propto M^3 \implies T \propto 1/M^2$ (fails $1/M$).
  3. `empty ticks` ($k P_k$, $k \ge 1$): $\propto M^2 \implies T \propto 1/M$ (identical to places at $k=1$; $0$ at $k=0$).
  4. `arrangements` ($P_k \ln\binom{B}{k}$, $k \ge 1$): $\propto M^2 \ln M \implies T \propto 1/(M \ln M)$ (fails pure $1/M$ by $1/\ln M$).
  5. `marks written while fed` ($\propto M$ if 1 mark adds fixed $\Delta M$): $\propto M^1 \implies T = \text{const}$ (fails $1/M$).
- **P2 (Mass bookkeeping $E_\infty = N E_{\text{loc}}$):**
  - On shell $k \ge 1$, $P_k \propto M^2$ and $N_k = k/(B - k) \propto 1/M$.
  - Summing over **bits present** ($Q = B - k$) gives $P_k Q N_k E_{\text{loc}} = k P_k E_{\text{loc}} \propto M^2 E_{\text{loc}}$: it scales as $M^1$ **only** if $E_{\text{loc}} \propto 1/B$ (and fails as $M^2$ for $E_{\text{loc}} = 1$ or fixed $m$).
  - Summing over **places** (or empty ticks $k$) gives $P_k N_k E_{\text{loc}} \propto M E_{\text{loc}}$: it scales as $M^1$ for $E_{\text{loc}} = 1$ (one tick) or constant $m$, with $\sum E_\infty = \frac{k \pi}{2\sqrt{3}a} M$ at $E_{\text{loc}} = 1$ — wait: let's check the exact prefactor!
- **P3 (Boltzmann weights & Tolman vs $dM/dS$):**
  - At shell $k$, $\binom{B}{Q-j}/\binom{B}{Q} \approx N^j$ (or $\binom{B}{Q+j}/\binom{B}{Q} \approx N^{-j}$), so the shell crowd obeys the power weight **$N^q = \exp(q\ln N)$**, NOT $\exp(-f N)$ (which is $\approx 1$ at $N \ll 1$, whereas $N = W(1) = 0.567143$ occurs at $u = 0.2762$, far outside the limit!).
  - **Key check:** With $B = \beta M/a$, $|T_{\text{far, crowd}}| = \frac{1}{(B-1)\ln(B-1)} \propto \frac{1}{M \ln M}$ STILL disagrees with $T_{\text{places}} = dM/dS_{\text{places}} \propto \frac{1}{M}$ by $1/\ln M$, **but has the SAME $1/(M \ln M)$ scaling as $T_{\text{arr}} = dM/dS_{\text{arr}}$** (with constant ratio $64\pi / (\beta^2 a)$ independent of $M$, though neither matches Hawking's $1/(8\pi M)$!).
  - $dM = T dS$ is NOT an algebraic identity of the counts unless $S(M) \propto M^2$ is taken as the definition of $T = dM/dS$.
