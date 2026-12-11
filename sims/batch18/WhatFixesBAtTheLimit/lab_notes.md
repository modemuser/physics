# Lab notes — B1 `WhatFixesBAtTheLimit`

**Spine section:** `The limit u to 1`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) the two gravity rules $N = \alpha/\omega = (1-u)/(1+u)$ and $\psi = 2\omega = 1+u$ (`CRY-640`, `CRY-662`), (2) the harmonic profile $u = M/(2\rho)$ (`CRY-775`), (3) the BCC cube side $a$ and link length $\ell = \sqrt{3}a/2$ with $L = 8$ undirected links per cube (`run 1894`).

## Searched first
- `.venv/bin/python scripts/registry.py find "fixes B" "area law"`: returned `CRY-1233` (run 1894: fixed $B$ gives $M^3$, $B = \beta M/a$ gives area law for places with $\beta = 8/\sqrt{3}$ for a 1-place-thick shell, $c = \sqrt{3}/4$, implied cube side $1.316\,\ell_P$, crowd Tolman mismatch $1/\ln M$), `CRY-155`, `CRY-435`, `CRY-436`, `CRY-479` (unrelated).
- `.venv/bin/python scripts/seen.py "shell thickness" "time to cross"`: 0 hits.
- `SPINE-INDEX.md` block `The limit u to 1`: `CRY-739`, `CRY-791`, `CRY-610`, `CRY-1232`, `CRY-1233`.
- Checked `ls sims/batch18/WhatFixesBAtTheLimit` and `notes/batch18/WhatFixesBAtTheLimit.md` free.

## What is tested and why
Run 1894 (`CRY-1233`) showed that at fixed $B$, every count near the limit scales as $M^3$, whereas an area law $S \propto M^2$ for the shell's places requires $B = \beta M/a$ (and the crowd Tolman temperature matches $dM/dS$ only if $B \sim M/\ln M$). Nothing in the model fixed $B$ yet. Here we test six candidates (a)–(f) built only from existing objects of the model ($N$, $\psi^2$, $\ell = \sqrt{3}a/2$, $\kappa = 1/(4M)$, day $30$, frame $120$, feeding rate $\Gamma_\infty$) as functions of $M$, $a$, and $\rho$, compute the resulting $B(M)$ scaling, $\beta$, $S(M)$, $T = dM/dS$, and implied cube side $a$ against `CRY-582`'s bound ($a = 2s \ge 2.287\,\ell_P$), check which (if any) is forced by the two rules without an extra choice, and solve the self-consistent radius and thickness of the innermost non-full shell $\rho_1$ when $B = B(\rho)$.

All statements below are about `[smooth profile]` combined with `[whole counts]`; a result here does not prove a `[lattice dynamics]` theorem.

## Predictions (written BEFORE running)
- **P1 (Scaling of candidates):**
  - (a1) Crossing one place $1/N(\rho)$ evaluated at one proper link $\ell$ from the limit gives $B = 4M/\ell = (8/\sqrt{3}) M/a$ ($\beta = 8/\sqrt{3} \approx 4.6188$); evaluated self-consistently at $\rho_1$, $1/N(\rho_1) = B - 1$ is an identity up to $-1$ and fixes no $B$, while crossing one link $\psi^2/N$ at $s = \ell$ gives $\beta = 32/\sqrt{3}$ ($4\times$ larger) and self-consistently at $\rho_1$ has no large-$B$ solution.
  - (b) Fall time from $\rho_0$ to $\rho_1$ scales as $4M \ln(\rho_0/\ell) \sim M \ln M$ (when $\rho_0 \propto M$ or solved self-consistently for $\rho_1$), NOT $M$ and NOT $M/\ln M$.
  - (c) Steady-feeding mark interval at one place goes as $M^2 / (\Gamma_\infty a^2)$ if a fixed far rate $\Gamma_\infty$ is shared across the shell's $\propto M^2$ places, or as $M/a$ if $\Gamma_{\text{place}}$ is fixed per place.
  - (d) Gap $e$-folding time $1/(2\kappa) = 2M$ (or $1/\kappa = 4M$) gives $B \propto M/a$ with $\beta = 2$ (for $2M/a$) or $\beta = 4$ (for $4M/a$), giving $c = 1$ ($a = 2.00\,\ell_P$) or $c = 1/2$ ($a = 1.414\,\ell_P$).
  - (e) Multiplying by a day ($30$) or frame ($120$) scales $\beta$ by $30$ or $120$, shrinking $c$ by $30$ or $120$ and $a$ by $\sqrt{30}$ or $\sqrt{120}$, far below `CRY-582`'s bound.
  - (f) Product (places across shell) $\times$ (ticks per place) $= (\Delta s / \ell) \cdot (1/N) \approx 4M/\ell$ cancels $\Delta s$ at leading order, giving $\beta = 8/\sqrt{3}$; setting $B$ equal to this product at $\rho_1$ forces $\Delta n = B/(B-1) \to 1$ (one place thick!), yet still requires choosing the reference scale (the proper link $\ell$ vs coordinate step, and `1/N` vs `psi^2/N`).
- **P2 (Is any candidate forced without choice?):** No single candidate is uniquely forced by the two rules alone without choosing *which* clock interval defines the counting window $B$ (place crossing at $s=\ell$, link crossing, $e$-folding time $1/\kappa$ vs $1/(2\kappa)$, or day/frame multiple).
- **P3 (Self-consistent shell):** Solving $B(\rho) = 1/(1 - u(\rho))$ or $B(\rho) = 4M/\ell$ fixes $B \propto M/a$ only when a local length scale ($s = \ell$) is held fixed; a purely $\rho$-dependent rule $B(\rho) = 1/N(\rho)$ cannot simultaneously determine both $B$ and $\rho_1$ because $u(\rho_1) = 1 - 2/B$ makes $1/N(\rho_1) = B - 1$ identically.
