# Lab notes — B4 `CanAPlaceBecomeFull`

**Spine section:** `The limit u to 1`  
**Frame:** neutral  
**Put-ins (count: 4):** (1) 3D BCC lattice ($2 L^3$ vertices, $L = 16$, $8$ links/vertex) with place capacity $B$, (2) `CRY-775` scattering rule on links, (3) marking rule `(f)` (Batch 17 universal $0 \to 1$) and Batch 16 arrival-marking rule (proportional to $\alpha$), (4) cap rule at $Q = B$ (refuse / reflect / pass on) and clock slowing $N = (B - Q)/Q$.

## Searched first
- `.venv/bin/python scripts/registry.py find "full place" "cap"`: returned `BOT-203`, `BOT-327`, `CRY-464` (top-down, demoted), `CRY-280`.
- `.venv/bin/python scripts/seen.py "can a place become full" "marking rule"`: 0 hits.
- `SPINE-INDEX.md` block `The limit u to 1`: `CRY-739`, `CRY-791`, `CRY-1232`, `CRY-1233`.
- Checked `ls sims/batch18/CanAPlaceBecomeFull` and `notes/batch18/CanAPlaceBecomeFull.md` free.

## What is tested and why
Lean (`VeryDarkNotBlackFixed`, `VeryDarkBridgeFixed`) proves that $N = 0 \iff Q = B$ and $N \ge 1/(B-1)$ if $Q < B$, and that the far fall time diverges logarithmically for the smooth profile. It does NOT prove whether the discrete lattice dynamics can fill a place ($Q = B$) in finitely many ticks, or whether no place starts full is implied by the empty start. Here we simulate the 3D BCC lattice (`2 x 16^3 = 8192` vertices) with capacity $B = 30$ (and $B = 60$), testing:
- Both Batch 17 rule `(f)` and Batch 16 arrival-marking rule,
- All 3 cap versions at $Q = B$ (`refuse`, `reflect`, `pass_on`),
- Both **un-slowed** dynamics and **clock-slowed** dynamics (where arrival/marking rate at a place is proportional to $N = (B-Q)/Q$), in both continuous mean-field counts and discrete integer walker counts,
- Empty start ($\alpha = 1$, $Q = 0$ everywhere) vs vacuum start ($Q = B/2$), and growth of shell radius and marks vs total active mass $M$ when fed steadily from far.

Every statement distinguishes `[lattice dynamics]` (these simulations) from `[whole counts]` and `[smooth profile]`.

## Predictions (written BEFORE running)
- **P1 (Can a place reach $Q = B$ in finite ticks?):**
  - **Un-slowed Batch 17 `(f)`:** **Yes** — a fixed non-zero marking rate $\lambda$ per tick adds $\lambda$ per tick regardless of $Q$, reaching $Q = B$ in finite ticks $\approx (B - Q_0)/\lambda$ under all 3 caps. (Un-slowed Batch 16 arrival-marking $\Delta Q = \lambda \alpha$ slows exponentially $\propto (1-\lambda/B)^t$ in continuous mean field, never hitting $B$, while discrete integer jumps hit $B$ at mean wait $\sim B/\lambda$.)
  - **Clock-slowed continuous dynamics ($\Delta Q \propto N = (B-Q)/Q$):** **No** — for $0 < \lambda \le Q_0 < B$, $B - Q_{t+1} = (B - Q_t)(1 - \lambda/Q_t) > 0$ strictly for all $t$, approaching $B$ **exponentially** as $(1 - \lambda/B)^t$ under Batch 17 `(f)` (and as **$1/t$** under clock-slowed Batch 16 arrival-marking $\Delta Q \propto N \alpha = (B-Q)^2/(BQ)$).
  - **Clock-slowed discrete integer jumps:** Even when jump probability scales as $p = \lambda N$, at $Q = B - 1$ we have $p = \lambda/(B-1) > 0$, so a whole $+1$ jump reaches $Q = B$ in finite ticks (geometric wait $\sim B/\lambda$) UNLESS the clock rule enforces $1/N = B-1$ ticks *before* a mark commits or a cap forbids $Q = B$.
  - When $Q = B$ is reached, $N = 0$: nothing leaves a full place under clock-slowed hopping (`refuse`/`reflect` freezes the site; `pass_on` forwards arriving excess to neighbours without changing $Q=B$).
- **P2 (Empty start $\alpha = 1$, $Q = 0$):** Because $Q_0 = 0 < B$ everywhere at the empty start, "no place starts full" IS implied by $\alpha = 1$ (since $B \ge 1$), and under clock-slowed continuous dynamics `Q_t < B` is preserved as an invariant for all $t \ge 0$ (requires $0 < \lambda \le Q_0$ or $Q_1 \le \lambda < B$ on the first step from $0$, where $N$ at $Q=0$ is undefined/unbounded until $Q \ge 1$).
- **P3 (Shape & growth under steady feeding from far):** Feeding walkers inward from the boundary against a central marking sink/source builds a nearly-full central src/python/physics/shell whose radius grows linearly with $M$ ($\rho_{\text{shell}} \approx M/2$ under `pass_on` which conserves far flux!), whereas `refuse`/`reflect` blocks inward flux at full sites unless excess is conserved outside; total marks on the shell of thickness $\Delta r \propto 1$ scale as $M^2$ (surface area), while marks inside the filled ball scale as $M^3$ (or total excess proportional to $M$ when balanced by $1/r$ tail).
