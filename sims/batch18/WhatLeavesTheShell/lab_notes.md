# Lab notes — B7 `WhatLeavesTheShell`

**Spine section:** `The limit u to 1`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) 3D BCC lattice ($L = 24$, $2 \times 24^3 = 27{,}648$ vertices) with capacity $B$ and `CRY-775` scattering (`B4`); (2) clock slowing $N = (B-Q)/Q$ with $N \ge 1/(B-1)$ on the nearly-full shell; (3) isolated shell relaxation vs steady-fed shell.

## Searched first
- `.venv/bin/python scripts/registry.py find "Hawking" "power"`: returned `BOT-009`, `BOT-013`, `BOT-056`, `BOT-096`, `BOT-100`, `QUA-019`, `QUA-022`, `QUA-124`.
- `.venv/bin/python scripts/seen.py "outward flux" "steady state"`: 0 hits.
- `SPINE-INDEX.md` block `The limit u to 1`: `CRY-739`, `CRY-791`, `CRY-1232`, `CRY-1233`.
- Checked `ls sims/batch18/WhatLeavesTheShell` and `notes/batch18/WhatLeavesTheShell.md` free.

## What is tested and why
On the shell of B4, $N \ge 1/(B-1) > 0$, so walkers there are not frozen (`N > 0`) and can leave. For masses $M \in \{2, 4, 6, 8\}$ in lattice units (with both fixed $B = 30$ and $B = \beta M/a$), we measure:
1. Outward flux $\Phi_{\text{out}}(t)$ across a far detector sphere ($r = 9$) for (a) the steady-state fed shell of B4, and (b) an isolated nearly-full shell after feeding stops (testing both permanent `P4` core marks and transient diffusing excess).
2. Dependence of any outward flux on $M$ (against Hawking's $1/M^2$, `known, from memory`).
3. FFT power spectrum of the far flux record $\Phi_{\text{out}}(t)$ (thermal Planckian vs DC/diffusive).

## Predictions (written BEFORE running)
- **P1 (Steady state without vacuum pair creation):** With `P4` ("a mark is never undone"), an isolated shell with permanent core marks emits **zero** steady-state outward flux ($\Phi_{\text{out}} \to 0$) once the initial field relaxes; when steadily fed from a central source, the far flux simply equals the fed rate $\Phi_{\text{fed}}$ (DC constant, zero thermal AC spectrum).
- **P2 (Transient leak when feeding stops):** If the shell's excess walkers are free to diffuse away at rate $N_{\text{shell}} = 1/(B-1)$ (`slow_all` or `slow_link_min`), the transient outward flux at $t=1..100$ scales as $N_{\text{shell}} \times (\text{shell area}) \propto \frac{1}{B} M^2$ (`M^2` at fixed $B$, `M^1` at $B \propto M$) — NOT Hawking's $1/M^2$ — and decays cleanly to zero with a monotonic non-thermal spectrum!
- **P3 (Stability & missing rule):** Small dark objects are **stable** in this framework (they do not evaporate by Hawking radiation). Getting $1/M^2$ thermal emission requires adding a rule absent from the model: `1 -> 0` unmarking / pair splitting at the shell with Planckian mode weights at temperature $T \propto 1/M$.
