# Lab Notes — J2 `MatterThatMarks`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find Brillouin bounce mark capacity shutoff` -> 4 records (`CRY-591` run 1646 marking rate `2 nu N/pi`; `CRY-1306` Batch 19 `DoesMarkingMatterBounce`).
2. `.venv/bin/python scripts/seen.py Brillouin bounce entanglement dephasing capacity` -> 0 lines.

## Goal
Extend Batch 19 `B5` (`DoesMarkingMatterBounce`, 1D chain `H = {N(y), W}/2`, `M = 120`, `m = 0.8`) by explicitly separating:
1. **Unitary S7 pure phase-loss entanglement** (`H_tot = H_sys x I + V_int(y) P_strong x sigma_x^(reg)` with degenerate register levels `Delta E_reg = 0`): tests whether losing phase coherence across S7's wall register stops Brillouin turn-back when energy is strictly conserved in the reduced system.
2. **Energy-absorbing mark register** (`Delta E_reg > 0` transition at strong field `u > 0.2`, or radiative cooling `gamma_rad`): tests inelastic transfer `E_sys -> E_reg` lowering `N_turn = E_sys / (pi - m)` deeper toward `rho_1`.
3. **Two-walker contact sweep (`U in {0, 0.25, 0.45, 0.75}`) and unequal masses (`m_A = 0.7, m_B = 0.5`)**: tests momentum/energy exchange near the turning wall.
4. **Collisional thermal crowd vs coherent thermal mixture** (`T in {0.05, 0.15, 0.40}` with two-body collisions included): tests whether collisional scattering thermalizes modes across the turnaround barrier.

## Predictions (written BEFORE running `run.py`)
- **P1 (Unitary S7 phase-loss register with degenerate `Delta E_reg = 0`):** Even with strong system-register entanglement (`S_vN > 0.5` bits, reduced purity `< 0.7`), the packet **still bounces back** (`outer_recovery ~ 0.65..0.95`), because degenerate dephasing preserves `<H_sys>` and cannot lower `N_turn = E / (pi - m)` below `N_0 m / (pi - m)`.
- **P2 (Energy-absorbing register `Delta E_reg > 0` / radiative cooling):** Only when marking transfers kinetic energy `delta E > 0` into an excited register or emitted radiation (`<H_sys>` drops by `>= 10-20%`) does `outer_recovery` collapse (`< 0.40`) and the trapped/delayed fraction inside `y_turn + 80` rise sharply.
- **P3 (Two-body collision sweep & unequal masses):** Turning on `U` (`0 -> 0.75`) increases entanglement `S_A = S_vN(rho_A)` from `0` to `> 0.5` and transfers energy between `A` and `B`, reducing the energy-losing partner's recovery monotonically (`rec < 0.55` at `U >= 0.45`).
- **P4 (Collisional thermal crowd):** Uncoupled thermal modes maintain high return (`0.78..0.92`); adding collisional exchange smears return times and traps a larger low-energy tail when `E_A` drops near `m`, though total `E_A + E_B` remains conserved without external emission.
