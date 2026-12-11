# Lab Notes — J6 `FullBallOrShell`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find Brillouin bounce mark capacity shutoff` -> `CRY-1302` / Batch 19 `FullPlacesWithWholeCounts` (`L=20, 22`, `B=30`: `pass_on` builds filled solid ball `n_full ~ M^2.04` vs `n_shell ~ M^1.63`).
2. `S6` (`sims/batch20/EntropyFromThePair`) established `S_ent = sum H(omega)` and the `0 < omega < 1` boundary area law (`c_0` per mode).

## Goal
Directly test **"Does a filled full ball hide its entropy in the interior, or does all entanglement sit on the shell `0 < omega < 1`?"** on a 3D BCC lattice (`L = 24`, `B = 30`, sweep `S in {20, 40, 80, 140, 220, 320}`):
1. Compare `pass_on` vs `refuse` (`p_hop = 1` harmonic and `p_hop = N(x)` clock-slowed).
2. Partition lattice sites into **full interior** (`omega = 1`, `alpha = 0`), **full boundary shell** (sites with `u >= 1 - 2/B` having `>= 1` unsaturated neighbor), **active transition shell** (`0 < alpha, omega < 1` where `u > 0.25`), and **outer halo**.
3. Compute Hinge entanglement entropy `S_ent = sum_x H(omega(x))` (`H(omega) = -omega ln omega - alpha ln alpha`, S1/S6) separately over the full interior (`omega = 1`), near-full boundary band (`0.8 <= omega < 1`), transition shell, and whole exterior.

## Predictions (written BEFORE running `run.py`)
- **P1 (`pass_on` solid ball interior has ZERO Hinge entanglement):** Inside any `pass_on` filled ball where sites reach `omega(x) = 1` (`alpha(x) = 0`), the local reduced state `diag(0, 1)` is **pure** (`H(1) = 0` identically!), so the growing interior volume `n_full ~ M^2..M^3` contributes **0 bits** of pair-across-the-wall entanglement (`S_int = 0`)! All `B * n_full` interior bits sit in a product state unless another degree of freedom holds hidden correlations.
- **P2 (All Hinge entanglement sits on the transition shell `0 < omega < 1`):** `S_ent(shell)` scales with the **surface shell size (`n_shell`, area law `~ M^2` in continuum, sub-cubic in finite box)** rather than interior `n_full` volume, while the ratio `S_ent(shell) / n_shell` stays `O(1)` per shell site!
- **P3 (Far `1/r^2` exterior halo tail):** Because `u = M/(2r) -> H(1/2 + u/2) = ln 2 - u^2/2 + ...`, on a finite lattice each vacuum site (`u = 0`) already carries maximum single-mode pair entropy `H(1/2) = ln 2` unless regulated by UV mass / difference `H(1/2) - H(omega)`! So computing **excess deficit / boundary entropy gradient `sum (ln 2 - H(omega))` vs boundary-band `sum_{0<alpha<=0.5} H(omega)`** cleanly separates the local near-horizon shell from the flat vacuum background!
