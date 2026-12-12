# Run 2278: Pauli from the hop (two-walker exchange phase on hop8 vs full step)

Explore mode, one round. Question: exchange two identical walkers by a sequence of hops (carrying each walker half-way round the other via `C4y` half-turns, or along closed BCC loops and momentum circles); compute the phase the two-walker state picks up from the hop's one-sided turns (`hop8`, without `S8`), against the same path with the full step (`V_L`, `W16`, with `S8`).

## Searched first
- `python3 scripts/registry.py find pauli exchange antisymmetry hop`
- `python3 scripts/registry.py find spinor full turn exchange`
- `python3 scripts/seen.py pauli exchange antisymmetry hop`
- `python3 scripts/seen.py spinor full turn exchange`

On file:
- `CRY-785` (`Physics/SpaceTime/PauliWithOneHand.lean`, run 1764): in Lean, `SWAP = kS * kF` (`exchange_sign_is_minus_second_factor`), where every hop `F_a` commutes with the second factor `R_b`, while `S8` does not; Pauli sign `-1` requires projecting/agreeing on the second factor (`(R_z tensor R_z) psi = -psi`, put in).
- `CRY-953` (run 1808): `V_L` has symmetry `D_4h` about the middle move axis `y`.
- `CRY-NEW-31` (run 2264): single-particle `{a, -a}` inversion does not commute with two-electron repulsion `G_12`.
- `CRY-NEW-33` (run 2265, `physics.spin.quarter_turn_audit`): `C4y` is the unique commuting cubic axis (`< 1e-15`); on `hop8` alone (`R_hop = Rev diag(u_L, u_L)`, `u_L = (I_4 + L_y)/sqrt(2)`), `R_hop^4 = -I_8` with spinor eigenphases `{+-pi/4, +-3pi/4}`; with `S8` (`V_L` and `W16`), `D_8^4 = +I_8` and `D_16^4 = +I_16` (left x right spin-1/2, eigenphases `{0, +-pi/2, pi}`); spin-statistics remains `borrowed` in `law_pauli_antisymmetry`.

New here: direct two-walker exchange phase computation under half-turn transport `U_half = R^2 tensor R^2` and full internal exchange `E_y = SWAP_int (R^2 tensor R^2)` across all eigenstates of `hop8`, `V_L`, and `W16`; real-space BCC link-projector closed loops (`H_link` vs `V_link`); momentum-space Berry/Wilczek-Zee holonomy on `hop8` vs `V_L`; and a concrete proposal (not applied) for `law_pauli_antisymmetry` in `physics.config`.

## Definitions (put in for this run)
- Two identical walkers at antipodal points `r_1 = (+R, 0, 0)` and `r_2 = (-R, 0, 0)` in the `xz`-plane are exchanged by carrying each half-way round the `y`-axis (two `C4y` quarter-turns each):
  - Internal transport operator: `U_half(R) = R^2 tensor R^2`.
  - Full exchange with internal-index swap: `E_y(R) = SWAP_int @ (R^2 tensor R^2)`.
  - Tested on:
    1. `hop8` (8x8 without `S8`): `R = R_hop`, `R_hop^2 = diag(L_y, L_y)` (since `Rev diag(u_L, u_L)` squares to `diag(u_L^2, u_L^2)` and `u_L^2 = L_y`).
    2. `V_L` (8x8 with `S8`): `R = D_8`, `D_8^2 = diag(-L_y R_x, -L_y R_x)` (or wait: `u_L^2 v_R^2 = L_y (-R_x) = -L_y R_x`).
    3. `W16` (16x16 with `S8`): `R = D_16 = diag(D_8, T1 D_8 T1^T)`.
- Real-space BCC link decomposition: `hop8(q) = sum_{d in {+-1}^3} H_link(d) e^{i q.d}` and `V_L(q) = sum_d V_link(d) e^{i q.d}` with `V_link(d) = H_link(d) @ S8`, evaluated around closed `xz`-plane BCC loops (4-step and 8-step) and semicircle paths.
- Momentum-space Berry/Wilczek-Zee loop: parallel transport of the positive-frequency eigenspace of `hop8(q)` vs `V_L(q)` around the `q_y = 0` circle `q(t) = r_q (cos theta_t, 0, sin theta_t)` (`r_q = 0.2`, `N = 128` steps).

## Predictions (written before running)
1. **Two-walker half-turn transport `U_half = R^2 tensor R^2`:**
   - On `hop8`, EVERY identical-state pair `|u> tensor |u>` (for all 8 eigenstates of `R_hop`) picks up phase **`-1`** (`<u tensor u | U_half | u tensor u> = -1`), because `R_hop^2` has eigenvalues `{+i, -i}` so `(+-i)^2 = -1`.
   - On `V_L` and `W16` (with `S8`), EVERY identical-state pair `|v> tensor |v>` picks up phase **`+1`** (`<v tensor v | U_half | v tensor v> = +1`), because `D_8^2` and `D_16^2` have eigenvalues `{+1, -1}` so `(+-1)^2 = +1`.
2. **Mixed-eigenstate pairs and full exchange `E_y = SWAP_int @ U_half`:**
   - On `hop8`, opposite-eigenphase pairs `|u_+> tensor |u_->` get `U_half = +1`; under `E_y = SWAP_int @ U_half`, the symmetric combinations `|++>`, `|-->`, and singlet `(|+-> - |-+>)/sqrt(2)` have eigenvalue **`-1`**, while the `m = 0` triplet `(|+-> + |-+>)/sqrt(2)` has **`+1`** (splitting `hop8` pairs into 36 antisymmetric `-1` vs 28 symmetric `+1` states, or per `2`-state spinor pair `3` vs `1`? Wait: on an 8-dim space, symmetric subspace has dim `8*9/2 = 36`? Actually on `|u_+> tensor |u_->` `U_half = +1` so `SWAP` gives `+1` on symmetric `|+-> + |-+>` (`4*4 = 16` states) and `-1` on antisymmetric `|+-> - |-+>` (`16` states); on same-sign subspaces `|++>` and `|-->` (`16 + 16 = 32` states), `U_half = -1`, so `SWAP` gives `-1` on symmetric (`10 + 10 = 20`) and `+1` on antisymmetric (`6 + 6 = 12`), total `-1: 36` and `+1: 28`!).
   - On `V_L`, `U_half` is `+1` on `|++>, |-->` and `-1` on `|+->, |-+>`!
3. **Momentum-space Berry loop & real-space link products:**
   - On the `q_y = 0` circle, `hop8` positive-energy modes (`cos omega` / `cos 2 theta`) will show non-trivial Berry holonomy (`-1` on the Weyl/Dirac spin-1/2 band) while `V_L` is tested honestly for what holonomy it gives.
   - Real-space single-link projector products `prod H_link(d)` around a closed loop may contract (`||prod|| < 1`) or vanish because `P_a^{+-}` are rank-2 projectors (`(I +- i L_a)/2`), reported plainly.

## Results (`out.txt`, `results.json`, < 1 s)
1. **Commuting `C4y` half-turn exchange `U_half = R^2 tensor R^2` and `E_y = SWAP_int @ U_half`:**
   - Commutation errors: `hop8 = 2.22e-16`, `V_L = 4.44e-16`, `W16 = 4.44e-16`.
   - `hop8` (`dim = 8`, `R_hop^4 = -I_8`, err `4.44e-16`):
     - Every identical-state pair `|u> tensor |u>` (all 8 eigenstates) gives `<u,u | U_half | u,u> = -1.000000` (`max_im = 6.08e-32`).
     - All eigenstate pairs take values in `{-1, +1}`; `E_y` has `-1` on 36 states and `+1` on 28 states.
   - `V_L` (`dim = 8`, `D_8^4 = +I_8`, err `8.88e-16`):
     - Every identical-state pair `|v> tensor |v>` gives `<v,v | U_half | v,v> = +1.000000` (`max_im = 4.93e-32`).
     - `E_y` has `-1` on 28 states and `+1` on 36 states.
   - `W16` (`dim = 16`, `D_16^4 = +I_16`, err `1.11e-15`):
     - Every identical-state pair `|w> tensor |w>` gives `<w,w | U_half | w,w> = +1.000000` (`max_im = 5.55e-17`).
     - `E_y` has `-1` on 120 states and `+1` on 136 states.
2. **Real-space BCC link-projector closed loops (`H_link` vs `V_link`):**
   - Fourier reconstruction errors: `hop8 = 5.72e-17`, `V_L = 1.14e-16`.
   - 4-step `xz`-plane loop: `hop8` has `norm = 0.08839`, 2 nonzero eigenvalues of magnitude `0.0625` (`1/16`), **both with phase `pi` (`-1`)**; `V_L` has `norm = 0.05413`, 3 nonzero eigenvalues (`0.0101, 0.0194, 0.0194`) with phases `0, +-0.913 pi`.
   - 8-step `xz`-plane loop: `hop8` vanishes identically (`norm = 0`, orthogonal projectors annihilate the path); `V_L` contracts to `norm = 0.00109` with phases `0, +-0.174 pi`.
3. **Momentum-space Berry / Wilczek-Zee holonomy (`q_y = 0` circle, `r_q = 0.2`, `N = 128`):**
   - `hop8` positive-frequency 4D band: all 4 eigenphases equal `pi` (`[-1.0, -1.0, +1.0, +1.0] * pi`), i.e., **holonomy `-I_4` (`-1` on all modes)**.
   - `V_L` positive-frequency 3D band: eigenphases `[-0.997478, 0.0, +0.997478] * pi` (two modes near `pi`, `omega` mode near `0`); isolated `omega`-branch holonomy phase is `+0.022054 * pi` (`~ +1`).

## Verdicts
1. **Half-turn exchange (`U_half`):** **HELD** (`-1` for all 8 eigenstates on `hop8`, `+1` for all 8/16 on `V_L` and `W16`).
2. **Mixed-state / `E_y` counts:** **HELD** (`hop8` gives 36 `-1` and 28 `+1`; `V_L` reverses to 28 `-1` and 36 `+1`).
3. **Berry holonomy & real-space link loops:** **HELD** (`hop8` positive-frequency band gives exact `-I_4` holonomy; `V_L` `omega` branch gives `+0.022 pi ~ +1`; real-space link-projector products contract strongly and annihilate on the 8-step `hop8` loop).

## Computed vs Reading, and Proposed Config Change (NOT applied)
- **Computed:** `R_hop^2 tensor R_hop^2 = -1` on every identical-state pair `|u> tensor |u>` of `hop8`; `D_8^2 tensor D_8^2 = +1` and `D_16^2 tensor D_16^2 = +1` on `V_L` and `W16`; `hop8` 4D positive-frequency Berry holonomy `-I_4`; real-space link-projector loop norms and phases.
- **Reading:** identifying two-walker physical exchange with simultaneous `C4y` half-turn transport `R^2 tensor R^2` (without two-body dynamical propagation on the net); projecting/fixing the second factor `R_a` (`CRY-785`) so `S8` does not restore `+1`; extending from identical-eigenstate transport to general antisymmetric multi-walker wavefunctions.
- **Proposed change to `law_pauli_antisymmetry` in `physics.config` (not applied):**
  Keep `law_pauli_antisymmetry` as `kind='borrowed'` for full-step (`V_L`/`W16`) and many-body exchange antisymmetry, OR split out a `found` hop-level sub-entry (`hop8` identical-state half-turn exchange `-1`, `test_hop_exchange.test_half_turn_exchange_hop_vs_full`), while keeping full-step multi-walker swap antisymmetry `borrowed` because `S8` couples the right quaternion factor `R_x` to restore `D_8^2 tensor D_8^2 = +1` and second-factor agreement (`CRY-785`) remains put in.

## Slips and limits
- No execution slips; restricted to `C4y` half-turn transport, free `hop8`/`V_L`/`W16` without interaction potential, and single `r_q = 0.2` Berry circle.
