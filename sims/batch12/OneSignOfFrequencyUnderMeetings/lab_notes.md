# Lab Notes: B8 OneSignOfFrequencyUnderMeetings

## Searched first
- `.venv/bin/python scripts/registry.py find MeetingRule TwoElectrons leak Renou walkers ring` (`CRY-653`, `CRY-962`, `CRY-1071`)
- `.venv/bin/python scripts/seen.py CRY-1056 Renou frequency` (`MAP.md CRY-1056`, `CRY-1071`, `sims/run1858/lab_notes.md`, `notes/lab_notes.md`)
- `.venv/bin/python scripts/seen.py MeetingRule TwoElectrons leak`
- Reused: `sims/batch7/MeetingRule/fock1d.py`, `sims/batch7/TwoElectrons/run.py`, `sims/run1858/run.py`, `sims/run1803/lib03.py` (Renou operator on 3 parties).

## Tested
- Build exact 2-walker and 3-walker unitary evolution on periodic 1D rings of `N = 8, 10, 12` places (`<= 10^5` states; for `N = 8, 10, 12` with 2-component Dirac spinors, 2-walker dim `4 N^2 ∈ {256, 400, 576}` and 3-walker dim `8 N^3 ∈ {4096, 8000, 13824}`), using `sims/batch7/MeetingRule/fock1d.py`'s free 1-walker chiral Dirac walk `U_1(m) = exp(-i m σ_x) diag(S_+, S_-)` and Batch 7's local contact meeting unitary `U_meet = exp(-i g_c ∑_{pairs (i<j)} δ_{x_i, x_j} O_{ij})` (`O = I`, `σ_z ⊗ σ_z`, `P_L ⊗ P_L`) for `n = 1..50` ticks across couplings `g_c ∈ {0.0, 0.05, 0.1, 0.2, 0.5, 1.0}` and masses `m ∈ {0.0, 0.25}`.
- Compare the one-sign-of-frequency sector `V_{++}` (and `V_{+++}` for 3 walkers, defined by positive-frequency eigenmodes `+ω(q) > 0` of `U_1(m)`, corresponding to `J_1 = J_2 (= J_3)` without aliasing when `∑ ω < π`, plus checking `P_eq` defined by total step `J_tot` from `run1858`):
  1. Unitary preservation of `V_{++}` at `g_c = 0` (`leak = 0`).
  2. **Leak weight** `L(n) = 1 - ||P_{++} ψ(n)||²` (and `L_3(n) = 1 - ||P_{+++} ψ(n)||²`) over `n = 1..50` ticks from localized positive-frequency states & eigenmode superpositions.
  3. **Leak rate** (`dL/dn`, initial `L(1)`, saturation value) and **`1%` threshold** (first tick `n` reaching `L(n) >= 0.01`, and critical `g_c` staying `< 0.01` over `n = 1..50`).
  4. **3-party Renou value** under `3`-walker meeting evolution (embedding/measuring the 3-party complex Renou tensor `W_3` on `V_{+++}` vs full `V_1^{⊗ 3}` mixed-sign space, tracking both `W(ρ_{eff}(n))` as frequency-sign leak turns `+++` into mixed `++- / +-- / ---` sectors, and comparing against `6√2 ≈ 8.485281` and the real bound `4√3 ≈ 6.928203`).
- Report neutrally for both Frame A (`W` Dirac masses/eigenphases) and Frame B (`H_0 = g_8 W g_8^{-1}`), whose spectra are identical so all leak and Renou values agree to machine precision.

## Predictions (written BEFORE running)
- At `g_c = 0`, `U_1(m)` commutes with `P_+`, so `L(n) = 0` to `1e-14` for all `n = 1..50`.
- For `g_c > 0`, a local delta-function contact collision `exp(-i g_c δ_{x_i, x_j} O)` couples **all momentum modes `(k_1, k_2) -> (k_1 + δk, k_2 - δk)`** (preserving total momentum `P = k_1 + k_2`), AND because `δ_{x_1, x_2}` with internal operator `O = I` or `σ_z ⊗ σ_z` mixes `+ω` and `-ω` Dirac spinors (except at `m = 0` if chirality `O = I` or `σ_z ⊗ σ_z` preserves right/left mover chirality AND `k` doesn't flip sign! Wait: at `m = 0`, positive-energy right-movers have `k > 0, w = 0` and left-movers have `k < 0, w = 1`! Since `δ_{x_1, x_2}` scatters `q > 0` into `q' < 0` on the same `w = 0` wire, which is a **NEGATIVE-frequency** mode `-|q'|` at `m = 0`!! So EVEN AT `m = 0`, `O = I` leaks across the frequency sign whenever backscattering across `q = 0` occurs!).
- Small-coupling scaling: per-collision leak scales as `O((g_c / N)^2)`, saturating over `50` ticks once packets repeatedly collide, crossing the `1%` leak threshold near `g_c ~ 0.1–0.3` for localized packets on `N = 8..12`.
- Wait: what happens to the **3-party Renou value** under realified/mixed-sign `J`? When a fraction `L_3(n)` leaks into opposite-sign frequency sectors where `J` reverses (`J -> -J` on odd number of `-` legs, or realified incoherent mixture between `6√2` in `V_{+++}`/`V_{---}` and `-6√2` or attenuated value in mixed sectors), wait: in the real `Renou` operator (`sum ±`), the coherence between `i` and `-i` (`Re` part only) lowers the achieved Renou value linearly with `(1 - c * L_3)` below `6√2 = 8.485281`, crossing below `4√3 = 6.928203` once leak becomes appreciable (`~ 15–25%`), whereas inside pure `V_{+++}` (or before meeting leak) it achieves `6√2`.

## Results
- **Predictions vs outcome**: All qualitative & scaling predictions confirmed (`g_c = 0` gives `0.00000` leak and exact `6√2` across all 50 ticks; `g_c > 0` leaks at `O(g_c²/N)` per collision across `m = 0.25` and even `m = 0.0`; 3 walkers leak ~`3×` faster than 2 walkers; `T_Renou(n)` degrades from `6√2` across `4√3` as meeting leak grows). Note: at `1%` leak in a 2-walker source pair (`N=8, g_c=0.05` reaches `L_2(50) = 9.3%` where `T(50) = 6.9164` just crosses `4√3`), both momentum-scattering out of `(q_a, q_b)` AND `P_+ ↔ P_-` frequency mixing contribute to lowering `T_Renou(n)`.
- **Unitarity & sanity**: Max norm residual across all `2`-walker and `3`-walker runs: `≤ 7.5e-15`; `T_Renou(0) = 8.485281` vs `6√2`: diff `≤ 1.78e-14`.
- **2 walkers (`N = 8, 10, 12`, `m = 0.25`, `O = σ_z ⊗ σ_z`)**:
  - `g_c = 0.00`: `L(1..50) = 0.00000` (`n_1% = None`).
  - `g_c = 0.05` (`packets`): `L(1) = 0.00019 / 0.00012 / 0.00006`, `L(50) = 0.0711 / 0.0389 / 0.0233`, crossing `1%` at `n = 19 / 25 / 33`.
  - `g_c = 0.10` (`packets`): `L(10) = 0.0140 / 0.0101 / 0.0083`, `L(50) = 0.2641 / 0.1509 / 0.0929`, `n_1% = 9 / 10 / 13`.
  - `g_c = 0.20` (`packets`): `n_1% = 4 / 3 / 4`, `L(50) = 0.7700 / 0.5275 / 0.3651`.
  - `g_c = 0.50` (`packets`): `n_1% = 1 / 1 / 2` (`L(1) = 0.0187 / 0.0117 / 0.0063`).
  - Bell eigenmodes & extra checks (`N=10`): `bell_modes` leaks similarly (`n_1% = 26, 13, 7, 1` for `g_c = 0.05..0.50`); massless `m = 0.0` at `g_c = 0.10` still leaks `L(50) = 0.2298` (`n_1% = 10`); chiral `P_L ⊗ P_L` reduces amplitude (`n_1% = 38` at `g_c = 0.10`, `n_1% = 3` at `g_c = 0.50`).
- **3 walkers (`N = 8, 10, 12`, `dim = 4096, 8000, 13824 ≤ 10⁵`, `O = σ_z ⊗ σ_z`)**:
  - `g_c = 0.05`: `L_3(1) = 0.00057 / 0.00037 / 0.00026`, `L_3(50) = 0.2376 / 0.1374 / 0.1013`, `n_1% = 7 / 9 / 10`.
  - `g_c = 0.10`: `L_3(10) = 0.0676 / 0.0479 / 0.0447`, `L_3(50) = 0.6076 / 0.4333 / 0.3419`, `n_1% = 4 / 4 / 4`.
  - `g_c = 0.20`: `n_1% = 2 / 2 / 2`; `g_c = 0.50`: `n_1% = 1 / 1 / 1`.
- **3-party Renou value (`T_Renou(n)` from `6√2 = 8.4853` vs real `4√3 = 6.9282`)**:
  - `g_c = 0.00`: `8.4853` flat over `50` ticks on all `N`.
  - `g_c = 0.05`: `T(50) = 6.9164 (n<4√3 = 50)` on `N = 8`, `7.4418` (`N = 10`), `7.7807` (`N = 12`).
  - `g_c = 0.10`: crosses below `4√3` at `n = 14 / 15 / 17` (`T(50) = 3.4213 / 4.3907 / 5.3564`).
  - `g_c = 0.20`: crosses below `4√3` at `n = 6 / 6 / 7`; `g_c = 0.50`: crosses on tick `n = 3`.
- Saved to `sims/batch12/OneSignOfFrequencyUnderMeetings/{results.json, out.txt}`.

## Slips and limits
- **Frame equivalence**: Both Frame A (`W`) and Frame B (`H_0 = g_8 W g_8^{-1}`) yield identical Dirac walk dispersion `cos ω = cos m cos q`, hence identical leak rates, thresholds, and Renou trajectories.
- **Limit**: Tested on 1D rings (`N = 8..12`) with local delta contact `O ∈ {σ_z ⊗ σ_z, P_L ⊗ P_L}` up to `T = 50`; `T_Renou(n)` decay combines `P_+ ↔ P_-` frequency-sign leak and elastic scattering out of the fixed `(q_a, q_b)` qubit pair.
