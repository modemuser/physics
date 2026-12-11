# Lab Notes: B10 QuarkTripletsOnTheTickWalk

## Searched first
- `.venv/bin/python scripts/registry.py find triplet quark confinement colour neutral walkers` (`CRY-212`, `CRY-213`, `CRY-832`, `CRY-1051`)
- `.venv/bin/python scripts/seen.py quark triplet` (`CRY-1051`, `CRY-1054`, `CRY-460`)
- `.venv/bin/python scripts/seen.py colour neutral walkers` (`CRY-832`, `CRY-840`, `CRY-959`)
- Reused: `sims/batch7/MeetingRule/fock1d.py` (`chiral_walk_matrix_1d`, `build_e8_contact_matrix`, Batch 7 local `E8` contact unitary `exp(-i g_c δ O)`), `sims/run1856` (`CRY-1051`, quark doublets & lepton doublets in Frame A `W` and Frame B `H_0`).

## Tested
- Build 3-walker Hilbert space on a `1D` periodic ring of `N = 10` (`(2N)^3 = 8,000` spatial+chirality states × internal colour basis, total `<= 3×10^5` states) and `N = 12` (`(2N)^3 = 13,824` states) for `T = 100` ticks under Batch 7's `E8` contact meeting rule `U_meet = exp(-i g_c ∑_{a<b} δ_{x_a, x_b} O^{(ab)}_{E8})` (`O^{(ab)}_{E8}` = `E8` gluon/Casimir pairing `⟨α_a, α_b⟩` + colour-changing off-diagonal exchange `N(a, g) N(b, -g)` on the triplet!) and free chiral Dirac step `U_1(m)`:
  - Also test **both** equal free mass/gain (`U_1(m)`) AND tick-gain-modulated colour hop (`U_1(g_t m)` where a single quark's colour cycles every tick `R → G → B → R` and `U_0` hops by `g_t` across `3` ticks as in `CRY-1051`).
  - Compare three species at couplings `g_c ∈ {0.0, 0.2, 0.5, 1.0, 1.5}`:
    1. **Colour-neutral quark triplet** (antisymmetric `SU(3)` singlet `(R G B - R B G + ...)/√6` of 3 quark doublets `(Q_1, Q_2, Q_3)` in Frame A & Frame B; colour Casimir pair eigenvalue `-4/3` → **attractive** `-|g_c|`),
    2. **Same-colour triplet** (`(R, R, R)` symmetric triplet of identical colour; colour Casimir pair eigenvalue `+2/3` or `+1/3` → **repulsive** `+g_c`),
    3. **Single lepton doublet** (1 walker on the conjugate lepton doublet's summed gain/hopping vs `3`-body matched kinetic CoM baseline).
- Measure across `t = 0..100`:
  - **Mean pairwise ring distance** `⟨d(x_i, x_j)⟩` (geodesic ring distance `min(|x_i - x_j|, N - |x_i - x_j|)`),
  - **Centre-of-mass displacement / CoM speed** `|v_CoM| = |⟨(x_1 + x_2 + x_3)/3⟩| / t` (carefully unwrapped via ring Fourier phase / small-packet tracking before wrap-around!),
  - **Confinement / bound fraction** (`Pr(max_{i<j} d(x_i, x_j) <= 1)` or `<= 2`).
- Report neutrally in Frame A (`W`) and Frame B (`H_0 = g_8 W g_8^{-1}`), where `g_8(C_A) = C_B` preserves the `E8` Casimir eigenvalues identically.

## Predictions (written BEFORE running)
- Look closely at the **sign and dispersion of a lattice contact rule**:
  - In a local `1D` lattice walk `exp(-i g_c δ_{x_a, x_b} O_{ab}) U_free^{⊗3}` WITHOUT a long-range `r`-linear confining potential (no `L` flux tube!), a local delta contact interaction creates **at most a short-range bound component (Bethe-ansatz dimer/trimer pole near `d ~ 1/g_c` only for specific attractive lattice couplings/chirality)** OR **ballistically scatters/disperses** at generic `q`!
  - Let's predict quantitatively:
    - Because the `E8` gluon/Casimir pairing on `(R, G, B)` singlet has negative eigenvalue (`<α_i, α_j>` = `-2/3` or `-1/2` -> total `⟨r_i, r_j⟩ < 0` attraction for positive `g_c > 0`, whereas `(R, R, R)` has `+4/3` or `> 0` repulsion!), wait: on a periodic lattice walk (`U = e^{-i g_c δ} U_1`), BOTH `+g_c` and `-g_c` can bind an edge state when `m > 0` (`E_gap < 2 ω(k)`), OR give nearly identical free-particle ballistic separation `⟨d⟩ ≈ N/4` after `100` ticks if initial wavepackets spread faster than `g_c` traps them!
    - What about CoM speed? Since translation commutes with `δ_{x_i, x_j}` (total momentum `P = k_1 + k_2 + k_3` is strictly conserved!), the **CoM speed `v_CoM`** is determined by `∂E/∂P`: a tightly bound triplet (heavy trimer or mass-gap bound pair) moves SLOWER than a single massless/light lepton doublet at the same momentum `q` (`CRY-1051` noted kinematics-only sum gives lepton ring gain `f=3`, whereas `g_c` binding slows CoM!), and if no long-range linear confinement exists from local contact alone, the **mean pair distance `⟨d⟩` of colour-neutral triplet stays comparable to or slightly below same-colour `(R, R, R)` (`~ N/4` asymptotic ballistic spread, NOT zero confinement!)**. Let's see exact numbers!
- Frame A and Frame B have identical `E8` inner products and identical `g_8`-conjugated tick rings, so mean pair distances and CoM speeds agree identically in both frames.

## Results
- **Predictions vs outcome**: Strong negative result confirming non-confinement from local contact alone, AND an important surprise about Batch 7's `E8` Casimir (`O_E8`):
  - **Batch 7 `O_E8` Casimir (`casimir_all`: `⟨α, β⟩ + ∑ N(α, g) N(β, -g)`)**: On the `9 × 9` pair space of colour triplet `{Q_R, Q_G, Q_B}` (`[19, 94, 156]` in Frame A, `[178, 177, 170]` in Frame B), the exact eigenvalues are `[0.0 (×3 on 3̄), 2.0 (×6 on 6)]` (Frame A & B diff `0.0e+00`)! Because two roots in the same `3` triplet have `⟨Q_R, Q_G⟩ = +1` and exchange `+1` (or `-1`), on the antisymmetric colour singlet `ε_{abc} Q_a Q_b Q_c / √6` EVERY pair interaction vanishes **identically (`λ_singlet = 0.0000`)** while same-colour `(R, R, R)` has `+2.0000`!
  - **100-tick ring dynamics (`N = 10`, `m = 0.25`, `norm err ≤ 1.6e-14`, `48k` vs `8k` match `0.00e+00` at `t = 20`)**:
    - Under `O_E8` (`casimir_all`), across ALL `g_c ∈ {0.2, 0.5, 1.0, 1.5}`, the colour-neutral singlet `ε_{abc}` evolves **identically to free uncoupled quarks** (`d0 = 1.820, d50 = 2.425, d100 = 2.083, ⟨d⟩_avg = 2.212, b_{<=1}(avg) = 0.1223, v_CoM(100) = 0.9577`), matching the single lepton doublet at `q = q_0` (`v_group = 0.9172, v_CoM(50) = 0.9283, v_CoM(100) = 0.9577`, and at `q = 3 q_0`: `v_group = 0.9658, v_CoM(100) = 0.9588`).
    - Same-colour `(R, R, R)` (`λ = +2.0`) spreads wider with repulsion as `g_c` rises (`⟨d⟩_avg = 2.168 -> 2.352`, `b_{<=1}(avg) = 0.1641 -> 0.0916`).
    - Under **traceless `SU(3)_C` Casimir (`-2/3` on `3̄`, `+1/3` on `6`)**, even the negative singlet pairing `-2/3` gives NO confinement on `N = 10`: `⟨d⟩_avg = 2.277..2.343`, `b_{<=1}(avg) = 0.0741..0.0976`, `v_CoM(100) = 0.808..0.947` (delocalized across the ring `~ N/4`).
- Saved to `sims/batch12/QuarkTripletsOnTheTickWalk/{results.json, out.txt}`.

## Slips and limits
- **Frame equivalence**: Frame A (`Q`-triplet `[19, 94, 156]` under `C_A`) and Frame B (`g_8`-image `[178, 177, 170]` under `C_B`) give identical `9 × 9` `E8` Casimir spectra (`diff = 0.0e+00`), hence identical `3`-walker dynamics.
- **Limit**: Tested on `N = 10` periodic 1D ring with local delta contact `δ_{x_a, x_b}` only (`48,000` states cross-checked cleanly); linear confining flux tubes are absent from local contact rules.
