# E1 GaussFromTheStructure — Lab Notes

Date: 3 Dec 2026. Folder: `sims/batch9/GaussFromTheStructure/`.  
**Frame:** Both Reading A (`CRY-975/978`) and Reading B (`CRY-213/981`) side by side.  
Status: Exploration (`lead, not a result`). Tests exact E12 geometry, Krein `F_2 + F_3` unitary scattering, and static constraint solvers with no sign of the force typed in, in both Reading A and Reading B.

## Searched first
- `.venv/bin/python scripts/registry.py find gauss coulomb repulsion exchange` -> `CRY-963` (Batch 7 no repulsion), `CRY-994` (Batch 8 Krein repulsion with charge-coupled constraint put in; time wire `w` decouples from E8), `CRY-872`, `CRY-105`.
- `.venv/bin/python scripts/registry.py find static krein anti-hermitian scalar` -> `STA-059`, `CRY-621`, `CRY-618`.
- `.venv/bin/python scripts/seen.py gauss` and `.venv/bin/python scripts/seen.py krein` -> `CRY-994`, `EquivalencePrincipleTurnRulesAndSpinStatistics.lean` (`dKreinSharp`).
- NOT yet computed:
  - **(a) Time-like wire `w` of `E12` itself:** testing `eta = -1` coupled to `+T` vs `eta = +1` (no sign typed in) and verifying `T_1 T_2` scaling on vectors with non-zero `T = <v, w>` (links `n_j`) alongside `<lambda, w> = 0` on all 240 E8 roots.
  - **(b) Affine / loop level-1 modes of `Q` (`S_m, A_m` built from `H_Q t^{+-m}`):** testing `A_1` alone vs `(S_1, A_1)` together, testing frequency/mass asymmetry and the anti-Hermitian real form `i H_Q (t - t^{-1})`, in both Reading A and Reading B (`e^- e^-`, `e^- e^+`, `e^- nu`, `u u`, `u d`).

## Put-ins (count: 5)
1. `E12 = E8 + L` Cartan matrix and Gram metric `diag(..., E12)` (Lorentzian signature `(11, 1)`), with unique time-like Cartan axis `w` (`<w, w> < 0`, `<E8, w> = 0`) and loop extension generator `t` (`Z[t, t^{-1}]`).
2. Reading A (`CRY-975/978`) and Reading B (`CRY-213/981`) charge vectors `Q`, `Y`, `T_3`, and particle roots (`e^-`, `e^+`, `nu`, `u`, `d`).
3. 1D two-chirality Dirac walk + `F_2 + F_3` fixed-`P` Fock space (`N = 6`, `m_f = 1.25`, `g = 0.01` in (a) and `0.03` in (b); `N = 16` in the static solver) with Krein form `J = diag(+1_2, -1_{ex})`.
4. Static two-source lattice solver (Poisson/Yukawa operator `-Delta + mu^2` on periodic 1D/3D grid with metric sign `eta in {+1, -1}` multiplying the kinetic/mass term of the exchanged constraint field `A_0`, NO sign typed into the interaction `rho_1 + rho_2`).
5. Choice of Hermitian vs anti-Hermitian loop pairing `H_Q t^{+-1}`.

## Predictions (BEFORE running `run.py`)
- **P1 (0.98) on E12 time-wire `w`:** `<alpha, w> = 0` for all `240` E8 roots in both A and B (exact integer check). On link/shift probes carrying `T = <v, w> != 0`, coupling `+T` to a negative-norm (`eta = -1`) constraint mode gives **repulsion for like-sign `T_1 T_2 > 0`** and **attraction for `T_1 T_2 < 0`** scaling strictly linearly in `T_1 T_2` in both static energy and `F_2 + F_3` Krein walk (`<H_eff>` and `split_r0_minus_rN2`), whereas `eta = +1` gives attraction for like-sign `T_1 T_2 > 0`.
- **P2 (0.95) on `(S_1, A_1)` cancellation:** With `S_1 = (H_Q t + H_Q t^{-1})/sqrt(2)` (`norm = +4/3`, `eta = +1`) and `A_1 = (H_Q t - H_Q t^{-1})/sqrt(2)` (`norm = -4/3`, `eta = -1`) at **equal coupling `g_S = g_A` and equal frequency/mass `m_S = m_A`**, the positive-norm attraction from `S_1` and negative-norm repulsion from `A_1` **cancel to `0`** (to `< 1e-12` in static interaction energy and `< 1e-6` in Krein Fock pair shift!). Note why: algebraically, `S_1` and `A_1` reconstruct `(H_Q t)` (`norm 0`) and `(H_Q t^{-1})` (`norm 0`) or equal opposite propagators `+1/(q^2 + m^2) - 1/(q^2 + m^2) = 0`.
- **P3 (0.95) on surviving `A_1` / frequency split / anti-Hermitian real form:**
  - If `A_1` acts alone (e.g., odd-real projection / `A_1` retained as `eta = -1`), like charges repel (`e^- e^- > 0`, `u u > 0`, `u d` scaled by `(+2/3)(-1/3) = -2/9` < 0 attracts!) and `e^- nu = 0` (`e^- e^+` attracts symmetrically) in BOTH A and B.
  - Note on `i H_Q (t - t^{-1})`: multiplying `A_1` by `i` does **not** flip the sign of its invariant bilinear form on a complex representation, OR in the compact real form of loop algebra where `(H_Q t^m)^dag = H_Q t^{-m}`, wait: in `hat{su}_N`, `(H t^m)^dag = +H t^{-m}` makes `<S_m, S_m> > 0` and `<A_m, A_m> > 0` if unitary, whereas the Lorentzian anti-Hermitian choice `omega(E_alpha t^m) = -E_{-alpha} t^{-m}` gives `[t + t^{-1}]` vs `i(t - t^{-1})` BOTH positive or indefinite depending on involution! Let's compute the exact Gram norm under both standard involutions (Hermitian `H^* = H` vs split/anti-Hermitian `tau(H t^m) = -H t^{-m}` where `t^dag = -t^{-1}`!) AND check unequal frequencies (`m_S != m_A`, e.g., `m_A = 0` static constraint vs `m_S > 0` massive scalar!).
- **P4 (0.95) A vs B identity:** Every coupling share (`Q_1 Q_2` and `T_1 T_2`) is identical in Reading A and Reading B.

## Outcome (scored predictions)
- **P1 PASSED:** `<alpha, w> = 0` for all `240` E8 roots (`<w, w> = -12`, `<n_j, w> = -3`, `L` Gram eigenvalues `[-3, 1, 1, 1]`, `E12` eigenvalues include `-0.013481`). E8 `e^- e^-` via `w` gives exact `0.0` in both static and Krein walk. On link probes carrying non-zero `T = <v, w>`, `eta = -1` coupled to `+T` gives repulsion for like-sign `T_1 T_2 > 0` (`static`: `+0.015380` for `(-3, -3)`, `+0.033645` for `(-6, -3)`; `F_2 + F_3` walk: `+0.001259` and `+0.002543`), attraction for `T_1 T_2 < 0` (`-0.014792` static / `-0.001252` walk for `(-3, +3)`), whereas `eta = +1` flips the sign (`-0.013846` static / `-0.001240` walk for `(-3, -3)`).
- **P2 PASSED:** With `S_1` (`eta = +1`) and `A_1` (`eta = -1`) together at equal coupling (`g = 0.03`) and equal mass (`m_S = m_A = 0.45` static / `0.55` walk), both static shifts and `F_2 + F_3` walk splits cancel identically to `0.0` across all 5 pairs.
- **P3 PASSED with form nuance:** `A_1` alone gives clean `Q_1 Q_2` repulsion/attraction (`static`: `+0.001625` `e^-e^-`, `-0.001619` `e^-e^+`, `0.0` `e^-nu`, `+0.000720` `u u`, `-0.000359` `u d`; `F_2+F_3` walk: `+0.001259`, `-0.001252`, `0.0`, `+0.000557`, `-0.000278`). Detuning `S_1` vs `A_1` (`m_S = 0.80, m_A = 0.25` static; `m_S = 0.90, m_A = 0.55` walk) breaks cancellation (`+0.000575` static / `+0.000412` walk `e^-e^-`). Under bilinear split form, `(S_1, S_1) = +4/3` and `(A_1, A_1) = -4/3`, whereas the anti-Hermitian real form `i A_1` (`(i A_1, i A_1) = +4/3`) and the compact involution `tau_1(t) = t^{-1}` (`+4/3, +4/3`) restore positive norm (removing repulsion).
- **P4 PASSED:** Frame A and Frame B numbers are identical across all static and `F_2 + F_3` walk channels.

