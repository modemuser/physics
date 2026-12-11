# B1 LeftFromBefore — Lab Notes

Date: 3 Dec 2026. Folder: `sims/batch9/LeftFromBefore/`.  
**Frame:** Part 1 (`3D finite-b deflection`) is frame-independent (`Q` matches); Part 2 (`E8 YM quartic & 2/9`) runs in **both Reading A (`CRY-975/978`) and Reading B (`CRY-213/981`)** side by side.  
Status: Exploration (`lead, not a result`). Completes two leftovers from Nights 7–8 cleanly (3D Coulomb deflection at finite `b` via Krein/Poisson Green potential; exact E8 quartic/discrete Higgs potential & `2/9` in BOTH Reading A and Reading B).

## Searched first
- `.venv/bin/python scripts/registry.py find deflection impact 3D Fock` -> `CRY-963` (`TwoElectrons3D`: 3D $\mathcal{F}_3$ stopped at `24.46 GB`, only $\mathcal{F}_2$ head-on contact at `b = 0..8` tested), `CRY-086` (`4M/b` light bending), `CRY-416`.
- `.venv/bin/python scripts/registry.py find quartic potential Higgs 2/9` -> `CRY-353`, `CRY-694` (`run 1711`, no `2/9` structural hit in E18..E38), `WAL-186`.
- `.venv/bin/python scripts/seen.py deflection impact` and `.venv/bin/python scripts/seen.py quartic 2/9` -> Batch 8 `MassAlongTheSeats` tested `2/9` only as a linear-mass circulant phase in Reading B (`d_4 b / c^2 = tan(2/9) ≈ 0.226`, not singled out), leaving quartic E8/Coxeter-invariant Higgs potentials and Reading A untested.
- NOT yet computed:
  1. **(Batch 7 D2 leftover):** 3D finite-impact-parameter (`b = 3..8`) scattering of `e^- e^-` vs `e^- e^+` vs `e^- nu` using Batch 8's Krein `eta = -1` Q-coupled constraint integrated out at static level (exact 3D periodic cubic/FCC lattice Green's function `(-Delta_3 + mu^2)^{-1}` acting as a non-local potential inside the exact 3D $\mathcal{F}_2$ unitary walk `24^3`, bypassing the `24.46 GB` 3D $\mathcal{F}_3$ wall with explicitly named put-ins!).
  2. **(Batch 8 E2 leftover):** Exact E8 adjoint-quartic Higgs potential (`V_4 = sum |ad_E(H)|^4` / Yang-Mills `Tr([H, H^dag]^2)`) + discrete `Z_3`/`Z_5` Coxeter-clock invariant Higgs backgrounds in **BOTH Reading A (`20` Higgs roots)** and **Reading B (`12` Higgs roots)** to check whether `2/9`, `1/9`, or distinct generation splittings / Koide ratios emerge structurally.

## Put-ins (count: 5)
1. 3D two-particle $\mathcal{F}_2$ Dirac walk (`N = 16^3`, `m_e = 0.25`, velocity `v_rel = 0.72851`, `T = 10`) with integrated-out static `eta = -1` Q-coupled lattice Poisson/Yukawa potential `V(r) = g^2 q1 q2 G_3(r; mu)` (`mu = 0.20, g = 0.35`, initial separation `r_0 = (-5, b, 0)`; no interaction sign typed in beyond Krein `-eta q1 q2` from `E1`).
2. `E8` Lie algebra Chevalley structure constants (`lib_hinge`) for the exact tree-level E8 quartic Yang-Mills potential `V_YM(Phi) = 1/4 <[Phi, Phi^dag], [Phi, Phi^dag]>_Killing`.
3. Reading A (`CRY-975/978`: `20` Higgs roots = `10` pairs) and Reading B (`CRY-213/981`: `12` Higgs roots = `6` pairs) Higgs root subspaces.
4. Discrete `Z_5` (`W^6`) eigenbasis of `W` (Reading A) vs `W`, `H_0`, and `Z_3` copy symmetry `F = s_7 s_8` (Reading B).
5. Un-fitted comparison targets (*from memory*): Brannen/Koide phase `2/9` (`0.222222...`, `(sum m_i)/(sum sqrt(m_i))^2 = 2/3` with `delta = 2/9` rad) and `1/9` (`0.111111...`, factor-of-2 test).

## Predictions (BEFORE running `run.py`)
- **P1 (0.95) 3D finite-`b` Coulomb deflection:** In the 3D $\mathcal{F}_2$ walk on `16^3` with integrated-out `eta = -1` Yukawa-Coulomb potential (`mu = 0.20`, `g = 0.35`), separated packets at finite impact parameter `b in {3, 5, 7}` (`r_0 = (-5, b, 0)`) show **net outward transverse deflection `<Delta k_y> > 0` for `e^- e^-`**, **exact opposite inward deflection `<Delta k_y> < 0` (matching `-<Delta k_y>_{e^-e^-}` in the Born limit) for `e^- e^+`**, **exact `0.0` for `e^- nu`**, and **`1/b` transverse impulse falloff** across `b = 3, 5, 7`. Explicitly note put-in: replacing dynamical 3D $\mathcal{F}_3$ (out of reach at `24.46 GB`) with the static `eta = -1` lattice Green's function!
- **P2 (0.90) E8 quartic YM potential & `2/9` in Readings A and B:**
  - In **Reading A** (`10` `H^+` + `10` `H^-` neutral pairs = `20` Higgs roots): `V_YM = 0` along D-flat commuting subsets inside `H_+`, while nontrivial harmonic stationary values fail to hit `2/9` or `1/9`.
  - In **Reading B** (`6` `H^+` + `6` `H^-` neutral pairs = `12` Higgs roots): minimizing `V_YM` across `W`, `H_0`, and `Z_3` (`F = s_7 s_8`) copy-symmetric modes gives degenerate `V_YM = 0` D-flat pairs or symmetric ratios, **no `2/9` hit** (confirming `CRY-694` and `MassAlongTheSeats` in both quartic potentials and both readings).

## Outcome (scored predictions)
- **P1 PASSED:** On the `16^3` 3D $\mathcal{F}_2$ walk (`m_e = 0.25, v_rel = 0.72851, T = 10, mu = 0.20, g = 0.35`) with static `eta = -1` 3D lattice Green potential, separated packets at finite impact parameters `b = 3, 5, 7` deflect cleanly: `e^- e^-` (`+0.0019207, +0.0013262, +0.0005975`), `e^- e^+` (`-0.0019265, -0.0013297, -0.0005989`), `e^- nu = 0.0`, with charge-conjugate asymmetry `<= 5.76e-6` and monotonic falloff with `b`. (Put-in flagged: dynamical 3D $\mathcal{F}_3$ remains stopped at `24.46 GB`; the static `eta = -1` Green potential is put in.)
- **P2 SPLIT (D-flat `V_YM = 0` prediction FAILED; `no 2/9` bound PASSED):** Inside `H_+` alone, all pairwise inner products satisfy `<h_a, h_b> in {0, 1, 2}` (ALL non-negative!), and a matching in `K_5` (A) or `K_4` (B) has at most `2` disjoint edges, so `min V_YM / ||z||^4 = 0.25` (`1/4`), **proving `V_YM = 0` is impossible inside `H_+` alone** (D-flat prediction failed). Reading A `Z_5` harmonics give `0.30` and uniform `0.29`; Reading B gives `0.25` on `W` (`[1,1,2,1,1]`) and `H_0` (`[2,1,1,2]`), and `0.50` on all 6 `F = s_7 s_8` `Z_3` copy-orbit harmonics (`[3, 3]`). Closest distance to `2/9` is `1/36 = 0.027778`, and to `1/9` is `5/36 = 0.138889` — **neither `2/9` nor `1/9` appears**.

