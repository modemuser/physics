# E1 GaussWithTheTimeWire: adding a negative-norm constraint mode to `fock1d.py`

Exploration; numerical / exact linear algebra on finite 1D Krein-Fock chains (`numpy`, `scipy`); not Lean.

## Searched first
- `.venv/bin/python scripts/registry.py find GaussWithTheTimeWire fock1d constraint negative-norm time wire` and `seen.py`: 2 records (`CRY-096`, `CRY-963`), 0 lines.
- `.venv/bin/python scripts/registry.py find repulsion Coulomb meeting rule E12 time-like -3T` and `seen.py`: 1 record (`CRY-647`), 0 lines.
- Free check: `ls sims/batch8/GaussWithTheTimeWire notes/batch8/GaussWithTheTimeWire.md` — both free.

## Put-ins (count: 3)
1. Batch 7's 1D Dirac walk on `F_1 ⊕ F_2 ⊕ F_3` (`sims/batch7/MeetingRule/fock1d.py`) extended to include the constraint (temporal) boson sector in `F_3` with Krein metric `η = diag(+I_{F_1}, +I_{F_2}, -I_{F_3})` (`[b_k, b_k^#] = -1`) and `η`-self-adjoint coupling `V` (`η V` Hermitian; NO repulsion/attraction sign typed into the vertex).
2. Candidate A's coupling charge: Standard Model electric charge `Q` (`Q(e^-) = -1`, `Q(e^+) = +1`, `Q(ν) = 0`), put in by hand to represent Gauss's constraint.
3. Candidate B's coupling charge: E12's own time-like wire `w = ∑_{j=1}^4 n_j` (`⟨x, w⟩ = -3 T` for `x = λ + ∑ a_j n_j` with lattice time `T = ∑ a_j`, not put in).

## Tested
1. Check `E12` root / label properties of `w` in Bourbaki coordinates: verify `⟨λ, w⟩ = 0` for all `240` `E8` roots (all SM fermions `e^-, ν, u, d` and their conjugates), while `⟨n_j, w⟩ = -3`, and verify the exact pairing `⟨r_1, r_2⟩` for like labels at different places (run 1818).
2. Build a `KreinFock12` (`F_2 ⊕ F_3` fixed-total-momentum `P` exact solver, extending `BracketF123FixedP` with Krein metric `η` and exact `exp(-i g V) U_walk` and Hamiltonian limit `H_0 + g V`, with constraint dispersion `ω_c(q) = sqrt(m_c^2 + sin^2(q))` and finite mass `m_c > 0` (`m_c = 0.25` static, `m_c = 0.55` walk, within the Krein stability window `2 g < m_c`) so the `q = 0` mode stays regular).
3. Measure BOTH (i) **static 2nd-order energy shifts `ΔE(r)`** of separated pairs (`r = 1, 2, ..., N/2`) from the lowest exact eigenenergy / Rayleigh-Schrödinger shift, and (ii) **exact Krein-unitary Floquet walk eigenphase shifts** (`U_step^\dagger η U_step = η`) for `(e^-, e^-)`, `(e^-, e^+)`, and `(e^-, ν)` under BOTH Candidate A and Candidate B (testing both positive-time walkers `T_1 = T_2 = +1` AND antiparticle negative-momentum/time `-T` convention).

## Predictions (written BEFORE running)
- **P1 (0.95)**: In Krein-space perturbation theory with `η = diag(+1, -1)` and `η`-self-adjoint `V` (no coupling sign typed in), the sign of the 2nd-order static energy shift reverses relative to a positive-norm photon: `ΔE_{cross}(r) = + 2 q_1 q_2 ∑_k |g_k|^2 cos(k r) / ω_k`. Wait: check whether discrete-time `U_step` preserves `η` (`U^\dagger η U = η`) and keeps all eigenvalues on `|λ| = 1` for sufficiently small `g` relative to the boson mass gap `m_c`!
- **P2 (0.95)**: For **Candidate A** (electric charge `Q`, put in), static `e^- e^-` (`q_1 q_2 = +1`) shifts **UP** (`ΔE > 0`, decreasing with separation `r`, i.e., **repulsion**!) while `e^- e^+` (`q_1 q_2 = -1`) shifts **DOWN** (`ΔE < 0`, **attraction**!), and `(e^-, ν)` shifts `0` cross-term.
- **P3 (0.90)**: For **Candidate B** (E12's time wire `w`, charge `-3 T`, not put in): because `⟨λ, w⟩ = 0` on ALL `240` roots of `E8`, **NO electric-charge repulsion vs attraction (`e^- e^-` up, `e^- e^+` down)** is found without additional structure (`NOT FOUND`):
  - If both particles move forward in lattice time (`T_1 = T_2 = +1`), `e^- e^-` and `e^- e^+` shift identically (`ΔE(e^- e^-) == ΔE(e^- e^+)`).
  - Even if antiparticles carry opposite lattice momentum/time (`T = -1`), a neutral neutrino `ν` (`T = +1`) still repels `e^-` identically to another `e^-`!

## Outcome (verified)
- **P1 confirmed:** In both the static `(N+1) × (N+1)` Krein Hamiltonian and the `fock1d` `F_2 ⊕ F_3` discrete-time Krein walk (`U_step = exp(-i g V) U_walk` with `η = diag(+I_2, -I_3)` and `η`-self-adjoint `V`, NO force sign typed in), `U_step` satisfies `U^\dagger η U = η` with all eigenvalues on `|λ| = 1` (error `<= 4.2e-14`), reversing the Hermitian (`η = +1`) attraction sign cleanly.
- **P2 confirmed:** Under **Candidate A** (electric charge `Q`, put in), after subtracting single-particle self-energy (`2 * ΔE(e^-, ν)`), `ΔE_int(e^- e^-)` is strictly positive and decreasing with `r` (`+0.002020, +0.000890, ..., +0.000206`), `ΔE_int(e^- e^+)` is strictly negative and increasing (`-0.001997, -0.000877, ..., -0.000198`), and the full discrete-time walk gives `split(r=0 - r=N/2) = +0.000668` for `e^- e^-` and `-0.000664` for `e^- e^+` (and mean interaction shift `+0.001263 - 2*(0.000471) = +0.000321` vs `+0.000623 - 2*(0.000471) = -0.000319`).
- **P3 confirmed (`NOT FOUND` for Candidate B):** Because `⟨λ, w⟩ = 0` across all `240` `E8` roots (`w` sees `-3 T` only), under forward-walk positive time (`T = +1`) `e^- e^-`, `e^- e^+`, and `e^- ν` shift identically (`diff = 0.00e+00`, all `dE(r=0) = +0.0387868`, `split = +0.006371`); and even if `e^+` carries `-T`, `(e^-, ν)` shifts identically to `(e^-, e^-)` (`diff = 0.00e+00`). Also verified run 1818's negative pairing: `⟨e_L + n_1, e_L + n_2⟩ = +1` (adjacent single links positive), whereas `⟨e_L + n_1, e_L + n_2+n_3+n_4⟩ = -1` and `⟨e_L + n_1, e_L + 2 n_2 + n_3⟩ = -1`.
