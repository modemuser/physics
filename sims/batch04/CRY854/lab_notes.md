# Batch 4 / CRY854: Second read of CRY-854 (`sims/run1790` and `Physics/SpaceTime/BellOnThePair.lean`)

## Searched first

Ran before any code or predictions:
- `.venv/bin/python scripts/registry.py find CRY-854 BellOnThePair run1790`: `0` records matched at least half of those terms.
- `.venv/bin/python scripts/registry.py find "6 sqrt2" analyser complex real`: `78` records matched at least half, including `CRY-854`, `CRY-857`, `CRY-860`, `CRY-097`, `CRY-100`, `CRY-735`, `CRY-161`, `CRY-170`.
- `.venv/bin/python scripts/seen.py CRY-854 BellOnThePair` and `run1790 "6 sqrt2"`: `0` lines matched at least most.
- `ls` confirmed `sims/batch4/CRY854`, `notes/batch4/CRY854.md`, and `notes/batch4/review/CRY854.md` did not exist.
- Read in full: `CRY-854` (and inspected `CRY-097`, `CRY-098`, `CRY-100`, `CRY-650`, `CRY-692`, `CRY-724`, `CRY-735`, `CRY-778`, `CRY-785`, `CRY-857`, `CRY-860`) in `registry/results/crystal.jsonl`; all scripts and outputs in `sims/run1790/`; and `Physics/SpaceTime/BellOnThePair.lean` (plus `RightHandIsBackward.lean` and definitions in `CombinedTick.lean`).

## What is tested and why

Independent adversarial check ("second read") of `CRY-854` and `sims/run1790`:
1. **Functional & complex maximum (`T <= 6 sqrt2`):** Independently check `run1790`'s memory-reconstructed Renou functional $T$ (symmetries, sign conventions $s_1, s_2, s_3$, equivalence to Renou et al. arXiv:2101.10873), prove the exact quantum upper bound $T \le 6\sqrt{2}$ via an explicit sum-of-squares (SOS) decomposition, and verify saturation on $|\Phi^+\rangle \otimes |\Phi^+\rangle$.
2. **Real optimization / lower bounds:** Independently optimize real strategies (for 1-rebit `(2,2,2,2)` and 2-rebit `(4,4,4,4)` including general 4-outcome real POVMs and free states, not just fixed-rank projective see-saw) to test `run1790`'s claims about $4 + 2\sqrt{2}$ and $4\sqrt{3}$ vs the published $\approx 7.6605$ bound. Also note any bugs in `run1790` scripts (e.g. `runB3.py` creating `st, st2` without passing them to `seesaw`).
3. **Tower operator algebra:** Independently rebuild `Lx, Ly, Lz, Rx, Ry, Rz, D2, Rev, Zfb, Jh, e0` from the Lean definitions (without importing `sims/run1790`) and test all algebraic dimensions, commutants, quaternion $I = D_2(R_a, R_a)$ / $D_2(L_a, L_a)$ properties, pair-state overlaps, and functional values under options `R0`, `R1`, `internal i = second factor`, `R'`, and `C` (central $i$).
4. **Lean audit (`BellOnThePair.lean`):** Check whether `'real as the records stand'` is an accurate reading of what `BellOnThePair.lean` defines and proves.

## Predictions (written BEFORE writing or running Python code)

- **P1 (Functional & SOS bound):** For any $\pm 1$ observables (or contractions $A_x^2 \le I, C_z^2 \le I$) and any quantum state $\rho_{AB_1B_2C}$ (even without source independence), each $(b, j)$ block satisfies the exact operator SOS identity
  $$2\sqrt{2}\, I - \big(s_{P_j}(b) A_{P_j}\otimes (C_{j0}+C_{j1}) + s_{Q_j}(b) A_{Q_j}\otimes (C_{j0}-C_{j1})\big) \ge 0,$$
  so summing over $j=1,2,3$ and $b\in\{0,1\}^2$ gives $T \le 6\sqrt{2} \approx 8.4852813742$ exactly. The sign convention $s_1=(-1)^{b_1}, s_2=(-1)^{b_2}, s_3=-(-1)^{b_1+b_2}$ has $s_1 s_2 s_3 = -1$ for all $b$ (matching $\langle ZZ\rangle, \langle XX\rangle, \langle YY\rangle$ on $(X^{b_1}Z^{b_2}\otimes I)|\Phi^+\rangle$), and is unitarily/relabel-equivalent to the $+1$-product sign convention via $A_3 \mapsto -A_3$ (or $C_{20}\leftrightarrow C_{21}, C_{30}\leftrightarrow C_{31}$).
- **P2 (Real strategies):**
  - On `(2,2,2,2)` (1-rebit per party), even allowing general 4-outcome real POVMs on Bob and arbitrary real states/observables, the maximum is $4 + 2\sqrt{2} \approx 6.828427$, achieved by $A_1=Z, A_2=X$, $C_{10,11}=(Z\pm X)/\sqrt{2}$, $C_{20}=C_{21}=Z$, $C_{30}=C_{31}=X$, and the real Bell basis on Bob (independent of $A_3$).
  - On `(4,4,4,4)` with fixed realified $\Phi^+$ (`psiP`), we will recover at least $4\sqrt{3} \approx 6.928203$ (and check whether general real POVMs on `psiP` or with free pure states can beat $4\sqrt{3}$ toward $\sim 7.66$; I expect `run1790`'s fixed-rank `bob_step` may have missed higher real optima if they exist in `(4,4,4,4)` POVMs, OR $4\sqrt{3}$ may be optimal on `psiP` while free states with POVMs/different ranks could potentially go higher—testing will decide).
  - Note already from reading `run1790/runB3.py`: lines 18-21 construct perturbed states `st, st2` around `psiP` and never pass them to `seesaw`, so `runB3.py` actually ran with random states (`fix_states=None`), not "started near the realified complex strategy" for the states (only `init_A, init_C` were passed).
- **P3 (Tower algebra):** Independently rebuilding `Lx..Rz, Rev, D2, Zfb, Jh` from Lean will reproduce to $<10^{-14}$:
  - `alg({Zfb, J Zfb})` has real dimension 4 ($\cong M_2(\mathbb{R})$), commutant dimension 16 ($\cong M_4(\mathbb{R})$), double commutant dimension 4, and restriction to $\mathrm{span}(e_0, J e_0)$ has commutant dimension 1.
  - Each $I_a = D_2(R_a, R_a)$ (left) or $D_2(L_a, L_a)$ (right) commutes with $Z_{fb}, J$, is antisymmetric with $I_a^2 = -1$, satisfies $P I_a e_0 = 0$ on the rebit plane, and satisfies $\langle \psi, (I_1 \otimes I_2)\psi\rangle = 0$ and $\|(I_1\otimes 1 - 1\otimes I_2)\psi\| = \sqrt{2}$ for ALL 9 pairs of axes $(a, b) \in \{x,y,z\}^2$ (and also for $(D_2(R_a,R_a)\otimes D_2(R_b,R_b))\psi$).
  - Functional values on the tower's pair: Option `R0` gives $4+2\sqrt{2}$, internal second factor $I$ gives $4\sqrt{2}$, Option `R'` realified complex gives $4\sqrt{2}$, Option `C` (central $i$) gives $6\sqrt{2}$ with $\langle Z\otimes Z\rangle = \langle J_L Z\otimes J_R Z\rangle = 1$ and $\langle i J_L \otimes i J_R \rangle = -1$.

## Results

All scripts ran cleanly in `.venv/bin/python`:
- `verify_functional_and_tower.py`:
  - **SOS upper bound:** `2*sqrt(2)*I - S_{b,j} == (R0^2 + R1^2 + slack)/sqrt(2)` held to `3.79e-15` across 10 random complex contraction trials; minimum eigenvalue `> -1e-12`. Thus $T \le 6\sqrt{2}$ holds unconditionally for all quantum strategies (even without source independence).
  - **Sign symmetries:** `run1790`'s `s_1=(-1)^{b_1}, s_2=(-1)^{b_2}, s_3=-(-1)^{b_1+b_2}` gives `[1,1,-1], [1,-1,1], [-1,1,1], [-1,-1,-1]` (product `-1`), matching `(<ZZ>, <XX>, <YY>)` on `(X^{b1} Z^{b2} x I)|Phi+>` to `2e-16`. Equivalent to `+1`-product signs (`[1,1,1], [1,-1,-1], [-1,1,-1], [-1,-1,1]`) via `A_3 -> -A_3` or `C -> C*, Pi -> Pi*`; both yield `T = 8.485281374238564` (`6*sqrt(2) = 8.485281374238571`, diff `7.11e-15`), `p(b) = 0.25` each. Bell operator max eigenvalue `8.485281` (multiplicity 4).
  - **Tower algebra (`Lx..Rz, Rev, D2, Zfb, Jh, e0` rebuilt from Lean):**
    - Left & right `{Z, JZ}`: algebra dim `4`, commutant dim `16`, double commutant dim `4`, plane commutant dim `1`.
    - `I_a = D2(R_a, R_a)` (left) and `D2(L_a, L_a)` (right): `I_a^2 = -1`, `I_a^T = -I_a`, commute with `Zfb` and `J`; `Y = I_a J` is symmetric involution anticommuting with `Zfb, J Zfb`, generating dim-`8` algebra with commutant dim `8`; `|P I_a e_0| = 0.00e+00` for all `a in {x,y,z}`.
    - Tower pair `psi`: `(J_L x 1 + 1 x J_R) psi = 0` verified. For all `9` pairs `(a, b) in {x,y,z}^2`, `|<psi|(I_1 x I_2)|psi>| = 0.00e+00` and `||(I_1 x 1 - 1 x I_2) psi|| = sqrt(2)` to `2.22e-16` (both `D2(R_a,R_a) x D2(L_b,L_b)` and `D2(R_a,R_a) x D2(R_b,R_b)`).
  - **Tower functional values:**
    - Option `C` (central `i`): `T = 8.485281374238564` (`6*sqrt(2)` to `7.11e-15`), `ZZ = 1`, `XX = 1`, `YY = -1`, `p(b) = 1/4` each, complement projector weight `2.22e-16`.
    - Internal second factor `I = D2(R_z,R_z) / D2(L_z,L_z)`, `Y = IJ`: `T = 5.656854249492376` (`4*sqrt(2)` to `4.44e-15`).
    - Option `R0` (tower analysers `A(a)`, real Bell measurement, 100 BFGS starts): `max T = 6.828427124746185` (`4 + 2*sqrt(2)`).
- `verify_real_opt.py` & `inspect_4sqrt3_and_R0.py`:
  - Analytic `(2,2,2,2)` real strategy (`A=[Z,X,Z]`, `C=[(Z±X)/sqrt2, Z, Z, X, X]`, real Bell meas): `T = 6.828427124746185 = 4 + 2*sqrt(2)`.
  - `(2,2,2,2)` general 4-outcome real POVM see-saw (60 starts): `best = 6.828427124738` (`4 + 2*sqrt(2)`).
  - Option `R0` (tower analysers `A(a)`, tower pair, **general** 4-outcome real Bob POVM, 30 starts): `best = 6.828427124746` (`4 + 2*sqrt(2)`).
  - `(4,4,4,4)` fixed `psiP` general real POVM see-saw (40 starts): `best = 6.928203230233` (`4*sqrt(3) = 6.928203230276`). Inspection shows `p(b) = [0.25, 0.25, 0.25, 0.25]`, Bob's POVM is a rank-4 projective measurement (`evals` in `{0, 1}`), `eigvals({A_0, A_1}/2) = {-0.5, -0.5, 0.5, 0.5}`, `eigvals({A_0, A_2}/2) = {-0.5, -0.5, 0.5, 0.5}`, `eigvals({A_1, A_2}/2) = {0.5, 0.5, 0.5, 0.5}`, and each `(b, j)` block contributes `S_{b,j}/p(b) = 2.309401 = 4/sqrt(3)`.
  - `(4,4,4,4)` free states with general real POVM started near realified complex (60 starts, actually passing perturbed `psiP` unlike `run1790/runB3.py`): `best = 6.928203230258` (`4*sqrt(3)`). Random starts on `(4,4,4,4)` general POVM and ranks `[2,2,6,6], [1,1,1,13], [2,2,2,10]` hit `6.0`; ranks `[4,4,4,4]` hit `6.828419`.

## Prediction check, slips, and limits

- **P1:** Held completely; upgraded to an exact operator SOS proof.
- **P2:** Held on `(2,2,2,2)` (`4 + 2*sqrt(2)`) and on `runB3.py`'s unused `st, st2` bug; even with general real 4-outcome POVMs and properly passed initial states near `psiP`, `(4,4,4,4)` did not exceed `4*sqrt(3) = 6.928203` (so `run1790`'s fixed-rank constraint was not what stopped it at `4*sqrt(3)`).
- **P3:** Held completely to `< 10^{-14}`.
- **Limits:** As in `run1790`, no SDP solver (`cvxpy`/`picos`) is installed, so `7.6605` (the published NPA upper bound of Renou et al. 2021) is checked against literature/notes rather than re-computed via an SDP hierarchy, and the `4*sqrt(3)` see-saw maximum remains a lower bound for general real quantum strategies.

