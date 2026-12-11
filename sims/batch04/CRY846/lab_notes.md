# Batch 4, Part B2 (`CRY846`): Second Read of CRY-846 (`sims/run1782`)

Independent verification of every algebraic and numeric claim in `CRY-846` (`sims/run1782`).
All scripts in `sims/batch4/CRY846/` are written from scratch without importing `sims/run1782/`.

## Searched first

- `.venv/bin/python scripts/registry.py find CRY-846 shared amount lepton` -> 31 records at >=2/4 words, led by `CRY-846` (`sims/run1782`) and `CRY-850` (`sims/run1786`).
- `.venv/bin/python scripts/registry.py find run1782 spectrum` -> matched `CRY-846`.
- `.venv/bin/python scripts/seen.py CRY-846 shared amount` and `.venv/bin/python scripts/seen.py run1782 lepton mixing` -> matched `CRY-846`, `CRY-850`, `CRY-851`, plus `sims/run1745/lab_notes.md` and `sims/run1780/lab_notes.md`.
- Checked `ls`: `sims/batch4/CRY846`, `notes/batch4/CRY846.md`, and `notes/batch4/review/CRY846.md` did not exist.
- Read `CRY-846` in `registry/results/crystal.jsonl` (line 819) and all scripts, outputs, and `lab_notes.md` in `sims/run1782/`.

## What is tested

1. **Exact algebraic reduction (`verify_exact.py`, sympy)**:
   - Hop-weighted table $M = \sum_{b=0}^2 [c(E_{bb} - E_{b+1,b+1}) + E_{b+2,b+2}] + s(\bar u h_b E_{b,b+1} + u \bar h_b E_{b+1,b})$: diagonal cancellation, reduction to $I + Z + Z^\dagger$, characteristic polynomial in $(S, R)$, $\mathrm{tr}(M^2) = 3 + 2S$, Koide $Q = (3+2S)/9$ on the nonnegative branch $(+++)$.
   - Rephasing invariants of $(z^u, z^d)$ and parameter counting (10 independent real observables for complex, 8 for real).
   - Pure phase $h = e^{i\kappa F}$ with $F_u = (1, 0, -1)$ and $F_d = (3, 2, 1)$ on sides $(12), (13), (23)$ (edges $0, 2, 1$): exact proof that $V$ is a permutation matrix.
   - Real shared-amount theorem for the electron on $(\sqrt{2}, 2/9)$ and $(+++)$: exact equivalence to $\sum h_b^2 = 3$ and $h_0 h_1 h_2 = 1$, AM-GM/Lagrange proof that $|h_b| = 1$, sign pattern equivalence to $\mathrm{diag}(1,-1,1)$, and the small-deviation expansion $(\sum h^2 - 3) - 2(\prod h - 1)$ both on and off $\sum \eta = 0$.
   - Complex shared-amount feasibility condition $g'_d = |z_0 z_1 z_2|/(S_d/3)^{3/2} \ge \cos(2/3)$ and all 6 branches of $\psi$ mod $2\pi$.
   - Whole-event weighting diagonal and scaling invariance.

2. **Sign branches and exact $(S, R)$ reconstruction (`verify_branches_and_real.py`, numpy/scipy/mpmath)**:
   - Independently compute $(S, R)$ and eigenvalues for all 4 sign branches $(+++), (-++), (+-+), (--+)$ of $u$, $d$, $e$, checking $g$ bounds on real amounts.
   - Independently search for real hop-weighted solutions (`R8h`) across branches, check multiplicity/symmetries, spreads, and test both electron branches ($(+++)$ and $(-++)$).
   - Independently check key "no solution" real sub-classes (`R6h`, `K4h`, `phiL`, `phiQ`, `Rdc`, `Ruc`, `R8w+e`).

3. **Complex amounts, leptons, and the `1 + cF` lead (`verify_complex_and_lead.py`, numpy/scipy)**:
   - Independently solve the 8 quark targets with complex hops, check the 2D solution manifold (Jacobian rank), minimize non-uniformity $U$, and verify the electron on $(+++)$ and PMNS across **all 6** roots of $\psi$ (note: `run1782` only checked 2 of the 6 roots of $3\psi \equiv \pm\arccos(R_{E0}/\rho) - \arg P \pmod{2\pi}$!).
   - Independently test the `leptons.py` 12-for-12 shared-amount fit including all 6 roots of $\psi$.
   - Independently test the lead $h = p(1 + cF)$ for quarks alone, quarks + electron on $(-++)$ and $(+++)$, and test the specific mechanism claim in `CRY-846` that "the work is done by $|1+cF|^2$, an even non-linear function of $F$" by splitting modulus vs phase and even vs odd parts of $|1+cF|^2$.

## Predictions (written BEFORE running any code)

- **P1 (Exact algebra)**: The hop-weighted reduction $M = I + Z + Z^\dagger$, characteristic polynomial $\lambda^3 - 3\lambda^2 + (3-S)\lambda - (1 - S + 2R)$, Koide $Q = (3+2S)/9$ on $(+++)$, and pure-phase permutation theorem will all confirm identically.
- **P2 (Real shared-amount theorem & nuances)**: The algebra $\sum h^2 = 3, h_0 h_1 h_2 = 1 \implies |h_b|=1$ holds **under the assumption that the charged leptons take their fixed base $(\sqrt{2}, 2/9)$** (if $(A_e, \delta_e)$ were free, unequal real $h_b$ would not be excluded). Notice `CRY-846` omits stating fixed $(\sqrt{2}, 2/9)$ in the Theorem sentence (though `lab_notes.md` states it). Also, for $h_d = (-1,-1,1)$, $M_d = D M_{d,\text{circ}} D^\dagger$ with $D = \mathrm{diag}(1,-1,1)$ gives no mixing *only* up to rephasing/sign-flipping of $h_u$ (if $h_u$ were constrained positive, $D$ would flip signs in $M_u$). For small deviations, $(\sum h^2 - 3) - 2(\prod h - 1) = \frac{2}{3}\sum_{b<c}(\eta_b-\eta_c)^2 - \frac{1}{3}(\sum\eta)^2 - 2\eta_0\eta_1\eta_2$, where $(\sum\eta)^2 = O(\eta^4 + \epsilon_2^2)$ near the solution.
- **P3 (Real solutions & branches)**: Independent search will recover the 8 modulus-patterns of real solutions on `up +++ / down -++` and `up -++ / down -++` (4 each, with both $J = \pm 3\times 10^{-5}$ by complex conjugation, so 16 up to cyclic permutation $P$, or 8 up to $P$ and conjugation), with spreads ~9–12% (up) and ~22–26% (down) defined as $\max_b ||z_b|/\overline{|z|} - 1|$. Joint fit with the electron on $(-++)$ will reach $\chi^2 \ll 1$, while $(+++)$ will fail ($\chi^2 \sim 900+$).
- **P4 (Complex amounts & PMNS)**: Independent search will confirm the 2-parameter family (rank 8 Jacobian on 10 observables), minimum non-uniformity $U \approx 0.0137$ (moduli spread $\le 5\%$, relative phase spread $\le 0.07$ rad), and exact electron fit on $(+++)$. On the 6 roots of $\psi$ for the electron in `leptons` (12-for-12), the 4 extra roots $\psi \pm 2\pi/3$ permute the rows of $U_{\text{PMNS}}$ near uniform $z_d$, which can swap $\sin^2\theta_{23} \approx 0.993$ to $1 - 0.993 \approx 0.007$ (not $0.55$), so I predict the 12-for-12 obstruction ($\sin^2\theta_{23} \ne 0.55$) will survive even when all 6 roots of $\psi$ are searched, though it must be checked!
- **P5 (The `1 + cF` lead & overstated claim)**: Independent search will confirm $\chi^2 \approx 1.25$ for quarks alone, $\sim 2.8$ for $(-++)$ electron, and $\sim 57.5$ for $(+++)$ electron. However, the claim in `CRY-846` that "the work is done by $|1 + cF|^2$, an even non-linear function of $F$" will prove **wrong/overstated**: $|1+cF|^2 = 1 + |c|^2 F^2 + 2\,\mathrm{Re}(c)\,F$ is NOT even when $\mathrm{Re}(c) \ne 0$ (and `run1782` itself saw purely imaginary $c$, where $|1+cF|^2$ IS even, stall at $\chi^2 = 62.5$), AND the non-linear phase $\arg(1 + cF)$ also varies non-uniformly with $F$ ($F_d - F_u = 2$ does not cancel $\arg(1+c(F_u+2)) - \arg(1+cF_u)$). Testing modulus-only $|1+cF|$ vs phase-only vs full $1+cF$ will quantify both contributions.


## Results

Scripts run in `sims/batch4/CRY846/` (`.venv/bin/python`, completely independent of `sims/run1782/`):
- `verify_exact.py` (`verify_exact_output.txt`)
- `verify_branches_and_real.py` (`verify_branches_and_real_output.txt`)
- `verify_complex_and_lead.py` (`verify_complex_and_lead_output.txt`)
- `verify_r8we_and_lead125.py` (`verify_r8we_and_lead125_output.txt`)

### 1. Exact algebra (`verify_exact.py`)
- Hop-weighted diagonal cancels to `[1, 1, 1]` identically; `M = I + Z + Z^\dagger`, $\mathrm{tr}(M) = 3$, $\mathrm{tr}(M^2) = 3 + 2S$, $\det(M) = 1 - S + 2R$, and $\det(\lambda I - M) = \lambda^3 - 3\lambda^2 + (3 - S)\lambda - (1 - S + 2R)$ all vanish identically in difference.
- Pure phase $h = e^{i\kappa F}$: with $F_u = (1, -1, 0)$ and $F_d = (3, 1, 2)$ on edges $(0,1,2)$, $p = (\kappa, 0, \kappa)$ gives $p_b - p_{b+1} = \kappa F_{u,b}$, so a single common rephasing $D = \mathrm{diag}(e^{i\kappa}, 1, e^{i\kappa})$ reduces both $M_u$ and $M_d$ to circulants (shifting $\delta_d \to \delta_d - 2\kappa$). Thus $V$ is a permutation matrix.
- Real shared amounts on fixed electron base $(\sqrt{2}, 2/9)$, branch $(+++)$: $S_e = \frac{1}{2}\sum h_b^2$, $R_e = \frac{\cos(2/3)}{2\sqrt{2}} h_0 h_1 h_2$. Lagrange critical points on $\sum h^2 = 3$ with nonzero product are exclusively $|h_b| = 1$ (8 sign choices; the 4 with product $+1$ are $(1,1,1)$ and the 3 cyclic permutations of $(-1,-1,1)$, generated by $\mathrm{diag}(1,-1,1)$). Small-deviation identity verified without assuming $\sum\eta = 0$: $(\sum h^2 - 3) - 2(\prod h - 1) - \frac{2}{3}\sum_{b<c}(\eta_b - \eta_c)^2 = -\frac{1}{3}(\sum \eta)^2 - 2\eta_0\eta_1\eta_2$.
- Edge case: if $(A_e, \delta_e)$ were NOT fixed (i.e. $\delta_e$ free), real $h$ would require only $g_h = |\prod h|/(\sum h^2/3)^{3/2} \ge \cos(2/3) \approx 0.785887$, which would NOT force equality.
- $|1 + cF|^2 = 1 + 2\,\mathrm{Re}(c)\,F + (\mathrm{Re}(c)^2 + \mathrm{Im}(c)^2)F^2$ is NOT even in $F$ unless $\mathrm{Re}(c) = 0$.

### 2. Sign branches and real solutions (`verify_branches_and_real.py`)
- Exact $(S, R)$ and $\min|g| = |R|/(S/3)^{3/2}$ across all 4 branches of $u, d, e$ reproduced identically. On `e` with fixed base $(\sqrt{2}, 2/9)$, the required $g_d = (R/R_{E0})/(S/S_{E0})^{3/2}$ is:
  - `(+++)`: `1.000000` (exact theorem forces $|h_b|=1$)
  - `(-++)`: `0.932451` (realizable!)
  - `(+-+)`: `1.049908` ($> 1$, impossible for real $h$)
  - `(--+)`: `1.106580` ($> 1$, impossible for real $h$)
- On `down (+++)`, $|g| \ge 0.946053$ bounds the maximum possible real spread $\max_b ||h_b|/\overline{|h|} - 1| \le 0.1953$, whereas `R8h` solutions need down spread $0.222$–$0.262$ ($g_d \in [0.9056, 0.9313]$), explaining why all real solutions sit on `down (-++)` ($\lambda_{\min} = -0.08977$).
- `R8h` (800 starts): 8 distinct modulus-patterns (mod cyclic permutation $P$ and conjugation $J \to -J$), 16 distinct `(modulus-pattern, J sign)` pairs; spreads up $0.089$–$0.119$, down $0.222$–$0.262$.
- `R8h+e`: unrestricted branch hits $\chi^2 = 0.02838$ on `e (-++)` ($\lambda_e = (-0.04147, 0.59625, 2.44521)$, $Q_e = 0.66666666$, $g_d = 0.93245$). Continuation onto `e (+++)` raises quark $\chi^2$ monotonically to $922.85$ at $\epsilon = 10^{-6}$ as down spread shrinks to $0.0015$.
- "No solution" minima (200 starts each): `R6h` $213.68$, `K4h` $2544.85$, `phiL` $1016.09$, `phiQ` $340.80$ (slightly lower than `run1782`'s $365.4$), `Rdc` $928.63$, `Ruc` $744.29$, `R8w+e` $841.14$ (80 random starts; $773.66$ in `run1782` seeded from `R8w`).

### 3. Complex family, leptons across all 6 $\psi$ roots, and the `1 + cF` lead (`verify_complex_and_lead.py`, `verify_r8we_and_lead125.py`)
- Complex quark solutions: $104/150$ starts solved; Jacobian ($8 \times 12$) has rank 8 (singular values $4156.8 \dots 58.2$), leaving a 4D nullspace = 2 common rephasing + 2 solution manifold parameters.
- Nearest-to-equal point: $U_{\min} = 0.013708$ on `(-++, -++)`, spreads up $0.0445$, down $0.0476$, relative phase spread $0.0686$ rad, $g'_d = 0.99656 \ge \cos(2/3) = 0.78589$. Electron `(+++)` held to $< 10^{-12}$ in log mass ratios, $Q_e = 0.6666666667$.
- PMNS across all $6 \times 6 = 36$ roots of $(\psi_e, \psi_\nu)$ at $U_{\min}$: all combinations give either a small angle ($< 0.012$) or a permutation ($\ge 0.989$ in at least one entry, e.g. `(0.4242, 0.5822, 0.9969)`).
- 12-for-12 shared complex lepton fit across ALL 6 roots of $\psi_e$ (`k3 = 0, 1, 2`, 100 starts each): `k3=0` min $\chi^2 = 218.42$ ($\sin^2\theta_{23} = 0.9933$), `k3=1` min $\chi^2 = 220.45$ ($0.9961$), `k3=2` min $\chi^2 = 218.91$ ($0.9940$). The obstruction holds across all 6 branches.
- Lead $h = p(1 + cF)$:
  - Quarks alone (`verify_r8we_and_lead125.py`, $s \in [0.5, 1.4]$, 400 starts): min $\chi^2 = 1.249$ at $c = +0.0301 - 0.2848i$ ($A_u^2 = 4.921, A_d^2 = 3.834$); second basin $\chi^2 = 2.704$ at $c = -0.0115 - 0.2526i$ ($A_u^2 = 2.968, A_d^2 = 2.319$).
  - Lead + electron (7 for 10): `(-++)` reaches $\chi^2 = 2.810$ ($c = -0.0118 + 0.2531i, p = 0.9423$); `(+++)` reaches $\chi^2 = 52.358$ ($c = +0.0030 + 0.2423i, p = 0.8818$), lower than `run1782`'s `57.54`.
  - Mechanism ablation (200 starts each):
    - `1 + ikF` (purely imaginary $c$, genuinely even $|h|^2$): min $\chi^2 = 64.086$ (`62.46` in `run1782`).
    - `|1 + cF|` (modulus-only, real, 6 params): min $\chi^2 = 354.613$.
    - `exp(i arg(1 + cF))` (phase-only, unit modulus, 6 params): min $\chi^2 = 9055.721$.

## Predictions scored

- **P1, P2, P3, P4**: **Held** completely (exact algebra, omitted fixed-$(\sqrt{2}, 2/9)$ hypothesis in `CRY-846`'s theorem summary, small-deviation remainder, 8/16 real solutions, complex 2D manifold and $U_{\min}$, and all 6 $\psi$-root PMNS failure).
- **P5**: **Held** — `CRY-846`'s statement `"the work is done by |1 + cF|^2, an even non-linear function of F"` is **wrong** on both counts: $|1+cF|^2$ is not even when $\mathrm{Re}(c) \ne 0$ (restricting to even $|1+ikF|^2$ degrades $\chi^2$ from $1.25$ to $62.5$), and the modulus $|1+cF|$ alone gives min $\chi^2 = 354.6$.

## Slips / Discrepancies found in `run1782` / `CRY-846`

1. **Wrong mechanism claim in `CRY-846`**: `"the work is done by |1 + cF|^2, an even non-linear function of F"`. Disproved by algebra and ablation (`1 + ikF` gives $\chi^2 \ge 62.5$; `|1+cF|` alone gives $\chi^2 \ge 354.6$; phase-only gives $9055.7$). Both the asymmetric modulus and the non-linear $F$-dependent phase are needed.
2. **Omitted hypothesis in `CRY-846`'s theorem**: `CRY-846` omits that the charged leptons are evaluated at their fixed base $(\sqrt{2}, 2/9)$ (stated in `sims/run1782/lab_notes.md` §A5). Also, $|h_b|=1, h_0 h_1 h_2=1$ only gives "no mixing from them" up to a copy-sign rephasing $\mathrm{diag}(1,-1,1)$ (absorbable into $h_u$ when $h_u$ is unconstrained real, not if $h_u > 0$).
3. **Minor numerical improvements**:
   - `lead + electron` on `(+++)`: min $\chi^2 = 52.36$ found (vs `57.54` in `lead2_output.txt`).
   - `phiQ` (real quadratic): min $\chi^2 = 340.80$ found (vs `365.4` in `solve_real_output.txt`).
   - Typo in `sims/run1782/lab_notes.md` line 168: writes `(3 + 2 S_e)/9 = 0.740` for $S_e = 1.668$, whereas `(3 + 2 * 1.668154)/9 = 0.7040` (not in `CRY-846` itself).
4. **Incomplete branch search in `run1782/leptons.py` & `complex_class.py`**: Only 2 of 6 roots of $3\psi \equiv \pm\arccos(R_0/\rho) - \arg P \pmod{2\pi}$ were checked; our check of all 6 roots confirms the `no solution` conclusion still holds ($\chi^2 \ge 218.4$).

## Limits

- Kept the same targets and tolerances from `run1782` (guide values at mixed scales, left rotations only, masses as eigenvalues squared) since this is a verification of `CRY-846` on its own setup.
- Did not re-run `run1781`'s 756 refitted stack-amount configurations (`extra.py` §3) or the 4-copy leading-order Schur continuation (`extra.py` §4).
