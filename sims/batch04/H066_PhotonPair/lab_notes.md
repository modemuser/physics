# H066_PhotonPair (`C1`): Light as a pair of Weyl walkers vs the `S_8 = -1` band

## Searched first

- `.venv/bin/python scripts/registry.py find "photon pair Weyl"`: 0 records held at least half of all three words.
- `.venv/bin/python scripts/registry.py find "S8=-1 Maxwell"`: 0 records held at least half of both words.
- `.venv/bin/python scripts/seen.py "photon pair Weyl"` and `.venv/bin/python scripts/seen.py "S8=-1 Maxwell"`: 0 matching lines.
- `ls -la sims/batch4/H066_PhotonPair notes/batch4/H066_PhotonPair.md Physics/SpaceTime/PhotonAsWeylPair.lean`: all three paths confirmed free (`No such file or directory`).
- Read directly:
  - [QUEUE.md](file://<local-path>) (item C1)
  - [diamonds-sweep-2026-12-02.md](file://<local-path>) (H-066, H-017, H-036)
  - [crystal.jsonl](file://<local-path>): `CRY-622`, `CRY-669`, `CRY-671`, `CRY-805`, `CRY-820`, `CRY-631`, `CRY-640`, `CRY-603`, `CRY-636`, `CRY-804`
  - [diamonds.json](file://<local-path>): `H-066`, `H-017`, `H-036`
  - [LightFromSpinOne.lean](file://<local-path>), [MaxwellFromTheTick.lean](file://<local-path>), [CombinedTick.lean](file://<local-path>), [RightHandIsBackward.lean](file://<local-path>), [DiracOnThePair.lean](file://<local-path>), [PhotonOnTheTick.lean](file://<local-path>)
  - [sims/run1659/](file://<local-path>) (`lib1659.py`, `t3.py`, `t4.py`) and [sims/run1770/](file://<local-path>) (`tick.py`)
  - [spine/light.md](file://<local-path>)

## What is tested (independent sympy / numpy scripts in `sims/batch4/H066_PhotonPair/`)

1. **Option A — Two-body Weyl-pair walk (`U_L(k_1) ⊗ U_R^*(k_2)`, `k_1 = K/2 + q`, `k_2 = K/2 - q`) and Maxwell's equations:**
   - Test at two levels:
     1. **(A1) 2-component BCC Weyl walk pair** (`W_L(k) = F_z F_y F_x` with $F_a = \cos(k_a/2) I_2 - i \sin(k_a/2)\sigma_a$, and opposite-hand $W_R(k)$ with $+\sigma_a$ and/or reversed order $F_x F_y F_z$), taking the particle–antiparticle pair $W_L(k_1) \otimes \overline{W_R(-k_2)}$ (also checking $W_L(k_1) \otimes W_R(k_2)^\dagger$). Project onto the $3 \oplus 1$ spin-1/spin-0 basis via the Pauli adjoint map $X(v) = \sum_a v_a \sigma_a$ (from `LightFromSpinOne.lean`).
     2. **(A2) 8-link tower pair of `CRY-622`** ($V_L(k_1) \otimes \overline{V_R(-k_2)}$ on $\mathbb{C}^8 \otimes \mathbb{C}^8 = \mathbb{C}^{64}$, restricting to the spin-1/2 sectors and the $(\theta,\theta)$ / $(\omega_s,\omega_s)$ triplet–singlet channels).
   - Expand symbolically (`sympy`) in $K$ and $q$ around $K = 0, q = 0$:
     - At $q = 0$: check the effective generator on $\mathbf{3} \oplus \mathbf{1}$, whether the triplet obeys $\omega F = \frac{1}{2}(S \cdot K) F$ and $K \cdot F = 0$ at leading order $O(K)$, and compute the exact order ($O(K^2)$ vs $O(K^3)$) of the curl, divergence, and singlet-leak remainders.
     - At $q \neq 0$ (both collinear $q = \lambda K/2$ and transverse $q \perp K$): compute the singlet–triplet coupling $q \cdot (J_1 - J_2)$, the dispersion $\Omega(K, q)$, the longitudinal/singlet contamination, and the violation of Maxwell's equations.
     - Connect explicitly to Pryce's composite-photon obstruction (H-017 / H-066): why $q = 0$ obeys leading-order Maxwell on the triplet (modulo $O(K^2)$ BCH terms in the 2-component walk, or $O(K^3)$ in $V_L$) while superposing $q \neq 0$ breaks exact transversality / closed Maxwell propagation, and $q=0$ alone cannot support Bose multi-photon occupancy.

2. **Option B — Direct algebraic comparison between the `S_8 = -1` three-vector band (`CRY-805`, `CRY-820`) and the pair of Weyl walkers:**
   - Compute exact symbolic expansions and exact rational-point eigenvalues / characteristic polynomials for:
     - The `S_8 = -1` three-vector band of $V^*(K)$ on $\mathbb{C}^8$ (dispersion $\cos 2\theta(K) = \prod \cos K_a$, carrier $-1$, small-$K$ expansion $\theta(K) = \frac{|K|}{2}(1 - \frac{K^2 Q}{6} + \dots)$).
     - The `CRY-622` pair $V_L(k_1) \otimes \overline{V_R(-k_2)}$ at $q = 0$ ($k_1 = k_2 = K/2$) and the 2-component Weyl pair $W_L(K/2) \otimes \overline{W_R(-K/2)}$.
   - Test algebraically whether the `S_8 = -1` band of $V^*(K)$ can be a subrepresentation, invariant subspace, or quotient of the Weyl pair (checking dimensions, eigenvalues at generic rational $K$ such as $K = (\pi/2, \pi/2, 0)$ and $\tan(K_a/8) = (1/2, 1/3, 1/5)$, carrier $(-1)^t$, and the origin of the 3-vector action in $\mathrm{Im}(\mathbb{H}) \subset \mathbb{H}$).

## Predictions (written BEFORE running any code)

1. **P1 (Option A, $q = 0$):** At $q = 0$ ($k_1 = k_2 = K/2$), the triplet $\mathbf{3} \subset \mathbf{2} \otimes \mathbf{2}$ of the opposite-hand Weyl particle–antiparticle pair obeys both Maxwell curl equations $\omega F = \frac{1}{2}(S \cdot K) F$ and both divergence equations $K \cdot F = 0$ at leading order $O(K)$.
   - For the 2-component Weyl walk $W_L(K/2) = F_z F_y F_x$ with same-order antiparticle $W_L(K/2)$, I predict an **$O(K^2)$** helicity-odd BCH correction (since $\sigma_y \overline{W_R(-K/2)} \sigma_y = W_L(K/2)$ when $W_R$ has opposite $\sigma$-signs and same order $z,y,x$), giving curl/divergence remainders of order $O(K^2)$. If $W_R$ also reverses axis order ($x,y,z$), then $\overline{W_R(-K/2)} \sim W_{L,\text{rev}}(K/2)$, cancelling the triplet $O(K^2)$ BCH term at the cost of mixing triplet with singlet at $O(K^2)$.
   - For the 8-link tower pair $V_L(K/2) \otimes V_L(K/2)$ of `CRY-622`, each factor has the even dispersion $\theta(K/2)$, so at $q = 0$ the $(\theta,\theta)$ triplet obeys Maxwell's curl and divergence equations to leading order with $O(K^3)$ remainders (relative $O(K^2)$), and frequency $\omega_s(K) = 2\theta(K/2)$.

2. **P2 (Option A, $q \neq 0$ and Pryce's obstruction):** For general $q \neq 0$, the generator $\frac{1}{2} K \cdot (J_1 + J_2) + q \cdot (J_1 - J_2)$ contains $q \cdot (J_1 - J_2)$, which couples the triplet $\mathbf{3}$ to the singlet $\mathbf{1}$ at order $O(|q|)$.
   - For transverse $q \perp K$, the $(+,+)$ frequency becomes $\Omega \approx \sqrt{(K/2)^2 + q^2} > |K|/2$ (massive-like dispersion, not lightlike), and the eigenstates pick up $O(|q|/|K|)$ singlet and longitudinal components, breaking Maxwell's curl and divergence equations at leading order unless $|q| \ll |K|$.
   - Even for collinear $q = \lambda K/2$ ($0 < |\lambda| < 1$), where the $(+,+)$ and $(-,-)$ modes stay lightlike at leading order, the $h = 0$ triplet state mixes $50/50$ with the singlet $\mathbf{1}$ at phases $\pm \lambda |K|/2$, so the triplet sector is not invariant under the two-body step (`||P_singlet W P_triplet|| ~ |q|`), and off-axis at $O(K^3)$ the $(+,+)$ energy varies with $\lambda$.
   - Thus Pryce's obstruction bites directly: $q = 0$ gives leading-order Maxwell on the triplet, whereas any spread in $q$ required to build a non-saturating bosonic mode introduces $O(|q|/|K|)$ singlet/longitudinal mixing and $q_\perp^2 / |K|$ dispersion spread.

3. **P3 (Option B, comparison with the `S_8 = -1` three-vector band):** The `S_8 = -1` three-vector band (`CRY-805`, `CRY-820`) is **genuinely a different object** from the pair of Weyl walkers (`CRY-622`), NOT algebraically that pair nor a subspace or quotient of it:
   - Hilbert space and arity: a 3-dimensional sector of a single 8-link walker $V^*(K)$ on $\mathbb{C}^8$, not a 2-walker state in $\mathbb{C}^8 \otimes \mathbb{C}^8$ or $\mathbb{C}^2 \otimes \mathbb{C}^2$.
   - Exact spectral mismatch: the `S_8 = -1` band has eigenvalues $\{-e^{+i\theta(K)}, -e^{-i\theta(K)}, -1\}$ with $\cos 2\theta(K) = \prod_a \cos K_a$, whereas the `CRY-622` pair at $q = 0$ has $\{e^{-i\omega_s(K)}, 1, e^{+i\omega_s(K)}\}$ with $\cos \omega_s(K) = \prod_a \cos(K_a/2)$ (and no $-1$ carrier). At $K = (\pi/2, \pi/2, 0)$ and generic rational points, $-e^{\mp i \theta(K)}$ does not appear among the eigenvalues of either pair.
   - Small-$K$ dispersion mismatch: $\theta(K) = \frac{|K|}{2}(1 - \frac{K^2 Q}{6} + \dots)$ vs $\omega_s(K) = \frac{|K|}{2}(1 - \frac{K^2 Q}{24} + \dots)$ — a factor of 4 difference in the cubic-anisotropy $O(K^3)$ term off the axes.
   - Algebraic origin of spin 1: in $V^*(K)$, the three-vector `phiVec` is the pure-imaginary quaternion subspace $\mathrm{Im}(\mathbb{H}) \subset \mathbb{H}$ on which left quaternion multiplication projects to the cross product $\mathbf{v} \times \mathbf{u}$, rather than the $\mathbf{3} \subset \mathbf{2} \otimes \mathbf{2}$ Clebsch-Gordan triplet of two Weyl spinors.

## Results (scripts: [option_a_weyl_pair.py](file://<local-path>), [option_b_compare_s8.py](file://<local-path>); outputs [option_a.out](file://<local-path>), [option_b.out](file://<local-path>))

### Option A
1. **2-component BCC Weyl pair (`sympy` exact + `numpy`):**
   - Antiparticle conjugation verified identically: $\sigma_y \overline{W_R^{\text{same}}(-p)} \sigma_y = W_L(p)$ and $\sigma_y \overline{W_R^{\text{rev}}(-p)} \sigma_y = F_x F_y F_z = W_{L,\text{rev}}(p)$.
   - In the exact $\mathbf{3} \oplus \mathbf{1}$ basis (`P`), $(J_1 + J_2)_a = \mathrm{diag}(S_a, 0)$ (zero error) and $(J_1 - J_2)_a$ has off-diagonal entries $1$ between triplet index $a$ and singlet index $3$ (zero inside $\mathbf{3}$ and $\mathbf{1}$).
   - First-order effective generator: $H_1 = \frac{1}{2} \sum_a K_a \mathrm{diag}(S_a, 0) + \sum_a q_a (J_1 - J_2)_a$ (exact).
   - At $q = 0$:
     - `same_order` ($W_L(K/2) \otimes W_L(K/2)$): $H_2[0:3, 0:3] = \frac{i}{8}\begin{pmatrix}0 & K_x K_y & K_x K_z \\ -K_x K_y & 0 & K_y K_z \\ -K_x K_z & -K_y K_z & 0\end{pmatrix}$ (the `bch_term` of `LightFromSpinOne.lean`), and $H_2[0:3, 3] = H_3[0:3, 3] = 0$. Singlet stays $\sim 10^{-16}$, while Maxwell curl and divergence residuals scale as $O(K^2)$ (relative $O(K)$): along $\hat{n} = (1,2,2)/3$, at $|K| = 0.2, 0.1, 0.05, 0.025$: `curl_res` $= 2.005\times 10^{-3}, 4.999\times 10^{-4}, 1.248\times 10^{-4}, 3.118\times 10^{-5}$; `div_res` $= 3.741\times 10^{-3}, 9.306\times 10^{-4}, 2.321\times 10^{-4}, 5.794\times 10^{-5}$.
     - `rev_order` ($W_L(K/2) \otimes W_{L,\text{rev}}(K/2)$): $H_2[0:3, 0:3] = 0$ (triplet BCH term cancels, so `curl_res` and `div_res` shrink to $O(K^3)$: $4.202\times 10^{-5} \to 8.207\times 10^{-8}$), **but** $H_2[0:3, 3] = [-K_y K_z/8, K_x K_z/8, -K_x K_y/8] \neq 0$, giving $O(K)$ singlet admixture (`1.852e-2 -> 2.315e-3`).
   - At $q \neq 0$:
     - Triplet subspace non-closure $\|P_{\mathbf{1}} W(k_1, k_2) P_{\mathbf{3}}\|_{\text{op}}$ at $|K| = 0.10$: `3.65e-18` at $q=0$; `1.489e-2` at collinear $q = 0.3 K/2$ ($|q|=0.015$); `2.000e-2` at $q_\perp$ ($|q|=0.02$); `4.998e-2` at $q_\perp$ ($|q|=0.05$).
     - At $|K| = 0.05$, transverse $q_\perp = 0.025$ inflates $\omega/(|K|/2)$ from $0.998$ to $1.415$ ($\approx \sqrt{2}$), singlet amplitude to $0.500$, and `curl_res` by $115\times$ (`1.25e-4 -> 1.44e-2`).

2. **8-link tower pair of `CRY-622` ($64\times 64$):**
   - Verified $\overline{V_R(-k)} = T_2 V_L(k) T_2^T$ to `2.22e-16`.
   - On the 16D $(\text{spin-}1/2 \otimes \text{spin-}1/2)$ subspace of $(\mathbf{2}\otimes\mathbf{2})_{\text{spin}} \otimes (\mathbf{2}\otimes\mathbf{2})_{R}$, verified $J_1 + J_2 = \mathrm{diag}(S_a, 0) \otimes I_4$ to $< 10^{-8}$.
   - For the $(\theta, \theta)$ pair at $q = 0$ along $\hat{n}=(1,2,2)/3$, using $F = E + iB = \overline{f_{\text{triplet}}}$ (the `MaxwellFromTheTick.lean` convention matching $V_L \sim e^{+i k \cdot G}$):
     - $|K| = 0.40, 0.20, 0.10, 0.05$: `curl_res` $= 3.990\times 10^{-4}, 4.980\times 10^{-5}, 6.222\times 10^{-6}, 7.776\times 10^{-7}$ (exact $8\times$ reduction per halving = $O(K^3)$, relative $O(K^2)$); `div_res` $= 9.797\times 10^{-5}, 1.232\times 10^{-5}, 1.542\times 10^{-6}, 1.929\times 10^{-7}$ (also $O(K^3)$); `singlet` $\sim 10^{-17}$; leakage out of 16D $= 1.49\times 10^{-5} \to 3.62\times 10^{-9}$ ($O(K^4)$).
   - At $q \neq 0$ ($|K| = 0.10$): transverse $|q_\perp| = 0.02, 0.05$ raises $\omega/(|K|/2)$ to $1.077, 1.414$, singlet fraction to $6.90\%, 25.0\%$, and `curl_res` to $5.44\times 10^{-3}, 2.89\times 10^{-2}$ (singlet amplitude $O(|q_\perp|/|K|)$, relative curl residual $O(q_\perp^2/K^2)$).

3. **Pryce's obstruction (H-017):**
   - For a composite mode $a_K^\dagger = \sum_q f_K(q) c_{1,K/2+q}^\dagger c_{2,K/2-q}^\dagger$ ($\sum_q |f_K(q)|^2 = 1$), $\|(a_K^\dagger)^2 |0\rangle\|^2 = 2(1 - \sum_q |f_K(q)|^4)$.
   - At $|K| = 0.10$ on a $dq = 0.005$ grid, getting near-Bosonic two-photon norm $\ge 1.95$ requires $\sigma_q \ge 0.005$, which gives $\mathrm{rms}(|q|)/|K| \ge 0.087$ (singlet/longitudinal leakage $\sim 9\%$) and $\Delta \omega/\omega \sim 1\%$; at $\sigma_q = 0.001$ (Maxwell clean), $\|(a_K^\dagger)^2 |0\rangle\|^2 = 10^{-4}$ (Pauli-saturated).

### Option B
1. **Small-$K$ symbolic dispersion comparison (`sympy`):**
   - `S_8 = -1` band of $V^*(K)$: $\theta(K) = \frac{|K|}{2}\left(1 - \frac{1}{6} Q(\hat{n}) K^2 + O(K^4)\right)$.
   - `CRY-622` pair at $q = 0$: $\omega_s(K) = 2\theta(K/2) = \frac{|K|}{2}\left(1 - \frac{1}{24} Q(\hat{n}) K^2 + O(K^4)\right)$ (factor of 4 smaller cubic anisotropy; plus carrier $+1$ instead of $-1$).
   - 2-comp Weyl pair: $2\phi_+(K/2) = \frac{|K|}{2} + \frac{1}{8} n_x n_y n_z K^2 + O(K^3)$ (odd quadratic term!); rev-order $\phi_+(K/2)+\phi_-(K/2)$ has $O(K^3)$ anisotropy distinct from both $\theta(K)$ and $\omega_s(K)$.
2. **Exact spectral & characteristic-polynomial separation:**
   - At $K = (\pi/2, \pi/2, 0)$: `S_8 = -1` moving eigenvalues are $-e^{\pm i \pi/4}$, while `CRY-622` $(\theta,\theta)$ pair has phases $\pm \pi/3$; minimum distance between $-e^{\pm i\pi/4}$ and ALL 64 eigenvalues of $V_L(K/2) \otimes \overline{V_R(-K/2)}$ is `0.23681288`.
   - At exact rational point $\tan(K_a/8) = (1/2, 1/3, 1/5)$: $\Pi(K) = -66377231 / 11156640625$, $\theta(K) \approx 0.78837297$. The exact quartet factor of $V^*(K)$ is $z^4 + \frac{132754462}{11156640625} z^2 + 1$. Minimum distance from $-e^{\pm i\theta(K)}$ (and even stripped $+e^{\pm i\theta(K)}$) to ALL 64 eigenvalues of $V_L(K/2)\otimes\overline{V_R(-K/2)}$ is `0.02464098`; to the 2-component Weyl pair it is `0.5612` (`0.7681` stripped) for `same_order` and `0.1515` (`0.3691` stripped) for `rev_order`.
3. **Algebraic origin of the `S_8 = -1` 3-vector (`sympy` exact):**
   - In the Walsh basis `(1_+, 1_-, phiVec, phiAntiVec)`, the $3\times 3$ `phiVec` block (`Vw[2:5, 2:5]`) equals $-(c_x c_y c_z I_3 + i (c_y c_z s_x S_x + c_x c_z s_y S_y + c_x c_y s_z S_z))$ identically, which equals $-\frac{A(K) + B(K)}{2}$ restricted to $\mathrm{Im}(\mathbb{H}) \subset \mathbb{H}$!
   - Thus `S_8 = -1` spin-1 arises inside ONE 8-link walker from left quaternion multiplication projected to $\mathrm{Im}(\mathbb{H})$, NOT from $\mathbf{2} \otimes \mathbf{2} = \mathbf{3} \oplus \mathbf{1}$ of two Weyl walkers.

## Predictions scored

- **P1:** Confirmed. (`same_order` 2-comp has $O(K^2)$ BCH curl/div defect and zero singlet leak; `rev_order` 2-comp cancels triplet BCH to $O(K^3)$ curl/div defect at the cost of $O(K)$ singlet leak; `CRY-622` 8-link pair at $q=0$ has $O(K^3)$ curl/div defect and zero singlet leak.)
- **P2:** Confirmed. (`H1[0:3, 3] = [qx, qy, qz]` exact; triplet non-closure is $\approx |q|$ for both collinear and transverse $q$; transverse $q$ gives massive dispersion and $O(|q|/|K|)$ singlet/curl violation; Pryce's Bose-vs-Maxwell trade-off quantified.)
- **P3:** Confirmed. (`S_8 = -1` three-vector band is genuinely a different object from the Weyl pair: 1-walker $\mathbb{C}^8$ vs 2-walker $\mathbb{C}^{64}$/$\mathbb{C}^4$, $-e^{\pm i\theta(K)}$ absent from all 64 pair eigenvalues at rational and face-diagonal $K$, $4\times$ dispersion anisotropy difference, $\mathrm{Im}(\mathbb{H}) \subset \mathbb{H}$ origin vs $\mathbf{2}\otimes\mathbf{2}$.)

## Slips and limits

- **Slips (caught and fixed during script development):**
  1. In `option_a_weyl_pair.py`, `np.linalg.eigh(2 * G_on_plus[2])` sorted eigenvalues ascending `(-1, +1)` instead of `(+1, -1)`, flipping `G_y` and `G_z` signs; fixed by reversing column order (`Vz[:, ::-1]`), after which `max |2G_a - sigma_a| < 1e-12`.
  2. In `Part 2`, `VL ~ exp(+i k.G4)` uses the `E + iB = conj(f)` convention (`MaxwellFromTheTick.lean`), whereas the first draft plugged `f` directly into `omega F - 0.5 (S.K) F`, giving `|K|` residual instead of `O(K^3)`; fixed by taking `F = np.conj(f31[:3])`, revealing the true $O(K^3)$ scaling.
  3. Minor variable shadowing (`F` array shadowing helper `def F`) fixed by renaming helper to `F_block`.
- **Limits:**
  - `CRY-622` 64-dim pair numerics used `numpy` floating-point eigendecomposition (verified against exact `sympy` in the 2-component reduction and exact rational characteristic polynomials in Option B).
  - No `lake` / `lean` run was performed (per Batch 4 instructions).
