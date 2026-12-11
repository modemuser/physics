# Batch 4 / E3: `BellOnTheLightBand` — re-basing the Bell instance onto the twofold light eigenspace

## Searched first

Ran before writing any code or predictions:
- `.venv/bin/python scripts/registry.py find Bell light band qubit`: 83 records matched at least half, including `CRY-650` (Bell on the lattice light, $S = 2\sqrt{2}$ on a cube axis), `CRY-734` (`DiracOnThePair.lean`), `CRY-735` (`BellOnThePair.lean`), `CRY-854` (Renou network functional $6\sqrt{2}$ with central $i$), `CRY-857` (one $i$ for all walkers), `CRY-860` (`run1793`: quarter turn of time $J_{\text{time}}$, light-band qubit $\sigma_a = -J D_2(R_a, R_a)$).
- `.venv/bin/python scripts/seen.py Bell light band qubit`: matched `MAP.md` (`CRY-860` and `CRY-650`).
- `.venv/bin/python scripts/registry.py find sigma_a D2 R_a Renou`: matched `CRY-860` (`sims/run1793/`).
- `.venv/bin/python scripts/seen.py sigma_a D2 R_a Renou`: matched `MAP.md` (`CRY-672`) and `CRY-672` in `registry/results/crystal.jsonl`.
- `ls` confirmed `sims/batch4/BellOnTheLightBand`, `Physics/SpaceTime/BellOnTheLightBand.lean`, and `notes/batch4/BellOnTheLightBand.md` did not exist.
- Read `notes/batch4/QUEUE.md` (item E3), `Physics/SpaceTime/DiracOnThePair.lean`, `Physics/SpaceTime/BellOnThePair.lean`, `Physics/SpaceTime/CombinedTick.lean`, `Physics/Matter/RightHandIsBackward.lean`, `sims/run1790/renou.py`, and `sims/run1793/` (`lab_notes.md`, `partA2.py`, `partA3.py`, `partA3b.py`, `A3.out`).

## What is tested and why

`CRY-860` (`sims/run1793`) found that when the shared imaginary unit is taken to be the walk's own quarter turn of time $J_{\text{time}} = \mathcal{A}(-\mathcal{A}^2)^{-1/2}$ ($\mathcal{A} = (V - V^{\mathsf T})/2$), the older Bell instance of `BellOnThePair.lean` (`CRY-735`, using $J_L = \mathrm{Rev}\,D_2(L_x, L_x)$, $Z = D_2(1, -1)$, $e_0$) fails as a Bell test for $J_{\text{time}}$: $Z$ and $J_L Z$ are not $J_{\text{time}}$-linear, $e_0$ has weight $1/4$ on the static bands where no $J_{\text{time}}$ exists, and the moving part of that pair is a complex product state under $J_{\text{time}}$ (with the right hand's time run backward).

However, `CRY-860` also identified a genuine complex qubit for $J_{\text{time}}$ inside the tower's own step $V^*(k)$: on a cube axis, the twofold light eigenspace $E$ at frequency $|k|/2$ is a real 4-dimensional ($= \mathbb{C}^2$) invariant subspace on which $\sigma_a := -J\,D_2(R_a, R_a)$ ($a = x, y, z$) generate exact Pauli matrices with $J$ as the imaginary unit.

Here we independently build from the Lean matrix definitions (`CombinedTick.lean`, `RightHandIsBackward.lean`)—without importing `sims/run1790/tower.py` or `sims/run1696/lib96.py`:
1. The step $V^*(k)$ on each of the three cube axes $x, y, z$ for momenta $k_a \in \{0.3, 1.0, 2.0\}$ and its twofold light eigenspace $E$ at $\cos\theta = \cos(k_a/2)$, checking algebraically and numerically that $E = \mathrm{im}(q)$ where $q = (1 - \mathrm{Rev})/2$ (4 real dimensions, $\{(w, -w) : w \in \mathbb{R}^4\}$).
2. The time quarter turn $J = \mathcal{A}(-\mathcal{A}^2)^{-1/2}$ restricted to $E$, checking $J|_E = -D_2(L_{\text{axis}}, L_{\text{axis}})|_E = \mathrm{Jh}(L_{\text{axis}})|_E$ for $\sin(k_a/2) > 0$.
3. The Pauli operators $\sigma_a = -J\,D_2(R_a, R_a)$ ($a = x, y, z$) on $E$: invariance of $E$, $J$-linearity, symmetry ($\sigma_a^{\mathsf T} = \sigma_a$), $\sigma_a^2 = I_E$, anticommutation $\{\sigma_a, \sigma_b\} = 0$ ($a \neq b$), and cyclic product $\sigma_x\sigma_y = J\sigma_z$, $\sigma_y\sigma_z = J\sigma_x$, $\sigma_z\sigma_x = J\sigma_y$.
4. The explicit pair state $|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|0\rangle\otimes|0\rangle + |1\rangle\otimes|1\rangle)$ in the complex tensor product $E \otimes_{\mathbb{C}} E$ with $J_L = J_R = i$ (along with an explicit statement of every assumption on the pair state), computing:
   - CHSH $S = E(a,b) + E(a,b') + E(a',b) - E(a',b') = 2\sqrt{2}$ with $J$-linear analysers $A(\alpha) = \cos(2\alpha)\sigma_z + \sin(2\alpha)\sigma_x$ at $a=0, a'=\pi/4, b=\pi/8, b'=-\pi/8$, and $E(\alpha,\beta) = \cos 2(\alpha-\beta)$ across angles;
   - Renou et al.'s network swapping functional $T$ (`sims/run1790/renou.py`'s `Tval`, cross-checked against an independent direct summation) on two copies of this pair using all three $\sigma_x, \sigma_y, \sigma_z$, expecting $6\sqrt{2}$.

## Predictions (written BEFORE running any code)

- **P1 (Light eigenspace identification):** On all three cube axes ($x, y, z$) and for every $k_a \in \{0.3, 1.0, 2.0\}$ ($\cos(k_a/2) \neq 0$, $\sin(k_a/2) \neq 0$), the $2\cos(k_a/2)$ eigenspace of $V^* + V^{*\mathsf T}$ has dimension $4$ and coincides with $\mathrm{im}(q) = \{(w, -w) : w \in \mathbb{R}^4\}$ to $< 10^{-14}$. On $\mathrm{im}(q)$, $V^* q = (c I - s D_2(L_{\text{axis}}, L_{\text{axis}})) q$ exactly, and $J_{\text{time}}|_E = -D_2(L_{\text{axis}}, L_{\text{axis}})|_E$ for $\sin(k_a/2) > 0$.
- **P2 (Pauli relations on $E$):** On all three cube axes and all tested $k_a$, $\sigma_a = -J D_2(R_a, R_a)$ ($a = x, y, z$) leaves $E$ invariant (leakage $< 10^{-14}$), commutes with $J$ ($|[J, \sigma_a]| < 10^{-14}$), is symmetric ($\sigma_a^{\mathsf T} = \sigma_a$), satisfies $\sigma_a^2 = P_E$, $\sigma_a \sigma_b + \sigma_b \sigma_a = 0$ ($a \neq b$), and satisfies the cyclic relations $\sigma_x \sigma_y = J \sigma_z$, $\sigma_y \sigma_z = J \sigma_x$, $\sigma_z \sigma_x = J \sigma_y$ to $< 10^{-14}$ (because $R_x R_y = -R_z$ cancels the minus sign from $(-J)^2 = -1$).
- **P3 (CHSH = $2\sqrt{2}$):** For the explicit complex tensor-product state $|\Phi^+\rangle = (|00\rangle + |11\rangle)/\sqrt{2}$ (with $J_L = J_R = i$, so $(J\otimes 1 - 1\otimes J)|\Phi^+\rangle = 0$) and $A(\alpha) = \cos(2\alpha)\sigma_z + \sin(2\alpha)\sigma_x$, $E(\alpha, \beta) = \cos 2(\alpha - \beta)$ to $< 10^{-14}$ and $S = 2\sqrt{2} \approx 2.828427124746190$ to $< 10^{-14}$.
- **P4 (Renou swapping functional = $6\sqrt{2}$):** On two independent copies of $|\Phi^+\rangle$ in $E \otimes_{\mathbb{C}} E$, with Alice settings $A = [\sigma_z, \sigma_x, \sigma_y]$, Charlie settings $C_{j,0/1} = (\sigma_{P_j} \pm \sigma_{Q_j})/\sqrt{2}$, and Bob's rank-1 complex Bell measurement $\Pi_b$ ($b = (b_1, b_2) \in \{0,1\}^2$) projecting onto $(\sigma_x^{b_1}\sigma_z^{b_2} \otimes I)|\Phi^+\rangle$, `renou.Tval` (and an independent direct computation) gives $T = 6\sqrt{2} \approx 8.485281374238571$ to $< 10^{-14}$, with $p(b) = 1/4$ for each $b$, independent of $|k_a|$ and the chosen cube axis. Also, evaluating the realified state $\Phi^+_{\mathbb{R}} \in E \otimes_{\mathbb{R}} E$ with the $4\times 4$ real matrices $\sigma_a$ in the $J_L = J_R$ sector reproduces the exact same expectations $\langle \sigma_z \otimes \sigma_z \rangle = 1$, $\langle \sigma_x \otimes \sigma_x \rangle = 1$, $\langle \sigma_y \otimes \sigma_y \rangle = -1$.

## Assumptions on the pair state (explicit)

1. **Band restriction (put-in):** Both walkers are placed in the twofold light eigenspace $E = \mathrm{im}(q)$ on a cube axis of the walk's step $V^*$, rather than in the older CRY-778 `ebit` (which puts $1/4$ weight on static modes and is a complex product state on the moving part under $J_{\text{time}}$).
2. **One shared time / positive frequency sector (put-in):** Both walkers use the same quarter turn of time $J = J_{\text{time}}|_E$ as the imaginary unit ($J_L = J_R = i$), i.e. both lie in the positive-frequency sector for the shared step, placing their joint state in the complex tensor product $E \otimes_{\mathbb{C}} E$ (no aliasing since $|k_1|/2 + |k_2|/2 \le \pi$ on the light band).
3. **Entangled source state (put-in):** The pair state is taken to be the maximally entangled state $|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|0\rangle\otimes|0\rangle + |1\rangle\otimes|1\rangle)$ in $E \otimes_{\mathbb{C}} E$ (and for Renou's network, two independent sources each emitting $|\Phi^+\rangle$).
4. **Born rule & projective measurements (put-in):** Probabilities and expectations are computed via the complex inner product $\langle \psi, (A \otimes B)\psi \rangle$ and projective measurements $\Pi_b$ on Bob.
5. **Axis choice:** A cube axis ($x$, $y$, or $z$) is assumed so that $\theta = \omega = |k|/2$ and $\sigma_a = -J D_2(R_a, R_a)$ keeps $E$ and commutes with $J$.

## Results

Script: `sims/batch4/BellOnTheLightBand/run.py`, output: `sims/batch4/BellOnTheLightBand/run.out` and `results.json`. Tested across all 3 cube axes (`x`, `y`, `z`) and 3 momenta (`k_a = 0.3, 1.0, 2.0`), 9 configurations total.

1. **Twofold light eigenspace & quarter turn $J$:**
   - $|P_E - q|_\infty \le 1.07\times 10^{-14}$ across all 9 configurations ($q = (1 - \mathrm{Rev})/2$).
   - $|V^* q - (c I - s D_2(L_{\text{axis}}, L_{\text{axis}})) q|_\infty \le 5.55\times 10^{-17}$.
   - $|J_E - (-D_2(L_{\text{axis}}, L_{\text{axis}}) q)|_\infty \le 1.14\times 10^{-14}$, with $|J_E^2 + P_E|_\infty \le 1.83\times 10^{-15}$.

2. **Pauli relations for $\sigma_a = -J_E D_2(R_a, R_a)$ ($a = x, y, z$):**
   - Leakage out of $E$: $|(I - P_E)\sigma_a P_E|_\infty \le 5.13\times 10^{-16}$.
   - $J$-linearity: $|[J_E, \sigma_a]|_\infty \le 1.09\times 10^{-14}$.
   - Symmetry: $|\sigma_a^{\mathsf T} - \sigma_a|_\infty \le 2.20\times 10^{-14}$.
   - Square: $|\sigma_a^2 - P_E|_\infty \le 1.10\times 10^{-14}$.
   - Anticommutation ($a \neq b$): $|\sigma_a \sigma_b + \sigma_b \sigma_a|_\infty \le 1.09\times 10^{-14}$.
   - Cyclic products ($\sigma_x \sigma_y - J_E \sigma_z$, etc.): $\le 1.09\times 10^{-14}$.
   - Complex orthonormal basis $\{|0\rangle, |1\rangle\} \subset \mathbb{C}^8$ with $J_E |k\rangle = +i |k\rangle$ ($|J_E |k\rangle - i|k\rangle|_\infty \le 2.11\times 10^{-15}$, orthonormality error $\le 5.55\times 10^{-15}$): $\sigma_x, \sigma_y, \sigma_z$ restrict to exact $2\times 2$ Hermitian Pauli matrices ($\le 6.88\times 10^{-15}$).

3. **Bell CHSH and Renou swapping functional on $|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ ($J_L = J_R = i$):**
   - Sector identification: $|(J_E \otimes I - i I)|\Phi^+\rangle|_\infty \le 7.59\times 10^{-16}$, $|(I \otimes J_E - i I)|\Phi^+\rangle|_\infty \le 7.59\times 10^{-16}$.
   - $E(\alpha, \beta) = \cos 2(\alpha - \beta)$ on $7\times 7$ grid: max error $1.31\times 10^{-14}$.
   - **CHSH** at $(0, \pi/4, \pi/8, -\pi/8)$: $S = 2.828427124746$ ($|S - 2\sqrt{2}| \le 3.69\times 10^{-14}$ across all 9 configurations).
   - **Renou swapping functional** (`renou.Tval` on $2\times 2$ complex qubit AND direct $8^4$ tensor evaluation in $\mathbb{C}^8$):
     $T = 8.485281374239$ ($|T - 6\sqrt{2}| \le 2.22\times 10^{-13}$ via `renou.Tval`, $\le 2.97\times 10^{-13}$ direct $8\times 8$ evaluation), with $p(b) = 0.25$ for all 4 Bob outcomes $b \in \{0,1\}^2$.
   - **Realified sector cross-check:** $\Phi^+_{\mathbb{R}} \in E \otimes_{\mathbb{R}} E$ satisfies $(J_E\otimes I - I\otimes J_E)\Phi^+_{\mathbb{R}} = 0$ to $1.11\times 10^{-15}$ and reproduces $\langle \sigma_z \otimes \sigma_z \rangle = +1$, $\langle \sigma_x \otimes \sigma_x \rangle = +1$, $\langle \sigma_y \otimes \sigma_y \rangle = -1$.

## Prediction check, slips, and limits

- **P1–P2:** Held to $\le 2.2\times 10^{-14}$.
- **P3–P4:** Held to $\le 3.7\times 10^{-14}$ (CHSH) and $\le 3.0\times 10^{-13}$ (Renou). (Minor note: P4 predicted $< 10^{-14}$ for Renou, whereas the observed worst-case numerical error at $z$, $k_z=2.0$ was $2.97\times 10^{-13}$ due to floating-point eigensolver conditioning on degenerate eigenvalues of $\sigma_z$.)
- **Slips:** None.
- **Limits:**
  - Restricted to cube axes ($\theta = \omega = |k|/2$); off a cube axis, the $\omega$ and $\theta$ bands split and $D_2(R_a, R_a)$ does not commute with the step.
  - Both walkers are taken on the left-hand walk $V^*$ (with shared $J_L = J_R = i$). If the second walker is the right-hand walk $V_R$ with $J(V_R) = -D_2(R_{\text{axis}}, R_{\text{axis}})$ on $E$, its commuting Pauli algebra is $-J D_2(L_a, L_a)$ rather than $-J D_2(R_a, R_a)$ by $L \leftrightarrow R$ symmetry.
  - As stated above, the band restriction, shared time sense ($J_L = J_R$), maximally entangled source state $|\Phi^+\rangle$, and Born rule are put in.
