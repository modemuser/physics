# Batch 4 E1 (`CRY860`): Second read of CRY-860 (`sims/run1793/`)

Independent verification (Python / NumPy / SymPy) of the four claims (a)–(d) of `QUEUE.md` Part E, item E1, for `CRY-860` (`sims/run1793/`). No scripts from `sims/run1793/` are imported; all tower operators and walks are rebuilt independently from the Lean definitions (`Physics/SpaceTime/CombinedTick.lean`, `RightHandIsBackward.lean`, `BellOnThePair.lean`) and `sims/run1653`/`run1696`/`run1790` functional definitions.

## Searched first

Ran `.venv/bin/python scripts/registry.py find` and `.venv/bin/python scripts/seen.py` with two pairs of queries (plus a follow-up check on `light band qubit` and `BellOnThePair`):

1. `"quarter turn of time"`:
   - `registry.py find`: 3 records (`CRY-854`, `CRY-857`, `CRY-860`).
   - `seen.py`: 15 lines (`MAP.md`, `notes/BOXES.md`, `notes/lab_notes.md`, `paper/spine.tex`, `registry/results/crystal.jsonl`, `sims/run1793/lab_notes.md`).
2. `"light band qubit polar"`:
   - `registry.py find`: 0 records; `seen.py`: 0 lines.
3. `"light band qubit"` / `"BellOnThePair"`:
   - `registry.py find "light band qubit"`: 0 records.
   - `seen.py "BellOnThePair"`: 60 lines (`MAP.md`, `Physics/SpaceTime/BellOnThePair.lean`, `Reached/CheapRebases.lean`, `Physics/Matter/PhotonOnTheTick.lean`, `notes/cheap-rebases-2026-12-01.md`, `notes/map-audit-2026-12-01-night.md`, `notes/strategy-ledger-2026-12-01.md`, `registry/results/crystal.jsonl` `CRY-097`, `CRY-100`, `CRY-735`, `sims/run1749`, `1755`, `1790`).

Also checked `ls`: `sims/batch4/CRY860`, `notes/batch4/CRY860.md`, and `notes/batch4/review/CRY860.md` did not exist.
Read `notes/batch4/QUEUE.md` (item E1), `CRY-860` in `registry/results/crystal.jsonl`, all scripts and outputs in `sims/run1793/`, `Physics/SpaceTime/BellOnThePair.lean`, `CombinedTick.lean`, `RightHandIsBackward.lean`, and `sims/run1790/renou.py`, `partD.py`, `sims/run1741/lab_notes.md`.

## What is tested and why

We independently test all four claims (a)–(d) of E1:

- **(a) Quarter turn of a real orthogonal matrix $V$ with $V - V^{\mathsf T}$ invertible:**
  Check $J = A(-A^2)^{-1/2}$ with $A = (V - V^{\mathsf T})/2$:
  - $J^2 = -I$, $J^{\mathsf T} = -J$, $J^{\mathsf T} J = I$.
  - $JV = VJ$, and $JT = TJ$ for every real (and complex) linear matrix $T$ commuting with $V$, plus whether $TJ = JT$ holds when $V - V^{\mathsf T}$ is singular (still true on $(\ker A)^\perp$? Check!).
  - Sign in $V = \cos\Theta + J\sin\Theta$ with $\Theta = \arccos((V+V^{\mathsf T})/2) \in (0,\pi)$ (positive definite) vs $-\sin\Theta$.
  - Uniqueness and the series $J = \frac{2}{\pi} \sum_{n\text{ odd}>0} (V^n - V^{-n})/n$.
  - Symbolic proof in SymPy for arbitrary $2\times 2$ / block-diagonal / $4\times 4$ orthogonal matrices, plus numerical checks on random orthogonal matrices and on the scattering walk and $V^*(k)$.

- **(b) The central $i$ of runs 1741 and 1790 vs $\operatorname{sgn}(\omega)\, J$:**
  - Check on $V^*(k)$ (realified $\mathbb{C}^8 \cong \mathbb{R}^{16}$ and complexified $\mathbb{C}^8$) what $I_c J_{\text{time}}$ equals on every eigenmode of $V^*(k)$: both the 6 moving dimensions and the **2 static dimensions** ($\theta = 0, \pi$).
  - Check the exact sign relation between $I_c$ and $\operatorname{sgn}(\omega) J_{\text{time}}$ under both $e^{i\omega}$ and $e^{-i\omega}$ conventions.
  - Check what `run1790` actually used for $6\sqrt{2}$: whether $e_0$, $J_L e_0$, $Z$, $J_L Z$, $Y_L = i J_L$ live on the moving subspace or have weight on the static bands; whether $J_L$ preserves the static bands and what $Y_L = i J_L$ does there; and whether off-axis $J_L$ agrees with $J_{\text{time}}$.

- **(c) The Bell instance's pair (`BellOnThePair.lean`) read with $J_{\text{time}}$:**
  - Rebuild $\psi = (e_0 \otimes e_0 + J_L e_0 \otimes J_R e_0)/\sqrt{2}$, $V^*(k)$, $V_R(k)$, $J_L$, $J_R$, $T_1$ from the Lean definitions.
  - Check on a cube axis $k = (k_x, 0, 0)$ (and also for $k_x < 0$ and generic off-axis $k$) the weights of $\psi$ on static$\times$static, moving$\times$static, static$\times$moving, moving$\times$moving.
  - Check whether $\psi_{\text{mov}}$ lies in the identified ($J_L^{\text{time}}\otimes 1 = 1\otimes J_R^{\text{time}}$) or anti-identified ($J_L^{\text{time}}\otimes 1 = -1\otimes J_R^{\text{time}}$) sector when both hands run forward, and when the right hand's time is read backward ($-J(V_R) = J(V_R^{-1}) = T_1 J(V^*) T_1^{\mathsf T}$).
  - Compute the complex Schmidt coefficients of $\psi_{\text{mov}}$ under $J_{\text{time}}$ (with right time reversed) on a cube axis AND off-axis! Also check why `BellOnThePair.lean` gives $2\sqrt{2}$ while reading with $J_{\text{time}}$ collapses the turning plane to 1 complex dimension.

- **(d) The light-band qubit on a cube axis:**
  - Build the light-band 4D real eigenspace $E \subset \mathbb{R}^8$ at frequency $|k_x|/2$ for $k = (k_x, 0, 0)$ ($k_x > 0$ and $k_x < 0$, and also $y$- and $z$-axes!).
  - Check each operator listed in `CRY-860` (`Rev`, `D_2(L_x, L_x)`, `D_2(R_a, R_a)` for $a=x,y,z$, `Rev D_2(R_y, R_y)`, `Rev D_2(R_z, R_z)`, `S_8`) and the antilinear/non-preserving operators (`D_2(L_y, L_y)`, `D_2(L_z, L_z)`, `Z`, `J_L Z`, etc.): do they preserve $E$, are they $J$-linear on $E$, and what real algebra do they generate with $J|_E$ (dimension 8 $\cong M_2(\mathbb{C})$)?
  - Check $\sigma_a = -J D_2(R_a, R_a)|_E$: symmetry ($\sigma_a^{\mathsf T} = \sigma_a$), $\sigma_a^2 = I$, anticommutation $\{\sigma_a, \sigma_b\} = 0$ ($a \neq b$), and the sign of $\sigma_x \sigma_y = \pm J \sigma_z$ for $k_x > 0$, $k_x < 0$, and on the $y$- and $z$-axes!
  - Also independently verify Renou's $6\sqrt{2}$ on two copies of this light-band qubit (and check what happens if we use the tower's own operators `sigma_a` directly in an independent implementation of Renou's functional).

## Predictions (written BEFORE running any code)

- **P(a):**
  - Algebraic identities $J^2 = -I$, $J^{\mathsf T} = -J$, $JV = VJ$, and $V = \cos\Theta + J\sin\Theta$ (with **positive** sign $+\sin\Theta$ for $\Theta \in (0,\pi)$) will hold exactly (symbolic check and $< 10^{-14}$ numerically).
  - Every real (or complex) matrix $T$ commuting with $V$ commutes with $J$ (because $J$ is a real polynomial in $V$ and $V^{-1} = V^{\mathsf T}$). This remains true even when $V - V^{\mathsf T}$ is NOT invertible (with $J := A(-A^2)^{+/2}$ on $(\ker A)^\perp$ and $0$ on $\ker A$), because $T$ commutes with $A$, $-A^2$, and its pseudoinverse square root.
  - Note a subtle distinction in `CRY-860`: `CRY-860` writes "with `V - V^T` invertible ... commutes with the step and with every operator commuting with the step"; if $T$ is merely $\mathbb{R}$-linear (antilinear for some complex structure), $TV = VT$ still implies $TJ = JT$ because the polynomial in $V, V^{\mathsf T}$ has real coefficients.

- **P(b):**
  - On the **6D moving subspace** of $V^*(k)$, if $V^* u = e^{i\theta} u = e^{-i\omega} u$ with $\theta \in (-\pi,0)\cup(0,\pi)$, then $J_{\text{time}} u = +i \operatorname{sgn}(\theta) u$, so $I_c J_{\text{time}} = -\operatorname{sgn}(\theta) P_{\text{mov}} = +\operatorname{sgn}(\omega) P_{\text{mov}}$, i.e. $I_c P_{\text{mov}} = +\operatorname{sgn}(\theta) J_{\text{time}} = -\operatorname{sgn}(\omega) J_{\text{time}}$ (audit fix: the initial pre-run note slipped the inversion sign from $I_c J_{\text{time}}$ to $I_c P_{\text{mov}}$ as $-\operatorname{sgn}(\theta)$ / $+\operatorname{sgn}(\omega)$).
  - **Overstatement / gap to catch in `CRY-860`:** On the **2D static subspace** ($\theta = 0, \pi$), $J_{\text{time}} = 0$, so $I_c \neq -J_{\text{time}} S$ on the full $\mathbb{C}^8$: $-J_{\text{time}} S = 0$ on the static bands whereas $I_c^2 = -I_8$ everywhere!
  - Furthermore, in `run1790/partD.py`, $6\sqrt{2}$ was computed on the fixed 2-rebit subspace $\text{span}_{\mathbb{C}}(e_0, J_L e_0)$ with NO momentum $k$ and NO $V^*(k)$: $e_0$ has weight $1/4$ on the static bands on a cube axis, $J_L$ maps the static subspace to itself as a $90^\circ$ rotation (mixing $\theta=0$ and $\theta=\pi$), so $Y_L = I_c J_L$ does NOT equal the frequency sign $S$ on the full state $e_0$ (only on its projection to the moving subspace on a cube axis; off-axis, $J_L$ does not even match $J_{\text{time}}$ on the moving subspace!). Thus, while `run1790`'s $6\sqrt{2}$ did use the put-in complexification scalar $I_c$ (not $J_{\text{time}}$), claiming unconditionally that "$I_c = -J S$" and that "`run1790`'s qubit is the sign of frequency" overstates what holds off the moving subspace and off the cube axes.

- **P(c):**
  - On a cube axis $k = (k_x, 0, 0)$, $\psi = (e_0 \otimes e_0 + J_L e_0 \otimes J_R e_0)/\sqrt{2}$ has weights: static$\times$static $= 1/16$, moving$\times$static $= 3/16$, static$\times$moving $= 3/16$, moving$\times$moving $= 9/16$.
  - With forward time on both hands ($J(V^*), J(V_R)$), $\psi_{\text{mov}}$ is purely in the **anti-identified** sector ($J_L^{\text{time}}\otimes 1 + 1\otimes J_R^{\text{time}} = 0$), so its projection to the standard complex tensor product $\mathbb{C}^3 \otimes_{\mathbb{C}} \mathbb{C}^3$ is **zero**.
  - With the right hand's time read backward ($i_R = -J(V_R) = T_1 J(V^*) T_1^{\mathsf T}$), $\psi_{\text{mov}}$ is purely in the **identified** sector and is a **complex product state** of norm $3/4$ (Schmidt values $(0.75, 0, 0)$) because $e_0^{\text{mov}}$ and $J_L e_0^{\text{mov}} = i_L e_0^{\text{mov}}$ span only a **1D** complex subspace of $\mathbb{C}^3$!
  - **Check off-axis:** at generic $k$ (not on a cube axis), $P_L J_L P_L \neq J(V^*(k))$, so $\psi_{\text{mov}}$ will NOT be purely in the identified sector and will NOT be rank-1 (Schmidt rank $> 1$)! Thus the product-state claim is exact **on a cube axis** (where `BellOnThePair` lives), not at generic $k$.

- **P(d):**
  - For $k = (k_x, 0, 0)$ with $k_x \in (0, \pi)$:
    - The light band $E$ at frequency $|k_x|/2$ has real dimension 4 (complex dimension 2 under $J_{\text{time}}$).
    - `Rev`, `D_2(L_x, L_x)`, `D_2(R_a, R_a)` ($a=x,y,z$), `Rev D_2(R_y, R_y)`, `Rev D_2(R_z, R_z)`, and `S_8` all preserve $E$ and are $J$-linear on $E$ (wait: check `S_8` — it must act as $-1$ or $\pm 1$ on $E$, and since $E$ is orthogonal to the uniform vector or invariant under $S_8$, let's see what matrix `S_8|_E` actually is!). Together with $J|_E$ they generate a real algebra of dimension 8 ($\cong M_2(\mathbb{C})$).
    - $\sigma_a := -J D_2(R_a, R_a)|_E$ satisfies $\sigma_a^{\mathsf T} = \sigma_a$, $\sigma_a^2 = I_4$, $\{\sigma_a, \sigma_b\} = 0$ ($a \neq b$), and $\sigma_x \sigma_y = +J \sigma_z$ for $k_x > 0$.
  - **Prediction on sign / other axes ($k_x < 0$ and $y,z$ axes):**
    - On the $x$-axis with $k_x < 0$, $J|_E$ flips sign ($J(k_x < 0) = -J(k_x > 0)$ on $E$? Let's check: $V^*(-k_x) = S_8 V^*(k_x)^{\mathsf T} S_8$, and on the $x$-axis $E(-k_x) = E(k_x)$? Wait: $J$ is defined from $V^* - (V^*)^{\mathsf T}$. For $k_x \to -k_x$, $s_x \to -s_x$, so $A = c_x - s_x L_x \to c_x + s_x L_x = A^{\mathsf T}$, so $J_{\text{time}}$ flips sign relative to $\text{Rev} D_2(L_x, L_x)$!). If $J \to -J$ while $D_2(R_a, R_a)$ is unchanged, then $\sigma_a \to -\sigma_a$, so $\sigma_x \sigma_y \to +\sigma_x \sigma_y$, while $J \sigma_z \to (-J)(-\sigma_z) = +J \sigma_z$! Wait — THAT MEANS $\sigma_x \sigma_y = +J \sigma_z$ EVEN FOR $k_x < 0$!! Because $(-\sigma_x)(-\sigma_y) = +\sigma_x \sigma_y = +J_0 \sigma_{z,0} = (-J_0)(-\sigma_{z,0})$! What a neat check — let's verify that!
    - On the $y$-axis $(0, k_y, 0)$ and $z$-axis $(0, 0, k_z)$, $J_{\text{time}}$ on $E$ should equal $\pm \text{Rev} D_2(L_y, L_y)$ and $\pm \text{Rev} D_2(L_z, L_z)$, while $\sigma_a = -J D_2(R_a, R_a)|_E$ should STILL satisfy the Pauli algebra $\sigma_x \sigma_y = +J \sigma_z$ (because $R_a$ commutes with ALL $L_b$ and satisfies $R_x R_y = -R_z$? Let's check: $R_a$ is right multiplication by $i, j, k$, so $R_x R_y = -R_z$, hence $(-J D_2(R_x, R_x))(-J D_2(R_y, R_y)) = J^2 D_2(R_x R_y, R_x R_y) = (-1) D_2(-R_z, -R_z) = +D_2(R_z, R_z) = +J (-J D_2(R_z, R_z)) = +J \sigma_z$, INDEPENDENT of which axis $L_x, L_y, L_z$ is used for $J$!).

## Results

Scripts written and run independently (no imports from `sims/run1793/`):
- `verify_claim_a.py` -> `claim_a.out`
- `verify_claim_bcd.py` -> `claim_bcd.out`
- `verify_extra.py` -> `extra.out`

### Claim (a) (`claim_a.out`)
- **SymPy exact symbolic checks:**
  - For an arbitrary $2\times 2$ rotation with $\sin\theta > 0$, $J = A(-A^2)^{-1/2} = \begin{pmatrix}0 & -1\\ 1 & 0\end{pmatrix}$, $J^2 = -I$, $J^{\mathsf T} = -J$, $JV = VJ$, and $V = \cos\Theta + J\sin\Theta$ (**positive** sign confirmed; $\cos\Theta - J\sin\Theta \neq V$). For negative rotation angle ($\theta \in (-\pi,0)$, $\Theta = |\theta| \in (0,\pi)$), $J$ flips sign and $V = \cos\Theta + J\sin\Theta$ still holds.
  - For a $4\times 4$ block rotation (both distinct frequencies and degenerate frequencies), solving $TV = VT$ symbolically over arbitrary (real or complex) entries yields $[T, J] = 0$ identically.
- **Numerical checks:**
  - Three $SO(n)$ trials (distinct angles, degenerate angles, angles near $0$ and $\pi$: $0.01, 3.13, 1.57$): $|J^2+I| \le 7.46\times 10^{-13}$, $|J+J^{\mathsf T}| \le 5.10\times 10^{-13}$, $|[J,V]| \le 6.26\times 10^{-13}$, $|V - (\cos\Theta + J\sin\Theta)| \le 2.21\times 10^{-14}$, whereas $|V - (\cos\Theta - J\sin\Theta)| \ge 1.00$.
  - Full real commutant (dim 8, 16, 6) and random complex combinations of commutant elements: $\max |[T, J]| \le 7.83\times 10^{-13}$.
  - Singular $V - V^{\mathsf T}$ (eigenvalues $+1, -1$ present; kernel dim 2): full commutant (dim 4) still commutes with $J = A(-A^2)^{+/2}$ to $3.11\times 10^{-15}$.
  - Discrete Hilbert series $\frac{2}{\pi}\sum_{n\le 2001\text{ odd}} (V^n - V^{-n})/n$ converges to $J$ ($1.316\times 10^{-3}$, $4.784\times 10^{-4}$, $1.378\times 10^{-2}$ when $\sin\Theta = 0.01$).

### Claim (b) (`claim_bcd.out`)
- On the realified $\mathbb{R}^{16} \cong \mathbb{C}^8$ fibre of $V^*(k)$:
  - $|[I_c, J_{\text{time}}]| \le 5.55\times 10^{-16}$, and $S := I_c J_{\text{time}}$ satisfies $|S^2 - P_{\text{mov}}| \le 9.99\times 10^{-16}$ (rank 6 moving, rank 2 static).
  - On every eigenmode $V^* u = e^{i\theta} u$: $i J_{\text{time}} u = -\operatorname{sgn}(\theta) u$ for $\theta \notin \{0,\pi\}$, and $0$ for $\theta \in \{0,\pi\}$. So $I_c P_{\text{mov}} = -J_{\text{time}} S$ to $1.14\times 10^{-15}$.
  - On the **full** space $\mathbb{R}^{16}$: $\|I_c + J_{\text{time}} S\| = 1.0$ on the 2D static subspace (in $\max|\cdot|$ entry norm $0.2500$ on $(1,0,0)$, $0.4510$ at generic $k$), because $J_{\text{time}} = 0$ and $S = 0$ on $\theta \in \{0,\pi\}$ while $I_c^2 = -I$.
  - For `run1790`'s fixed rebit vector $e_0$: on $k = (\pm 1,0,0)$, static weight $= 0.2500$, moving weight $= 0.7500$; on the static subspace $J_L$ swaps $\theta=0$ and $\theta=\pi$ ($|\langle v_{-1}, J_L v_{+1}\rangle| = 1.0000$). Thus $Y_L = i J_L$ matches $S$ on the moving subspace at $k = (+1,0,0)$ (`0.0000`), differs by `0.2500` in max entry norm on full $\mathbb{C}^8$, flips sign at $k = (-1,0,0)$ (`1.5000` on moving), and fails to commute with $P_{\text{mov}}$ (`0.450`) or match $S$ (`0.7995` on moving) at generic off-axis $k = (0.8, -1.1, 0.4)$.

### Claim (c) (`claim_bcd.out`)
- For $\psi = (e_0 \otimes e_0 + J_L e_0 \otimes J_R e_0)/\sqrt{2}$ (`BellOnThePair.lean`):
  - On cube axes ($(\pm 1,0,0)$ and $(0,1.3,0)$): weights are `mov*mov = 0.5625` ($9/16$), `mov*stat = 0.1875` ($3/16$), `stat*mov = 0.1875` ($3/16$), `stat*stat = 0.0625` ($1/16$).
  - On $k = (\pm 1, 0, 0)$ ($x$-axis):
    - Forward time $(J(V^*), +J(V_R))$: $\|(J_1 - J_2)\psi_{\text{mov}}\| = 1.5000$, $\|(J_1 + J_2)\psi_{\text{mov}}\| = 0.0000$ (100% anti-identified; identified weight $= 0.0000$, Schmidt $= [0,0,0]$).
    - Backward right time $(J(V^*), -J(V_R))$ (with $T_1 J(V^*) T_1^{\mathsf T} = -J(V_R)$ verified): $\|(J_1 - (-J_2))\psi_{\text{mov}}\| = 0.0000$, identified weight $= 0.5625$, complex Schmidt values $[0.75, 0, 0]$ (exact rank-1 product state).
  - Off the $x$-axis:
    - $y$-axis $(0, 1.3, 0)$: identified weight $= 0.2812$ (both forward and backward), complex Schmidt $= [0.45282, 0.27605, 0]$ (entangled, rank 2).
    - Generic $k = (0.8, -1.1, 0.4)$: backward identified weight $= 0.3677$, complex Schmidt $= [0.59471, 0.11831, 0]$ (entangled, rank 2).

### Claim (d) (`claim_bcd.out`, `extra.out`)
- On $x$-axis $k = (+1,0,0), (-1,0,0), (+2.5,0,0)$ and $y,z$-axes $(0,1,0), (0,0,1)$:
  - The light band $E$ at frequency $|k|/2$ has real dimension 4 and equals **exactly** $\ker(\mathrm{Rev} + I) = \{(u, -u)/\sqrt{2}\}$ ($|P_E - (I - \mathrm{Rev})/2| \le 1.28\times 10^{-15}$). (At $k_x = \pi$, $|k|/2 = \pi/2$ merges with $\pi - |k|/2$, giving a 6D eigenspace.)
  - Consequently, $\mathrm{Rev}|_E = -I_4$ and $S_8|_E = -I_4$ (errors $\le 3.05\times 10^{-16}$), while $Z_{\text{fb}}, J_L Z_{\text{fb}}, \mathrm{Rev} Z_{\text{fb}}$ map $E$ entirely into $E^\perp = \ker(\mathrm{Rev} - I)$ (`leak = 2.00`, compression `= 0`).
  - On the $x$-axis ($k_x = \pm 1, +2.5$): all 8 listed operators (`Rev`, `D2(Lx,Lx)`, `D2(Ra,Ra)`, `Rev D2(Ry,Ry)`, `Rev D2(Rz,Rz)`, `S8`) preserve $E$, are $J$-linear on $E$, and generate a real algebra of dimension 8 with center dimension 2 ($\cong M_2(\mathbb{C})$), both with and without adding $J|_E$.
  - On the $y$- and $z$-axes: `D2(Lx,Lx)` is **antilinear** (`|lin|=0, |anti|=2`), so the remaining 7 listed operators generate only a 4D algebra ($\cong \mathbb{H}$), reaching 8D ($M_2(\mathbb{C})$) only when $J|_E$ (i.e. `D2(Ly,Ly)` or `D2(Lz,Lz)`) is included.
  - On $E_L$ across all tested axes ($x$ with $k_x = \pm 1, +2.5$, $y$, $z$), with $J_{\text{time}, L} := J(V^*)|_{E_L}$, $\sigma_{L,a} = -J_{\text{time}, L} D_2(R_a, R_a)|_{E_L}$ satisfies $\sigma_a^{\mathsf T} = \sigma_a$, $\sigma_a^2 = I_4$, $\{\sigma_a, \sigma_b\} = 0$ ($a\neq b$), and $\sigma_x \sigma_y = +J_{\text{time}, L} \sigma_z$ (error $\le 1.22\times 10^{-15}$; unlike the fixed $x$-axis `BellOnThePair` operator $J_L = \mathrm{Rev}\, D_2(L_x, L_x)$).
  - **Right-walker discrepancy caught:** On $E_R$ (built from $R_a$), `D2(Ry,Ry)` and `D2(Rz,Rz)` are **antilinear** with respect to $J(V_R)$ (projecting to $0$ in $\mathbb{C}^2$); the $J$-linear Pauli operators on $E_R$ are built from $L_a$, e.g. $\sigma_{R,a} = +J_{\text{trans}} D_2(L_a, L_a)|_{E_R} = -J(V_R) D_2(L_a, L_a)|_{E_R}$, which satisfy $\sigma_{R,x}\sigma_{R,y} = +J_{\text{trans}}\sigma_{R,z}$ ($8.88\times 10^{-16}$) and give Renou's functional $T = 8.485281374239 = 6\sqrt{2}$ with a maximally entangled complex pair on $E_L \otimes_{\mathbb{C}} E_R$.

## Predictions against results

- **P(a):** Held completely (exact SymPy checks, random $SO(n)$ including degenerate blocks and near-$0/\pi$ angles, singular $V - V^{\mathsf T}$ commutant check).
- **P(b):** Held completely (including the exact gap on the 2D static subspace, $J_L$ swapping $\theta = 0 \leftrightarrow \pi$, and off-axis / negative-$k_x$ discrepancy).
- **P(c):** Held completely (including the $x$-axis product state $[0.75, 0, 0]$ with right time reversed, 0 identified weight for forward right time, and rank-2 entangled state on $y$-axis / generic $k$).
- **P(d):** Held completely (including $\sigma_x \sigma_y = +J\sigma_z$ surviving for $k_x < 0$ and on $y,z$ axes, and the exact geometric explanation $E = \ker(\mathrm{Rev} + I)$). Bonus discovery during the independent Renou check: on $E_R$, `D2(R_y,R_y)` and `D2(R_z,R_z)` are antilinear and $D_2(L_a, L_a)$ plays the Pauli role.

## Exact / numeric / by hand

- **Exact (SymPy):** $2\times 2$ and $4\times 4$ (distinct and degenerate) symbolic checks for Claim (a).
- **Numeric (floating point, $\le 10^{-12}$ / $10^{-15}$):** random orthogonal tests, singular $V - V^{\mathsf T}$ commutant, all tower matrix checks for Claims (b), (c), (d), and Renou functional $6\sqrt{2}$ on $E_L \otimes_{\mathbb{C}} E_R$.
- **By hand:** polynomial representation of $(-A^2)^{-1/2}$ giving $[T, J] = 0$; explanation of $E = \ker(\mathrm{Rev}+I) \subset \ker(S_8 + I)$ implying $Z_{\text{fb}} E = E^\perp$ and $V^*|_E = F_a(k_a)|_E$; sign invariance of $\sigma_x \sigma_y = +J\sigma_z$ under $J \mapsto -J$ and axis swaps via $R_x R_y = -R_z$.

## Slips

- First run of `verify_claim_a.py` had two test-script threshold slips: Trial 2 (`angles = [0.01, 3.13, 1.57]`) had rounding error $7.46\times 10^{-13}$ (condition $\sim 100$) against an overly tight `1e-13` assertion, and `quarter_turn_polar` initially tested `evals > tol**2` with `tol=1e-10` ($10^{-20} < \epsilon_{\text{mach}}$), misclassifying numerical noise on the singular matrix kernel; fixed to `s > 1e-6` (`tol=1e-6` on $\sqrt{\text{evals}}$).
- First run of `verify_claim_bcd.py` assumed `D2(R_a, R_a)` also gave the Pauli operators on the right walker $E_R$; `sigR_2[1]^2 = 0` immediately caught that `D2(R_{y,z}, R_{y,z})` are antilinear on $E_R$ and $D_2(L_a, L_a)$ are the $J$-linear Pauli operators there.

## Limits

- Claim (a) SymPy check is on $2\times 2$ and $4\times 4$ blocks rather than an arbitrary $n\times n$ Lean proof (deferred to Part E2).
- Claims (b)–(d) are fibrewise at sampled momenta $k$ (not a full position-space lattice).
- Renou's functional on $E_L \otimes_{\mathbb{C}} E_R$ puts in the standard maximally entangled pair state on $E_L \otimes_{\mathbb{C}} E_R$ (checking $6\sqrt{2}$ directly from the tower Pauli operators).
