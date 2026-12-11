# Lab Notes: A7 `OctonionMeetsPair`

**Status:** Exploration (leads, not results).

## Searched first
- `.venv/bin/python scripts/registry.py find "forward block backward block octonion"` -> 0 hits; `"RightHandIsBackward DiracOnThePair"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "OctonionMeetsPair"` -> 0 hits; `"RightHandIsBackward"` -> 40 lines (`CRY-623`, `CombinedTick`, `DiracOnThePair`, `BellOnTheLightBand`, etc.).
- Inspected `Physics/SpaceTime/CombinedTick.lean`, `RightHandIsBackward.lean`, `DiracOnThePair.lean`, and `notes/batch4/E16TwoQuaternions.md`.
- `ls -la sims/batch5/OctonionMeetsPair notes/batch5/OctonionMeetsPair.md` -> both free.

## Predictions (written BEFORE running any script)
1. **Isomorphism test on our walk $V^*$'s `(forward block, backward block)`:**
   - **Exact answer: FALSE.** In `Physics/SpaceTime/CombinedTick`, both the forward block $A = F_z F_y F_x$ and the backward block $B = F_x F_y F_z$ use the **same** left turns $L_x, L_y, L_z$, giving first-order directional operators $X_a = \mathrm{diag}(L_a, L_a)$ (or `Gh L_a = -S_8 diag(L_a, L_a) S_8`).
   - Their triple product is $X_1 X_2 X_3 = \mathrm{diag}(-I_4, -I_4) = -I_8$ ($\mathrm{tr} = -8$), whereas in $\mathbb{O} = \mathbb{H} \oplus \mathbb{H}l$, $L_{e_1} L_{e_2} L_{e_3} = \mathrm{diag}(L_1 L_2 L_3, R_1 R_2 R_3) = \mathrm{diag}(-I_4, +I_4)$ ($\mathrm{tr} = 0$). Since $\mathrm{tr}(X_1 X_2 X_3) \neq \mathrm{tr}(L_{e_1} L_{e_2} L_{e_3})$, **no** invertible linear map $P \in GL_8(\mathbb{R})$ conjugates $(X_1, X_2, X_3)$ to $(L_{e_1}, L_{e_2}, L_{e_3})$.
   - (Even on the right-turn tick $V_R$, $\mathrm{diag}(R_a, R_a)$ has $R_1 R_2 R_3 = +I_4$ with $\mathrm{tr} = +8 \neq 0$, also not isomorphic.)
   - **Wait: what IS isomorphic to $(\mathbb{H}, \mathbb{H}l)$ with $L_{e_1..e_3} = \mathrm{diag}(L_a, R_a)$?** Either (i) the pair of **chiral forward blocks** `(A_L, A_R)` of the Dirac pair `(V_L, V_R)`, or (ii) the sign-flipped pair `diag(L_a, -L_a)` (which conjugates to `diag(L_a, R_a)` via $U = \mathrm{diag}(I_4, C)$ where $C = \mathrm{diag}(1,-1,-1,-1)$).
2. **What $e_4..e_7$ do in our walk's terms:**
   - **Inside our single 8-wire walk $V^*$:** **Nothing present.** No 4 further anticommuting square-$-1$ operators exist on our 8 wires alongside $\mathrm{diag}(L_a, L_a)$ (nor alongside $\mathrm{diag}(L_a, R_a)$ if one restricts to $V^*$): $\mathrm{Rev}_8$ commutes with $\mathrm{diag}(L_a, L_a)$ (and has $4\times 4$ blocks of $\det +1$, whereas $L_{e_4..e_7}$ have off-diagonal blocks $\pm D_a$ of $\det -1$, so $\mathrm{Rev}_8$ cannot lie in $\operatorname{span}(L_{e_4..e_7})$!); $S_8$ has eigenvalues $+1$ and $-1$ (not $-I_8$ when squared? Wait: $S_8^2 = +I_8$, not $-I_8$, and does not anticommute with $\mathrm{diag}(L_a, R_a)$); and the mass coupling $K = \begin{pmatrix}0 & -T_1^{\mathsf T}\\ T_1 & 0\end{pmatrix}$ of `DiracOnThePair` lives on the **16-dimensional** pair space $V_L \oplus V_R$, not on the 8-wire single walk $V^*$.
   - **Relation to the chiral pair's intertwiner $Mm$:** On $(\mathbb{H}_L, \mathbb{H}_R)$ directly, $D_a = L_{b_a} C$ ($a = 4..7$, $b_a = 1, e_1, e_2, e_3$) satisfies $\frac{1}{2}(D_4 - D_5 - D_6 - D_7) = L_{\bar{w}} C = Mm$ (`RightHandIsBackward`), so $\frac{1}{2}(L_{e_4} - L_{e_5} - L_{e_6} - L_{e_7}) = \begin{pmatrix} 0 & -Mm^{\mathsf T} \\ Mm & 0 \end{pmatrix}$ — the 4×4 chiral parity kernel of $T_2 = \mathrm{diag}(Mm, Mm)$ and $T_1 = -S_8 T_2$ (which acts on 16D, not 8D).

## Results (computed via `analyze.py`, saved in `results.json`)
- **Isomorphism test (`exact_statement_isomorphic_fwd_bwd`: `False`):**
  - Triple-product traces: $\mathrm{tr}(X_1 X_2 X_3) = -8$ for $\mathrm{diag}(L_a, L_a)$, $+8$ for `Gh(L_a) = -S_8 \mathrm{diag}(L_a, L_a) S_8` and for $\mathrm{diag}(R_a, R_a)$, whereas $\mathrm{tr}(L_{e_1} L_{e_2} L_{e_3}) = \mathrm{tr}(\mathrm{diag}(-I_4, +I_4)) = 0$.
  - Sign-flipped $\mathrm{diag}(L_a, -L_a)$ and the chiral pair's forward blocks $\mathrm{diag}(L_a, R_a)$ ARE isomorphic to $L_{e_1..e_3}$ via $U = \mathrm{diag}(I_4, C)$ ($C = \mathrm{diag}(1,-1,-1,-1)$).
- **What $e_4..e_7$ do:**
  - $\det(D_4..D_7) = -1$ (vs $\det(I_4) = +1$ for $\mathrm{Rev}_8$); neither $\mathrm{Rev}_8$ nor $S_8$ lies in $\operatorname{span}(L_{e_4..e_7})$. $\mathrm{Rev}_8$ commutes with $\mathrm{diag}(L_a, L_a)$, and $S_8$ neither commutes nor anticommutes.
  - On $\mathbb{O} = \mathbb{H} \oplus \mathbb{H} l$, $\frac{1}{2}(L_{e_4} - L_{e_5} - L_{e_6} - L_{e_7}) = \begin{pmatrix} 0 & -Mm^{\mathsf T} \\ Mm & 0 \end{pmatrix}$ where $Mm = L_{\bar{w}} C$ is the 4×4 parity kernel of `RightHandIsBackward` ($T_2 = \mathrm{diag}(Mm, Mm)$, $T_1 = -S_8 T_2$), whereas `DiracOnThePair.K` lives on the 16D pair $V_L \oplus V_R$, not on the 8-wire single walk $V^*$.

## Slips and limits
- **Status:** Exploration: leads, not results.
- Pre-run notes assumed `Gh L_x Gh L_y Gh L_z = -I_8` like `diag(L_a, L_a)`; SymPy caught the extra minus sign in `Gh X = -S_8 D_2(X, X) S_8`, giving `Gh L_x Gh L_y Gh L_z = +I_8` (`tr = +8 != 0`). Fixed in `analyze.py`; the non-isomorphism conclusion holds even more strongly.
