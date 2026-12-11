# Lab Notes: C1 `OrderingOfTheStep`

**Status:** Loose-end verification (`CRY-865`).

## Searched first
- `.venv/bin/python scripts/registry.py find "ordering step symmetric Fy Fx"` -> 0 hits; `"palindromic Weyl Lorentz fourth order"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "symmetric ordering"` -> 3 lines (`CRY-865` in `MAP.md` & `crystal.jsonl`, `sims/run1684/lab_notes.md`); `"palindromic"` -> 131 lines (`CRY-603`, `QUA-130`, `MAP.md`).
- Inspected `CRY-603`, `CRY-613`, `CRY-621`, `CRY-636`, `CRY-748`, `CRY-810`, `CRY-865` in `registry/results/crystal.jsonl`, `notes/batch4/CRY859.md`, `Physics/SpaceTime/CombinedTick.lean`, `Physics/SpaceTime/LeadingLorentzViolationOnTheWalk.lean`, and `Physics/Matter/MaxwellFromTheTick.lean`.
- `ls -la sims/batch5/OrderingOfTheStep notes/batch5/OrderingOfTheStep.md` -> both free.

## Predictions (written BEFORE writing or running `analyze.py`)

We compare the **ordered step** ($A_{\text{ord}}(k) = F_z(k_z) F_y(k_y) F_x(k_x)$, $B_{\text{ord}}(k) = F_x(k_x) F_y(k_y) F_z(k_z)$, $V_{\text{ord}} = \mathrm{Rev}_8 \mathrm{diag}(A_{\text{ord}}, B_{\text{ord}}) S_8$) against the **symmetric (palindromic) step** of `CRY-865` / `CRY-603`:
$$A_{\text{sym}}(k) = F_x(k_x/2)\, F_y(k_y/2)\, F_z(k_z)\, F_y(k_y/2)\, F_x(k_x/2), \qquad F_a(\theta) = \cos(\theta/2) I_4 - \sin(\theta/2) L_a.$$

1. **Reversal law (`CRY-613`, `CRY-621`):**
   - For any orthogonal forward block $A(k)$, `S8 V(-k) S8 = V(k)^{-1} <=> B(k) = A(-k)^T`.
   - For $A_{\text{ord}}$, this uniquely selects $B_{\text{ord}} = F_x F_y F_z \neq A_{\text{ord}}$.
   - For $A_{\text{sym}}$, because palindromic order reverses back to itself, $A_{\text{sym}}(-k)^{\mathsf T} = A_{\text{sym}}(k)$, forcing $B_{\text{sym}}(k) = A_{\text{sym}}(k)$ identically. Thus **both** orderings satisfy the `T2` reversal law, while $V_{\text{sym}}$ has identical forward and backward blocks.
2. **Unitarity & published Weyl walk (`CRY-636`):**
   - Both $A_{\text{ord}}$ and $A_{\text{sym}}$ are products of orthogonal factors in $SO(4)$, so both $V_{\text{ord}}$ and $V_{\text{sym}}$ are **exact orthogonal (`O(8)`)**.
   - On $A_{\text{ord}}$ (`CRY-636`), $A_{\text{ord}}$ IS the published Weyl walk (half-trace $c_x c_y c_z - s_x s_y s_z$ on its 2D complex subblocks? Wait: check both $E_{\text{Weyl}}$ $\cos E = c_x c_y c_z - s_x s_y s_z$ and whether $A_{\text{sym}}$'s half-trace drops the $s_x s_y s_z$ cubic term!).
   - Under `A_sym`, because $B_{\text{sym}} = A_{\text{sym}}$, all `O(k^2)` turn-ordering commutators vanish from $A_{\text{sym}} - B_{\text{sym}}$, removing the cubic handed term $k_x k_y k_z$ on the Weyl block (`CRY-603`) and removing the single-cone $\pm E_0$ Landau splitting in a uniform magnetic field (`CRY-865`).
   - Also check whether `V_sym` keeps or alters the exact spectrum $\{0, \pi, \pm\omega, \pm\theta, \pm(\pi-\theta)\}$ and annihilator polynomial `(V^2 - 1)(W - 2C)(W^2 - 2(1 + \Pi)) = 0` of `CombinedTick.lean`! Wait: $A_{\text{sym}} \in SO(4) \cong SU(2)_L \times SU(2)_R$ has scalar trace $\cos E_{\text{pal}}(k)$ with `sin^2 + cos^2 = 1`, wait — `B_{\text{sym}} A_{\text{sym}} = A_{\text{sym}}^2 \neq I_4`! Whereas in `V_ord`, $B_{\text{ord}} = A_{\text{ord}}(-k)^{\mathsf T}$, Wait: what is $\mathrm{det}(W - \lambda)$ for $V_{\text{sym}}$? Since $A_{\text{sym}} = \cos\phi I_4 - \sin\phi (\hat{n}\cdot L)$ is pure quaternion-unit form ($c_0 I_4 + \sum v_a L_a$), $B_{\text{sym}} = A_{\text{sym}}$, wait: $\mathrm{Re}(A_{\text{sym}}) = c_0 I_4$, $S_8$-orthogonal quartet eigenvalues $\pm e^{\pm i\theta}$ have $\cos 2\theta = 2 c_0^2 - 1$? Let's test!
3. **Fourth-order Lorentz result (`CRY-810`, `CRY-748`):**
   - Look at `LeadingLorentzViolationOnTheWalk.lean` (`CRY-748`) and `LorentzBoostOfSolutions.lean` (`CRY-810`): they study the scalar massive dispersion $\cos\omega = F(a, b, c, \nu) = c_a c_b c_c c_\nu + s_a s_b s_c s_\nu$, which has $\Delta_4 = \mathbf{2 a b c \nu} - \frac{1}{3}(a^2 b^2 + b^2 c^2 + c^2 a^2 + \nu^2(a^2+b^2+c^2))$.
   - Under `symmetric` ordering (with mass angle $\nu$, either symmetric $\nu/2$-split or outer mass), the odd parity-violating cubic/quartic term $2 a b c \nu$ (and any cubic $a b c$ in massless Weyl) vanishes by $k_a \to -k_a$ reflection symmetry (`E(k) = E(-k)`), and the quartic $Q_4$ coefficient shifts from `ordered` to `symmetric` (`CRY-603`, `CRY-865`!). Let's check exact quartic `Delta_4` of BOTH $\omega$ and $\theta$ bands (and massive Dirac / Klein-Gordon extension) for `ordered` vs `symmetric`!
4. **Maxwell on the tick (`Physics/Matter/MaxwellFromTheTick`):**
   - Because `A_ord(k) = I_4 - \frac{1}{2}(k_x L_x + k_y L_y + k_z L_z) + O(k^2)` and `A_sym(k) = I_4 - \frac{1}{2}(k_x L_x + k_y L_y + k_z L_z) + O(k^2)` share the **exact same $O(1)$ and $O(k)$ expansions**, `Vs_sym` has the exact same `phiVec a` `-1` eigenspace at $k=0$ and obeys all four Maxwell equations at $O(k)$ with $O(|k|^3)$ remainders (the numerical constant in the $O(|k|^3)$ bound may shift slightly).
5. **Overall expectation before computing:**
   - The tower forces the **reversal law** ($B(k) = A(-k)^{\mathsf T}$) and **orthogonality** ($F_a \in SO(4)$), both of which are satisfied by BOTH `ordered` and `symmetric` steps! Maxwell's equations survive on both, while `ordered` carries the handed `2abc nu` term and split zeroth Landau level ($\pm E_0$) and `symmetric` eliminates odd-parity $a b c \nu$ terms, alters $O(k^3)/O(k^4)$ anisotropy, and (per `CRY-865`) gaps the doublers at $(\pm\pi/2, \pm\pi/2)$ in a magnetic field. Check carefully whether `CombinedTick` / `CRY-748` / `CRY-810` require `ordered`, or whether the tower's axioms leave `ordered` vs `symmetric` **free** (or force one through an exact obstruction)!

## Results (computed exact in SymPy + numpy via `analyze.py`, saved in `results.json`)
1. **Reversal law & unitarity (`CRY-613`, `CRY-621`):**
   - `S_8 V(-k) S_8 = V(k)^T` (`T2`) holds identically for **both** `V_ord` and `V_sym` (while `T1` fails for both by `0.701` / `0.712`); both are exact `O(8)` orthogonal.
   - `B_sym(k) = A_sym(-k)^T = A_sym(k)` identically (`B_ord(k) = F_x F_y F_z != A_ord(k)`).
2. **Traces, spectrum, & published Weyl walk (`CRY-636`):**
   - Both `V_ord` and `V_sym` share the **exact same scalar dispersion** `cos(omega_ord) == cos(omega_sym) == cos(kx/2)cos(ky/2)cos(kz/2)`.
   - Moreover, `[Rev8, V_sym] = 0` identically and `cos(2 * theta_sym) = 2(cx*cy*cz)^2 - 1 = cos(2 * omega_sym)` holds **to all orders** (collapsing `CombinedTick.lean`'s degree-5 annihilator to `(V_sym^2 - I)(W_sym^2 - 4 C^2 I) = 0`, verified symbolically modulo `c^2 + s^2 = 1`). Thus `theta_sym(k) == omega_sym(k)` identically everywhere, removing the distinct quartet band dispersion of `CombinedTick`.
   - On the 4x4 Weyl block `A`, `tr(A_ord)/4 = cx*cy*cz - sx*sy*sz` (giving an odd-parity `O(K^3)` shift `+K^3 n1 n2 n3 / 4` in `weyl2_ord` and `0.07480` parity asymmetry at `(0.4, -0.7, 0.5)`), whereas `tr(A_sym)/4 = cx*cy*cz` (`O(K^3)` handed term vanishes identically).
   - On `V`'s quartet branch `theta`: `theta2_ord` has **4x larger** quartic Lorentz violation (`-K^4 (n1^2 n2^2 + n1^2 n3^2 + n2^2 n3^2)/12`) than `theta2_sym` (`-K^4 (...)/48`, matching `omega2` identically to all orders).
   - Massive `Wtick(m)` (`VsR = T1 * V^T * T1^T` per `RightHandIsBackward.backward_Vs_one`, mass-shell residual `2.22e-16`) preserves `k_x -> -k_x` symmetry in both orderings (`split = 0.0`).
3. **Fourth-order Lorentz result (`CRY-748`, `CRY-810`):**
   - In `WalkOnLinksLaw`, `cos omega = cos(a)cos(b)cos(c)cos(nu) - sin(a)sin(b)sin(c)sin(nu)` comes from the 4 commuting link shifts `(1/4) sum cos(k . s_i - nu)`, completely **independent** of the `V_ord` vs `V_sym` operator ordering (`Delta_4` holds unchanged regardless of operator ordering).
4. **Maxwell on the tick (`Physics/Matter/MaxwellFromTheTick`):**
   - In the Walsh basis, `V_ord` and `V_sym` are identical at `O(1)` and `O(K)`. At `O(K^2)`, both parity-diagonal `4x4` blocks (`[0,2,3,4]` including the `[2:5,2:5]` 3-vector `F_+` block, and `[1,5,6,7]` `F_-`) have `diff_K2 = 0`, while all **24 cross-parity entries** (`hVec`, `Kcross`, `Ktop` linking `Rev=+1` and `Rev=-1`) differ at `O(K^2)` because `[Rev, V_sym] = 0` decouples the two parities to all orders. At `O(K^3)`, `diff_K3[2:5,2:5]` is also nonzero (`±(n1^2+n2^2)n3/16, ±n1^2 n2/16`).
5. **2D uniform magnetic field (`Fz = I_4`):**
   - On `N = 30` (`beta_step = 2*pi/30`, `dx = 2` plaquette flux `Phi = 4*pi/15 = 0.837758`, `beta_eff = 2*pi/15`), `A_ord = Fy Fx` and `A_sym = Fx_h Fy Fx_h` are isospectral (`max diff <= 2.7e-15`). On `V` at `ky = 0`, `V_ord` has `30` zero modes (`±0.15191`) vs `38` zero modes (`±0.017849`) for `V_sym`, which is a strong-flux parity-ring artifact at `ky = 0`: shifting to `ky = 0.13` drops `V_sym`'s zero modes back to `30` (`±0.005486` vs `±0.161816` in `V_ord`).
   - In the genuine **weak-flux regime** (`N = 240`, plaquette flux `2*pi/60 = pi/30 = 0.10472`, `beta_eff = 2*pi/120 = pi/60 = 0.052360`), `V_ord` keeps `240` zero modes and pushes `16` split zeroth Landau levels out to `±0.050202`, whereas `V_sym` restores all `16` to exact `0` (`256` zero modes for **both** `ky = 0` and `ky = 0.13`, lowest nonzero `±0.320749`), cleanly verifying `CRY-865` inside `V`.
6. **Slips & failed expectations disclosed:**
   - Pre-run notes line 26 wrote a sign typo `+ s_a s_b s_c s_nu` in `WalkOnLinksLaw` (whose true `-` sign gives `+2abc nu`, verified in `analyze.py` and `CRY-748`).
   - Pre-run notes guessed `CRY-865` might gap doublers vs split zeroth Landau levels on `A_sym`, and initially misread the strong-flux `N=30, ky=0` check as `2*pi/15` (`diff_K2` cross-parity coupling was also overlooked in the first draft, plus `VsRn` initially passed `Vn` instead of `Vn.T`). All four are corrected in `analyze.py` (`N=240` weak-flux test, exact `24` cross-parity entries, `T1n @ Vn.T @ T1n.T`, and `poly_mod_unit_circle` annihilator check).
7. **Verdict:** **FREE** under the tower's structural requirements (`T2` reversal, `O(8)` unitarity, Maxwell through `O(k^2)` on the 3-vector block, and `WalkOnLinksLaw` `Delta_4` hold under both; note `V_sym` uses 5 axis factors rather than `ThirdsOnLinks.three_thirds` `BOT-339`, and forces `theta_sym == omega_sym` identically).
