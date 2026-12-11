# Lab Notes: C2 `OwnMassForced`

**Status:** Loose-end verification (`CRY-896`).

## Searched first
- `.venv/bin/python scripts/registry.py find "own mass Brill Lindquist 1/4 1/2"` -> 0 hits; `"steady counts Newton force two body"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "Brill"` -> 250 lines (`H-098`, `CRY-896`, `CRY-793`, `CRY-855`); `"own mass"` -> 40+ lines (`GridAtRestExact.lean`, `TwoBodiesOwnRate`, `CRY-896`, `H098_BrillLindquist.md`).
- Read `notes/batch4/H098_BrillLindquist.md`, `spine/newtons-force.md`, `spine/einstein-beyond-rest.md`, and `CRY-826`, `CRY-829`, `CRY-896` in `registry/results/crystal.jsonl`.
- `ls -la sims/batch5/OwnMassForced notes/batch5/OwnMassForced.md` -> both free.

## Predictions (written BEFORE writing or running `analyze.py`)
1. **Which own-mass definition do the paper's rules force?**
   - **Rule set 1 — Additive steady counts (`CRY-826`, `CRY-829`):** Balance $c(\mathbf{x}) = \frac{1}{8}\sum_\sigma c(\mathbf{x}+\sigma) + s \delta$ is linear in the source $s$, giving $M_i = \frac{2 s_i}{\pi T}$ independent of separation $d$. If $s_i$ (the additive steady source) is held fixed, $m_i = M_i$ (**C1**), so $M_{\text{tot}} - (m_1 + m_2) = 0$ (no $1/d$ binding in the static count sum itself, even though the metric's stress force is $M_1 M_2/d^2$!).
   - **Rule set 2 — Non-additive marking net (`CRY-572`, `run 1636`, vs `CRY-826` limit) + `CRY-818` Newton's force (`spine/newtons-force.md`):**
     - When a marking body holds fixed conversion chance $q_i$ per incoming tick (`2 alpha_i = 1 - u_i`), the far parameter obeys $M_i = m_i(1 - u_i) = m_i(1 - M_j/(2d))$ (**C8**).
     - Remarkably, `H098_BrillLindquist.md` proved $\frac{d M_{\text{tot}}^{\text{C8}}}{d(1/d)} = -M_1^{\text{C8}}(d) M_2^{\text{C8}}(d)$ to ALL orders, so **requiring the change in total ADM/Komar energy $M_{\text{ADM}}(d) - (m_1 + m_2)$ to equal the quasistatic mechanical work $-\int_d^\infty F(s)\,ds$ done against the `CRY-818` stress force $F(s) = M_1(s)M_2(s)/s^2$** forces the **C8 = C11** shielding relation and yields **$k_2 = 1/4$**!
     - Meanwhile, `spine/einstein-beyond-rest.md` works only at $O(1)$ linear order (`EIN-059`, `EIN-077`) and does not fix $O(1/d^2)$ self-energy conventions.
   - **Conformal / local metric definition (`C2`, proper-ruler mass $m_i = M_i(1 + u_i)$):**
     - Wait: in the static two-body metric itself (`spine/newtons-force.md` eqs. for $\psi = 1 + u$, $N = (1-u)/(1+u)$), there is NO throat (`CRY-739`). Measuring the spatial conformal monopole in body 1's local proper coordinates $\tilde{\mathbf{x}} = \psi_1^2 \mathbf{x}$ gives $m_1^{\text{C2}} = M_1(1 + u_1)$ ($k_2 = 1/2$), while measuring the local clock redshift / Kepler test-particle mass in the same buffer zone gives $m_1^{\text{C3}} = M_1 \frac{1+u_1}{1-u_1}$ ($k_1 = 2$, splitting from C2 because $G_{ij} \neq 0$).
2. **Is `1/4` vs `1/2` a measurable physical difference or pure bookkeeping?**
   - **At fixed static configuration $(M_1, M_2, d)$:** Every local metric component ($N, \psi$), ADM/Komar mass $M_1 + M_2$, holding force $F = M_1 M_2 / d^2$, and proper separation $D_{\text{prop}}(d)$ is an invariant function of $(M_1, M_2, d)$ alone — choosing which formula in table `C1..C12` to label "$m_i$" is **pure bookkeeping**.
   - **Across a physical assembly process (varying separation $d \to \infty$ while holding a body's physical invariant fixed):** The split becomes a **measurable physical difference** in **work / total energy $M_{\text{ADM}}(d) - (m_1 + m_2)$ at order $1/d^2$** (and in the **holding force $F(d) = M_1 M_2 / d^2$ at order $1/d^4$**, and **ADM mass shift $\Delta M_{\text{ADM}}/F$**)! Specifically:
     - Holding **local spatial ruler monopole $m_i^{\text{C2}}$ fixed** (the throat/irreducible-mass analogue in BL) makes $M_i(d) = m_i(1 - \frac{m_j}{2d} + \frac{m_j(m_i + m_j)}{4d^2} + \dots)$ and gives $E_{\text{int}} = -\frac{m_1 m_2}{d} + \mathbf{\frac{1}{2}}\frac{m_1 m_2(m_1 + m_2)}{d^2}$, which **violates** the static work balance $E_{\text{int}} \neq -\int_d^\infty F(s)\,ds$ at $O(1/d^2)$ by $+\frac{1}{4}\frac{m_1 m_2(m_1 + m_2)}{d^2}$!
     - Holding **marking-net chance (`C8`) / static stress-work balance (`C11`)** gives $E_{\text{int}} = -\int_d^\infty F(s)\,ds = -\frac{m_1 m_2}{d} + \mathbf{\frac{1}{4}}\frac{m_1 m_2(m_1 + m_2)}{d^2}$, which forces the local spatial monopole $m_i^{\text{C2}}(d) = M_i(1 + M_j/(2d)) = m_i(1 - \frac{m_j^2}{4d^2} + \dots)$ to **shift** at $O(1/d^2)$!

## Results (computed exact in SymPy via `analyze.py`, saved in `results.json`)
- Verified `E_int` exact expressions:
  - `C1` (`CRY-826` fixed additive source $s_i$): $E_{\text{int}} = 0$.
  - `C2` (`BL` local proper-ruler mass): $-\frac{m_1 m_2}{d} + \frac{m_1 m_2(m_1+m_2)}{2d^2} - \frac{m_1 m_2(m_1^2+3m_1 m_2+m_2^2)}{4d^3} + \dots$.
  - `C8` (`CRY-572` fixed marking chance $q_i$) & `C11` (`CRY-818` quasistatic stress work): $\frac{m_1 m_2(4 - \lambda(m_1+m_2))\lambda}{m_1 m_2 \lambda^2 - 4} = -\frac{m_1 m_2}{d} + \frac{m_1 m_2(m_1+m_2)}{4d^2} - \frac{m_1^2 m_2^2}{4d^3} + \dots$ (`d M_tot / d lam == -M1 M2` verified identically to all orders).
- **Measurable difference (`1/4` vs `1/2`):**
  - Static frozen snapshot $(M_1, M_2, d)$: **pure bookkeeping** ($g_{\mu\nu}, M_{\text{ADM}}, F, D_{\text{prop}}$ depend only on $(M_1, M_2, d)$).
  - Measurable differences along assembly:
    - Gauge-free $(E_{\text{int}}, F_J)$ relation ($x = \sqrt{F_J/(m_1 m_2)}$): $E_{\text{int}}^{\text{C2}}(F_J) - E_{\text{int}}^{\text{C8}}(F_J) = +\frac{m_1+m_2}{4} F_J + O(F_J^{3/2})$.
    - Work ratio $\frac{M_{\text{ADM}}(d) - (m_1 + m_2)}{-\int_d^\infty F(s)\,ds}$: `1` identically under `C8/C11` vs $1 - \frac{m_1+m_2}{4d} + O(d^{-2})$ under `C2` (while proper-distance work $-\int F\,dD_{\text{prop}}$ gives $k_2 = -1/4$).
    - Non-uniqueness & $m_1 \to 0$ conflict verified in SymPy: `sym_ODE` satisfies $\frac{d M_{\text{ADM}}}{d\lambda} = -M_1 M_2$ identically yet differs from `C8` at $O(\lambda^2)$ in $M_i$ and $O(\lambda^3)$ in $M_{\text{ADM}}$; `C8` splits from exact static test-mass Killing energy $m_1 N(u_2)$ at $O(d^{-2})$ (`-m1*m2^2/4`).
    - Midplane flux verified: $J_{zz} = N\psi^2 G_{zz}$ gives exact $m^2/d^2$ ($M_1 = M_2 = m$), while bare orthonormal $G_{zz}$ flux gives $m^2/d^2 + \frac{8 m^4}{3 d^4} + O(d^{-6})$.
    - Force law splits at $O(d^{-4})$ by $+\frac{m_1 m_2(m_1^2 + m_2^2)}{4 d^4}$; cross-shifts are $\mp\frac{m_1 m_2^2}{4 d^2}$.

## Slips and limits
- **Pre-run sign slip reported plainly:** In initial pre-run prose I guessed $m_i^{\text{C2}}(d)$ would *increase* by $+\frac{m_i m_j^2}{4d^2}$ under `C8`; exact SymPy expansion of $(1 - \frac{m_2\lambda}{2})(1 + \frac{m_2\lambda}{2}) + \dots = 1 - \frac{m_2^2\lambda^2}{4}$ showed it actually **decreases** by **$-\frac{m_1 m_2^2}{4d^2}$**.
- **Rule-layer contradiction noted after review:** Initial draft overstated `C8` as "jointly forced"; in fact `CRY-826`/`CRY-829` force `C1`, `CRY-572` + postulated coordinate-$d$ work + local shielding force `C8/C11`, while static Killing energy $m_1 N(u_2)$ matches `C2` to all orders.
- Loose-end verification (`CRY-896`).
