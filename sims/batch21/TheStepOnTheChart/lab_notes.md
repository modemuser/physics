# W3 `TheStepOnTheChart`: Lab Notes

**New relative to:** Batch 19 `U11`, `W1 NoClockInTheStep`, `W2 TheFieldIsTheMap3D`.
**Spine section:** `Gravity: the two counts as clock and ruler` / `Conformal invariance and mass`.

## Predictions (Written Before Running)
1. **1+1D radial/tortoise chart $(x_*, t)$ with $dx_* = (\psi^2/N)\,dx$:**
   - Under the Weyl scaling $ds^2 = N^2(x)\,[dt^2 - dx_*^2]$, the massless 1+1D Dirac equation is **strictly conformally invariant**: setting $\tilde\psi = \sqrt{N}\psi$? Wait: check exact conformal spin weight in 1+1D ($d=2$, $(d-1)/2 = 1/2$, $\sqrt{g_{1D\text{ space}}} = N$, wait: $\sqrt{-g} e_a^\mu \gamma^a \nabla_\mu \psi$ with 2-component spinor in $d=2$: $\psi = N^{-1/2} \tilde\psi$ makes the kinetic term $i(\gamma^0 \partial_t + \gamma^1 \partial_{x_*})\tilde\psi$ **exact** free flat space at ALL orders in $u$!).
   - With mass $m > 0$: $N(x_*) m \tilde\psi$ survives as the unique breaking term (`E = m N(x_*)` in the rest frame), reproducing `W1-B1`'s gravitational fall.
   - Numerically on the discrete walk: an $m=0$ wavepacket on $(x_*, t)$ moves at exact unit speed $dx_*/dt = 1$ with zero reflection (`|v_* - 1| < 1e-4`), whereas an $m > 0$ wavepacket with uniform coin $C(m)$ on uniform $x_*$ does not fall (`dx_* = 0`), while $C(m N(x_*))$ falls identically to `W1-B1`.
2. **3+1D conformal chart obstruction (SymPy exact):**
   - Factoring $N^2$ out of isotropic Schwarzschild $ds^2 = N^2 [dt^2 - n^2(r)\, d\mathbf{x}^2]$ with $n(r) = \psi^2/N = (1+u)^3/(1-u) = 1 + 4u + 7u^2 + \dots$:
   - While 3D isotropic conformal metric $g_{ij}^{\text{opt}} = n^2(r)\delta_{ij}$ has zero 3D Cotton tensor (conformally flat), its **3D Ricci tensor $R_{ij}^{\text{opt}}$ is NONZERO already at first order $O(M/r^3)$**: $R_{ij}^{\text{opt}} = -2 (3\hat{r}_i\hat{r}_j - \delta_{ij}) M / r^3 + O(M^2/r^4)$, while the optical Ricci scalar vanishes at first order ($R_{\text{opt}} = O(M^2/r^4)$) because $\nabla^2 u = 0$!
   - Thus on $(3+1)$D, the two-rules light walk **cannot** be mapped globally to a uniform flat Cartesian walk (any coordinate flattening along radial rays leaves tangential curvature $O(M/r^3)$ that produces $4M/b$ light bending). Along any 1D radial ray, however, $m=0$ is locally exact in $r_*$ and $m>0$ breaks it via $m N$.

## Actual Outcomes (Plain Report)
- **Symbolic (SymPy):**
  - Optical refractive index $n(u) = \psi^2 / N = (1+u)^3/(1-u) = 1 + 4u + 7u^2 + 8u^3 + 8u^4 + O(u^5)$, $\ln n(u) = 4u - u^2 + \frac{4}{3}u^3 - \frac{1}{2}u^4 + O(u^5)$.
  - 1+1D Dirac conformal rescaling $\psi \mapsto N^{1/2}\psi$ cancels the spatial connection term with exact residual `0` (`dx_* = (\psi^2/N) dx` makes $m=0$ **strictly** the free uniform walk at all orders in $u$).
  - 3D optical Ricci tensor $R_{ij}^{\text{opt}}$ on axis $(r, 0, 0)$ is nonzero already at **first order** $O(M/r^3)$: $R_{xx}^{\text{opt}} = -4M/r^3 + 2M^2/r^4 + O(M^3)$, $R_{yy}^{\text{opt}} = R_{zz}^{\text{opt}} = 2M/r^3 - 4M^2/r^4 + O(M^3)$, while the optical Ricci scalar vanishes at first order ($\nabla^2 u = 0$) and enters at second order $R_{\text{opt}} = -6M^2/r^4 + O(M^3)$.
- **Numerical 1D walk on chart $(x_*, t)$ (`L=2000`, `dx_* = 0.25`, `j0=600`):**
  - **Light ($m=0$):** $c_* = 1.00000000$ on the chart, matching coordinate speed $N/\psi^2$ to `(dx/dt)/(N/psi^2) = 0.999981`.
  - **Uniform mass $m$ (no $N$ in $m$):** `dj = +4.08e-08`, $v^2 = 1.03\times 10^{-18}$ (no fall, prediction `0` confirmed).
  - **Conformal-breaking mass $m N(x_*)$:** falls inward (`dj = -6.68`, `dx = -1.23`, `x_end = 153.907`), reaching $v^2 = 0.000516$ vs exact dispersion prediction $1 - \sin^2(m_* N)/\sin^2(m_* N_0) = 0.000513$ (`< 0.6%` error).
