# W1 `NoClockInTheStep`: Lab Notes

**New relative to:** `CRY-1205` (run 1889: place-dependent $H = \{N, W\}/2$), `CRY-1311` (run 1897: gated whole-count walk WC failed via reflections), `CRY-649`, `CRY-660`, `CRY-662`, `run 1672` (delay-line light walk).
**Spine section:** `Gravity: the two counts as clock and ruler` / `Matter moves: mass, charge and light`.

## Rule Honoured
**No clock in the step:** At every active place/event, the transition coin $C(m) = \begin{pmatrix}\cos m & i\sin m \\ i\sin m & \cos m\end{pmatrix}$ and hop operator are identical everywhere. Nothing multiplies $W$ or $m$ by $N(x)$ or takes a fractional power $U_e^N$. Place-dependence resides ONLY in:
- Version A: the ruler spacing $n_p(x) = \operatorname{round}(S \psi^2(x))$ places per unit $x$.
- Version B: whole-tick FIFO delay slots $D(j) \in \mathbb{Z}_{\ge 1}$ (pure unitary shifts, zero reflection) attached to each place $j$, with Sturmian/Bresenham distribution matching mean wait $\omega/\alpha = 1/N(j)$.

## Predictions (Written Before Running)
1. **Version A (Ruler-only chain):**
   - Light ($m=0$): coordinate speed $dx/dt = 1/\psi^2(x)$ (misses $N/\psi^2(x)$ by $1/N$, giving only half of GR's Shapiro delay, $\gamma = 1$, no clock redshift).
   - Massive ($m > 0$) released from rest: since $U_e(m)$ is identical at every place $j$, the place-chain Hamiltonian is translationally invariant in $j$; a packet with $q_0 = 0$ does NOT fall ($v(x) \approx 0$).
2. **Version B1 (FIFO delay line, coin $C(m)$ once per place-event; delay slots pure shift):**
   - Strictly unitary ($\|U^\dagger U - I\| < 10^{-14}$), zero reflection at wait boundaries.
   - Light ($m=0$): local speed $dy/dt = N(y)$ places/tick, coordinate speed $dx/dt = N(x)/\psi^2(x)$.
   - Massive ($m > 0$) from rest: slowly varying $D(j)$ gives $e^{i E D(j)} = e^{\pm i w_e(q)}$, i.e. $w_e(q) = E D(j) = E/N(j)$, reproducing CRY-1205's exact fall law $v^2 = 1 - \sin^2 m / \sin^2(m N_0/N)$!
   - Potential limit to check: Sturmian steps in $D(j) \in \{\lfloor 1/N \rfloor, \lceil 1/N \rceil\}$ act as a high-frequency grating; at low frequency ($E D \ll \pi$) forward transmission should hold, whereas short-wavelength modes could Bragg-scatter off the Sturmian transitions.
3. **Version B2 (FIFO delay line, coin $C(m)$ on EVERY tick including wait slots):**
   - Light ($m=0$): still $N/\psi^2$ (since $C(0) = I$).
   - Massive ($m > 0$): over $D(j)$ ticks, $C(m)^{D(j)} = C(m D(j))$, giving $\cos(E D(j)) = \cos(m D(j)) \cos q$; at $q = 0$, $E = m$ independent of $N(j)$, so a resting body has **no gravitational potential gradient** and does NOT fall ($v \approx 0$)!

## Actual Outcomes (Plain Report)
- **Exact unitarity**: `vec_err = 0.00e+00`, `full_mat_err = 0.00e+00` for A, B1, and B2.
- **Light ($m=0$)**:
  - Version A gives $1/\psi^2$: ratio to $1/\psi^2$ is `0.99993` at $x_0 = 200$ (`0.99770` at $x_0 = 60`), while ratio to $N/\psi^2$ is off (`1.07826` at $x_0=200$, `1.19035` at $x_0=60$). Clock delay is missing.
  - Version B1 gives $N/\psi^2$: ratio to $N/\psi^2$ is `0.99973` at $x_0 = 200$ (`max_err = 4.58e-04`) and `0.99274` at $x_0 = 60$ (`max_err = 1.36e-02`).
- **Massive fall from rest ($q_0 = 0$)**:
  - **Version A does NOT fall**: $v^2_{\text{walk}} = 3.22\times 10^{-26}$ ($m=0.15$) and $2.94\times 10^{-9}$ ($m=0.05$) vs $v^2_{\text{CRY1205}} = 0.001249, 0.011425$ (`rel_err = 1.000`). Prediction 1 confirmed.
  - **Version B2 does NOT fall**: $v^2_{\text{walk}} = 0.000000$ ($m=0.15$) and $0.000023$ ($m=0.05$) (`rel_err = 0.9999, 0.9952`). Prediction 3 confirmed: applying the mass turn $C(m)$ on field-occupied ticks cancels the clock redshift of energy ($E = m$ everywhere).
  - **Version B1 DOES fall!** At $m=0.05$, $\text{scale}=1$: $dx = -30.97$ ($dj = -359.53$), $v^2_{\text{walk}} = 0.155935$ vs $v^2_{\text{CRY1205}} = 0.190315$ (`rel_err = -18.07%`); at $m=0.15$, $\text{scale}=1$: $v^2_{\text{walk}} = 0.146968$ vs $0.175090$ (`rel_err = -16.06%`).
  - **Diagnostic follow-up** (`scale = 1, 4, 16`, $t=5600$, `x0=60`, `sigma_x=2.5`): raising `delay_scale` reduces the Sturmian grating reflection (`p_right` drops from `0.0512` at `sc=1` to `0.0406` at `sc=4` and `0.0404` at `sc=16` for $m=0.05$; from `0.0364` to `0.0190` to `0.0179` for $m=0.15$), bringing `rel_err` in $v^2$ down from `-17.26%` to `-8.20%` ($m=0.05$) and from `-15.71%` to `-6.00%` (`sc=4`) / `-7.26%` (`sc=16`, $m=0.15$). The residual ~6-8% deficit comes from packet dispersion and weak Bragg reflection at the integer jumps $D(j) \to D(j)+1$.
