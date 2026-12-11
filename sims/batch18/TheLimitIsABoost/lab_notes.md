# Lab notes — B5 `TheLimitIsABoost`

**Spine section:** `The limit u to 1`; `The stretch above the stack`  
**Frame:** neutral  
**Put-ins (count: 3):** (1) clock $N = (1-u)/(1+u)$, ruler $\psi = 1+u$, $u = M/(2\rho)$ (`CRY-640`, `CRY-775`), (2) observer's angle advancing by $\alpha\omega = (1-u^2)/4$ radians per tick (`CRY-1171` rule `(i)`), (3) outward Coxeter turns $C_{10}..C_{13}$ and null eigenvector $v_+$ (`CRY-1206`, `run 1890`).

## Searched first
- `.venv/bin/python scripts/registry.py find "Rindler" "null direction"`: returned `CRY-082` (open: isotropic near-horizon Rindler limit $\kappa = 1/(4GM)$, Tolman-Unruh), `CRY-041` (E10 web interval), `BOT-102`.
- `.venv/bin/python scripts/seen.py "boost" "rapidity"`: returned `CRY-1206` (`run 1890`: $v_+$ null, link part $(1, \lambda, \lambda^2, \lambda^3)$, rapidity $\ln\lambda$), `CRY-810`, `Physics/SpaceTime/KinematicsOnTheWalk.lean`.
- `SPINE-INDEX.md` blocks `The limit u to 1` and `The stretch above the stack`.
- Checked `ls sims/batch18/TheLimitIsABoost` and `notes/batch18/TheLimitIsABoost.md` free.

## What is tested and why
Testing our lead ("the logarithmic time ... smells like this never quite reaching the horizon"):
- **(a)** Near $\rho = M/2$, expand $N$ in the exact proper distance $s(\rho) = \int_{M/2}^\rho \psi^2\,dx$: $N = \kappa s + c_2 s^2 + c_3 s^3 + \dots$ with $\kappa = 1/(4M)$, checking to which order the tick acts on $(s, t)$ as a Rindler boost (`known, from memory`).
- **(b)** Test whether the observer's angle $\alpha\omega = (1-u^2)/4$ per tick (`CRY-1171`) closes after $2\pi$ at far time $2\pi/\kappa = 8\pi M$ — i.e., whether the $2\pi$ of $T_H = 1/(8\pi M)$ comes from $\alpha\omega$ or is put in.
- **(c)** Compare $\kappa = 1/(4M)$ per tick against $\ln\lambda_n$ per turn for $n = 10..13$, finding $M_n$ in lattice units.
- **(d)** Compare the limit sphere's outgoing radial null vector on the 4 links ($G_L = 1 - J_4$) against $v_+$ of $C_{12}$ (`CRY-1206`, link part $(1, \lambda, \lambda^2, \lambda^3)$).

Every statement distinguishes `[smooth profile]` from `[lattice/tower algebra]`.

## Predictions (written BEFORE running)
- **P1 (Rindler series):** Since $\psi(M/2) = 2$ and $\psi'(M/2) = -2/M$ while $N'(M/2) = 1/M$ and $N''(M/2) = -2/M^2$, let's check $d^2N/ds^2$ at $s=0$: $\frac{dN}{ds} = \frac{N'}{\psi^2}$, $\frac{d^2 N}{ds^2} = \frac{N''\psi^2 - 2 N' \psi \psi'}{\psi^6} = \frac{(-2/M^2)(4) - 2(1/M)(2)(-2/M)}{64} = \frac{-8/M^2 + 8/M^2}{64} = 0$! So **$c_2 = 0$ identically** ($N = \kappa s + O(s^3)$, exact to second order in $s$, matching the Schwarzschild proper-distance expansion where curvature enters only at $s^3$!).
- **P2 (Observer's angle vs $8\pi M$):** Along a light-like fall $dx/dt = -N/\psi^2$, the total angle accumulated from $\rho_0$ to $\rho = M/2$ is $\int_{M/2}^{\rho_0} \alpha\omega \frac{\psi^2}{N}\,d\rho = \int_{M/2}^{\rho_0} \frac{(1+u)^4}{4}\,d\rho$ because $1-u$ cancels! That is finite (not $2\pi$ per cycle). Meanwhile, at fixed shell $\rho_1$, $\alpha\omega = (B-1)/B^2 \approx 1/B$ per tick, so over $8\pi M$ ticks with $B = \beta M/a$ it accumulates $\frac{8\pi M}{B} = \frac{8\pi a}{\beta}$ radians ($\sqrt{3}\pi a$ for $\beta = 8/\sqrt{3}$), which equals $2\pi$ **only** if $a = 2/\sqrt{3}$ or $B = 4M$! Thus $\alpha\omega$ does **NOT** derive $8\pi M$ or $2\pi$ without choosing $B = 4M$.
- **P3 ($M_n$ from $\kappa = \ln\lambda_n$):** $M_n = \frac{1}{4\ln\lambda_n}$ gives $M_{10} = 1.540$, $M_{11} = 1.206$, $M_{12} = 1.077$, $M_{13} = 1.011$ (order 1 in lattice units).
- **P4 (Null vector comparison):** An outgoing radial null vector on the 4 links (`G_L = 1 - J_4`) can point along any spatial direction $\mathbf{n}$; the link part of $v_+$ at $E_{12}$ is $(1, \lambda, \lambda^2, \lambda^3)$ (`CRY-1206`), which IS null in $G_L$ (`sum^2 = sum of squares`? Wait: $v_+^{\text{link}}$ has nonzero spatial part along $(0.887, 0.449, 0.103)$ and is NOT null by itself in $G_L$: remember `CRY-1206` found $\langle E_8\rangle^2 + \langle\text{links}\rangle^2 = 0$ with $\langle\text{links}\rangle^2 = -0.357 < 0$, so $v_+^{\text{link}}$ is **time-like**, NOT null on the links alone!).
