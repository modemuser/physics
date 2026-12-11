# Run 1792: one crowd, one temperature

Aim (from the coordinator, after us: temperature "is like a macroscopic crowd-based thing, so it lives further up in the tower. And alpha and omega does travel further up in the tower"): one clean definition of a crowd and its temperature on the present structure, and an honest count of which of the fifteen waiting boxes follow by short arguments.

## Searched first

`registry.py find`: "temperature omega over alpha", "Boltzmann weight ways", "entropy bits made clock" (0 hits each as phrases), "Tolman", "Unruh", "Hawking surface gravity", "second law", "heat mark". `seen.py`: temperature, Boltzmann, entropy bits made, Hawking, Landauer, Planck law, heat death, binary entropy. Records read in full: WAL-008, 009, 011, 013, 014, 015, 016, 035, 038, 050, 051, 052, 212; CRY-066, 082, 110 to 116, 132, 142, 167, 175 to 178, 182, 610, 640, 791. Lean read: `TopDown/Horizon/HorizonWays.lean` (`i_ii_agree_iff`, `boltzmann_temp_not_temp`).

What exists (before anything was computed here):

- **Old map.** WAL-008 (proven): a cell is a run of draws; the slope of the draw's entropy is $\ln(\alpha/\omega)$, "paper one's potential", the clock its exponential; at most $\ln 2$ a draw. WAL-011 (adopted, we 20 Nov): entropy made by $q$ bits is $q\,\alpha/\omega$ ("heat over the temperature $\omega/\alpha$"). WAL-013 (proven): one more bit multiplies the ways by $\alpha/\omega$; "temperature $\omega/\alpha$". WAL-014 (adopted, we 20 Nov): the weight is a ratio of ways, not $e^{-f/T}$ with $T=\omega/\alpha$. WAL-015 (open): two weights, (i) $e^{-f/T}$ with $T = \omega/\alpha$, i.e. $e^{-qN}$, (ii) the ratio of ways $\approx N^q = e^{q\ln N}$; they agree only where $\ln N = -N$; "Boltzmann's temperature of the count, $1/\ln N$, is never $\omega/\alpha$" (`boltzmann_temp_not_temp`). WAL-212 (proven): $C(N,q+1)/C(N,q) = (\alpha/\omega)\,q/(q+1)$ exactly, so one bit adds $\ln(\alpha/\omega) = -2\varphi$ ($u = \tanh\varphi$) to the log of the ways, never the clock itself; it already says WAL-011 uses $\omega/\alpha$ where the ways give $1/\ln(\alpha/\omega)$. WAL-016: balance under the ratio of ways is flat space. WAL-050/051 (proven, earlier layer): $S = A/4$ from W (weight $= e^{S(M-\Omega)-S(M)}$) and R (slope $-2\pi/\kappa$ at $\Omega = 0$) with $S(0)=0$. WAL-035: the period of turned time as an inverse temperature is the textbook's step. WAL-038: a horizon cell is all bits, its own ways are one. WAL-198/200: Bekenstein given the generalised second law. WAL-204/211, BOT-269: counting with a tape, the demon, Landauer as bookkeeping (old map).
- **New map.** CRY-790/CRY-111 (whole, Lean): Tolman, $\Theta N = \Theta_\infty$, given CRY-813 (put-in: equilibrium means one weight of the far frequency, local frequency $\omega_\infty/N$). CRY-791 (Lean): $N a \to \kappa = 1/(4M)$; "the temperature $\kappa/2\pi$ is not derived". CRY-082, 110, 112, 113, 114, 116, 132, 142, 167, 175, 176, 177, 178, 182, 066: all "open", top-down target Lean (textbook statements on put-in ensembles), demoted 30 Nov. CRY-610 (computed, negative): the one-place horizon's entropy does not pin T/W. CRY-080 (whole): recurrence and Loschmidt (E8 turn returns in 30, E9's step never on 212 roots).

The fifteen boxes and their records: laws of thermodynamics CRY-110; Boltzmann's distribution CRY-177; second law in time CRY-175; arrow of time CRY-142; Planck's law CRY-167; Hawking temperature CRY-082 (part: $\kappa$ in Lean, CRY-791); Unruh CRY-113; first law of a horizon CRY-112; area over four CRY-114; Hawking evaporation CRY-176; Bekenstein bound CRY-182; holographic bound CRY-178; heat death CRY-132; Landauer CRY-066; Maxwell's demon CRY-116. (Tolman CRY-111 is already whole.)

## Predictions (written before running)

A. (P1) With energy = number of bit-carrying ticks and $S = \ln C(T,\eta)$, $1/T = \ln(\alpha/\omega)$ exactly in the limit, with the finite step $\ln(\tau/(\eta+1))$ (WAL-212). (P2) The two weights of WAL-015 are then reconciled thus: (ii) is right and is the Boltzmann factor $e^{-1/T}$ (per bit, with sign conventions to be fixed), (i) is wrong: it read the Boltzmann factor $\omega/\alpha$ as the temperature. Both earlier records "right in different notations" only in that WAL-013's sentence "the factor for one more bit is $\alpha/\omega$" is right and its word "temperature" for $\omega/\alpha$ is a misnaming. (P3) For $\omega > \alpha$ the temperature is negative. (P4) The share $\omega$ is the Fermi–Dirac occupation $1/(e^{1/T}+1)$ of one tick: a tick holds at most one bit.
B. (P5) The count temperature is infinite far from bodies and goes to nought (from the negative side, energy = bits) at $\rho = M/2$: the opposite of Tolman's walkers, whose temperature diverges there. So it is not a temperature of matter; it is the potential in exponential form (WAL-008). (P6) Tolman follows from "maximal ways at fixed conserved energy" with the conserved energy the Hamiltonian $H = N\sqrt{m^2+p^2/\psi^4}$, which replaces CRY-813's put-in by the definition.
C. (P7) Boltzmann's distribution exact as a hypergeometric/binomial ratio, limit $(\omega/\alpha)^k$. (P8) Planck's mean occupation needs a count with one state per occupation number (Bose); the binomial ticks give Fermi. (P9) Hawking: Euclidean regularity gives $\beta = 2\pi/\kappa = 8\pi M$; the first law then gives $S = 4\pi M^2 = A/4$; W of WAL-050 is the definition of temperature itself and R is the full-turn periodicity: the same two assumptions as before, but W is no longer an assumption. (P10) Unruh only near the horizon (via Hawking + Tolman), not on the walk in flat space. (P11) Landauer and the demon immediate given the counting second law; heat death and the arrow not reached.
D. (P12) About eight boxes reached given the definition plus two named assumptions (the full-turn periodicity; a reversible step); the second law in time, the arrow and heat death not.

## Tested

`run.py` (sympy exact; mpmath 30 digits for the frame table); output in `results.json`. By hand where said.

## Results

### The one definition

A **crowd** is a collection of whole counts with a conserved total $E$; its ways $W(E)$ count the arrangements, each counted once; its temperature is
$$\frac{1}{T} = \frac{d\ln W}{dE},$$
and equilibrium between crowds that exchange the total is the arrangement with the most ways. (Standard; nothing new is put in beyond "each arrangement counted once".)

### A(i). Ticks at one place (exact)

$W = \binom{T}{\eta}$, $E = \eta$ (bit-carrying ticks). Finite step (exact, as WAL-212): $\binom{T}{\eta+1}/\binom{T}{\eta} = (T-\eta)/(\eta+1)$. Limit:
$$\frac1T = \frac{dh}{d\omega} = \ln\frac{\alpha}{\omega} = \ln N = -2\varphi\quad(u = \tanh\varphi),\qquad e^{-1/T} = \frac{\omega}{\alpha} = \frac1N .$$
So the share is the Fermi–Dirac occupation of one tick, exactly: $\omega = 1/(e^{1/T}+1)$, $u = \omega-\alpha = -\tanh\frac{1}{2T}$ (checked symbolically: residual 0). A tick holds at most one bit: the tick crowd is fermionic.
- $T > 0$ for $\omega < \alpha$; $T = \infty$ at $\omega = \alpha$ (flat space, $u = 0$); $T < 0$ for $\omega > \alpha$. The energy per tick is bounded, so negative temperatures are genuine (as for spins).
- At the 2/9 point $\omega = 1/3$: $e^{-1/T} = 1/2$ exactly, $T = 1/\ln 2$, and $T\ln 2 = 1$.
- The Boltzmann factor $\omega/\alpha = \eta/\tau$ is a fraction of whole counts; $T$ itself is its logarithm, not a fraction. The reals enter through $T$, not through the factor.
- First law of the tick crowd (by hand, from $S \approx T_{\rm ticks}h(\omega)$): $dS = \ln(\alpha/\omega)\,d\eta - \ln\alpha\;dT_{\rm ticks}$, so at fixed shares a new tick adds $h(\omega) \ge 0$.

**The two weights of WAL-015, reconciled.** They are the weights of two different crowds, and both are right:
- (ii), the ratio of ways $\approx N^q = (\alpha/\omega)^q$, is $e^{q/T_c}$ with $1/T_c = \ln(\alpha/\omega)$: the Boltzmann factor of $q$ bits of the **tick crowd**. In flat space it is 1 because the ticks are at infinite temperature there.
- (i), $e^{-f/T}$ with $T = \omega/\alpha$, is $e^{-fN}$: the Boltzmann weight of a **walker** of local energy $f$ in a Tolman crowd whose far temperature is the unit, $\Theta_\infty = 1$, since Tolman's local temperature is $\Theta = \Theta_\infty/N = \Theta_\infty\,\omega/\alpha$. So WAL-013's "temperature $\omega/\alpha$" is exactly Tolman's local-to-far ratio $\Theta/\Theta_\infty$; its "temperature times clock is one" is Tolman with $\Theta_\infty = 1$.
- The tie between them: $\ln(\Theta_\infty/\Theta(x)) = \ln N = 1/T_c(x)$. The tick crowd's inverse temperature per bit is the log of the walkers' Tolman redshift, i.e. the potential $\Phi = \ln N$ of $N = e^{\Phi}$ (WAL-008's "paper one's potential"). Far away $1/T_c = -M/\rho + O(\rho^{-3})$: the Newtonian potential.
- What was wrong: one word for two crowds, and the free unit $\Theta_\infty = 1$ in (i) hidden. WAL-015's "they agree at one clock only" is right and harmless. WAL-011 ("entropy made $= q\,\alpha/\omega$") is Clausius $dS = dQ/\Theta$ for heat $q$ given to walkers at $\Theta = \omega/\alpha$ (far temperature 1): a reading, consistent with (i), not with (ii).

### A(ii). A frame

Shares on the 240 roots; the conserved count $f(\alpha)$, frames a day (the multiplicities of CRY-053). Exact:
$$Z(\beta) = 28 + 60\cosh\beta + 60\cosh2\beta + 40\cosh3\beta + 30\cosh4\beta + 12\cosh5\beta + 10\cosh6\beta = \chi_{\rm adj}(e^{-\beta b}) - 8 .$$
$S$ runs from $\ln 240 = 5.4806$ ($T = \infty$, all alike, $\langle f^2\rangle = 15/2$) down to $\ln 5$ (the five roots with $f = \mp 6$) as $T \to 0^\pm$: a residual entropy $\ln 5$, no third law for this crowd. Heat capacity peaks near $\beta \approx 1$ (table in results.json). Bounded $|f| \le 6$: negative temperatures again. A lead only: what a frame's shares are is itself a reading (CRY-050).

### A(iii). Many places

Total bits conserved and exchanged between places: most ways at equal shares, i.e. equal $T_c$ (zeroth law); that is flat space (WAL-016, already proven). So the steady counts round a body are **not** an equilibrium of the counts alone; they are held by the source.

### B. In a field

$1/T_c(\rho) = \ln\frac{2\rho - M}{2\rho + M}$: $\to 0^-$ far away ($T_c \to -\infty$), $\to -\infty$ at $\rho \to M/2$ ($T_c \to 0^-$). With empty ticks as the conserved count the signs flip; $|T_c|$ is infinite far away and nought at the sphere either way. Tolman's walkers go the other way: $\Theta = \Theta_\infty(2\rho+M)/(2\rho-M) \to \infty$.
- So the count temperature is not a temperature of matter. It is the potential: $e^{-1/T_c} = 1/N$.
- Walkers in equilibrium with the local tick crowd would need $\Theta(x) = e(x)/\ln(\alpha/\omega)$ with $e(x)$ the energy of one bit there, and Tolman then forces $e(x) = \Theta_\infty \ln N/N$, which is nought far away. So the local ticks are not the walkers' heat bath. Each crowd has its own temperature.
- **Tolman from the definition** (by hand, short): walkers with the conserved energy $H = N\sqrt{m^2+p^2/\psi^4}$ (the Hamiltonian already assumed, CRY-776; its conservation is in Lean, CRY-788); most ways at fixed total $H$ gives weights $e^{-\beta_\infty H} = e^{-\beta_\infty N \varepsilon}$ with $\varepsilon = H/N$ the local energy; the local temperature $d\ln W/d\varepsilon$ is $\beta_\infty N$, so $\Theta N = \Theta_\infty$. This **replaces CRY-813's put-in** ("one weight of the far frequency") by the definition plus the Hamiltonian already assumed. CRY-790's proof uses $T$ as the parameter of $e^{-f/T}$ with $f = \omega_\infty/N$: the same, read the other way.

### C. The boxes

1. **Zeroth law**: two tick crowds exchanging bits are in equilibrium iff $\alpha_1/\omega_1 = \alpha_2/\omega_2$ (equal $T_c$); finite form WAL-016. Walkers: equal $\Theta_\infty$. Reached. **First law**: $dS = \beta\,dE$ by the definition; with the tick count as a volume, $dS = \ln(\alpha/\omega)\,d\eta - \ln\alpha\,dT_{\rm ticks}$. Reached. **Third law**: tick crowd $S/T_{\rm ticks} = h(\omega) \to 0$ as $T_c \to 0^+$ ($\omega\to0$). Reached for ticks; fails for the frame crowd (residual $\ln 5$). **Second law**: only the counting statement: for a one-to-one step on arrangements, if every arrangement of a coarse class $A$ goes into class $B$, then $|B| \ge |A|$, so $\ln W$ does not fall (needs (R) below). Mixing (Boltzmann's H) for the walk is not shown: the walk's step is unitary, and $|U_{ij}|^2$ is doubly stochastic for one step from a diagonal state only.
2. **Boltzmann's distribution**, exact. A small part exchanging bits with a bath of $B$ ticks holding $Q$ bits:
$$\frac{\binom{B}{Q-k}}{\binom{B}{Q}} = \prod_{j=0}^{k-1}\frac{Q-j}{B-Q+1+j} \xrightarrow[Q=\omega B,\ B\to\infty]{} \Big(\frac{\omega}{\alpha}\Big)^k = e^{-k/T_c},$$
with the bound $1 - \frac{k(k-1)}{2Q} - \frac{k(k+1)}{2(B-Q)} \le \text{ratio}/(\omega/\alpha)^k \le 1$ (proof: Weierstrass product inequality; checked on 12 rows, all inside). A part of $n$ ticks: hypergeometric $\to$ binomial $\binom nk\omega^k\alpha^{n-k}$, partition function exactly $Z = \sum_k\binom nk(\omega/\alpha)^k = \alpha^{-n}$.
3. **Planck**: a whole count $n = 0,1,2,\dots$ in one mode, one arrangement per value, energy $n\nu$ (in bits): $Z = 1/(1-y)$, $\bar n = y/(1-y) = 1/(e^{\nu/T}-1)$, $y = (\omega/\alpha)^\nu$, i.e. $\bar n = \omega^\nu/(\alpha^\nu - \omega^\nu)$. At $\omega = 1/3$, $\nu = 1$: $\bar n = 1$. The spectrum $\nu^3/(e^{\nu/T}-1)$ needs the walk's light modes to have density $\propto\nu^2$ in three directions: true at $\nu$ small against the lattice, not computed here; a cutoff and a departure from Planck and Stefan–Boltzmann are predicted near the lattice scale (lead).
4. **Unruh**: near the sphere, $\rho = M/2 + x$: $N = x/M - x^2/M^2 + \dots$, proper distance $\ell = 4x - 4x^2/M + \dots$, $N/\ell \to 1/(4M) = \kappa$; with Hawking's $T_\infty$ and Tolman, $2\pi\ell\,\Theta_{\rm loc} \to 1$ and $\ell\,a \to 1$: $\Theta_{\rm loc} \to a/(2\pi)$ for static bodies near the sphere (exact limits). Unruh in flat space on the walk (a detector on a hyperbola reading the walk's vacuum) is not computed; it needs the walk's vacuum correlations along a boosted path, where the walk has a Lorentz defect.
5. **Hawking**: near the sphere $ds^2 \approx -\kappa^2\ell^2dt^2 + d\ell^2 + (2M)^2d\Omega^2$. Assumption (F): equilibrium at a place where the clock is $\kappa\ell$ is periodic in turned time with one full turn of $\kappa t$ (equivalently the Euclidean section is regular). Then $\beta_\infty = 2\pi/\kappa = 8\pi M$, $T_H = 1/(8\pi M)$. First law by the definition: $dS/dM = 8\pi M$, $S(0)=0$ $\Rightarrow$ $S = 4\pi M^2 = A/4$, $A = 4\pi(2M)^2$ (exact, residual 0). **Against WAL-050/051**: W ("the weight is $e^{S(M-\Omega)-S(M)}$") is the definition $1/T = dS/dE$ itself, no longer an assumption; R ("slope $-2\pi/\kappa$") is (F). So the area over four now rests on one assumption, (F), plus $S(0) = 0$. Caveat (CRY-739): $N > 0$ at finite counts, so there is no sphere where the clock stops; (F) is applied to the limit, and without it the far temperature of a dark hole is a free constant of the crowd.
6. **Evaporation**: $P = \sigma A T_H^4$, $\sigma = \pi^2/60$ (light, two polarisations): $P = 1/(15360\pi M^2)$, $t_{\rm evap} = 5120\pi M_0^3$ (exact; greybody factors ignored; the constant counts species). Given (F) and box 3. **Landauer**: erasing one bit lowers a register's ways by 2; under (R) the bath's ways must rise by at least 2, so it takes $\Delta E \ge T\ln 2$, in bits $\ln 2/\ln(\alpha/\omega)$: 1 at $\omega = 1/3$, 0.631 at 1/4, 0.315 at 1/10, 3.45 at 9/20. Finite bath at $\omega = 1/3$ ($B = 3m$, $Q = m$): one bit gives the ratio $2m/(m+1) < 2$, so **two whole bits are needed at every finite size**; one suffices only in the limit. **Maxwell's demon**: the same counting (WAL-211). **Bekenstein**: needs the generalised second law (WAL-200), i.e. that the horizon's $A/4$ is a count of ways of the same kind as the box's; not given by the definition (WAL-052, WAL-038 open). Not reached. **Holographic bound**: Bekenstein plus $2E \le R$; not reached. **Heat death**: not reached. Under the tick crowd the most ways are at $\omega = \alpha$ (flat, $T_c = \infty$); "every tick marked" (COS-004, $\omega = 1$) has $S = 0$, the least. So if heat death is all bits, it is not a state of maximal entropy of this crowd: a clash to record. **Arrow of time**: with P1 (the total count grows) at fixed shares the crowd's ways grow by $h(\omega) \ge 0$ a tick; a reading, not a dynamical theorem (COS-057: no return for any step).

## Predictions against results

- P1 held. P3, P4 held. P5 held. P6 held. P7 held, with an exact bound. P8 held. P9 held. P10 held.
- **P2 failed in part.** I predicted (i) wrong and (ii) right. In fact both are right, for different crowds: (i) is the Tolman weight of walkers with far temperature set to 1; (ii) is the tick crowd's Boltzmann factor. The error was the shared name.
- P11 held for Landauer and the demon; the heat death clash with COS-004 was not predicted. The finite-bath Landauer price at 2/9 (two whole bits, not one) was not predicted.
- P12: the count came out as below, close to the prediction.

## The count (D)

Definition (one sentence): a crowd is a collection of whole counts with a conserved total, each arrangement counted once, and its temperature is $1/T = d\ln W/dE$. Two named assumptions: **(F)** at a place where the clock vanishes linearly in proper distance, equilibrium is periodic in turned time with one full turn; **(R)** the step is one-to-one on arrangements. The Hamiltonian of the tests chapter (CRY-776) is already assumed and is not counted again.
- Theorems-in-waiting (definition alone, short Lean): Boltzmann's distribution (exact product and limit, $Z = \alpha^{-n}$); the zeroth, first and third laws for the tick crowd; the mean occupation in Planck's law; Tolman rederived (replaces CRY-813).
- Given (F): Hawking temperature; first law of a horizon; area over four; Unruh for static bodies near the sphere; evaporation as $M^3$ (also needs Planck's spectrum, i.e. the walk's mode density, a reading at low $\nu$).
- Given (R): the second law as counting; Landauer; Maxwell's demon.
- Not reached: Planck's full spectrum on the walk (mode density not computed); Unruh in flat space on the walk; the Bekenstein bound and the holographic bound (need the generalised second law: the horizon's ways as a count); the second law as mixing in time; the arrow of time as dynamics (only a reading from P1); heat death (clash noted).

Lean sketch (short file, e.g. `Physics/Storeys/CrowdTemperature.lean`, name not checked): `binom_step` (exists on the old map, WAL-212); `bath_ratio_prod`: $\binom{B}{Q-k}/\binom BQ = \prod_{j<k}(Q-j)/(B-Q+1+j)$; `bath_ratio_bounds` with the Weierstrass bound; `bath_ratio_tendsto`: $\to(\omega/\alpha)^k$; `share_is_fermi`: $\omega = 1/(\exp\ln(\alpha/\omega) + 1)$; `small_part_Z`: $\sum_k\binom nk(\omega/\alpha)^k = \alpha^{-n}$; `bose_mean`: $\sum n y^n/\sum y^n = y/(1-y)$; `tolman_from_max_ways`: weights $e^{-\beta H}$ with $H = N\varepsilon$ give local $\beta N$; `euclid_period`: $N/\ell \to 1/(4M)$ (CRY-791's limit and the old rhoIso); `area_from_first_law`: $S' = 2\pi/\kappa(M)$, $S(0) = 0$ $\Rightarrow S = A/4$ (WAL-050's shape with W removed); `landauer_two_whole_bits`: $\binom{3m}{m+1}/\binom{3m}{m} = 2m/(m+1) < 2$.

## Odd things kept as leads

1. Negative temperature of the field: round a body $\omega > \alpha$, so the tick crowd near any body is population-inverted ($T_c < 0$) when bits are the conserved count.
2. Flat space is the infinite-temperature state of the ticks; the dark-hole sphere is its zero-temperature end. Opposite to Tolman's walkers.
3. The 2/9 point: $e^{-1/T} = 1/2$ exactly, $T = 1/\ln 2$; erasing one bit of information costs exactly one bit-carrying tick in the limit, and two whole ones at any finite size.
4. Ticks are fermionic (at most one bit a tick, the share is Fermi–Dirac); whole counts on a link would be bosonic.
5. The frame crowd's partition function is E8's adjoint character along $b$, with residual entropy $\ln 5$.
6. The tick crowd's inverse temperature per bit is $-2\varphi$, twice the rapidity of $u = \tanh\varphi$.

## Slips

- First pass of the plan read (i) as simply wrong; corrected when Tolman's ratio $\Theta/\Theta_\infty = \omega/\alpha$ was written out.
- `C3_Z_bose` printed with sympy's Piecewise; the mean was taken from $1/(1-y)$ for $y < 1$.

## Limits

Exact: A(i) slope and finite step, the Fermi identity, the 2/9 values, the product form, its limit and $Z = \alpha^{-n}$, the near-sphere series, $\kappa$, $S = A/4$, the evaporation constants, Landauer at 1/3 finite. By hand: Tolman from the definition, the first law of the tick crowd, the reconciliation of WAL-015, the second law as counting, the bound's proof. Digits: the frame table. Not Lean. The walk's own mode density, flat-space Unruh and the generalised second law were not computed. Nothing was compared with measurement.
