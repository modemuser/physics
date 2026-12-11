# Run 1782: is there ANY assignment of side amounts that gives quark mixing and keeps the masses? (closing the class)

Exploration (the working rules, "Exploring"). Everything here is a lead or a question, never a result.
Measured masses, mixing angles and the CP invariant are typed FROM MEMORY and used as a GUIDE only (flagged in each table).
This is the closing computation asked for by run 1780's and run 1781's verdicts (CRY-842, CRY-845 open: "the inverse problem
with the light masses held fixed").

## Searched first

- `registry.py find side amounts mixing masses held` (27 records at half the words; the new ones are CRY-845, CRY-842, CRY-654),
  `registry.py find inverse problem quark mixing Koide electron` (12; CRY-842, 845, 658, 837, 249, 403, 648, 670, 723, 725, 728, 839);
  `seen.py side amounts mixing`, `seen.py masses fixed CKM inverse` (nothing beyond the runs below).
- Read in full: run 1780 (lab notes, `base.py`, `familyB.py`, `complexB.py`, `reverse.py`, outputs), run 1781 (lab notes,
  `mixlib.py`), run 1778 and run 1779 (lab notes); records CRY-845, 842, 841, 839, 837, 664, 725, 731, 709, 677;
  `notes/two-ninths-dossier.md` section 7 (quark fits).
- CRY-843 (the residual of the lepton phase with the current tau mass) is named in `notes/lab_notes.md` (2 Dec) but no record with
  that id is in `registry/results/*.jsonl` (searched all files and the git history). Its numbers are in CRY-709's correction of 2 Dec,
  used here: with $m_\tau = 1776.93(9)$ MeV, free amplitude: $\delta = 2/9 + (2.5\pm6.3)\times10^{-6}$, $a = \sqrt2-(4.7\pm10.8)\times10^{-6}$,
  so $Q_e - 2/3 = (\sqrt2/3)\,\Delta a = -(2.2\pm5.1)\times10^{-6}$; from $\mu/e$ alone $\delta = 0.2222220471(39)$.
- Not found anywhere: the inverse problem with the masses held; the observation that the hop-weighted table's spectrum depends on
  two numbers only (below); a proof that excludes amounts shared with the leptons.

## Set-up (from runs 1780, 1781; not re-derived)

Sector $X$: $M_X = \sum_{b} \big[c\,(E_{ii}-E_{jj}) + E_{kk}\big] + s\,(\bar u\,h_b E_{ij} + u\,\bar h_b E_{ji})$, edge $b=(i,j)=(b,b+1)$,
$s = A/2$, $c=\sqrt{1-s^2}$, $u = e^{i\delta}$ ("hop" weighting); "whole" weighting multiplies the whole event by a real $h_b$.
Masses are squares of the eigenvalues; mixing $V = U_u^\dagger U_d$ of the left bases ($MM^\dagger$). Sides (12),(13),(23) are edges 0, 2, 1.
Up type and neutrinos share the roots of the up sides; down type and charged leptons share the roots of the down sides (run 1779).
Frames a day of the side roots: $F_u = (1,0,-1)$, $F_d = (3,2,1)$ on (12),(13),(23).

Targets (guide, from memory; the quark ratios are those of the dossier's quark fits, run 1780's "unperturbed"):
$m_u/m_t = 1.375\times10^{-5}$, $m_c/m_t = 7.401\times10^{-3}$, $m_d/m_b = 1.115\times10^{-3}$, $m_s/m_b = 2.228\times10^{-2}$;
$|V_{us}| = 0.225$, $|V_{cb}| = 0.041$, $|V_{ub}| = 0.0037$, $J = 3.0\times10^{-5}$ (its sign is the convention of the day, CRY-845).
Charged leptons: base $(\sqrt2, 2/9)$, $m_e/m_\tau = 2.876\times10^{-4}$, $m_\mu/m_\tau = 0.05946$ (known to about $5\times10^{-5}$ through
$m_\tau$; $m_e/m_\mu$ to $10^{-8}$). Neutrinos: base $(\sqrt2, 0.4783)$ (dossier fit), PMNS guide $\sin^2\theta = 0.31, 0.55, 0.022$.
Tolerances used for "held" (log, about one sigma, from memory): $m_u$ 0.2, $m_c$ 0.05, $m_d$ 0.1, $m_s$ 0.08; $|V_{us}|$ 0.005, $|V_{cb}|$ 0.03,
$|V_{ub}|$ 0.05, $J$ 0.05; leptons $10^{-4}$.

## Predictions (written BEFORE computing)

- P1 (exact, by hand): in the hop weighting the $c$ terms cancel round the triangle ($\sum_b (E_{bb}-E_{b+1,b+1}) = 0$), so
  $M = 1 + Z + Z^\dagger$, $Z=\sum_b z_b E_{b,b+1}$, $z_b = s\bar u h_b$: only the three complex numbers $z_b$ matter, $A$ and $\delta$ are not
  separate from the amounts. The characteristic polynomial is $\lambda^3 - 3\lambda^2 + (3-S)\lambda - (1 - S + 2R)$ with
  $S=\sum_b|z_b|^2$, $R = \mathrm{Re}(z_0z_1z_2)$: **the spectrum depends on $S$ and $R$ only**, and for nonnegative eigenvalues Koide's
  $Q = (3+2S)/9$.
- P2 (exact): counting real numbers that the observables see (rephasing the copies removes two phases, common to all sectors):
  complex amounts with $(A,\delta)$ free: 10 against 8 targets (underdetermined: a two-parameter family of solutions expected);
  real amounts with $(A,\delta)$ free, hop: per sector three $s h_b$ and $\delta$: 8 against 8 (square); whole: 8 (square);
  frames-function class $h = \varphi(F)$ with $(A,\delta)$ free: $5 + 4 - 1 = 8$, the same as free real amounts (the shared $\varphi(1)$ only
  ties the two normalisations, which $A_u, A_d$ undo); $\varphi$ linear: 5, quadratic: 6 (overdetermined); with $(A,\delta)$ fixed at the
  quark fits: real 6, $\varphi$ 5, linear 2, quadratic 3 (all overdetermined); one common Koide form, real, mean one: 4 (and locked).
- P3 (exact, by hand): real amounts shared by d and e: the electron's spectrum is held exactly only if $\sum h_b^2 = 3$ and
  $h_0h_1h_2 = 1$ (from $S_e$, $R_e$ with $\cos(2/3)\ne0$); by the inequality of means this forces $|h_b| = 1$ on all three sides, i.e. the
  down-type amounts equal up to signs that are a rephasing. Koide's ratio alone does NOT constrain (one scale can always be chosen).
  So real amounts shared with the leptons cannot break P in the down sector; with a tolerance $\epsilon$ on the electron's
  spectrum the amounts may differ by about $\sqrt\epsilon$.
- P4 (exact, by hand): complex amounts with $A_d,\delta_d$ free: the electron's table is the down table with all hops scaled by
  $r = s_e/s_d$ and turned by $\psi = \delta_d-\delta_e$; two free numbers for two equations: the electron's masses can be held
  exactly for any down-type solution (if $|z_0z_1z_2|$ is large enough, which I expect). So the electron does not exclude complex amounts.
- P5 (numeric): the real square system (hop) has a few isolated solutions (mod the family cycle and conjugation), with amounts
  differing by 30 to 60 per cent between sides ("wild"); whole weighting likewise or none. Weak guess: 60 per cent that solutions exist.
- P6 (numeric): real amounts with the electron held: no solution; the least-squares minimum bounded well away from zero, with
  $|V_{ub}|$ or $|V_{cb}|$ missing by a factor two or more (the down table is then a circulant and the up table alone must mix).
- P7 (numeric): the complex family exists (two parameters); its point nearest to equal amounts still has moduli differing by 15 to
  30 per cent; the electron held exactly on it; PMNS from the neutrinos' tie misses the guide (theta_23 too small).
- P8 (numeric): frames-function linear and quadratic: no solution, minima far from zero. With $(A,\delta)$ free the $\varphi$ class
  equals the real class.
- P9: four copies with the fourth heavy and amounts per $\chi$ (the same on a root and its opposite): the down triangle's amounts
  are the up type's amounts to the fourth copy and vice versa (from run 1779's table); I expect this extra tie to make it impossible.

## Results

Scripts (this folder, `.venv/bin/python`): `exact.py` (A, sympy; `exact_output.txt`), `lib.py` (numpy tables, checked against run
1781's `mixlib` to $4\times10^{-12}$ by `checks.py`, `checks_output.txt`), `solve_real.py` (real classes; `solve_real_output.txt`,
`solve_real.json`), `analyse_real_output.txt` (branches, $(A,\delta)$ and $\varphi$ shapes of the real solutions), `branches.py`
(the sign branches; `branches_output.txt`), `complex_class.py` (`complex_output.txt`), `solve_real_e.py` (real amounts with the
electron tied; `solve_real_e_output.txt`), `extra.py` (down equal, complex functions of $F$, run 1781's amounts with the masses held,
four copies; `extra_output.txt`), `lead.py`, `lead2.py` (the one overdetermined class that came close; `lead_output.txt`,
`lead2_output.txt`), `leptons.py` (everything shared, leptons included; `leptons_output.txt`).

### A. The exact set-up (sympy, exact)

1. **Hop weighting: the triangle's own share drops out.** The diagonal of $M$ is $(1,1,1)$ whatever $c$, so
   $$M = 1 + Z + Z^\dagger,\qquad Z=\sum_b z_b E_{b,b+1},\qquad z_b = s\,\bar u\,h_b .$$
   $A$ and $\delta$ are not separate from the amounts: only the three complex hops $z_b$ count. (P1 held.)
2. **The spectrum depends on two numbers.**
   $$\det(\lambda - M) = \lambda^3 - 3\lambda^2 + (3-S)\lambda - (1 - S + 2R),\qquad S=\sum_b|z_b|^2,\quad R=\mathrm{Re}(z_0z_1z_2),$$
   and $\mathrm{tr}\,M^2 = 3+2S$, so on the branch with all eigenvalues $\ge0$ Koide's ratio is $Q=(3+2S)/9$ (P1 held). For the
   circulant $S=3s^2$, $R=s^3\cos3\delta$; the electron's form ($s=1/\sqrt2$, $\delta=2/9$): $S=3/2$, $R=\cos(2/3)/(2\sqrt2)=0.277853$.
3. **The sign branches.** Masses are $\sigma^2$, so the measured ratios fix $(S,R)$ only once the signs of the eigenvalues are chosen.
   With trace 3 there are four branches per sector: $(+++)$, $(-++)$ (lightest negative), $(+-+)$, $(--+)$ (`branches_output.txt`;
   exact given the ratios):

   | sector | $(+++)$: $S$, $R$ | $(-++)$: $S$, $R$ |
   |---|---|---|
   | up | 2.31749, 0.66207 | 2.36998, 0.68159 |
   | down | 1.79260, 0.43698 | 2.19850, 0.55083 |
   | electron | 3/2, 0.27785 | 1.66815, 0.30385 |

   Only on $(+++)$ is Koide's 2/3 the hop share one half ($S_e = 3/2$). On $(-++)$ the electron's masses are the same, $Q=2/3$ still
   (it is a function of the masses), but $S_e = 1.668$: the 2/3 is then not the hop share.
4. **Counting** (P2 held): real parameters the observables see (rephasing the copies, common to all sectors, removes two phases):
   per sector three moduli $|z_b|$ and the flux $\arg(z_0z_1z_2)$; across the two sectors two relative phases
   $\arg(z^u_b\bar z^d_b)-\arg(z^u_c\bar z^d_c)$. Complex amounts: 10 against 8 targets. Real amounts with $(A,\delta)$ free: the relative
   phases are fixed (all $\arg z^X_b = -\delta_X$), 8 against 8 (square). $h=\varphi(F)$ with $(A,\delta)$ free: $5+4-1 = 8$, the same as
   free real amounts (the shared $\varphi(1)$ only fixes $s_d/s_u$; checked: all 8 real solutions below map to a $\varphi$, the signs agree).
   $\varphi$ linear 5, quadratic 6; with $(A,\delta)$ fixed at the quark fits: real 6, $\varphi$ 5, linear 2, quadratic 3; common Koide
   form, mean one: 4.
5. **Theorem (real amounts and the electron's Koide branch; exact).** If the charged leptons take the down type's real amounts on their
   own form $(\sqrt2, 2/9)$, the electron's spectrum on $(+++)$ is held exactly if and only if
   $$\sum_b h_b^2 = 3\quad\text{and}\quad h_0h_1h_2 = 1\qquad(\cos(2/3) = 0.7859\ne0),$$
   and by the inequality of means $(h_0h_1h_2)^{2/3}\le\frac13\sum h_b^2$ with equality only for $|h_0|=|h_1|=|h_2|$ (sympy: the only critical
   point of $(h_0h_1h_2)^2$ on the sphere with product nonzero is $|h_b|=1$). So $|h_b| = 1$: **the down-type amounts are equal** (sign
   patterns with product $+1$ are the rephasing $\mathrm{diag}(1,-1,1)$), and the down table is a circulant. Near equality, holding $S_e$
   and $R_e$ to $\epsilon_1,\epsilon_2$ bounds the spread: $(\sum h^2-3)-2(\prod h-1) = \tfrac23\sum_{b<c}(\eta_b-\eta_c)^2+O(\eta^3)$. The
   Koide ratio alone does not constrain (one scale, $s_d$, can always set $\sum h^2=3$). (P3 held.)
6. **Complex amounts and the electron (by hand, checked numerically).** With $A_d,\delta_d$ free the electron's table is the down table
   with every hop multiplied by $r e^{i\psi}$, $r=s_e/s_d$, $\psi=\delta_d-\delta_e$. $S_e=3/2$ fixes $r$; $R_e$ then fixes $\psi$ whenever
   $g'_d = |z_0z_1z_2|/(S_d/3)^{3/2}\ge\cos(2/3)=0.786$ ($g'=1$ for equal moduli). So the electron does not constrain complex amounts that
   are within some 40 per cent of equal. (P4 held.)
7. **A pure phase in the frames gives nothing (exact by hand, numeric check $2\times10^{-13}$):** $h = e^{i\kappa F}$: since
   $F_d - F_u = 2$ on every side, the relative phases are uniform, and each sector's pattern is a rephasing plus a shift of $\delta$:
   $V$ is a permutation. (Run 1778's "exponential of a linear function cancels" holds for phases too.)

### B. Solving (numeric; targets from memory)

**The quark problem alone.** Solutions = all eight targets to $10^{-6}$ of their tolerances.

| class | unknowns : targets | starts | result | amounts |
|---|---|---|---|---|
| complex, $(A,\delta)$ free (hop) | 10 : 8 | 300 | **solutions** (220 of 300 starts); a two-parameter family | nearest to equal: moduli within **4.5 and 4.8 per cent**, relative phases within **0.069 rad** |
| complex, each of the 16 branch pairs | 10 : 8 | 60 each | solutions on every branch pair | moduli within 1 to 9 per cent, phases within 0.07 to 0.09 rad |
| real, $(A,\delta)$ free, hop | 8 : 8 | 1200 | **8 isolated solutions**, distinct up to relabelling by P and conjugation ($J\to-J$); 4 with the up type on $(+++)$, 4 on $(-++)$ | up 9 to 12 per cent, down 22 to 26 per cent |
| real, hop, by branch | 8 : 8 | 120 per pair | solutions ONLY with the down type on $(-++)$ (up $(+++)$ or $(-++)$); every other pair: min $\chi^2$ 77 to 956 | |
| real, $(A,\delta)$ free, whole | 8 : 8 | 1200 | 52 solutions, **all wild** | hop moduli 87 per cent apart, $A$ 0.06 to 0.2, one amount of the opposite sign |
| $\varphi(F)$, five values, $(A,\delta)$ free | 8 : 8 | (= real) | the 8 real solutions | $\varphi(-1..3)/\varphi(0)$ ranges 0.60 to 1.80; no relabelling smooth |
| $\varphi$ linear, real, $(A,\delta)$ free | 5 : 8 | 600 | none; min $\chi^2$ 1016 | |
| $\varphi$ quadratic, real, $(A,\delta)$ free | 6 : 8 | 600 | none; min $\chi^2$ 365 | |
| real, quark fits fixed, hop | 6 : 8 | 600 | none; min $\chi^2$ 214 ($m_c$ 12σ, $V_{cb}$, $V_{ub}$ 5σ) | |
| real, quark fits fixed, whole | 4 : 8 | 600 | none; 1035 | |
| $\varphi$ five values / linear / quadratic, fits fixed | 5, 2, 3 : 8 | 600, 400, 400 | none; 229, 4952, 1268 | |
| one common Koide form, real, mean one | 4 : 8 | 400 | none; 2545 (the lock of CRY-842) | |
| down amounts equal, up real free | 6 : 8 | 400 | none; 929 ($m_c$ 17σ, $V_{cb}$ 18σ, $V_{ub}$ 16σ) | |
| up equal, down real free | 6 : 8 | 400 | none; 744 | |
| $\varphi = 1 + cF$, $c$ complex, $(A,\delta)$ free | 6 : 8 | 600 | **min $\chi^2$ 1.25** (every residual within 0.9σ) | see "the one near hit" |
| $\varphi = 1 + i k F$, $k$ real | 5 : 8 | 300 | none; 62 | |
| $\varphi$ complex quadratic | 8 : 8 | 400 | solutions (110) | |
| run 1781's headline amounts, $(A,\delta)$ refitted to hold the masses | 4 : 8, no freedom left | 756 configurations | none within a factor two; best $(0.316, 0.0066, 0.0031)$ | 4 to 6 per cent |

$\chi^2$ is the sum of squared residuals in units of the tolerances above (from memory). The real solutions: $(A_u^2,\delta_u)\approx(3.09$
or $3.16$, $\pm0.02$ to $0.05)$ and $(A_d^2,\delta_d)\approx(2.93, \pm0.08$ to $0.11)$ (rms $A$, $\delta$ mod $2\pi/3$): close to the dossier's
fits $(3.09, 0.0745)$, $(2.39, 0.110)$, except that the down table sits on the sign-flipped branch (its lightest eigenvalue $-0.090$).

Why the real amounts need the down type's flipped branch (by hand, consistent with the numerics, not a proof): for real amounts
$g\cos3\delta = R/(S/3)^{3/2}$ with $g = \prod|z|/(\overline{|z|^2})^{3/2}\le1$; for the down type this is 0.946 on $(+++)$ and 0.878 on
$(-++)$, so on $(+++)$ the down amounts cannot spread by more than a few per cent before $g < 0.946$, while the angles need a spread of
about 22 per cent ($g\approx0.91$ to $0.93$).

**The leptons tied** (e takes the down type's amounts on $(\sqrt2,2/9)$; $\nu$ the up type's on $(\sqrt2, 0.4783)$).

- Real amounts, the electron on its Koide branch: the theorem (A5) forces equal down amounts; numerically (continuation from loose to
  tight, `solve_real_e.py` (2)): holding $(S_e,R_e)$ to $\epsilon = 10^{-6}$ leaves a down spread of 0.002 and a quark $\chi^2$ of 918; an
  acceptable quark fit ($\chi^2\lesssim5$) needs $\epsilon\ge3\times10^{-3}$, where the electron's lowest eigenvalue is 0.016 instead
  of 0.040: $m_e$ six times too small. **Excluded**, exact in the limit.
- Real amounts, the electron on the sign-flipped branch: 9 unknowns (the split $s_d$ added) for 10 targets: **min $\chi^2 = 0.028$**: quarks
  within 0.12σ, the electron's ratios exact ($10^{-7}$), $Q_e = 0.6666667$, electron eigenvalues $(-0.0415, 0.596, 2.445)$, $s_d = 0.811$,
  spreads up 0.088, down 0.220. The electron's masses are kept, but its Koide ratio is no longer the hop share ($S_e = 1.668$; the signed
  $(3+2S_e)/9 = 0.740$); the match needs $g_d = 0.9325$, one condition, met inside the quark tolerances.
- Real amounts, whole weighting (`solve_real_e.py` (3), 352 starts from the 52 solutions and random points): the electron's table is fixed
  by the ratios of $h_d$; the minimum drives $h_d$ to equal ($1, 1, 0.999$) and the quarks fail: **min $\chi^2 = 774$** ($m_c$ 13σ, $m_d$ 18σ,
  $m_s$ 14σ, $V_{cb}$ 8σ). Excluded (numeric).
- Complex amounts: the electron on its Koide branch is held EXACTLY on every solution near equal amounts ($g'_d\approx0.997\gg0.786$),
  with $s_d = 0.856$ and $\psi = \delta_d-\delta_e = \pm0.057$ or $\pm0.385$: Koide's 2/3 by the hop share, both electron ratios exact.
- Lepton mixing with the dossier's neutrino form: $\sin^2\theta = (0.004$ to $0.05,\ 0.0002$ to $0.003,\ 0.0001$ to $0.002)$, or a
  permutation ($\sin^2\theta_{12}\approx0.99$), in every class, against $(0.31, 0.55, 0.022)$.
- Everything shared and complex, the neutrinos' form free (`leptons.py`: 12 unknowns the observables see, 12 targets: 8 quark numbers,
  the neutrinos' ratio of splittings 0.0296, three lepton angles; 400 starts): **no solution; min $\chi^2 = 218$**: everything fits except
  $\sin^2\theta_{23} = 0.993$ against 0.55 (14.8σ). The atmospheric angle cannot be had.

**The one near hit of an overdetermined class (found, not predicted; a lead):** amounts linear in the frames a day with a complex slope,
$h = p\,(1 + cF)$, $(A,\delta)$ free per quark sector: 6 unknowns for the 8 quark targets, best $\chi^2 = 1.25$ ($c = 0.030 - 0.285i$)
and $2.70$ ($c = -0.0115-0.2526i$ with $(A_u^2,\delta_u) = (2.968, -0.0745)$, $A_d^2 = 2.319$: the up form is the dossier's own).
With the electron tied (7 unknowns, 10 targets): on the electron's sign-flipped branch $\chi^2 = 2.8$ ($c = -0.0118 + 0.2531i$,
$p = 0.942$, largest residual $|V_{ub}|$ 1.1σ); **on its Koide branch $\chi^2 = 57.5$** ($|V_{cb}| = 0.0332$, 7σ). Neutrinos: no lepton
mixing ($0.98, 0.0003, 0.0008$). The real part of $c$ is small but matters ($c$ purely imaginary: $\chi^2 = 62$), so this is a fitted
complex number, not a forced one. What does the work: since a pure phase $e^{i\kappa F}$ is a rephasing (A7), it is the modulus
$|1+cF|^2 = 1 + |c|^2F^2 + 2\,\mathrm{Re}(c)F$, even in $F$ to first order: the fold at $F = 0$ that run 1778 said only a non-linear
weight could supply. Look-elsewhere: 15 overdetermined sub-classes tried, this the only one under $\chi^2 = 50$.

**Four copies** (`extra.py` (4)): with amounts per $\chi$ (the same on a root and its opposite) the down type's triangle amounts are the up
type's amounts to the fourth copy and the reverse (run 1779's table). With the fourth heavy and integrated out to leading order,
$M_{\rm eff} = M_3 - \kappa\,v v^\dagger$, the real solutions continue only up to $\kappa\approx0.06$ to $0.08$ (in units of the triangle,
$s_u, s_d$ held at 0.85, 0.81); at $\kappa = 0$ the class contains every three-copy solution. So the fourth copy adds freedom unless its
coupling is fixed, and it does not by itself exclude anything. Numeric, one round, leading order only.

## Predictions scored

- P1, P2, P3, P4 held (exact).
- **P5 held in its main part, failed in its size:** the real square system has isolated solutions (8 up to relabelling and conjugation), but the
  amounts are 9 to 26 per cent apart, not 30 to 60; with whole weighting all 52 solutions are wild (as guessed for "whole").
  Not predicted: every real solution needs the down type's lightest eigenvalue negative.
- **P6 failed as stated:** with the electron on its Koide branch it held (exact, and the scan); but on the sign-flipped branch real amounts
  shared with the electron DO solve everything (chi^2 0.028). I had not thought of the branch.
- **P7 failed in the size:** the complex family's point nearest to equal amounts is within 5 per cent in size and 0.07 rad in phase, not
  15 to 30 per cent. The electron held exactly: held. PMNS missing the guide: held (and stronger: with everything free the atmospheric angle
  cannot be had).
- P8 held for the real functions of $F$ (no solution, minima 365 to 4952), **failed for the complex linear one** ($\chi^2$ 1.25 with 2
  degrees of freedom): not predicted.
- P9 failed: the four copies with amounts per $\chi$ do not make it impossible; with the fourth's coupling free they contain the three-copy
  solutions; a fixed coupling above about 0.07 loses the real ones (leading order).

## C. What extra freedom makes it work, and what it costs

The question "if no, what minimal extra freedom gives yes" splits by what is asked to hold:

| what is held | real amounts | complex amounts |
|---|---|---|
| quark masses and mixing | yes, with $(A_X,\delta_X)$ refitted per quark sector (+4 numbers over the fixed fits: 8 for 8, no prediction) | yes, 10 for 8 (a two-parameter family) |
| ... and the electron's masses, Koide as the hop share ($(+++)$) | **no** (exact theorem: down amounts equal; then $\chi^2 \ge 918$) | yes, exactly, on every solution near equal amounts |
| ... and the electron's masses, any sign | yes, on the sign-flipped branch (9 for 10, $\chi^2$ 0.03); Koide then not the hop share | yes |
| ... and the three lepton angles (neutrinos' form free) | (not reached) | **no**: $\sin^2\theta_{23}$ stuck at 0.99 ($\chi^2$ 218, 12 for 12) |

So the minimal extra freedom over "real amounts shared with the leptons, Koide by the hop share" is **a phase on each amount** (three phases
a sector; the observables see two relative phases and the two fluxes, i.e. +2 over the real class after $(A,\delta)$): with it the electron
is held exactly and Koide stays the hop share; the amounts are within 5 per cent and 0.07 rad of equal. The alternative with no new number is
the sign-flipped electron, which keeps the masses but gives up the reading of 2/3 as the hop share. Leptons' own amounts (+3 or +6 numbers)
are not needed for the quarks or the electron; they ARE needed for the lepton angles, which no shared amount gives; the only label that
tells a quark's root data from its lepton's is colour, and runs 1780 and 1781 found that amounts per $\chi$ cannot use it at first or second
order; what could: an amount that differs between a root and its opposite (CRY-842), or a second-order term through the triplet and
leptoquark lines. Neither is computed here.

## D. Verdict

**The class is not excluded.** The question was whether ANY assignment of side amounts gives the measured quark mixing with the masses
held; the answer is yes, and for the quarks alone it is yes trivially once each quark sector keeps its own $(A,\delta)$:

1. *Exact:* in the hop weighting the table is $1 + Z + Z^\dagger$ and its spectrum depends only on $S=\sum|z_b|^2$ and $R=\mathrm{Re}\,z_0z_1z_2$.
   Complex amounts with $(A_X,\delta_X)$ free are a complete description of two Hermitian tables with unit diagonal: 10 numbers for 8
   targets. Real amounts: 8 for 8.
2. *Numeric (memory targets, many starts):* complex amounts reach all eight numbers with the amounts **within 5 per cent in size and 0.07 rad
   in phase of equal** (a two-parameter family; on every sign branch). Real amounts reach them at 8 isolated points, 9 to 26 per cent
   apart, and only with the down type's lightest eigenvalue negative. Whole weighting: only wild solutions. What failed in runs 1780 and
   1781 was the fixed form: holding $(A_X,\delta_X)$ at the fits (min $\chi^2$ 214), or one common Koide form (2545, the lock).
3. *The electron's Koide relation* separates the two: real amounts shared with the electron, with Koide as the hop share, force the down
   amounts equal (**exact theorem**), and then nothing fits ($\chi^2\ge918$; whole weighting 774). With a phase on each amount the electron is
   held exactly and Koide stays the hop share. Real amounts can keep the electron's masses only on its sign-flipped branch, where the 2/3 is
   then not the hop share ($\chi^2$ 0.028).
4. *The leptons' own mixing* is not given by any shared amount: with the dossier's neutrino form the angles are below 0.05 or a
   permutation; with everything free (12 for 12) $\sin^2\theta_{23}$ is stuck at 0.99 ($\chi^2$ 218).
5. *Nothing forces the amounts:* the near-equal complex amounts are a fit; run 1781's own stack amounts, with the masses held by refitting
   $(A,\delta)$, give no configuration within a factor two (756 tried). One overdetermined form came close: $h = p(1+cF)$ with a complex
   slope $c\approx\pm0.25i$ (6 for 8: $\chi^2$ 1.25; with the electron 7 for 10: $\chi^2$ 2.8 on its sign-flipped branch, 57.5 on its Koide branch).

Two sentences a paper could print:

> Amounts on the Higgs-shaped roots of the family triangle can account for quark mixing while keeping all six quark masses: with each quark
> sector's own amplitude and phase, complex amounts within five per cent in size and 0.07 radians in phase of equal reproduce the three
> angles and the CP invariant, and the charged leptons, sharing the down type's amounts, then keep their masses and Koide's relation exactly;
> real amounts can do the same only at 10 to 25 per cent, and then the charged leptons' Koide relation no longer follows from the hop
> share (an exact theorem: real shared amounts that keep it as the hop share must be equal). The class is therefore not excluded but not explanatory: it has as
> many free numbers as targets or more, nothing in the structure yet fixes the amounts, and no shared amount gives the large lepton angles.

What "not excluded" rests on: explicit solutions, checked by full diagonalisation (residuals below $10^{-11}$ of the tolerances), so
existence is certain for the stated targets; what "excluded" rests on where said: the theorem A5 (exact), and minima bounded away from
zero by many-start searches (numeric; "none found" is not a proof, but the minima are hundreds to thousands in units of the tolerances).

## Slips

- First drafts of this run expected the electron's Koide relation to forbid unequal real amounts outright; it forbids them only on the
  branch with all eigenvalues nonnegative. Found by the joint fit (chi^2 0.028 where I expected a bounded-away minimum), explained by the
  branch table, not hidden.
- `exact.py` first crashed on sympy solutions with a free variable (`so[x]` on a line of critical points); fixed with `so.get`.
  The first by-hand second-order claim was mis-stated (the $t^2$ coefficient is positive only on $\sum\eta = 0$); corrected and checked.
- In zsh the first background launch passed "script N" as one file name; nothing ran; relaunched.
- `solve_real_e.py`'s first version (tolerance scan without continuation) gave non-monotone minima (local minima); rewritten with
  continuation and with the electron's branch fixed through $(S,R)$.
- The dedupe of real solutions by sorted moduli merges a solution with its relabelling by P and its conjugate; the count 8 is up to those.

## Limits

- Targets from memory (quark ratios = the dossier's fits at mixed scales; CKM, PMNS, the neutrinos' ratio of splittings); tolerances from
  memory, about one sigma; no running. CRY-843 is not in the registry; its numbers were taken from CRY-709's correction of 2 Dec.
- Masses as squares of eigenvalues, left rotations only, Hermitian tables (as in runs 1778 to 1781).
- "Amount on a side" in two readings (hop, whole event); the hop reading makes $A$ and $\delta$ redundant with the amounts, which is why
  "$(A,\delta)$ free" is the decisive freedom.
- Four copies: leading order in $1/m_4$, one continuation; not integrated out exactly at finite $m_4$.
- Numeric searches: 300 to 1200 starts a class; least squares (trf), SLSQP for the nearest-to-equal point; the two-parameter complex family
  was not mapped whole, only its point nearest to equal amounts (U minimum 0.0137) and the leptons over it.
- The lead $h = p(1+cF)$: 15 overdetermined sub-classes were tried in all; it is the only one below $\chi^2 = 50$; its slope is fitted.
- Names (u, d, e, $\nu$, copies as generations) are put in (CRY-013).
