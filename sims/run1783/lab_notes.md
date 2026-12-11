# Run 1783: does anything the stack already has FIX the complex amounts of run 1782?

Exploration (the working rules, "Exploring"). Everything here is a lead or a question, never a result.
Folder checked free with `ls` before creating it.

## Searched first

- `registry.py find complex amounts slope frames quarter` (6 records at half the words: CRY-846, CRY-004 and older),
  `registry.py find fix amounts family triangle return frames` (43 at half; the relevant ones CRY-845, 846, 842, 217, 269,
  654, 668, 674); `seen.py complex slope frames`, `seen.py return law dwell amount` (nothing beyond runs 1778 to 1782).
- Read in full: run 1782 (lab notes; `lib.py`, `exact.py`, `complex_class.py`, `lead.py`, `lead2.py` and their outputs,
  `branches_output.txt`), run 1781 (lab notes; `stack.py`, `amounts.py`, `mixlib.py`, `amounts_output.txt`), the verdicts of runs
  1780, 1779, 1778; records CRY-846, 845, 842, 841, 835, 830, 725, 677, 674, 664.
- Not found anywhere: a map of the whole two-parameter family of run 1782; a test of fixed (no fitted number) complex slopes;
  the needed amount as a complex function of the frames a day.

## Measured values used

- From the PDG service (`https://pdgapi.lbl.gov/summaries/<node>`, edition 2026; plain GETs, saved in `pdg/`): $m_u = 2.16(7)$ MeV,
  $m_d = 4.70(7)$ MeV, $m_s = 92.9(7)$ MeV (node Q123), $m_c = 1.2729(45)$ GeV (Q004), $m_b = 4.186(6)$ GeV (Q005),
  $m_t = 172.60(27)$ GeV (Q007, direct). Mixed scales, as in the dossier's fits: $m_u/m_t = 1.2514\times10^{-5}$, $m_c/m_t = 7.375\times10^{-3}$,
  $m_d/m_b = 1.1228\times10^{-3}$, $m_s/m_b = 2.2193\times10^{-2}$.
- CKM: the service's summaries for the CKM elements were not found under the node ids tried (Q100, B001, Q010 to Q012 gave
  server errors); FROM MEMORY (PDG 2024): $|V_{us}| = 0.2243$, $|V_{cb}| = 0.0408$, $|V_{ub}| = 0.00382$, $J = 3.08\times10^{-5}$.
- Charged leptons (given in the brief, PDG): $m_e = 0.51099895069$, $m_\mu = 105.6583755$, $m_\tau = 1776.93$ MeV.
- Tolerances (as run 1782, about one sigma, log, from memory; they include the ambiguity of mixed scales): $m_u$ 0.2, $m_c$ 0.05,
  $m_d$ 0.1, $m_s$ 0.08; $|V_{us}|$ 0.005, $|V_{cb}|$ 0.03, $|V_{ub}|$ 0.05, $J$ 0.05. The sign of $J$ is the convention of the day
  (CRY-845): $|J|$ is the target.

## Predictions (written BEFORE computing)

- PA1 (exact, by hand, from run 1782's reduction): the four mass ratios pin $(S_u,R_u,S_d,R_d)$ exactly on each sign branch. The
  rest of the 10 invariants: per sector two shape numbers of the moduli (the flux then follows from $R$) and two relative phases:
  6, of which the CKM pins 4. Guess: along the free two directions the moduli shapes move by $\pm$10 per cent or more while the
  relative phases stay within 0.1 rad; the pinned combinations are roughly the DIFFERENCES of up and down breaking (mixing sees
  $U_u^\dagger U_d$).
- PA2 (exact, by hand): a complex function $\varphi(F)$ on the five values $F=-1,\dots,3$ with each quark sector's $(A,\delta)$ free
  reaches every point of the family, and uniquely once its phase is taken modulo $a + bF + \gamma[F\ \mathrm{odd}]$ (all three are
  absorbed by $\delta_u,\delta_d$ and the rephasing of the copies). So "is there a complex $\varphi$" is trivially yes; the content
  is its shape. I expect its modulus to be even-ish with a minimum near $F = 0$ and its phase non-linear (an $\arctan$-like bend).
- PA3: with the amounts' size free ($p$) the electron on its Koide branch constrains nothing near equal amounts (run 1782);
  with the size fixed by the root at rest ($\varphi(0)=1$, the electron's form $(\sqrt2, 2/9)$) it keeps a one-parameter curve.
- PB (no fit): no structural candidate hits (all eight quark numbers within 2 sigma, masses held by $(A,\delta)$ per sector). Nearest:
  a slope $c$ of size near $1/4$ to $1/(2\sqrt3)$ with $\chi^2$ of 5 to 60. My chance of a hit: one in ten. Pure phases linear in
  $F$ ($e^{2\pi i f/30}$, $e^{i\kappa f}$) give no mixing at all (exact, A7 of run 1782). The stack's own counts at $\kappa=2/3$:
  amounts of a few per cent, mixing several times too small even with $(A,\delta)$ free.
- The coordinator's prediction, to be scored: "the stack's counts at $\kappa = 2/3$ give a slope $|c|$ of a few per cent, some five
  times too small, as in run 1781; chance of a hit about one in five".
- PC: the needed complex $\varphi$ is not linear in $F$; one function for both sectors exists (PA2) but needs a fold: $|\varphi|$ grows
  on both sides of $F=0$ faster than $|1+cF|$ with a structural $c$ can supply on the down side (F = 2, 3).

## Results

Scripts (this folder, `.venv/bin/python`): `lib83.py` (targets; exact $(s,\delta)$ per sector from $(S,R)$; candidate evaluation;
the electron), `check_smoke.py`, `cmap.py` + `cfine.py` (the linear class over the complex slope), `candidates.py` (286 parameter-free
candidates), `stackslope.py`, `famsample.py`, `sheets.py`, `sens.py`, `pinned.py` (part A), `polyfits.py` (electron any branch, kept as
`polyfits_anybranch_*`), `polyfits_koide.py`, `needed.py` (+ `needed_summary.txt`), `chance.py`. Every number below is numeric
(double precision, full diagonalisation) unless marked exact; targets as in "Measured values used".

### A. The family (numeric; the reduction exact)

1. **Exact (by hand, from run 1782's $\det(\lambda-M)$):** on each sign branch the four mass ratios fix $(S_X, R_X)$ per sector,
   with $S=\sum_b|z_b|^2$, $R=\mathrm{Re}\,z_0z_1z_2$. PDG values: up $(+++)$: $S_u = 2.31964$, $R_u = 0.66299$; $(-++)$: $2.36974$, $0.68164$;
   down $(+++)$: $1.79332$, $0.43742$; $(-++)$: $2.20092$, $0.55191$; electron (Koide branch, exact PDG masses): $S_e = 1.4999901$,
   $R_e = 0.2778487$ ($Q_e = 0.6666645$). So given a shape $\varphi$ on a sector, $s$ and $\delta$ follow in closed form:
   $s^2 = S/\sum|\varphi_b|^2$, $\cos(\arg\Pi\varphi - 3\delta) = R/(s^3|\Pi\varphi|)$ (6 values of $\delta$ mod $2\pi$, 4 branches).
2. **Exact (by hand):** a complex $\varphi(F)$ on $F=-1,\dots,3$ with each quark sector's $(s,\delta)$ free reaches every point of the
   family, and is unique once its phase is taken modulo $a + bF + \gamma[F\text{ odd}]$: $a$ and $b$ are absorbed by $\delta_u,\delta_d$ and the
   rephasing, and $\gamma$ too, because $F_u$ and $F_d$ have the same parity on every side ($F_d - F_u = 2$). Gauge used: $\varphi$ real at
   $F=-1,0,1$, $\varphi(0)=1$:
   $$\varphi = \big(m_{-1},\ 1,\ m_1,\ m_2e^{i\Psi_1},\ m_3e^{i\Psi_2}\big),\quad \Psi_1 = A_2 - A_1 + A_{-1} - A_0,\ \ \Psi_2 = A_3 - 2A_1 + A_{-1}$$
   ($A_F = \arg\varphi(F)$; both gauge invariant). The ten invariants are then $(m_{-1},m_1,m_2,m_3,\Psi_1,\Psi_2,s_u,\delta_u,s_d,\delta_d)$.
3. **Which are pinned (numeric):** the family is a union of sheets, each a graph over the up sector's two moduli $(m_{-1}, m_1)$: given
   those, $(m_2,m_3,\Psi_1,\Psi_2)$ and $(s,\delta)$ per sector are fixed. **The two free numbers are the up sector's two relative moduli**
   (equivalently, locally: free direction 1 moves $m_2, m_3$ together against $s_d$, direction 2 moves $m_{-1}, m_1$ together against $s_u$;
   `sens_output.txt`). 5000 starts: 2441 solutions on all 16 branch pairs (most on $(-++,-++)$); continuation over a grid $0.80$ to $1.25$
   gives about 30 distinct sheets up to conjugation (64 found, deduplication imperfect). Over the sheets $m_2, m_3$ range $0.6$ to $1.8$,
   $\Psi_{1,2}$ within $\pm0.18$. **Nothing beyond $(S,R)$ per sector is pinned globally.**
4. **How sharply the CKM pins the shape (numeric, at the point nearest to equal amounts: $\varphi = (1.0139, 1, 0.9545, 0.9649e^{-0.0193i},
   1.0561e^{0.0831i})$, $U = 0.0139$):** singular values of the Jacobian (tolerance units) 3687, 1803, 1481, 433, 341, 257, 172, 99: the
   pinned combinations have widths **$2.7\times10^{-4}$** (mostly $m_1$ and $\delta_u$: $|V_{us}|$), $5.6\times10^{-4}$ ($m_u$),
   $6.8\times10^{-4}$ (mostly $\Psi_1$: $|V_{ub}|$ and $J$), $2.3\times10^{-3}$, $2.9\times10^{-3}$, $3.9\times10^{-3}$ (mostly $\Psi_2$: $|V_{cb}|$),
   $5.8\times10^{-3}$, $1.0\times10^{-2}$. **A rule must produce the amounts to a few parts in $10^4$ in its best-pinned combination.**
5. **The electron (numeric).** With the amounts' size free ($p$) the electron on its Koide branch constrains nothing near equal amounts
   (held exactly whenever $g'_d \ge 2\sqrt2R_e/\ldots$; run 1782). With the size fixed by the root at rest, $\varphi(0)=1$, on its own form
   $(\sqrt2, 2/9)$: $S_e = \tfrac12(m_1^2+m_2^2+m_3^2)$, so **one condition, $m_1^2+m_2^2+m_3^2 = 2S_e = 2.99998$ (the down amounts' mean
   square equals the root at rest's)**; a curve survives on each sheet; it forces $A_d^2 = 4S_d/(m_1^2+m_2^2+m_3^2) = 2.935$ on the
   $(-++)$ down branch (all tables below have it). The electron's other condition is on the rule's ABSOLUTE phases (the quark gauge is
   physical for the electron, whose $\delta_e = 2/9$ is fixed):
   $$|\varphi(1)\varphi(2)\varphi(3)|\cos\!\big(A_1+A_2+A_3 - \tfrac23\big) = 2\sqrt2\,R_e .$$
   With also an even modulus $m_{-1}=m_1$ (`pinned.py`): 155 isolated points (up to conjugation) on the sheets; nearest to equal, e.g.
   $\varphi = (0.9350(12), 1, 0.9350(12), 0.9898(36)e^{-0.0416(40)i}, 1.0705(33)e^{-0.1594(39)i})$, $A_1+A_2+A_3 = 1.3214$ or $0.0119$.
   Too many to call pinned.

### B. Parameter-free candidates (numeric)

Each candidate fixes the shape; each quark sector keeps $(A,\delta)$ (4 numbers: the masses held, then all eight polished). Hit: all eight
residuals within 2. **286 candidates (52 linear, 28 return law, 55 even functions with phases, 7 quarter, 144 stack counts): no hit.**

| candidate | $\chi^2$ (8 targets, 4 fitted) | worst | $\lvert V_{us}\rvert,\lvert V_{cb}\rvert,\lvert V_{ub}\rvert$ | electron, $p=1$: $\ln$ errors $(e/\tau,\mu/\tau)$ |
|---|---|---|---|---|
| $1+\tfrac i4F$ (= Grover's quarter, $\lvert1+iF/4\rvert e^{i\arctan F/4}$) | **106.7** (best of all 286) | $\lvert V_{ub}\rvert$ $9.6\sigma$ (0.00616) | 0.2234, 0.0407, 0.00616 | $1.80$, $-0.28$ |
| $1+(e^{i\kappa/3}-1)F$ | 109.1 | $\lvert V_{cb}\rvert$ $-9.7\sigma$ | 0.2243, 0.0305, 0.00428 | $-4.7$, $-0.25$ |
| $1+\tfrac{2i}9F$ ($=i\kappa/3$, $4\alpha\omega$ type) | 118.5 | $\lvert V_{cb}\rvert$ $-8.9\sigma$ | 0.2243, 0.0313, 0.00504 | $-0.71$, $-0.47$ |
| $1+i\sin(2/9)F$ | 126.8 | $\lvert V_{cb}\rvert$ | 0.2242, 0.0307, 0.00503 | |
| $1+\tfrac{2\pi i}{30}F$ | 211.2 | $\lvert V_{cb}\rvert$ $-13\sigma$ | 0.2243, 0.0274, 0.00475 | |
| $\lvert\varphi\rvert = 1+2F^2/81$, $\arg = \arctan(\kappa F/2)$ | 250 | $\lvert V_{ub}\rvert$ | 0.2225, 0.0429, 0.00814 | |
| best return law: $(1-\rho)/(1-\rho e^{2\pi iF/30})$, $\rho=\tfrac12$ | 807 | | 0.228, 0.057, 0.0096 | |
| $e^{i\kappa F}$, $e^{2\pi iF/30}$, $e^{iF/4}$ (pure linear phases) | no mixing (exact, A7 of run 1782) | | | |
| return mean over a ring of $e^{-i\kappa n}$ (tick data) | 13022 | | 0.216, 0.115, 0.106 | |
| best stack count: rule ii-a, $\nu$ source raw, modulus | 635 | | 0.227, 0.034, 0.011 | |
| stack headline (ii-a, S3 mean-free, complex) | > 834 | | | |

Also tried (all worse, in `candidates_output.txt`): $i/6$, $i/(2\pi)$, $i/3$, $i/(2\sqrt3)$, $i/(2\sqrt2)$, $i\tan(2/9)$, $i\sin(\kappa/2)$,
$i\tan(\kappa/3)$, $e^{i\kappa}-1$, $(e^{i\kappa}-1)/2$, $e^{2\pi i/30}-1$, $ie^{\pm2i/9}/4$, $ie^{\pm i\kappa}/4$, $i/9$, $i/8$, $i/2$, $1/4$,
all with both signs; $(1+e^{i\kappa F})/2$; $(1-\rho)/(1-\rho e^{i\kappa F})$ for $\rho = 1/3, 1/2, 2/3$ and $\kappa = 2/3, 2\pi/30, 2\pi/3$; per-return
forms with the frames on per return (CRY-835); ring length; eleven even moduli times five phases; geometric $(1\pm i/4)^{\pm F}$;
the Cayley phase $(1+iF/4)/(1-iF/4)$; four rules x six sources x raw/mean-free x three readings of the stack's counts at $\kappa=2/3$.

**Why every purely imaginary slope fails (numeric, `cmap.py`, `cfine.py`):** over $c$ in $[-0.8,0.8]\times[0,0.8]$ (step 0.01; $c$ and
$\bar c$ are equivalent with $|J|$ as target) the linear class has exactly two islands where all eight are within 2:
$$c_1 = -0.0110 + 0.2525i\ \ (\chi^2 = 2.45;\ \mathrm{Re}\,c\in[-0.0135,-0.0075],\ \mathrm{Im}\,c\in[0.2465, 0.2580]),$$
$$c_2 = +0.0298 + 0.2843i\ \ (\chi^2 = 1.10;\ \mathrm{Re}\,c\in[0.0273, 0.0318],\ \mathrm{Im}\,c\in[0.2743, 0.2928]),$$
total area $6.2\times10^{-5}$. **$\mathrm{Re}\,c = 0$ is in neither: no purely imaginary slope (no $i\times$ a real structural number) can hit.**
At $\mathrm{Im}\,c$ fixed, moving $\mathrm{Re}\,c$ by 0.005 raises $\chi^2$ from 2.5 to 38 to 54. (Values as in run 1782's lead, with PDG targets.)

**The stack's own counts (scoring the coordinator).** Read as a slope, $a_b/\bar a = 1 + c(F-\bar F)$: rule ii-a (headline)
$c_u = -0.0556+0.0099i$, $c_d = -0.0364+0.0026i$: **$|c| = 0.056$ and $0.036$, 4.8 and 7.4 times smaller than the needed 0.25 to 0.29**, and
almost real where the needed slope is almost imaginary; rules iib, i, iii: $|c|$ 0.14/0.19, 0.09/0.05, 0.06/0.04 (`stackslope_output.txt`).
Taken as the amounts themselves (not linearised) with $(A,\delta)$ free: best $\chi^2$ 635 of 144.

**Look-elsewhere (numeric, `chance.py`):** a random slope in the box $|\mathrm{Re}\,c|\le0.12$, $0.15\le\mathrm{Im}\,c\le0.40$ (where the
structural slopes lie) hits with probability $1.0\times10^{-3}$ (from the island area; sampled: 3 in 4000); a random near-equal table
($m\in[0.85,1.15]$, $|\Psi|\le0.2$) with $4\times10^{-4}$ (4 in 10000). With 52 linear and about 230 other candidates the expected number of
chance hits is about $0.05 + 0.1$: **zero hits is what chance gives; one hit would have been about a one-in-ten event.**

### C. What a rule must do: the needed amount as a function of $F$ (numeric)

1. **Is it a function of $F$ at all, one for both sectors?** Yes, trivially (A2): five complex values with $(A,\delta)$ per sector reach
   every point of the family. The content is which tables are smooth.
2. **Smooth rules, quarks and the electron on its Koide branch together** (rule in absolute phase; electron on $(\sqrt2, 2/9)$ with
   $\varphi(F_d)$; $(S_e,R_e)$ held to $10^{-5}$; 10 targets; `polyfits_koide_output.txt`):

   | class | unknowns | best $\chi^2$ | |
   |---|---|---|---|
   | $1+cF$ | 6 | 1071 | excluded |
   | $p(1+cF)$ | 7 | 48.3 ($c = 0.0026+0.2422i$, $\lvert V_{ub}\rvert$ $5.7\sigma$) | excluded at 2 sigma (run 1782: 57.5) |
   | $1+c_1F+c_2F^2$ | 8 | 58.0 | excluded |
   | $1 + ikF + qF^2$, $1+ikF+qF^2+ik_3F^3$ ($\varphi(-F)=\overline{\varphi(F)}$) | 6, 7 | 2321, 849 | excluded |
   | $p(1+c_1F+c_2F^2)$ | 9 | **0.04, 0.09, 0.10, 0.21, 0.73** (several) | fits |
   | $1+c_1F+c_2F^2+c_3F^3$ | 10 (square) | 0 (126 distinct tables) | fits |

   With the electron on ANY branch (`polyfits_anybranch_output.txt`) $p(1+cF)$ gives $\chi^2 = 2.7$ on its sign-flipped branch, as run 1782.
   A striking sensitivity: $p(1+cF)$ fails (48) while $p(1+c_1F+c_2F^2)$ with $c_1 = -0.0159+0.2408i$, $c_2 = 0.0022-0.0021i$, $p = 0.907$
   fits ($\chi^2 = 0.09$): a quadratic term of $3\times10^{-3}$ decides.
3. **The needed table** (cubic class, $\varphi(0)=1$, quarks and electron exact; `needed_output.txt`, `needed_summary.txt`). Of 126 tables,
   59 are within 15 per cent and 0.15 rad of equal; over those (uncertainties: medians, from one tolerance on each target):

   | $F$ | $-1$ | $0$ | $1$ | $2$ | $3$ |
   |---|---|---|---|---|---|
   | $\lvert\varphi\rvert$ range | 0.902 to 1.107 | 1 | 0.952 to 1.050 | 0.936 to 1.062 | 0.877 to 1.104 |
   | $\lvert\varphi\rvert$ median ($\pm$) | 0.998 (26e-4) | 1 | 0.973 (14e-4) | 0.988 (19e-4) | 1.038 (33e-4) |
   | $\arg\varphi$ range (rad) | $-0.106$ to $0.116$ | 0 | $-0.030$ to $0.035$ | $-0.037$ to $0.054$ | $-0.073$ to $0.071$ |
   | median $\lvert\arg\rvert$ ($\pm$) | 0.025 (28e-4) | 0 | 0.022 (10e-4) | 0.026 (13e-4) | 0.049 (22e-4) |

   Two examples, each exact (residuals $<10^{-10}$), uncertainties in units of $10^{-4}$:
   $\varphi = 0.9620(85)e^{-0.0207(12)i},\ 1,\ 0.9564(9)e^{0.0213(16)i},\ 0.9473(23)e^{0.0199(13)i},\ 1.0899(27)e^{-0.0249(35)i}$ (branches $-++,-++$; $A_u^2 = 3.338$, $A_d^2 = 2.935$);
   $\varphi = 1.0230(66)e^{0.0176(9)i},\ 1,\ 0.9628(13)e^{0.0254(11)i},\ 0.9664(25)e^{0.0298(12)i},\ 1.0673(34)e^{-0.0463(19)i}$.
   The other 67 are linear-like ($|\arg\varphi(3)|>0.4$, slopes near $0.24i$).
   The quadratic class with a free size has one recurring table, a fold: $c_1 = -0.0127(16)+0.0352(16)i$, $c_2 = 0.0275(6)-0.0137(7)i$, $p = 0.904(4)$,
   $\varphi/\varphi(0) = 1.0414e^{-0.047i},\ 1,\ 1.0151e^{0.021i},\ 1.0848e^{0.014i},\ 1.2098e^{-0.015i}$ ($\chi^2 = 0.73$; its conjugate partner 0.21).
4. **What property a rule must have** (from the above, numeric): (i) a phase that is NOT linear in $F$ (linear phases are gauge), or a
   modulus that is not linear: the work is done by the non-linear part; (ii) precision: the best-pinned combination to $3\times10^{-4}$,
   so a rule must be exact, not approximate, in that combination; (iii) the at-rest root's amount and the down sides' mean square must agree
   ($m_1^2+m_2^2+m_3^2 = 3|\varphi(0)|^2$) if the electron is to keep Koide's 2/3 as the hop share with the bare size, or else a size $p$
   that the electron fixes; (iv) on the electron's absolute phase sum, $\cos(A_1+A_2+A_3-\tfrac23)$ fixed by the moduli. Two shapes satisfy it
   all: near-real tables within 5 to 10 per cent of equal with phases of 0.02 to 0.05 rad, or a linear slope near $\pm0.24i$ dressed by a
   small curvature, with a size of 0.90.

## Predictions scored

- PA1 held in its exact part ($(S,R)$ pinned by the masses). Its guess failed in part: the free directions are the up and down moduli
  against each sector's size, and the pinned combinations are not up-minus-down differences but single-sector items ($m_1,\delta_u$ for
  $|V_{us}|$, $\Psi_1$ for $|V_{ub}|$ and $J$, $\Psi_2$ for $|V_{cb}|$). The moduli do move far more than the phases (held). Not predicted:
  some 30 sheets, and widths down to $3\times10^{-4}$.
- PA2 held (exact). The shape guess (even fold, arctan bend) held only as one of several kinds: the family also holds near-real tables.
- PA3 held.
- PB held: no hit. Its size failed: the nearest structural candidate, $1+iF/4$, has $\chi^2 = 107$, not 5 to 60.
- **The coordinator's prediction held:** the stack's counts at $\kappa=2/3$ read as a slope have $|c| = 0.056$ (up) and $0.036$ (down), 4.8 and
  7.4 times too small, and no hit. Not said by it: the stack's slope is almost real where the needed one is almost imaginary.
- PC failed in part: for the quarks alone a linear complex slope does fit ($\chi^2$ 1.1 and 2.45, fitted $c$); with the electron on its Koide
  branch linear fails and a quadratic with a free size fits.

## Verdict

**No.** Nothing the stack already has fixes the complex amounts: 286 parameter-free candidates (every structural slope, the return law,
even functions with phases, quarter-type numbers, the stack's own counts at $\kappa=2/3$ under four rules) give no hit; the best,
$h = 1 + \tfrac i4 F$, misses $|V_{ub}|$ by $9.6\sigma$ ($\chi^2 = 107$ with each sector's $(A,\delta)$ fitted). The reason is sharp: the
linear class hits only in two islands of total area $6\times10^{-5}$ in the plane of the slope, at $c = -0.011+0.2525i$ and
$c = 0.030+0.284i$, and neither contains a purely imaginary slope; the CKM pins the amounts to a few parts in $10^4$ in its best
combination. Zero hits is the chance expectation (about 0.15). What the structure must produce, if anything: a table with
$m_1^2+m_2^2+m_3^2 = 3$ (electron's Koide with the bare size), and either near-real amounts within 5 to 10 per cent of equal with phases
of 0.02 to 0.05 rad, or a slope near $0.24i$ with a curvature of a few $10^{-3}$ and a size 0.90. A lead, not a result.

## Slips

- `polyfits.py` first fitted the electron's mass ratios only, and the fits landed on its sign-flipped branch $(-0.0415, 0.596, 2.445)$; redone
  with $(S_e,R_e)$ held (`polyfits_koide.py`); the first output is kept as `polyfits_anybranch_*`.
- `sheets.py`'s deduplication compared sheets over their whole overlap; continuation that jumped sheets at folds made duplicates survive (64
  listed, about 30 up to conjugation by eye). The sheet count is approximate.
- `pinned.py`'s "nearest linear table" fit has a gauge-dependent misfit and is not used.
- The CKM nodes of the PDG service were not found (server errors on the five node ids tried); CKM from memory.

## Limits

- CKM targets from memory; mass ratios at mixed scales (as the dossier); tolerances from memory, about one sigma; no running.
- Masses as squares of eigenvalues, left rotations only, hop weighting only (as runs 1778 to 1782).
- The family's map is numeric (sampling, continuation on a 0.01 grid); "no hit" is for the listed candidates, not a proof that no rule exists.
- The electron's form is held at $(\sqrt2, 2/9)$; neutrinos and lepton mixing not touched.
- Names (u, d, e, copies as generations) are put in (CRY-013).
