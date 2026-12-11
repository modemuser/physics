# Run 1786: where could the slope $c_0 = \frac{i}{\sqrt{12}}e^{-i\pi/30}$ come from? The candidate origins one by one

Exploration (the working rules, "Exploring"). A lead, never a result. Folder checked free with `ls` and created.
No network; no registry edits; nothing outside this folder. `.venv/bin/python`; run 1784's scorer imported by path, unmodified.

## Searched first

- `registry.py find`: "uniform distribution variance twelve", "Euler Maclaurin half twelfth", "Gauss sum discriminant form",
  "half tick phase", "Weyl vector strange formula", "E12 dual lattice glue", "rho squared 620", "b squared 30 frames",
  "variance frames a day", "group velocity link": **0 records at half the words, every one.**
- `seen.py`: "uniform spread tick", "Euler Maclaurin", "Gauss sum Milgram", "Freudenthal strange formula", "one over root twelve":
  nothing; "half a tick": only CRY-849 itself and an unrelated old line (`TopDown/Rule/RestFromScatter.lean`: "half a tick's writing";
  BOT-027 on the old map). BOT-273 (the angle step $pr/(p+r)^2$) seen in passing, not related.
- The coordinator had already found nothing for "twelve neutral Higgs-shaped roots", "determinant E12 dual lattice", "sqrt 12",
  "uniform spread within a tick".
- Read in full: run 1785 (notes, `check.py`), run 1784 (notes, `lib84.py`), run 1783 (notes, `lib83.py`), run 1782 (notes,
  `lib.py`), run 1779 (notes, `common.py`, `run.py` head), run 1780 `base.py` (the tick of the nine mirrors), run 1781 notes (head);
  records CRY-849, 848, 847, 846, 841, 835, 831, 830, 677, 531, 532, 130.

## What is tested, and why

 on a twelve-dimensional cube: "isn't that something that E12 is? And we find
space-time in E12". The candidate origins of the slope are gone through one by one, each by calculation, not by fit (the data
cannot separate moduli within 1.5 per cent: the structure must).

## Two exact rewritings, by hand, before any computation

$$c_0 = \frac{i}{\sqrt{12}}e^{-i\pi/30} = \frac{1}{\sqrt{12}}\,e^{2\pi i\cdot 7/30},\qquad c_0^2 = -\frac{1}{12}\,e^{-2\pi i/30}.$$
(i) $\pi/2 - \pi/30 = 14\pi/30$: the angle of $c_0$ is exactly **seven ticks** of thirty, and 7 is an exponent of E8
(1, 7, 11, 13, 17, 19, 23, 29): $e^{2\pi i\cdot7/30}$ is an eigenvalue of E8's Coxeter element. (ii) $c_0$ is the square root of
$-\tfrac1{12}$ times one whole tick's turn: the $i$ is $\sqrt{-1}$, the $1/\sqrt{12}$ is $\sqrt{1/12}$, and the half tick is the square
root of a whole tick. Both are identities; neither is a derivation. Added to the list below (reading 7) because they suggest tests.

## Predicted (BEFORE computing)

- **Part 0.** With size 1 the electron fails badly: $\tfrac12\sum|h_d|^2 = \tfrac12(3 + 12\,\mathrm{Re}\,c_0 + 14|c_0|^2) = 2.264$ against
  $S_e = 1.49999$ (by hand). With a free size $p = 0.814$ (Koide held), the second condition misses: electron ratios off by 1 to 10 per
  cent. With the electron's own $(A,\delta)$ free: $A_e^2 = 4S_e/\sum|h_d|^2 = 1.325$ ($A_e = 1.151$ against $\sqrt2$, exact from $S$), and
  $\delta_e$ within 0.05 of $2/9$ but not equal.
- **Reading 1** (twelve alternatives). By hand: the 12 neutral Higgs-shaped roots (pairings $-2,-1,0,1$, orthogonal in complementary
  pairs) form an $A_3$ root system spanning three dimensions; $\sum_r rr^T = 8\,\mathbb 1_3$; the frames a day are $f(r) = \langle r, b_\parallel\rangle$
  with $|b_\parallel|^2 = \tfrac18\sum f^2 = 4$. The equal superposition gives $1/\sqrt{12}$ trivially and on one pair $1/\sqrt2$ (the hop's
  balance), on the three sides $1/\sqrt3$: $1/\sqrt N$ for any set of $N$; nothing in it is linear in $F$. Verdict expected: modulus only,
  by the choice of the set. Chance that a natural operator (Gram, projector, adjacency) has a matrix element $1/\sqrt{12}$ per frame: 0.15.
- **Reading 2** (cube of E12). By hand: $s_i\cdot s_j/|s_j| = -\tfrac14/\tfrac{\sqrt3}2 = -1/\sqrt{12}$ exactly (one link's step projected on
  another link's direction), and $w/\sqrt{12}$ is the unit time vector ($w\cdot w = -12$). Real numbers; no $i$, no half tick. Verdict expected:
  modulus only.
- **Reading 3** (even spread). Plain averages of a phase give sinc functions whose linear term is $-i\tau/2 = -i\pi/30$ (modulus 0.105,
  angle $-\pi/2$): far from $c_0$; scored exactly they fail ($\chi^2 > 100$). The linear form with the deviation as the coupling,
  $c = \frac{i}{\sqrt{12}}\langle e^{-i\tau u}\rangle = c_0\,\mathrm{sinc}(\pi/30)$, passes (modulus 0.28815, in the window). The uniform's own
  cumulant function at $s=e^{-i\pi/30}$, $h = \sinh(sF/2)/(sF/2)$ (the same second cumulant as $1+c_0F$, no third): fails. Verdict: half tick
  derivable as a mean phase; modulus only by reading the deviation as a coupling; no single natural object gives both.
- **Reading 4** (Lie theory). $\sum_\alpha f^2 = 1800$, mean 7.5, $\mathrm{rms}(f)/|b| = 1/2$ exactly; $|\rho|^2/(h\dim) = 1/12$ exactly (the strange
  formula) but it is not a per-frame coefficient. Expected: modulus only through the strange formula as a reading, nothing per frame.
  The E8 part $W$ of the nine-turn has eigenvalue 1 (else $f\equiv0$); its other eigenvalues: I guess thirtieth roots of unity, with
  $e^{2\pi i\cdot7/30}$ among them with probability one half.
- **Reading 5** (E12 itself). By hand: $G^{-1} = 1 - J/3$ on the links, glue norm $2/3$, $q = 1/3$, Gauss sum $1 + 2e^{2\pi i/3} = i\sqrt3$,
  normalised $i = e^{2\pi i\cdot10/8}$ (Milgram, signature 10); so $\Gamma/6 = i/\sqrt{12}$ exactly. E11: glue norm $1/2$, $\Gamma = 1+i$; E10: 1.
  The phases are multiples of $\pi/4$: no route to $\pi/30$. Verdict expected: the $i$ and the modulus (with a factor $\tfrac12$ that has to be
  chosen), not the half tick.
- **Reading 6** (Euler–Maclaurin). $\sum_{n=0}^{F-1}e^{-i\tau n}\big/\!\int_0^F e^{-i\tau x}dx = i\tau/(1-e^{-i\tau}) = \frac{\tau/2}{\sin(\tau/2)}e^{i\tau/2}$: an
  exact half-tick phase, independent of $F$; the $\tfrac1{12}$ comes as $B_2/2!$ times $\tau^2$, not as $1/\sqrt{12}$. Verdict: half tick only.
- **Reading 7** (the tick phases). Of the thirty slopes $e^{2\pi im/30}/\sqrt{12}$, $m = 0..29$, exactly $m = 7$ and its mirror hit (with $|J|$ as the
  target $c\to\bar c$ is free: $\bar c_0 = e^{2\pi i\cdot23/30}/\sqrt{12}$, 23 also an exponent). The chance of the exponent coincidence: 8 of 30.
- **Overall**: no reading gives a derivation that fixes both; the best is a statement of $c_0$ as $\sqrt{-e^{-i\tau}/12}$ or as an E8 Coxeter
  eigenvalue over $\sqrt{12}$, which predicts nothing new until a mechanism is named. My chance that some reading fixes the second-order term
  to what the electron needs: one in twenty.
- **The coordinator's** (to be scored): "Reading 3 gives the half tick as the mean for certain, and the linear term's modulus $1/\sqrt{12}$ with
  probability about one third; with $c_0$ exactly and size 1 the electron's two conditions fail; none of the readings gives a derivation that also
  fixes the second-order term to what the electron needs (probability of that: one in ten)."

## The list of what is computed, per reading (written BEFORE computing)

- **Part 0** (`part0.py`): $h_d = 1 + c_0F_d$; the electron's table $z_e = \frac{A}{2}e^{-i\delta}h_d$ at $(\sqrt2, 2/9)$: $S$, $R$ against $(S_e,R_e)$,
  the three masses with $m_\tau$ held, Koide's $Q$; (b) $h = p(1+c_0F)$, $p$ from $S_e$: the same; (c) $(A,\delta)$ free: solve both conditions,
  the distance from $(\sqrt2,2/9)$; residuals in MeV and in the measurement's standard deviations ($m_e$, $m_\mu$, $m_\tau$ errors as PDG:
  $m_\mu$ 2.3e-6 MeV, $m_\tau$ 0.09 MeV; $m_e$ to 1.5e-13 MeV). Also run 1784's `electron_checks`.
- **Reading 1** (`r1_twelve.py`, exact): the sets of twelve that the 24 Higgs-shaped roots offer (12 neutral, 12 charged, 6 pairs x 2, 4 copies x 3
  sides of their triangles), their Gram matrices and spectra; the rank of the neutral span; is it $A_3$; $\sum rr^T$; $b_\parallel$; the matrix
  elements of the Gram, the projector, the adjacency (pairing $\pm1$) and the uniform state on the joining roots; on one pair: $1/\sqrt2$? Any
  operator linear in $f$ with a natural normalisation: $\langle\psi|\hat f|\cdot\rangle$, $\hat f/|\hat f|$.
- **Reading 2** (`r2_cube.py`, exact sympy): $s_i\cdot s_j$, $s_i\cdot\hat s_j$, $s_j\cdot\hat e_a$, $\hat w$, the dispersion $\cos\omega = \tfrac14\sum\cos p_j$
  with $p_j = k\cdot s_j$: group velocity and its projections; the stack root $\alpha - n\,n_1$ in E12 (frame $n$ along link 1, CRY-831): its
  time component, its projection on $\hat w$, on the other links' directions, per frame.
- **Reading 3** (`r3_spread.py`): exact closed forms (sympy) and expansions of: (a) $\langle e^{-i\tau Fu}\rangle$ (one instant for all frames);
  (b) $\langle e^{-i\tau u}\rangle^F$ (independent instants); (c) discrete thirty-tick versions of (a) and (b); (d) $1 + i\sigma F\langle e^{-i\tau u}\rangle$
  (the deviation as coupling, Born-like average over the instant); (e) $\sinh(sF/2)/(sF/2)$, $s = e^{\mp i\pi/30}$ (the uniform's cumulant
  function at the needed second cumulant); (f) the off-diagonal elements of the position in one frame, $\langle m|x|m'\rangle$, and their norm; (g) the
  mean and rms of $A = e^{-i\tau u}$. For each: the linear coefficient to 6 digits, distance from $c_0$ and from the fit $0.03022+0.28733i$, second and
  third order terms; the exact functions scored (W, P) and on the electron's conditions.
- **Reading 4** (`r4_lie.py`, exact): $\sum f^2$, means over the 240, the 24, the 12, the six up/down joining roots; $b$ against $\rho$ ($\langle b,\rho\rangle$,
  $|\rho|^2$, $b - 2\rho/h$...); the strange formula; the eigenvalues of the E8 part $W$ of the nine-turn (hub order) and of E8's own Coxeter element;
  the amplitudes of the six joining roots in $W$'s eigenvectors.
- **Reading 5** (`r5_e12.py`, exact): E10, E11, E12 Gram matrices (from CRY-532's form: E8 plus links with Gram $1-J$); dual lattices, glue
  vectors, their norms, discriminant forms, Gauss sums and phases, Milgram's check; $\hat w$; projections of the stack roots.
- **Reading 6** (`r6_em.py`, sympy): Euler–Maclaurin ratios for $e^{\mp i\tau n}$; the amount "sum over whole ticks against the smooth angle" as a
  function of $F$ where it can be made one; its expansion.
- **Reading 7** (`r7_ticks.py`): score $e^{2\pi im/30}/\sqrt{12}$ for $m = 0..29$ (W and P); and the modulus variants that the readings give
  ($\frac1{\sqrt{12}}\mathrm{sinc}(\pi/30)$, $\frac1{\sqrt{12}}/\mathrm{sinc}$, $\sqrt{899/900}/\sqrt{12}$, $|\rho|/(h\sqrt8)$) at angle 7 ticks.
- **Beyond the fit** (`beyond.py`), for every full function that passes: the second-order term; the electron (Part 0's three ways); lepton mixing
  with the neutrinos on the up type's amounts (form $(\sqrt2, 0.4783)$, the dossier's, and with the neutrinos' $(A,\delta)$ free over a grid).

## Results

Scripts (this folder): `part0.py`, `part0b.py`, `r1_twelve.py`, `r2_r5_e12.py`, `r4_lie.py`, `r3_r6_spread.py` (+ `r3_r6.json`),
`r7_beyond.py`; outputs `*_output.txt`. Exact = integer/rational or sympy; numeric = double precision with run 1784's scorer.

### Part 0. The electron with $c_0$ exactly (numeric; the sums by hand, checked)

Down sides $h_d = 1 + c_0F_d$, $F_d = (3,2,1)$: $\sum|h_d|^2 = 3 + 12\,\mathrm{Re}\,c_0 + 14|c_0|^2 = 4.52876$.
- (a) Size 1, form $(\sqrt2, 2/9)$: $S = 2.26438$ against $S_e = 1.49999$ ($\Delta S = +0.764$), $R = 0.45489$ against $R_e = 0.27785$
  ($\Delta R = +0.177$). Eigenvalues $(-0.236, 0.561, 2.676)$: $m_e = 13.86$ MeV (27 times too heavy), $m_\mu = 78.07$ MeV ($-26$ per cent),
  $Q = 0.6243$. **Both conditions fail by order one.**
- (b) Free size $p$ from $S_e$ (Koide's 2/3 as the hop share): $p = 0.81390$; $R = 0.24525$ ($\Delta R = -0.0326$); lightest eigenvalue
  $-0.0062$: $m_e = 0.0124$ MeV ($-97.6$ per cent), $m_\mu = 131.31$ MeV ($+24$ per cent); $Q = 0.6611$. $p$ from $R$ alone: 0.84847, then
  $S = 1.630$, $m_e = 0.727$ MeV ($+42$ per cent), $m_\mu = 119.26$ ($+13$ per cent). On the sign-flipped branch ($S_e = 1.66815$,
  $R_e = 0.30385$): $p = 0.85831$, $\Delta R = -0.0162$, $m_e = 1.118$ MeV, $m_\mu = 116.04$ MeV (`part0b`). **Fails on both branches**,
  by $10^4$ to $10^5$ standard deviations of $m_\tau$ in the ratios.
- (c) The electron's own $(A,\delta)$ free, amounts exactly $1 + c_0F$ (closed form): $A_e = 2\sqrt{S_e/\sum|h_d|^2} = 1.151024$
  ($A_e^2 = 1.324856$; $\sqrt2$ minus 18.6 per cent), $\delta_e = 0.271921$ ($2/9 + 0.049699$); the masses then held to $10^{-13}$, $Q = 0.6666645$
  (the masses' own). **So the lead $c_0$ keeps the electron only with a form $(1.1510, 0.2719)$, not with $(\sqrt2, 2/9)$.**

### Reading 1. Twelve alternatives (exact, `r1_twelve.py`)

- Sets of twelve: the 12 neutral and the 12 charged Higgs-shaped roots (Gram rank 4 each, eigenvalues $12^{(1)}, 4^{(3)}, 0^{(8)}$; all 24: rank 5,
  $12^{(2)}, 8^{(3)}$). 6 pairs x 2 signs is the neutral twelve itself. 4 copies x 3 sides: the 12 (triangle, side) incidences hit each pair of copies twice.
- **My by-hand claim "the twelve form $A_3$" failed**: they are not closed under their own reflections and span four dimensions. What they are
  (exact): with $u = \tfrac16\sum_{jk} r^+_{jk}$, $\langle u,u\rangle = 1$, $\langle r^+_{jk}, u\rangle = 1$ for all six, and
  $$r^+_{jk} = u \pm e_a,\qquad \langle e_a, e_b\rangle = \delta_{ab},$$
  three orthonormal axes, one for each split of the four copies, $\{12|34\},\{13|24\},\{14|23\}$ (an octahedron lifted by the unit vector $u$; the
  sum of the six $r^+$ is $(0,3,0,0,-3,0,0,0)$, $Q = 0$, $f = -6$). The day: $\langle u,b\rangle = -1$, $\langle e_a, b\rangle = (2,1,0)$, so
  $f(r^+_{jk}) = -1 + \langle\pm e_a, b\rangle$.
- **The diagonal over twelve is a natural object**: the leading eigenvector of the twelve neutral roots' Gram (eigenvalue 12) has amplitude
  exactly $\pm1/\sqrt{12}$ on every root ($+$ on $r^+$, $-$ on $r^-$); it is the direction $u$ seen from the twelve. The same construction on one pair
  $\{r,-r\}$ gives $(1,-1)/\sqrt2$ (eigenvalue 4): the hop's balanced $1/\sqrt2$, consistently.
- Other natural normalisations give other numbers: $\sum f^2/12$: $\langle f^2\rangle = 8/3$; $1/|f|$ over the twelve $= \sqrt2/8$, over the six joining
  roots $= 1/4$; Gram at unit Frobenius norm: diagonal $\sqrt3/12$; adjacency eigenvalues $8, -4^{(2)}, 0^{(9)}$.
- **F-dependence**: not produced by the eigenvector (it is uniform). But linearity in $F$ is natural in another way (by hand, exact from the above): any
  overlap $h(r) = |\langle r, u\rangle| + c\,\langle r, b\rangle$ is $1 + cF$ exactly on all six joining roots, for any $c$. So "amount = overlap of the root with
  $u + cb$" gives the linear form; it does not give $c$.
- Verdict: **modulus only** (the $1/\sqrt{12}$ is the leading Gram eigenvector's amplitude; no $i$, no half tick, no $c$ multiplying $F$).

### Reading 2. The cube of E12 (exact, `r2_r5_e12.py`)

$s_j = \tfrac12(\pm1,\pm1,\pm1)$ (even number of minus signs), $|s|^2 = \tfrac34$, $s_i\cdot s_j = -\tfrac14$, $\sum_j s_js_j^T = \mathbb 1$. Per frame ($\delta = -n_1$
in E12, by hand from CRY-532: $c_8 = -n_1 + r$, $\delta = c_8 + \theta$ null forces $r = -\theta$):
| quantity per frame | value |
|---|---|
| step along link 1 on another link's direction, $-s_1\cdot\hat s_j$ | $+\tfrac1{2\sqrt3} = \tfrac1{\sqrt{12}}$ (exact) |
| axis step times $\cos(\text{link},\text{axis})$, $\tfrac12\cdot\tfrac1{\sqrt3}$ | $\tfrac1{\sqrt{12}}$ |
| along its own link direction | $\sqrt3/2$ |
| on a cube axis | $\tfrac12$ |
| time $t = \langle v,w\rangle/\langle w,w\rangle$ | $-\tfrac14$ |
| along the unit time vector $w/\sqrt{12}$ | $\sqrt3/2$ |
| $1/|w|$ ($w\cdot w = -12$, the sum of the four links) | $1/\sqrt{12}$ |
The walk: $\cos\omega = \tfrac14\sum\cos(k\cdot s_j)$ gives $\omega = |k|/2$ (light at $\tfrac12$); with only $p_1 = p$: $\omega = p/2 - p^3/64 + \dots$, group velocity $\tfrac12$.
The $1/\sqrt{12}$ is there twice, exactly: the projection of one link's step on another link, and the inverse length of the time diagonal $w$
($|w|^2 = d(d+1) = 12$ for three space directions; E11: 6, E10: 2). Real numbers; an $i$ appears only by linearising a plane wave $e^{ipx}$, whose full
form (a phase linear in $F$) gives no mixing (run 1782, A7). Verdict: **modulus only**.

### Reading 3. An even spread over one unit (exact closed forms with sympy; scores numeric; `r3_r6_spread.py`)

Uniform $u\in[0,1]$: mean $\tfrac12$, variance $\tfrac1{12}$. $\langle e^{-i\tau u}\rangle = e^{-i\pi/30}\,\mathrm{sinc}(\pi/30) = 0.992705 - 0.104338i$
($\tau = 2\pi/30$; the phase is exactly the half tick). $\mathrm{std}(e^{-i\tau u}) = 0.0604158$, $/\tau = 0.288464$. Position in one frame,
Fourier basis: $\langle m|x|m+k\rangle = -i/(2\pi k)$, diagonal $\tfrac12$, $\sum_{k\ne0}|\cdot|^2 = \tfrac1{12}$ (exact): the off-diagonal row is purely
imaginary with norm $1/\sqrt{12}$, but its elements are $i/(2\pi k)$, not one amplitude.

| candidate (exact function) | linear coefficient $c$ | $\lvert c-c_0\rvert$ | 2nd, 3rd order | P: $\chi^2$ (max) | W: $\chi^2$ |
|---|---|---|---|---|---|
| 3a $\langle e^{-i\tau Fu}\rangle$ (one instant for all frames) | $-0.104720i$ ($=-i\pi/30$) | 0.393 | $-0.00731$; $+0.00038i$ | 37392 (166) | 15702 |
| 3a* $\langle e^{+i\tau Fu}\rangle$ | $+0.104720i$ | 0.185 | | 37392 | 15702 |
| 3b $\langle e^{-i\tau u}\rangle^F$ (independent instants) | $-0.001828-0.104720i$ | 0.393 | | 36933 | 15447 |
| 3c discrete thirty, one instant | $-0.101229i$ | 0.389 | | 37401 | 15704 |
| 3c2 discrete thirty, independent | $-0.001826-0.101229i$ | 0.390 | | 36939 | 15450 |
| 3e $\sinh(sF/2)/(sF/2)$, $s = e^{\mp i\pi/30}$ (the uniform's cumulants, centred) | 0 | 0.289 | $0.040756\mp0.008663i$; 0 | 338 (15.1) | 173 |
| 3e3 $(e^{sF}-1)/(sF)$ (uncentred) | $0.497261-0.052264i$ | 0.577 | | 82822 | 36948 |
| 3h $e^{c_0F}$ (the slope as an exponent) | $c_0$ | 0 | $c_0^2/2$ | 4431 (42.9) | 2306 |
| **3d $1 + i\sigma F\langle e^{-i\tau u}\rangle$** (deviation as coupling) | $0.030120+0.286569i$ | 0.00053 | 0 | **0.68 (0.59)** | 0.52 |
| 3d* $1 - i\sigma F\langle e^{+i\tau u}\rangle$ (other sense) | $\bar c$ | (conj) | 0 | 0.68 | 0.52 |
| 3dd $1 + i\sigma_{30}F e^{-i\pi/30}$, $\sigma_{30} = \sqrt{899/900}/\sqrt{12}$ | $0.030158+0.286934i$ | 0.00016 | 0 | 0.61 (0.54) | 0.48 |
| L0 $1 + c_0F$ (the lead) | $c_0$ | 0 | 0 | 0.60 (0.52) | 0.47 |

- **Every plain average of a phase** (3a to 3c2) has linear term $\mp i\pi/30$: the MEAN of the instant times a tick's angle, as a modulus, at angle
  $\mp\pi/2$; far from $c_0$ and the exact functions fail by $10^4$ in $\chi^2$ ($|V_{cb}|\to1$: they are nearly pure phases linear in $F$ plus a tiny fold).
- 3e (the same second cumulant as $1 + c_0F$, $-c_0^2/2 = \tfrac1{24}e^{-i\tau}$, and no third) fails: $\chi^2$ 338. **The third-order part of
  $\ln(1 + c_0F)$ matters**: the data see the whole function, not only its fold. $e^{c_0F}$ fails too (4431).
- Passes are the linear forms, where $1/\sqrt{12}$ is PUT IN as the coupling and only the phase is an average over the instant. **No natural object
  gives $i\times$ std as its first-order coefficient by itself.** The nearest single object (found here, exact by symmetry):
  $$-\mathrm{Cov}\big(u, e^{-i\tau u}\big) = i\,e^{-i\pi/30}\,K,\qquad K = \int_{-1/2}^{1/2} v\sin(\tau v)\,dv = \frac{2\sin(\tau/2)}{\tau^2} - \frac{\cos(\tau/2)}{\tau} = 0.0174342\ (\approx\tau/12),$$
  so the covariance of the instant with its own phase factor has exactly the phase of $c_0$ (the $i$ and the half tick together, from one uniform
  distribution); normalised by the phase factor's own spread, $K/\mathrm{std}(e^{-i\tau u}) = 0.288570 = \sigma_u\times0.99963$. Score of $1 + i(K/\sigma_A)e^{-i\pi/30}F$:
  P $\chi^2$ 0.605. The sign ($-\mathrm{Cov}$, i.e. the instant counted backwards) and the normalisation ($/\sigma_A$, i.e. $\sigma_u\times$ the complex correlation)
  are choices; the linear form in $F$ is put in.
- Verdict: **half tick derived (as the mean phase over the instant, exactly); modulus only by reading the deviation as a coupling or by the covariance
  normalised as above; the $F$-linearity added.**

### Reading 4. Lie theory (exact, `r4_lie.py`)

$|b|^2 = 30 = h$; $\sum_{240}f^2 = 1800$, $\langle f^2\rangle = 15/2$, $\langle f^2\rangle/|b|^2 = 1/4$, $\mathrm{rms}(f)/|b| = 1/2$ (exact). Variances of $f$: the 24 Higgs-shaped
$25/6$; the 12 neutral $8/3$; the six joining roots $5/3$ (mean 1); each triangle $2/3 = (3^2-1)/12$. $\rho = (46,68,91,135,110,84,57,29)$, $|\rho|^2 = 620 = h\dim/12$:
$|\rho|^2/(h\dim) = 1/12$ exactly (the strange formula), but nothing makes it a per-frame coefficient; $|\rho|/(h\sqrt8) = \sqrt{31/360} = 0.29345$ is
weaker (P $\chi^2$ 5.9, max 1.5: still a hit by the "all within 2" rule, but ten times the $\chi^2$ of $1/\sqrt{12}$, and outside run 1785's window by 0.8 per cent). $\langle b,\rho\rangle = 52$, $\cos(b,\rho) = 0.381$;
$b$'s Dynkin labels $(-2,-3,-2,6,-1,-1,-1,-1)$: $b$ is not a multiple of $\rho$. **The tick's E8 part $W$** (hub order $0,1,2,8,7,6,5,4,3$): order 30, eigenvalues
$e^{2\pi im/30}$ with $m = 0, \pm6, \pm10, \pm12, 15$; the fixed direction is exactly $b$ (Tvec). **E8's own Coxeter element** ($s_1\cdots s_8$): $m = \pm1, \pm7, \pm11, \pm13$.
So "seven ticks" (the angle of $c_0$, reading 7) is an eigenvalue of E8's Coxeter element and **not** of the tick $W$. A joining root's share along $b$ is $f^2/60$;
its share in $W$'s $-1$ eigenspace is $\tfrac14$ for five of the six. Verdict: **neither** (a 1/12 exists; no per-frame 1/√12; no half tick).

### Reading 5. E12 itself (exact, `r2_r5_e12.py`)

$M_d$ = the links' Gram ($0$ diagonal, $-1$ off), $\det = -d$:
| | E10 ($d=1$) | E11 ($d=2$) | E12 ($d=3$) |
|---|---|---|---|
| glue vector, norm | none (unimodular) | $\tfrac12(1,-1,-1)$, $\tfrac12$ | $\tfrac13(2,-1,-1,-1)$, $\tfrac23$ |
| $q$ (mod 1), group | 0, trivial | $\tfrac14$, $\mathbb Z/2$ | $\tfrac13$, $\mathbb Z/3$ |
| short coset norms | $-4..4$ even | $-\tfrac72, -\tfrac32, \tfrac12, \tfrac52$ | $-\tfrac{10}3, -\tfrac43, \tfrac23, \tfrac83$ |
| Gauss sum $\Gamma = \sum e^{2\pi iq}$ | 1 | $1+i$ | $1 + 2e^{2\pi i/3} = i\sqrt3$ |
| $\Gamma/\sqrt{\lvert D\rvert}$ (Milgram $e^{2\pi i\sigma/8}$, $\sigma = d+7$) | 1 | $e^{i\pi/4}$ | $i$ |
| mean $\Gamma/\lvert D\rvert$; half of it | 1; $\tfrac12$ | $\tfrac{1+i}2$; $\tfrac{1+i}4$ | $\tfrac{i}{\sqrt3}$; $\boldsymbol{\tfrac{i}{\sqrt{12}}}$ |
| $1/|w|$ | $1/\sqrt2$ | $1/\sqrt6$ | $1/\sqrt{12}$ |
So at E12 (and only there of the three) $\tfrac{i}{\sqrt{12}}$ appears exactly, as half the mean of the discriminant form's phases (the $i$ is Milgram's quarter turn
from the signature 10), and $1/\sqrt{12}$ as $1/|w|$. The phases of Gauss sums are multiples of $\pi/4$: **no route to $\pi/30$** from E12's lattice. The "half" in
$\Gamma/(2|D|)$ is chosen. Verdict: **modulus and the $i$, not the half tick.**

### Reading 6. Euler–Maclaurin (exact)

$$\frac{\sum_{n=0}^{F-1}e^{-i\tau n}}{\int_0^F e^{-i\tau x}\,dx} = \frac{i\tau}{1-e^{-i\tau}} = \frac{\pi/30}{\sin(\pi/30)}\,e^{i\pi/30} = 1.001830\,e^{i\pi/30},$$
independent of $F$: whole ticks against the smooth angle give **exactly the half-tick phase**, with $\tfrac1{12}$ only as $B_2/2!$ in $x/(e^x-1) = 1 - \tfrac x2 + \tfrac{x^2}{12} - \dots$
(times $\tau^2$). As a function of $F$ (6a: $i\tau F/(1-e^{-i\tau F})$): linear term $i\pi/30$, fails (P $\chi^2$ 39778). Used as the phase factor of the linear form
(6b, $c = \frac{i}{\sqrt{12}}/\overline{\langle e^{i\tau u}\rangle}$, $|c| = 0.289203$): passes, P 0.65. Verdict: **half tick only.**

### Reading 7. The thirty tick phases (numeric, `r7_beyond.py`)

$c_m = e^{2\pi im/30}/\sqrt{12}$, $m = 0..29$: **hits only at $m = 7$ and $m = 23$** (P $\chi^2$ 0.60 both; $c_{23} = \bar c_7$, equivalent under $|J|$); next best
$m = 22$ (P 5270), $m = 8$ and others above 3800. $7$ and $23$ are exponents of E8 (chance 8/30 for an angle that is a whole number of ticks; given 7, 23 follows by
symmetry). Modulus variants at seven ticks: $1/\sqrt{12}$ 0.599; $\times\mathrm{sinc}$ 0.684; $/\mathrm{sinc}$ 0.650; $\sqrt{899/900}$ 0.610; covariance form 0.605;
$\mathrm{std}(A)/\tau$ 0.616; $\sqrt{31/360}$ 5.875 (max 1.5). **The data do not separate any of the variants within 0.4 per cent** (as run 1785 said).

### Beyond the fit (numeric)

- **The second-order term the electron needs, with $c_0$ fixed**: $h = p(1 + c_0F + c_2F^2)$, electron on $(\sqrt2, 2/9)$ on its Koide branch held to $10^{-5}$, quarks under P
  (12 starts): best $c_2 = 0.01161 - 0.01008i$, $p = 0.79947$, **quark $\chi^2 = 368$** ($m_c$ $8.2\sigma$, $|V_{cb}|$ $14.7\sigma$, $m_s$ $5.4\sigma$). Other minima 748, 5564.
  **With the slope pinned at $c_0$, no quadratic term and size hold the electron on $(\sqrt2, 2/9)$ and the quarks together** (run 1783's fitting quadratics have
  $c_1 = -0.0159+0.2408i$ or $-0.0127+0.0352i$, not $c_0$). No reading supplies a second-order term at all except 3e ($+0.0408\mp0.0087i$ with $c_1 = 0$) and 3h ($c_0^2/2$), both failing.
- **Lepton mixing** on the shared amounts $1 + c_0F$ (charged leptons on their own $(1.15102, 0.27192)$, masses exact): neutrinos on $(\sqrt2, 0.4783)$:
  $\sin^2\theta = (0.941, 0.0001, 0.0007)$; on $(\sqrt2, 2/9)$: $(0.929, 0.0001, 0.0011)$; over a $36\times121$ grid of the neutrinos' $(A,\delta)$ the largest $\sin^2\theta_{23}$ is
  0.366 and the nearest point to $(0.31, 0.55, 0.022)$ is $(0.022, 0.366, 0.028)$. **No lepton mixing**, as run 1782 found for every shared amount.

## Verdicts, one line each

| reading | verdict | what was put in |
|---|---|---|
| 1 twelve alternatives | **modulus only**: $\pm1/\sqrt{12}$ is exactly the leading Gram eigenvector of the twelve neutral roots ($1/\sqrt2$ on a pair, consistent) | the choice of the twelve as the space; the $F$-linearity (natural as an overlap $\langle r, u + cb\rangle$, but $c$ not given) |
| 2 cube of E12 | **modulus only**: $-s_1\cdot\hat s_j = 1/\sqrt{12}$ per frame; $1/|w| = 1/\sqrt{12}$ | which projection; the $i$; the phase |
| 3 even spread | **half tick only** as a derivation (the mean phase of the instant, exactly); $i\times$ modulus only by the covariance $-\mathrm{Cov}(u, e^{-i\tau u})$, normalised by hand | the normalisation, the sign, the linear form |
| 4 Lie theory | **neither** ($|\rho|^2/(h\dim) = 1/12$ is not per frame; the tick $W$ has no eigenvalue at seven ticks) | |
| 5 E12 lattice | **modulus and $i$**, not the half tick ($\Gamma/(2|D|) = i/\sqrt{12}$; phases multiples of $\pi/4$) | the factor $\tfrac12$ |
| 6 Euler–Maclaurin | **half tick only** (exact: $\arg\, i\tau/(1-e^{-i\tau}) = \pi/30$) | |
| 7 tick phases | the angle of $c_0$ is **seven ticks**, an E8 exponent; only $m = 7, 23$ of thirty hit | the modulus |

**Overall: no reading derives $c_0$.** The two halves come apart cleanly: the half tick has two exact derivations (the mean phase of an instant spread evenly over a
tick; whole ticks against the smooth angle), and the modulus $1/\sqrt{12}$ has three exact homes (the leading Gram eigenvector of the twelve neutral Higgs-shaped
roots; one link's step on another link's direction at E12, and $1/|w|$; half the mean Gauss phase of E12's discriminant form, which also gives the $i$). No single
construction gives both with the linear dependence on $F$; the closest is the covariance of the instant with its own phase, whose phase is exactly that of $c_0$
and whose size is $\sigma_u$ only after a normalisation chosen by hand. Compact exact forms of the lead: $c_0 = e^{2\pi i\cdot7/30}/\sqrt{12}$, $c_0^2 = -e^{-2\pi i/30}/12$.
**The lead itself is under strain from the electron**: with $c_0$ the electron on $(\sqrt2, 2/9)$ fails at size 1, with a free size on both branches, and with a free
size and a free quadratic term (quark $\chi^2 \ge 368$); it is held only with its own form $(A_e, \delta_e) = (1.1510, 0.2719)$. Prediction beyond the fit: none
(no reading fixes a second-order term or the leptons' mixing, which stays absent).

## Predictions scored

- Part 0: held (size 1 fails by order one; $A_e = 1.151$; $\delta_e$ within 0.05 of 2/9: 0.0497, by a hair). **Failed in size**: with a free size I said the electron's
  ratios would be off by 1 to 10 per cent; they are off by $-98$ and $+24$ per cent (lightest eigenvalue near nought).
- Reading 1: **failed in its by-hand part**: the twelve are not $A_3$ (rank 4: an octahedron lifted by $u$). Failed too: "by the choice of the set": the $1/\sqrt{12}$ is
  the leading Gram eigenvector, a natural object. Held: nothing gives $F$; $1/\sqrt2$ on a pair.
- Reading 2: held (exact $1/\sqrt{12}$, real). Reading 5: held (Gauss sum $i\sqrt3$, phases in $\pi/4$). Reading 6: held.
- Reading 3: held (plain averages give $\mp i\pi/30$ and fail by $10^4$; 3d passes; 3e fails, 338). Not predicted: the covariance $-\mathrm{Cov}(u, e^{-i\tau u})$ has exactly
  $c_0$'s phase.
- Reading 4: the strange formula held; **my "even odds that $W$ has the eigenvalue $e^{2\pi i\cdot7/30}$" failed** (its angles are 0, ±6, ±10, ±12, 15 thirtieths;
  seven is E8's Coxeter element's, not the tick's).
- Reading 7: held (only 7 and 23).
- Overall: held (no derivation of both; no second-order term). My one in twenty for a reading fixing the electron's second-order term: none did; stronger than predicted,
  $c_0$ with any quadratic and size cannot hold the electron on $(\sqrt2,2/9)$ (368).
- **The coordinator's**: "Reading 3 gives the half tick as the mean for certain": **held** (exactly, as the phase of $\langle e^{-i\tau u}\rangle$; but as the linear term of a
  plain average it comes as a modulus $\pi/30$ at a right angle, not as the phase of $c$). "The linear term's modulus $1/\sqrt{12}$ with probability about one third":
  **did not happen**: no natural average has $1/\sqrt{12}$ as its linear coefficient; it enters only as a coupling put in, or through a hand-normalised covariance.
  "With $c_0$ exactly and size 1 the electron's two conditions fail": **held** ($\Delta S = +0.764$, $\Delta R = +0.177$). "None of the readings gives a derivation that also
  fixes the second-order term to what the electron needs (one in ten)": **held**, and more: with $c_0$ pinned no second-order term does.

## Slips

- My by-hand $A_3$ for the twelve neutral roots (wrong; rank 4). The first `r1_twelve.py` used a frame constant ($\sum rr^T = 8$) that holds only for a root system;
  replaced by the decomposition $r = u \pm e_a$; the line "projector $P = G/8$" in `r1_output.txt` is not a projector ($G^2 \ne 8G$): ignore it.
- My first guess of $G^{-1} = 1 - J/d$ for the links' Gram was wrong in its diagonal; the computed inverse is used (glue norm $2/3$ held).
- `r2_r5_e12.py` first printed the mean Gauss phase at E12 through `nsimplify` as $i(\sqrt3-1)$ (wrong); recomputed exactly ($i/\sqrt3$).
- `r4_lie.py` crashed once on a Fraction in `np.round`; fixed.

## Limits

- Scorer of run 1784 unchanged (masses at mixed scales, squares of eigenvalues, left rotations, hop weighting, no running; down type on its sign-flipped branch).
- The electron's form held at $(\sqrt2, 2/9)$ except in Part 0 (c); the quadratic search is 12 starts of least squares (numeric minima, not proofs).
- The lepton scan ignores the neutrinos' mass ratios (it only asks whether the angles can be had).
- $m_e$, $m_\mu$, $m_\tau$ errors typed from memory for the sigma counts (PDG: $m_\mu$ 2.3e-6 MeV, $m_\tau$ 0.09 MeV).
- E8 exponent "chance 8/30" is a count, not a look-elsewhere for all integer-valued angle readings.
