# Run 1787: let's test the colour. Do quarks have a second path between the same two members that leptons lack?

Exploration (the working rules, "Exploring"). A lead, never a result. Folder checked free with `ls` and created.
No network; no registry edits; nothing outside this folder. `.venv/bin/python`; run 1784's scorer imported by path, unmodified.

## Searched first

- `registry.py find`: "leptoquark two step path", "coloured triplet Higgs partner", "second order hop colour quark lepton",
  "doublet triplet split ten six": **0 records at half the words, each.** Also the ids CRY-842, CRY-213 (read).
- `seen.py`: "triplet partner Higgs", "two hop mass", "colour only quarks": nothing. **"leptoquark path": two lines, both in
  `sims/run1780/lab_notes.md` (part D)**: run 1780 already enumerated the two-meeting paths between copies. What it found (read in
  full, with `base.py`, `colour.py`, `colour_output.txt`), not re-derived as new:
  - per left member, between two copies, **12 paths** for every sector (u, d, e, nu), the 12 non-matter decompositions of the join
    root: 4 carrier + neutral Higgs-shaped, 6 colour triplet + leptoquark, 1 W_L + charged Higgs-shaped, 1 right-handed colourless
    gauge root + charged Higgs-shaped; in one copy 6;
  - **no path through a gluon**; leptons have triplet-leptoquark paths too (the middle walker a quark);
  - with amounts alike on a root and its opposite, the second-order table of every quark colour equals its lepton's (CRY-842);
    amounts on the signed f broke colour (but its order-B convention had rho1 - rho2 = join root, a slip it names).
- Read in full: run 1786 (notes; the state), run 1785 (notes, `check.py`), run 1779 (notes, `common.py`, `run.py` head),
  run 1784 `lib84.py` (scorer interface), records CRY-842, CRY-213 (find output).

So the counting half of the question (A) is known: quarks have NO path kinds that leptons lack. What is new here: (1) a clean
convention $r_1 + r_2 = r$ for all paths, ordered (which step comes first, at the left member's end), with x allowed to be any
root or the Cartan; (2) the frames a day $(f(r_1), f(r_2))$ per path, per colour, per side; (3) whether a colour-blind rule on
signed frames can still tell a quark from its lepton (ordering, colour averaging); (4) the rules of B scored; (5) the twelve (D).

## Convention (exact)

The join (run 1779): left member $e_1$ (copy a) and partner $e_2$ (copy b) in $M^+$ with $e_1 + e_2 = r$, $r$ the side's neutral
Higgs-shaped root. Read as a hop: $e_1 - r = -e_2$ (the member, stepping by $-r$, lands on the conjugate of the partner). A two-step
path: roots $r_1, r_2$ with $r_1 + r_2 = r$, intermediate $x = e_1 - r_1$ (a root, or $0$ = the Cartan when $r_1 = e_1$), then
$x - r_2 = -e_2$. $f(v) = \langle v, T\rangle$ with the hub day $T = (3,6,8,15,10,6,3,1)$ (run 1779), so $f(r_1)+f(r_2) = F$.
"Boson-step" paths: $r_1, r_2$ both non-matter (x then matter): run 1780's 12.

## Predicted (BEFORE computing)

- A1. All paths (any $r_1$ with $\langle r_1, r\rangle = 1$, $\langle r_1, e_1\rangle = 1$, plus the Cartan one): per member the same
  count in every sector and on every side (I guess 12 boson-step + a handful with a matter step; total under 30). Boson-step: 12, as
  run 1780. No gluon step (a gluon pairs 0 with the colourless $r$).
- A2. Quarks have no path KIND leptons lack (from run 1780). Ordered: for a lepton the first step of a triplet-leptoquark path is the
  leptoquark (lepton to quark) in one order and the triplet in the other; for a quark both orders too. I expect the ORDERED multisets
  of kinds to agree between u and nu; the frames $(f_1, f_2)$ to differ between the three colours of one quark (f has a colour part)
  and the colour average of a quark to equal the lepton's multiset (probability 0.6).
- A3. Per side the multiset $\{(f_1,f_2)\}$ shifts with F; the multiset of $f_1 - f_2$ or of $f_1$ alone is NOT a function of F only
  (the side changes the intermediate roots' frames in a way not fixed by F); guess 0.5.
- B1. $\sum_{\rm paths} f_1 f_2$, $\sum f_1$, $\sum f_1^2$ as functions of F per sector: with 12 paths, $\sum f_1 = 6F$ if the set is
  symmetric under $r_1 \leftrightarrow r_2$ (it is, as a set of decompositions with both orders present), so linear trivially; $\sum f_1f_2$
  of the form $a + bF + cF^2$ with $c = 3$ or so? (no firm guess); it must hold on three sides with three F values, so a quadratic always
  fits three points: the real test is whether the SAME coefficients hold for u and d (two sectors, six points). Guess: no (0.6).
- B2. Any rule symmetric in the two steps and colour-blind gives the same for a quark and its lepton (run 1780). Any rule that is a
  product of step phases gives $N z^{-F}$: a pure phase linear in F, no mixing (run 1782). So no rule of the listed kinds gives quarks
  $1 + c_0F$ and leptons $1$. Probability that one does: 0.05.
- C. Scores: the definite candidates will fail (P $\chi^2 > 100$) unless they reduce to $1 + cF$ near $c_0$.
- D. The twelve. By hand: E12's $w\cdot w = \sum_{i\ne j} n_i\cdot n_j = -12$ (twelve ORDERED pairs of links, each $-1$); the twelve
  neutral Higgs-shaped roots are six pairs of copies times two SIGNS. So "two per pair of four things" holds in both, but the two is not
  the same two (order against sign). New guess, to be checked exactly: with $r^+_{jk} = u \pm e_a$ (run 1786), there are four
  orthonormal vectors $\tau_j$ with $r^+_{jk} = \tau_j + \tau_k$ ($\tau_j = u/2 + t_j$, the $t_j$ a regular tetrahedron of length
  $\sqrt3/2$ in the span of the $e_a$), the same tetrahedron as E12's link directions $s_j$ ($|s|^2 = 3/4$, $s_i\cdot s_j = -1/4$); the
  three axes $e_a$ = the three splits of four things in both. Probability that this holds exactly: 0.8.
  The twelve boson-step paths per member are a third twelve. "$c_0^2 = -z^{-1}/12$: a tick shared over the twelve paths" then applies to
  leptons too (same twelve), so it cannot separate them.
- E. Verdict expected: (c) at the level of kinds and of any colour-blind symmetric rule; possibly (b) if an ordered rule on signed frames
  separates the colour average of a quark from its lepton.
- The coordinator's (to be scored): "Quarks have two-step paths that leptons lack (probability two thirds; through gluon-type and
  leptoquark-type roots); the sum over those paths is linear in F (one third); it lands on $c_0$ with a parameter-free rule (one in ten).
  The 'two per pair of four things' reading of the twelve holds exactly in both places (four in five)."

## Candidate rules for B, listed BEFORE scoring

Step phase $\phi(f)$: (p1) $z^{-f}$, $z = e^{2\pi i/30}$; (p2) half tick $e^{-i\pi f/30}$; (p3) frame momentum $e^{-i\kappa f}$, $\kappa = 2/3$.
Path value: (v1) product of both steps' phases (gives $z^{-F}$ per path); (v2) the first step's phase only; (v3) the second's only;
(v4) the phase of the step difference, $\phi(f_1 - f_2)$ (the intermediate's offset, centred);
(v5) the resolvent $1/(1 - \phi(f_1))$ when $\phi(f_1) \ne 1$ (a discrete energy denominator; paths with $\phi = 1$ dropped, counted).
Amplitude per path: (a1) $1/2$ ($1/\sqrt2$ per hop); (a2) $1/N$ with $N$ the number of paths (= $1/\sqrt N$ per step if each step
has $\sqrt N$ alternatives... no: $1/N_1$ with $N_1$ counted exactly); (a3) 1 (the count).
amount(side) $= 1 + \sum_{\rm paths}$ amplitude $\times$ value, per member, colour-averaged for quarks (and per colour, to check colour-blindness).
Each restricted to (i) all boson-step paths, (ii) the coloured ones (triplet + leptoquark), (iii) those whose intermediate x is coloured.

## Results

Scripts (this folder): `paths.py` (A; `paths.json`, `paths_output.txt`), `sums.py` (B, exact sums; `sums_output.txt`),
`score.py` (B and C, 240 rules scored; `score_output.txt`), `gluonx.py` (added after A, see below; `gluonx_output.txt`),
`twelve.py`, `ucharge.py` (D; `twelve_output.txt`, `ucharge_output.txt`). Exact = integer/fraction/sympy; numeric = run 1784's scorer.

### A. The paths (exact)

Every left member, every sector, every side of the triangle $\{12\},\{13\},\{23\}$, every colour: **28 two-step paths**
($r_1 + r_2 = r$, $x = e_1 - r_1$ a root or 0): **12 boson-step** (both steps non-matter, x a member or its conjugate) and **16
matter-step** (both steps matter roots, x a gauge root, a (10,6) root, or the Cartan once). The counts are the same in every sector, on
every side, for every colour.

Boson-step, ordered kinds (first step at the left member's end), per member, identical for u, d, e, nu and every colour (exact):

| first step $r_1$ | second step $r_2$ | number |
|---|---|---|
| neutral Higgs-shaped | carrier (copy to copy) | 2 |
| carrier | neutral Higgs-shaped | 2 |
| leptoquark | colour triplet | 3 |
| colour triplet | leptoquark | 3 |
| $W_L$ | charged Higgs-shaped | 1 |
| charged Higgs-shaped | colourless right-handed gauge root | 1 |

No step is a gluon (a gluon pairs 0 with the colourless join root, so $r - g$ is not a root): run 1780 confirmed in the clean convention.

Matter-step paths, kinds of the intermediate x per member (exact):

| x | u, d (each colour) | e, nu |
|---|---|---|
| colour triplet | 6 | 6 |
| charged Higgs-shaped | 2 | 2 |
| leptoquark | 4 | **6** |
| **gluon** | **2** | **0** |
| carrier | 1 | 1 |
| Cartan (x = 0, $r_1 = e_1$) | 1 | 1 |

**So the one place colour shows in the path counts: a quark has 2 paths a side in which the walker becomes a gluon** ($r_1$ is the same
member of another colour, x = $e_1 - r_1$ a gluon, $r_2$ the partner of that other colour); a lepton has 2 leptoquark paths in their place.
With the day as it is, the gluon paths' frames depend on the colour; with the colour-blind day (below) both gluon paths of every colour sit
at $(f'(e_1), f'(e_2))$, the members' own frames, e.g. u: $(-1,2), (-1,1), (-2,1)$ and d: $(2,1), (2,0), (1,0)$ on the three sides; in
general $f'(u_j) = -j$, $f'(u^c_j) = 4-j$, $f'(d_j) = f'(d^c_j) = 3-j$ for copy $j$, so $F_u(a,b) = 4-a-b$, $F_d(a,b) = 6-a-b$.

Frames of the boson-step paths, per member (table in `paths_output.txt`, A3): the multiset $\{(f_1,f_2)\}$ **differs between the three
colours of one quark** (f has a colour part), and the colour average **differs from the lepton's**. Exact finding: the colour-averaged quark
multiset is the lepton's with **8/3 of the 12 paths per member read in the opposite order** ($(f_1,f_2)\to(f_2,f_1)$), all of them
leptoquark/triplet paths; e.g. u/nu on $\{12\}$, per three members, lepton-only $\{(1,0),(3,-2),(4,-3),(6,-5)\}\times2$, quark-only the same
reversed. As unordered pairs quark and lepton agree (CRY-842 extended to signed frames).

The colour-blind day: removing the day's colour part ($T' = T + 2\alpha_1 + 2\alpha_3 = (5,6,10,15,10,6,3,1)$, orthogonal to the colour
Cartan) makes every sum per member the same for the three colours (checked for all six statistics below), and leaves every colourless root's
frames unchanged.

### B. Sums over the paths (exact, `sums.py`)

Per member, boson-step paths, quark colour-averaged, day as it is (the colour-blind day gives the same differences):

| statistic | quark minus its lepton (u minus nu, d minus e) | function of F only? |
|---|---|---|
| $\sum f_1$ | $-16$ (both sectors, all sides) | yes, constant |
| $\sum (f_1 - f_2)$ | $-32$ | yes, constant |
| $\sum f_1^2$ | $\boldsymbol{-16F}$ (both sectors) | **yes, linear, real** |
| $\sum f_1 f_2$, $\sum (f_1-f_2)^2$ | 0 | (symmetric: no difference) |
| $\sum f_1^3$ | u: $-24F^2 - 48F - 240$; d: $-24F^2 + 48F - 240$ | **no** (differs by sector) |

Why: for any $g$, $\Sigma_q g - \Sigma_\ell g = \tfrac23\sum_{L}[g(f_2,f_1) - g(f_1,f_2)]$ over the reversed paths $L$; the reversed paths have
$\tfrac23\sum(f_2 - f_1) = -16$, and $f_2^2 - f_1^2 = F(f_2 - f_1)$, so the second moment's difference is exactly $-16F$; the third moment
already sees more than F. The sector sums themselves are not one polynomial in F for u and d (e.g. $\sum f_1 f_2 = 2F^2 - 8F - 68$ from u,
fails for d): **the paths depend on the side through more than F**; only differences up to second moments are functions of F alone.

The products of step phases are $\phi(f_1)\phi(f_2) = \phi(F)$ on every path: $N\,z^{-F}$, a pure phase in F (no mixing, run 1782); its
linear term $-iN\tau aF/(1+Na)$ has modulus below $\tau = 2\pi/30 = 0.209 < 0.2887$ for any positive weight: **the tick's own phase cannot
reach $|c_0|$ this way** (exact bound). The first-step phase gives, quark minus lepton, $\approx a(16i\tau + 8\tau^2F)$ to second
order: a constant imaginary part and a real slope, not $c_0$'s form.

### C. Scores (numeric, `score.py`, `gluonx.py`)

240 rules of the list (2 days x 2 families x 2 path sets x 2 amplitudes x 5 values x 3 phases) plus 60 on the gluon paths (added):
**no hit** (P max residual under 2: 0 of 300). Best: colour-blind day, own paths, coloured only, $a = \tfrac12$, first-step phase at $\kappa$:
P $\chi^2$ 733 (max 24.6); then the step-difference phase at a tick, 1146 to 2237. Fitted as $\alpha + \beta F$ the amounts are not linear
(residuals 0.01 to 0.9) and the readings $c = \beta/\alpha$ lie far from $c_0$ (nearest: family D, step difference at $\kappa$, $c_u = -0.027 + 0.283i$
but $c_d = 0$: P 28483). The gluon paths (leptons have none): best P 3325. Electron: in family S (leptons share the rule) $\Delta S$, $\Delta R$
from 0.3 to 70: the electron breaks again; in family D and on the gluon paths the leptons see exactly 1 and keep $(\sqrt2, 2/9)$ by construction.

What does work, by construction (not a derivation): put the lead's F-term on the gluon paths, value $(c_0/2)$ times the path's frames
$f_1 + f_2 = F$ on each of the two: quarks get $1 + c_0F$ (P 0.60, the lead), leptons get 1 and keep $(\sqrt2, 2/9)$ exactly
($\Delta S = \Delta R = 0$), colour-blind automatically (each path's $f_1 + f_2 = F$ for every colour). **The lepton strain of run 1786
disappears if the F-term lives on the paths where the walker becomes a gluon**; the per-path value $(c_0/2)F$ is put in.

### D. The twelve, and one object behind the half tick (exact, `twelve.py`, `ucharge.py`)

- **The four copies are four orthonormal vectors.** $\tau_j$ (root coordinates, half-integers, not lattice vectors) with
  $\langle\tau_i,\tau_j\rangle = \delta_{ij}$ and $r^+_{jk} = \tau_j + \tau_k$ for all six pairs; $\langle\tau_j, \text{members of copy } c\rangle \in \{\tfrac12, 1\}$
  if $c = j$, $\{-\tfrac12, 0\}$ otherwise. The twelve neutral Higgs-shaped roots are $\pm(\tau_j + \tau_k)$: six pairs times two signs.
  $u = \tfrac12\sum_j\tau_j$ (unit), $\tau_j = \tfrac12u + t_j$, the $t_j$ a regular tetrahedron: $|t|^2 = \tfrac34$, $t_i\cdot t_j = -\tfrac14$, $\sum t = 0$;
  their pair sums are run 1786's $\pm e_a$ (an octahedron; the three axes = the three splits of four).
- **E12's four links are the same tetrahedron with another fourth direction.** $n_j = \tfrac{\sqrt3}2\hat w + s_j$, $\hat w\cdot\hat w = -1$,
  $|s|^2 = \tfrac34$, $s_i\cdot s_j = -\tfrac14$. So exactly: E8's copies $\tau_j = \tfrac12u + t_j$ (Euclidean, orthonormal), E12's links
  $n_j = \tfrac{\sqrt3}2\hat w + s_j$ (timelike axis, null, $n_i\cdot n_j = -1$), with the same $t \leftrightarrow s$ (an isometry for any labelling).
  Pair sums: $\tau_j + \tau_k$ norm $+2$ (a root), $n_j + n_k$ norm $-2$.
- **The twelves**: E8: $12 = \sum_{12}\langle r, u\rangle^2$ (each $\pm1$), six pairs times two SIGNS; E12: $-w\cdot w = 12 = -\sum_{i\ne j}n_i\cdot n_j$,
  six pairs times two ORDERS. Both "two per pair of four things", but not the same two; the E8 analogue of $w\cdot w$ is $|\sum\tau|^2 = 4$.
- **The day on the copies**: $\langle b,\tau_j\rangle = (1, 0, -1, -2)$: the four copies one frame a day apart; $\langle b, u\rangle = -1$, so
  **each copy's common part $\tfrac12u$ reads exactly half a frame a day** ($\langle b, \tfrac12u\rangle = -\tfrac12$); $\langle b, t_j\rangle = (\tfrac32, \tfrac12, -\tfrac12, -\tfrac32)$;
  $|Pb|^2 = 6$, $|Pb|^2/|b|^2 = \tfrac15$; $f(r^+_{jk}) = \langle b,\tau_j\rangle + \langle b,\tau_k\rangle$. Hence $F_u = -1 + (2,1,0)$ and $F_d = +1 + (2,1,0)$ on the
  three sides: the two sectors share the spatial part and differ only in the sign of the u-part.
- **What u is**: $\langle u, v\rangle = +\tfrac12$ on $u, \nu, u^c, \nu^c$ and $-\tfrac12$ on $d, e, d^c, e^c$; 0 on gluons, triplets, carriers; $\pm1$ on
  $W_L$ and the neutral Higgs-shaped roots. u is up-ness (like $T_{3L} + T_{3R}$): colour-blind and lepton-blind.
- **A reading, one object with two faces**: $c_0 = \frac{i}{\sqrt{12}}e^{-i\pi/30}$: the $1/\sqrt{12}$ is u's amplitude over the twelve (run 1786's
  leading eigenvector) and the half tick is $z^{\pm1/2}$ with $\tfrac12 = |\langle b, \tfrac12u\rangle|$, the day on each copy's share of u (the sign
  is free: $\bar c_0$ fits as well). So $c_0 = \frac{i}{\sqrt{\sum_{12}\langle r,u\rangle^2}}\,z^{\langle b,u\rangle/2}$ up to conjugation. The $i$ and the
  linear form are still put in. Because u is lepton-blind, this cannot by itself tell a quark from a lepton.
- Other "halves" and "twelves", exact: $\sum_\alpha f^2 = 2h|b|^2 = 1800$, so $\sum f^2/|b|^2 = 2h = 60$ (the number of half ticks in a day), and
  $\mathrm{rms}(f)/|b| = \sqrt{2h/(h\cdot\mathrm{rank})} = \sqrt{2/8} = \tfrac12$: this half comes from the rank 8, **not** from the tick (the half
  tick is $2\pi/2h$); different halves. $60$ is also the number of (10,6) roots; $2h = 60 = 10\times6$: a coincidence of counts with no mechanism
  found here (open). The twelve boson-step two-hop paths per member and pair of copies are a third exact twelve: "$c_0^2 = -z^{-1}/12$ = a tick over
  the twelve paths" holds as an identity, but leptons have the same twelve, so as a rule it would give the leptons the same slope.
- Numerology, noted only: the ratio of the axis parts, $(\tfrac{\sqrt3}2 i)/\tfrac12 = i\sqrt3$, is E12's Gauss sum (run 1786), and $\tfrac{i\sqrt3/2}{3} = \tfrac{i}{\sqrt{12}}$.

## Verdict

**(b), with a twist.** Through the boson-step paths (the walker stays matter) quarks have nothing leptons lack: the same 12 paths of the
same kinds, no gluon step; the only difference is that 8/3 of a quark's 12 leptoquark/triplet paths (colour-averaged) run in the opposite order,
so only rules that are not symmetric in the two steps see it, and then the difference is $-16$ (first moment), $-16F$ (second moment, linear
and real), and not a function of F alone from the third moment on. **Through the matter-step paths (the walker becomes a boson) quarks do have
2 paths a side that leptons lack: through a gluon.** No parameter-free rule of the list puts $c_0$ on them (0 hits of 300); the tick's phase cannot
even reach $|c_0|$ ($|c| < \tau$). Put on the gluon paths by hand, the lead keeps everything: quarks $1 + c_0F$ (P 0.60), leptons exactly 1,
electron on $(\sqrt2, 2/9)$, colour-blind. That is the lead's new form: a quark-only second path exists in E8 and it is the gluon one.

On our hunch: the half tick and the 1/√12 are two faces of one vector, u, the common direction of the four copies (u's amplitude over
the twelve neutral roots; the day on each copy's half of u). E12's 12 is the same tetrahedron of four things with a timelike fourth direction in
place of u; its 12 counts ordered pairs, the E8 12 counts signed pairs.

## Predictions scored

- A1 held (28 all, under 30; 12 boson-step; no gluon step). Not predicted: the gluon as INTERMEDIATE in matter-step paths (2 per quark member).
- A2: kinds equal held; colours differ in frames held; **"colour average equals the lepton's" failed** (8/3 paths reversed).
- A3 held (sums not one polynomial in F for u and d).
- **B1 failed** in its first half ("$\sum f_1 = 6F$ by swap symmetry": the set is not swap-symmetric; e.g. u: $\sum f_1 = 0, -4, -12$); "same
  polynomial for u and d: no" held.
- B2 held (no listed rule gives quarks $1+c_0F$ and leptons 1; only by hand). C held (best P 733).
- D: the $\tau_j$ guess held exactly (0.8); "the two is not the same two" held.
- **The coordinator's**: "quarks have two-step paths leptons lack (2/3; through gluon and leptoquark roots)": **failed for steps through a gluon or
  leptoquark** (no gluon step; leptoquark steps shared), **held in another form**: 2 matter-step paths through a gluon as intermediate. "The sum is
  linear in F (1/3)": partly: the quark-minus-lepton second moment is exactly $-16F$; any value depending on a path's total frames is a function of
  F; the listed phase rules are not linear. "Lands on $c_0$ parameter-free (1/10)": **did not happen**. "Two per pair of four things exactly in both
  (4/5)": **held as a count, not as one thing**: signs in E8, orders in E12; what is exactly the same is the tetrahedron and its octahedron.

## Slips

- `paths.py` first crashed: Tvec holds Fractions (format); fixed by an integer check.
- `sums.py` first missed `C8` (imported from run 1779's `common.py`); fixed. Its last block ("which paths differ") keys on x's name too, so it lists
  colourless paths (W, carrier, Higgs) as differing because their intermediates have different names (d against e); the frame-only comparison in
  `paths.py` A3 is the right one.
- Found in passing: run 1779's notes write $f(r^+_{jk}) = -(\rho_j+\rho_k)$ with $\rho = (1,0,-1,-2)$; the table values fit $+(\rho_j+\rho_k)$
  ($\rho_j = \langle b, \tau_j\rangle$). A sign slip in that sentence, not in its numbers; not edited (outside this folder).
- The gluon-path scoring (`gluonx.py`) was added after A showed the gluon intermediates; it was not in the list written before.

## Limits

- Scorer of run 1784 unchanged (masses at mixed scales, squares of eigenvalues, left rotations, hop weighting, no running).
- Paths read in one direction (the first step at the left member's end); a side's amount from the partner's end would read the reversed order.
  Which end is meant is not fixed by anything here; the order-only difference of the boson-step paths depends on it.
- Second order only; no third-order paths. "Amplitude" choices are the listed ones; the colour average of the quark is a choice under the day
  as it is (with the colour-blind day it is not needed).
- Lepton mixing with leptons on amounts 1 not computed here.
