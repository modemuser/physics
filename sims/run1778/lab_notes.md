# Run 1778: the shape of what makes quark mixing, and whether the frames a day tell up from down

Exploration (the working rules, "Exploring"). Everything here is a lead or a question, never a result.
Measured mixing numbers are typed FROM MEMORY and used as a GUIDE only.

## Searched first

- `registry.py find mixing CKM`, `find Wolfenstein Cabibbo`, `find frames a day copy`; `seen.py mixing angle`,
  `seen.py frames a day`, `seen.py mixing commute`, `seen.py Cabibbo hierarchy`.
- Found: CRY-350 (the open CKM summit; an old Froggatt-Nielsen shape on Z6xZ7 and Z5, "shape, not a result");
  CRY-403 (antisymmetric Yukawas, Koide 1/2); CRY-647, CRY-654 (family coupling above E8, the affine node of
  E12 as the one mixer); CRY-670 (Cabibbo arcsin(0.2243) = 0.2262 vs 2/9, a near miss); MAT-090 (old map);
  batch 3's `notes/batch3/MixingFromTheJoiningWeights.md` with `sims/batch3/MixingFromTheJoiningWeights/`:
  V_CKM = V_PMNS = 1 exactly because D5 is orthogonal to the family A3 and every P-circulant commutes;
  16 perturbation shapes tried (rank one on copy 3, triangle edge, s7/s8 breaking): |V_ub| always 4 to 13
  times too large, J = 0 except with two free parameters; the hostile read (notes/hostile-read-2026-12-02-batch3.md)
  showed C3's mixing was a cocycle artefact.
- Read: the dossier `notes/two-ninths-dossier.md` sections 1, 3, 7 (quark fits up A^2 = 3.09, delta = 0.0745;
  down A^2 = 2.39, delta = 0.110; Constraint 2: d and e share roots and copy matrix, u and nu likewise;
  Constraint 3: two circulants in one P give V = 1); CRY-664, CRY-725, CRY-731 (the triangle form and Koide);
  CRY-216, CRY-231, CRY-232, CRY-246, CRY-250, CRY-253, CRY-254 (three copies and the fourth, one carrier
  root per ordered pair of copies, the fourth one frame on); CRY-679, CRY-674 (the helix, pitch +1,+1,+1,-3);
  CRY-824, CRY-827, CRY-832 (massPair, joining weight +-e_4); CRY-661; CRY-774, CRY-781, CRY-782 (stretch
  factors, tilt beta); CRY-830, CRY-831 (f = <alpha, b>, |b|^2 = 30, the day a light-front boost).
- Not found anywhere: a test of whether the frames a day of a member differ between copies differently for up
  and down. Not found: the inverse problem (what X must look like in the copy basis for Wolfenstein's hierarchy).

## Tested, and predictions written BEFORE computing

Conventions: tower node order (tower/e8.py), copies = coefficients on nodes 6, 7, 8 = (1,0,0), (1,1,0),
(1,1,1), (-3,-2,-1); f(alpha) = <alpha, b> with the day vector b = Tvec = (3,6,8,15,10,6,3,1) of run 1775
("out from the hub"), and all 256 orientations as a check.

P1 (exact, by hand, from linearity and CRY-216): for a member X the frames-a-day difference between copies,
f(X, j) - f(X, i) = <c_ij, b> with c_ij the one carrier root from copy i to copy j, is the SAME for every
member (u, d, e, nu and their conjugates, every colour) and for every orientation b. Prediction: the frames
a day between copies do NOT distinguish up from down. (Key structural finding either way.)

P2 (exact, by hand): the root that a mass meeting uses between left in copy i and right partner in copy j
has frames F_X(i,j) = K_X + g_i + g_j (g_i = <copy-i weight shift, b>), with K_u = K_nu, K_d = K_e and
K_u - K_d a nonzero integer (from the opposite joining weight -+e_4). So up and down differ only by a
constant offset. A coupling eps^F (signed) gives eps^K D J D with D = diag(eps^g): the same matrix up to a
factor for up and down: no mixing. Only a non-linear function (eps^|F|) can turn the offset into mixing.

P3 (exact): if the fourth copy couples equally to the three (the three alike, CRY-232), integrating it out adds
a multiple of J (all ones), a circulant: V = 1 exactly.

P4 (exact): if down takes the conjugate phase (u -> conj u, i.e. delta -> -delta) the eigenvectors are the
same Fourier vectors with the two light modes swapped in mass order: V is a permutation, |V_us| = 1.
Dead on the guide.

P5 (exact): any perturbation diagonal in the copies gives Fourier elements equal in size in every band, so
the three first-order angles are in the fixed ratio 1/Delta_ds : 1/Delta_sb : 1/Delta_db; at delta = 2/9
I expect |V_ub|/|V_us| near 0.23 (guide wants about 0.016): too large, as batch 3 found.

P6 (numeric): the X needed for Wolfenstein's hierarchy is NOT a single entry or a rank-one piece on one copy;
my guess: in sqrt-mass units the Fourier elements needed are much less hierarchical than eps, eps^2, eps^3,
because the Koide splittings in sqrt-mass are themselves hierarchical only mildly (Delta_ds = sqrt6 sin delta).

P7 (numeric): a common non-circulant perturbation added to two DIFFERENT circulants (the quark fits) does give
mixing, of size (perturbation)/(splitting) times the difference of the two spectra's inverse splittings.

P8 (guide): of the candidate small numbers from above E8 none gives all three of |V_us|, |V_cb|, |V_ub| with
no freedom; a one-parameter fit to |V_us| will miss |V_ub| by a factor of several. Chance of a hit: low.

P9 (guide): leptons in the same construction: e shares d's matrices and nu shares u's (Constraint 2), so
with the same eps the lepton angles are the quark angles unless the neutrino's spectrum (nearly degenerate
for the fitted delta = 0.4783) makes the denominators small; I expect larger lepton angles, but theta_13
not small.

## Order of work (as done)

1. `structure.py` (exact integers; output `structure_output.txt`, `structure.json`): copies, carriers, member
   names, frames a day per member and copy for b = Tvec, and for all 256 orientations of the nine-turn
   (T_9^30 checked to be a shift by delta on all 240 roots in every orientation).
2. `mixing.py` (mpmath 30 digits, sympy for the closed forms; `mixing_output.txt`, `results.json`): A(i) the
   inverse problem, P4, P5, A(ii) the fourth copy, B (constructions C1 to C6 x nine small numbers), the
   reverse solves, all 48 orientation classes, C leptons.
3. Added after B's first round (said here, not planned before): `fn_test.py` (the ladder read as
   Froggatt-Nielsen charges, C7, C7r, C8; `fn_output.txt`) and `one_event.py` (which single natural breaking
   gives which angle ratios; `one_event_output.txt`); a sign-crossing count (`sign_crossing_output.txt`).

## Results

### A(ii) first, the key structural question: do the frames a day tell up from down? NO (exact, computed)

Carriers: for each ordered pair of copies exactly one root moves all sixteen members (CRY-216 again):
$c_{12} = \alpha_7$, $c_{23} = \alpha_8$, $c_{13} = \alpha_7+\alpha_8$, and into the fourth $c_{i4}$ at hub level $-6$
($c_{34} = -\theta$). Since $f(\alpha) = \langle\alpha, b\rangle$ is linear,

$$f(X,\text{copy } j) - f(X,\text{copy } i) = \langle c_{ij}, b\rangle \quad\text{for every member } X.$$

Computed on all 16 members (u, d, e, nu, their conjugates, every colour): with $b = $ Tvec the copies sit at
frames $g = (0, -1, -2, -3)$ relative to copy 1, the same tuple for all 16 (one distinct tuple). Over all 256
orientations: in every orientation one tuple for all 16 members, and the tuples are the permutations of
$\pm(1,2,3)$: **the four copies always stand on four consecutive frames**, in an order that depends on the
orientation. Within the three copies the spacings are $(1,1)$, $(1,2)$ or $(2,1)$.

So the frames a day between copies treat up and down **identically**. P1 held. (exact)

What does differ (P2 held, exact): the root a mass meeting uses, left member in copy $i$ with its right partner
in copy $j$, has

$$F_X(i,j) = K_X + g_i + g_j,\qquad K_u = K_\nu,\quad K_d = K_e,$$

and $K_u - K_d \in \{\pm2, \pm4, \pm8\}$, never nought, in all 256 orientations ($|K_u + K_d| = 6$ always). With
$b = $ Tvec: $K_u = 2$, $K_d = 4$, so on copies 1 to 3

$$F_u = \begin{pmatrix}2&1&0\\1&0&-1\\0&-1&-2\end{pmatrix},\qquad F_d = \begin{pmatrix}4&3&2\\3&2&1\\2&1&0\end{pmatrix}.$$

(The off-diagonal sums are roots, the diagonal ones are not, as CRY-824 says.) This offset comes from the
opposite joining weights $\mp e_4$. It is the only frame quantity that tells the two sectors apart, and it is a
constant: any weight that is the exponential of a linear function of $F$ gives
$\epsilon^{F_X} = \epsilon^{K_X} D J D$ with $D = \mathrm{diag}(\epsilon^{g_i})$, the same matrix up to a number for
up and down: **no mixing** (exact, by hand). Only a non-linear weight (for instance $\epsilon^{|F|}$, which
folds where $F$ changes sign) turns the offset into mixing. Whether $F_u$ or $F_d$ changes sign on the three
copies depends on the orientation: in 16 of the 48 orientation classes neither does (computed).

### A(ii) the fourth copy (exact)

If the fourth copy couples equally to the three, integrating it out (Schur complement) gives

$$M_{\rm eff} = M_0 - \frac{c^2}{m_4} J,\qquad [M_{\rm eff}, P] = 0$$

(sympy): circulant, $V = 1$. P3 held. But in frames the three carriers into the fourth are NOT alike:
$\langle c_{i4}, b\rangle = (-3, -2, -1)$ for Tvec: the fourth copy is three, two and one frames from copies 1, 2, 3.
A coupling through the fourth that fades with the frames is the rank-one $w w^T$ with $w \propto (\epsilon^3,
\epsilon^2, \epsilon)$: not circulant, but member-blind, so it mixes only where the up and down circulants differ.

### P4: the conjugate phase (exact)

If down takes $\bar u$ (i.e. $\delta \to -\delta$), the eigenvectors are the same Fourier vectors with the two light
modes exchanged in mass order: $|V| = $ the permutation $(12)$, $|V_{us}| = 1$. Dead on the guide. P4 held.

### A(i) the shape of what is missing

Splittings (exact; sum-to-product):

$$\sigma_n = 1 + A\cos(\delta + 2\pi n/3),\quad \sigma_0-\sigma_1 = \sqrt3 A \sin(\delta+\tfrac\pi3),\quad
\sigma_0-\sigma_2 = \sqrt3 A\sin(\delta+\tfrac{2\pi}3),\quad \sigma_2-\sigma_1 = \sqrt3 A\sin\delta .$$

At $A=\sqrt2$, $\delta = 2/9$: $2.33909$, $1.79923$, $0.53986$ (light pair $=\sqrt6\sin\delta$). For $\delta>0$ the
lightest mass is Fourier mode 1, the middle mode 2, the heaviest mode 0. First order:
$V \approx 1 + A$, $A_{ij} = X_{ij}/(\sigma_j - \sigma_i)$ in the Fourier basis of the copies.

**Copy-diagonal perturbations** (one copy shifted; the fourth reached through one carrier; a rank-one piece on one
copy): the Fourier elements are equal in size in every band, so (exact)

$$\frac{|V_{cb}|}{|V_{us}|} = \frac{\sin\delta}{\sin(\delta+2\pi/3)},\qquad
\frac{|V_{ub}|}{|V_{us}|} = \frac{\sin\delta}{\sin(\delta+\pi/3)} :$$

$0.300$ and $0.231$ at $2/9$; $0.136$, $0.120$ on the down fit; guide $0.182$, $0.0164$. P5 held; this is why
batch 3's copy-3 and copy-4 shapes overshot $|V_{ub}|$ by 4 to 13 times. Which copy or edge is singled out does
not change any first-order $|V|$ (conjugating by $P$ only puts phases on the Fourier elements; exact).

Other single breakings, first order, $|V_{cb}|/|V_{us}|$ and $|V_{ub}|/|V_{us}|$ (numeric; Koide spectrum):

| breaking | $V_{cb}/V_{us}$ | $V_{ub}/V_{us}$ |
|---|---|---|
| one copy's diagonal | 0.300 | 0.231 |
| real hop between two copies | 0.150 | 0.115 |
| imaginary hop between two copies | ($V_{us}=0$) | |
| the share of one of the three events | 0.253 | 0.162 |
| the phase of one of the three events | 1 | 1 (all three $= 1/(3\sqrt3)$ per radian: a gauge plus a flux shift, by hand) |
| a hop with phase $\varphi$ | | $=0$ exactly at $\varphi = 5\pi/6 \bmod \pi$, for every $A, \delta$; there $V_{cb}/V_{us} = \sin\delta/\sin(\delta+2\pi/3)$ |
| guide (memory) | 0.182 | 0.0164 |

**The exact inverse** (M_u left as the circulant; $M_d$ Hermitian with left eigenvectors $U_u V$ and the circulant's
eigenvalues): $X = M_d - M_{0,d}$ is $U_u(V\Sigma V^\dagger - \Sigma)U_u^\dagger$, so its spectrum does not depend on any
phase convention. Numbers (guide CKM from memory, $\delta_{CP} = 1.14$):

| | Koide both sectors | quark fits (dossier) |
|---|---|---|
| singular values of X | 0.146, 0.139, 0.0063 | 0.114, 0.107, 0.0072 |
| $\lVert X\rVert/\lVert M_0\rVert$ | 8.2 % | 6.1 % |
| $\lvert X\rvert$ in the mass basis: (d,s), (s,b), (d,b) | 0.118, 0.075, 0.0079 | 0.065, 0.089, 0.0083 |

The shape (numeric): **two-sided and nearly traceless, rank two** (eigenvalues about $\pm0.14$), **a hop from the
middle Fourier mode to a fixed mixture of the lightest and heaviest modes, with the lightest-heaviest element
almost absent** (7 per cent of what a copy-diagonal breaking would give). In the copy basis it has no simple form:
all nine entries of comparable size (0.03 to 0.13), not one entry, not rank one, not circulant. P6 held: in
sqrt-mass units the needed elements are $1 : 0.63 : 0.067$, far milder than $\epsilon : \epsilon^2 : \epsilon^3$, because
the triangle's splittings are mild ($0.54 : 1.80 : 2.34$).

### B: a small factor from further up (all numeric, guide)

Candidates: $1/\lambda_{10} = 0.85014$, $1/\lambda_{12} = 0.79288$, $1/\lambda_{13} = 0.78086$, $1/\rho = 0.75488$,
$\beta_{12} = 0.14836$, $\rho^{-7/2} = 0.37374$, $1/30$, $1/120$, and $2/9$ (added; not from above E8): nine.
Constructions with no further freedom: C1 add $\epsilon^{|F_X(i,j)|}$ off the diagonal; C2 the same on all
entries; C3 dress each hop of the triangle by $\epsilon^{|F_X|}$; C5 through the fourth, $M_0 - w w^T$ with
$w_i = \epsilon^{|F_X(i,4)|}$; and member-blind C4 ($\epsilon^{|g_i-g_j|}$ off the diagonal), C6 (through the fourth,
$w_i = \epsilon^{|g_i - g_4|}$); on the common Koide form and on the dossier's quark fits (C4, C6 on the fits only,
as on a common form they give $V = 1$ exactly). Ten constructions x nine numbers = 90 evaluations at $b = $ Tvec;
4320 over all 48 orientation classes; 2592 more for the Froggatt-Nielsen reading (C7, C7r: $D M_0 D$ with
$D = \mathrm{diag}(\epsilon^{g_i - \min g})$; C8: the Hadamard $M_0\circ\epsilon^{|F|}$).

Results (primary orientation, selected; full table in `mixing_output.txt`): no evaluation comes within a factor
two of all three. Small $\epsilon$ gives $|V_{us}| \approx 0.7$ to $0.8$ (the up sector gets $\epsilon^0 = 1$ entries where
$F_u = 0$, the down sector does not: an O(1) difference); $\epsilon$ near one gives little mixing. Best of all 4320
(summed $|\ln(\text{ratio})|$ 1.52, a factor about 4.5 spread over the three): C3, Koide, $1/\lambda_{10}$:
$|V_{us}| = 0.261$, $|V_{cb}| = 0.063$, $|V_{ub}| = 0.0094$, $J = 0$.

Reverse (solve $\epsilon$ for $|V_{us}| = 0.225$, read the other two):

| construction | $\epsilon$ | $\lvert V_{cb}\rvert$ | $\lvert V_{ub}\rvert$ | $J$ | nearest framework numbers |
|---|---|---|---|---|---|
| C1 Koide | 0.8926 | 0.0142 | 0.0145 | $+1.0\times10^{-5}$ | $1/\lambda_{10}$ (-0.043), $1/\lambda_{12}$ (-0.100), $1/\lambda_{13}$ (-0.112) |
| C2 Koide | 0.9020 | 0.0283 | 0.0376 | $-1.0\times10^{-4}$ | $1/\lambda_{10}$ (-0.052) |
| C3 Koide | 0.8712 | 0.0498 | 0.0210 | 0 | $1/\lambda_{10}$ (-0.021) |
| C5 Koide | 0.9628 | 0.0771 | 0.0233 | $-1.7\times10^{-4}$ | $1/\lambda_{10}$ (-0.113) |
| C1 fits | 0.9495 | 0.0065 | 0.0060 | $+1.5\times10^{-6}$ | $1/\lambda_{10}$ (-0.099) |
| C2 fits | 0.9586 | 0.0109 | 0.0158 | $-1.5\times10^{-5}$ | $1/\lambda_{10}$ (-0.109) |
| C3 fits | 0.9424 | 0.0160 | 0.0118 | $+6.5\times10^{-6}$ | $1/\lambda_{10}$ (-0.092) |
| C5 fits | 0.9775 | 0.129 | 0.0996 | $+9.6\times10^{-4}$ | $1/\lambda_{10}$ (-0.127) |
| C4 fits (blind) | 0.1675 | 0.0016 | 0.0021 | 0 | $\beta_{12}$ (-0.019), 2/9 (+0.055) |
| C4 fits (blind) | 0.3025 | 0.0026 | 0.0016 | 0 | $\rho^{-7/2}$ (+0.071) |
| C6 fits (blind) | 0.9334, 0.9843 | 0.652, 0.0427 | 0.0945, 0.0193 | 0 | $1/\lambda_{10}$ (-0.08, -0.13) |
| guide | | 0.041 | 0.0037 | $3\times10^{-5}$ | |

In every row at least one of the two predictions misses by a factor 2 to 25, and in most $|V_{ub}| \gtrsim |V_{cb}|$
(the copy-diagonal ratio of A(i) showing through). The nearest framework number is never closer than 0.02.
The Froggatt-Nielsen reading of the ladder (C7, C7r): $|V_{us}| \le 0.092$ for every candidate, every orientation;
no $\epsilon$ in (0, 1) reaches 0.225; and the masses are ruined (the ladder's $\epsilon^{2\Delta g}$ multiplies Koide's own
hierarchy: $m_d/m_b$ down to $10^{-10}$). The ladder's spacings $(1,2)$ (3 of 4 orientation classes) are the
textbook Froggatt-Nielsen charges for $\epsilon, \epsilon^2, \epsilon^3$, but on top of the triangle they do not act that
way, because the triangle already makes the masses and its eigenvectors are spread over all three copies.
P7 held (C4: a common non-circulant term mixes through the two different spectra), P8 held (no hit).

Look-elsewhere: about 7000 evaluations in all (90 primary). With that many, a single-number match at the per-cent
level would be expected by chance; none of the two-prediction tests passed, so no chance estimate is needed.

### C: leptons (numeric, guide)

Exact: $K_e = K_d$ and $K_\nu = K_u$ in every orientation (Constraint 2 again, now for the frames), so in every
frame construction the electron takes the down quark's matrices and the neutrino the up quark's. With the same
circulant for all four, PMNS = CKM exactly (checked: $\sin^2\theta_{12} = |V_{us}|^2$ row by row). Large lepton angles
come only from the neutrino's own circulant (the dossier's $\delta_\nu = 0.4783$, nearly degenerate light pair) or
from $\epsilon$ near one. Nothing gives $(0.31, 0.55, 0.022)$: e.g. C5 with $1/\lambda_{12}$ and $\delta_\nu = 0.4783$:
$(0.224, 0.548, 0.274)$, $\theta_{13}$ twelve times too large; C3 with $\beta_{12}$: $(0.583, 0.492, 0.114)$; C1 small
$\epsilon$: $\sin^2\theta_{12} \approx 0.8$, $\theta_{23}$ near nought. P9 held in part: larger angles, $\theta_{13}$ not small.

## Verdict

1. **The shape (exact where stated).** A perturbation of the triangle mixes through
   $A_{ij} = X_{ij}/(\sigma_j - \sigma_i)$ with the exact splittings $\sqrt3 A\sin\delta$, $\sqrt3A\sin(\delta + 2\pi/3)$,
   $\sqrt3 A\sin(\delta+\pi/3)$. Every breaking that singles out one copy (a diagonal shift, the fourth copy through
   one carrier) gives the fixed ratios $\sin\delta/\sin(\delta+2\pi/3)$ and $\sin\delta/\sin(\delta+\pi/3)$ (0.30, 0.23 at
   2/9), which is why $|V_{ub}|$ always came out too large. The guide needs, in the mass basis, elements
   $1 : 0.63 : 0.067$ for (d,s), (s,b), (d,b): a rank-two, two-sided hop from the middle family mode to a mixture of
   the other two, with the lightest-heaviest element suppressed about fourteen-fold against any one-copy
   breaking. Its size is 6 to 8 per cent of the triangle. In the copy basis it is not simple. Exactly one
   single-term shape kills $V_{ub}$ at first order: a hop between two copies with phase $5\pi/6$ (mod $\pi$), for any
   $A$ and $\delta$.
2. **Do the frames a day between copies distinguish up from down? No** (exact, all 256 orientations): one carrier
   moves all sixteen members, so the copies stand on four consecutive frames for every member alike. The one
   frame quantity that differs is the offset of the mass meeting's root, $K_u - K_d \in \{\pm2,\pm4,\pm8\}$ (from
   $\mp e_4$), which cancels from any linear or exponential-of-linear weight. Only a non-linear dependence on the
   frame (where the meeting's root crosses frame nought) could make mixing out of it.
3. **A small factor from further up, with no freedom:** no. ~7000 evaluations, nine candidate numbers; the
   one-parameter solves need $\epsilon \approx 0.87$ to $0.98$ (nearest $1/\lambda_{10}$ at 0.02 to 0.13 away) and then miss
   $|V_{cb}|$ or $|V_{ub}|$ by factors 2 to 25. The member-blind ladder reaches $|V_{us}|$ at $\epsilon = 0.1675$ near
   $\beta_{12} = 0.148$ but gives $|V_{cb}| = 0.0016$. Not a lead beyond the list of what failed. The textbook
   Froggatt-Nielsen spacing (1, 2) is there in the ladder in three orientation classes out of four, but stacked on
   the triangle it ruins the masses and caps $|V_{us}|$ at 0.09.
4. **What would settle it:** the stack's own rule for how the amplitude of an event of two between copies $i$ and
   $j$ depends on the frames of the root that carries it ($F_X(i,j) = K_X + g_i + g_j$). If that dependence is a
   phase or an exponential of a linear function (the frame as a place, CRY-831, whose partner is momentum), the
   quarks cannot mix from it, exactly, and the missing piece must lie outside the frames (most likely colour:
   the one label the joining roots carry that the leptons lack, untried as a flux, dossier Constraint 2). If it is
   non-linear (a fold at frame nought, a threshold, a distance $|F|$), it is the first thing in the structure that
   treats up and down differently, and its shape is fixed by $K_u - K_d$ and the orientation. One computation: the
   amplitude of one up-type and one down-type meeting between copies 1 and 2 on the walk on E9's stack
   (run 1670's walk with the frames as places), read as a function of $F$.

## Slips

- `structure.py` first asserted that $T_9^{30}$ leaves the E8 part fixed; it shifts by a multiple of
  $\delta = (\theta, 1)$, whose E8 part is $\theta$. Fixed to check the shift by $\delta$; no number was affected.
- `one_event.py` first wrote the event without the identity on the third copy (the sum did not reproduce $M_0$)
  and used the Koide share $\pi/4$ for the quark fits; both fixed (event as in CRY-664; share $\sin t = A/2$) before
  the numbers above. The 'imaginary hop' row prints an infinite ratio because its $V_{us}$ is nought at first order.
- The orientation scan of $K$ inside `structure.py` has a dead line (a leftover expression, evaluates to None).

## Limits

- Guides from memory (CKM, PMNS, quark masses through the dossier's fits). The quark fits are two fitted numbers
  per sector, used as a guide.
- Mass as the square of the triangle's eigenvalue, Hermitian sectors, the left rotation only; no running.
- The constructions C1 to C8 are mine; a different "no-freedom" way to weight by frames could do otherwise.
  The structural results (P1 to P5, the splittings, the fixed ratios, $K_u - K_d$) do not depend on them.
- First-order statements are checked against exact diagonalisation (A(i) table: first-order $|A|$ against the exact $|V|$:
  0.2193 vs 0.225, 0.0415 vs 0.041, 0.00336 vs 0.0037, so within 3 per cent for the two larger and 9 per cent
  for $V_{ub}$; the copy-diagonal ratios of P5 agree to 0.4 per cent at $\epsilon = 0.01$).
- Names (u, d, e, nu, copies as generations) are put in (CRY-013, sixteen.py).
