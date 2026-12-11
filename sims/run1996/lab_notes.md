# Run 1996: is the generation carried by the growing (Salem) part of the turn above E8?

Exact: integer matrices; elements of $\mathbb{Q}(\lambda_n)$ as integer vectors modulo the Salem factor; digits (mpmath, 50) for display only. `src/python/physics/` read-only.
Files: `predictions.md` (closed before the computation), `run.py`, `out.txt`, `results.json`, `draft_record.json`.
Storeys: n = 10, 11, 12, 13, 14 and 38. Labels: both, said at each statement (older labels: `physics.labels.old_label`; the tick's: `tick_frame_label`, reading A).
Side: a Coxeter element of $E_n$ iterates a turn above the stack; the project files this as mixed (no ticks on E12's links). A probe.

## Searched first
`registry.py find` and `seen.py`: 'Salem', 'stretch generation', 'spectral radius', 'expanding eigenvector', 'hierarchy growth', 'generating function bits lambda'.
On file:
- the polynomials and $\lambda_n$: CRY-552, CRY-330, CRY-1170, CRY-1211 (Lean: $(X-1)P_n = X^{n-2}(X^3-X-1) + (X^3+X^2-1)$), CRY-891, CRY-1753 (cyclotomic parts);
- the expanding eigenvector: CRY-1206 (null; link part a geometric run; $c_+ \ne 0$ on all 240 roots; the first turn's link part is the tick's bit), CRY-1242 (Lean), CRY-1277 ($\ln|c_+|$ not a function of f), CRY-1462;
- the stretch and the four copies: CRY-295 (1+1+1+1 by sign counts and means, bipartite cut, n = 10..13; does not separate quarks from leptons);
- 'stretch generation', 'hierarchy growth': nothing.
Not on file: the form written in the labels; a closed formula for $k_+$; seat-to-seat ratios tested as powers of $\lambda$; the triangle.

## Set-up
$E_n = E_8 \oplus$ links (run 1989's split basis; Gram diag($E_8$; 0 on the diagonal, $-1$ off it)).
Element used throughout: $c_n = s_n \cdots s_{10}\, W_9$, the tick in the standard order (4,2,3,5,1,6,7,8,0) and then the link reflections. This is the standard order extended up the chain AND the tick extended by the link reflections: one element. All Coxeter elements of $E_n$ are conjugate (a tree), so there is one conjugacy class; but the conjugations do not keep $E_8$, so the form on $E_8$ depends on the order. Four more orders run beside it (tick then $s_n..s_{10}$; links first; literal; bipartite): same $\lambda_n$, same E8 share of $\langle u_+,u_-\rangle$ (0.208, 0.033, $-0.074$, $-0.141$, $-0.185$ for n = 10..14), different signs by copy.
Projector on the $\lambda$ line, with $P_n = \mathrm{Cyc}\cdot S$, $S$ the Salem factor of degree d:
$$\Pi_\lambda = \frac{\mathrm{Cyc}(c)\,S(c)/(c-\lambda)}{\mathrm{Cyc}(\lambda)\,S'(\lambda)} = \frac{\sum_{m<d}\lambda^m A_m}{D(\lambda)},\qquad A_m = \sum_k s_{k+m+1}\,\mathrm{Cyc}(c)\,c^k \ \text{(integer matrices)}.$$
Checked exactly: $c\,N = \lambda N$ modulo S on every entry; trace $N = D$.
Normalisation (label-free in $E_8$): $u_+$ and $u_-$ have coordinate 1 on the link $n_1$. $k_+(a) = (\Pi_\lambda a)_{n_1}$, $k_-(a)$ the same at $1/\lambda$.

## Results

### 1. The element and its eigenvectors (reproduced)
Salem factors and $\lambda_n$ = 1.17628081825991750654 (E10), 1.23039143440722470279, 1.26123096113713885194 (E12), 1.28063815626775759670, 1.29348595312545410651, 1.32468895106770641367 (E38); cyclotomic parts none, $\Phi_2$, $\Phi_3$, $\Phi_2\Phi_8$, $\Phi_5$, $\Phi_{30}$: **reproduced** (CRY-552, CRY-1753, CRY-330). $u_\pm$ null; link part of $u_+$ is $(1,\lambda,\lambda^2,\dots)$, of $u_-$ $(1,\lambda^{-1},\dots)$: **reproduced** (CRY-1206, CRY-1242). $k_+ \ne 0$ on all 240 roots at every storey: reproduced (CRY-1206). $\langle u_+,u_-\rangle = -2.558, \dots, -12.2005$ (E12).
Signs by older copy: for the literal order at E12 copies 1, 2, 3 are 3+/13− and copy 4 is 16+/0−: CRY-295's "copy 4 all of one sign" reproduced in kind for that order; for $c_n$ it is 9/7, 6/10, 5/11, 12/4: order-dependent, as CRY-295 said of the cut.

### 2. The form (NEW)
STRUCTURE. $c$ is an isometry, so the left eigenform is $\langle\cdot,u_-\rangle$:
$$k_+(a) = \frac{\langle a,u_-\rangle}{\langle u_+,u_-\rangle} = \langle a,\ell_n\rangle,\qquad \ell_n = \frac{(u_-)_{E_8}}{\langle u_+,u_-\rangle}\in E_8\otimes\mathbb{Q}(\lambda_n)$$
(checked to $10^{-60}$). So $k_+$ is a linear form with $\ell$ in the span of E8, for every order.
For $c_n$: $c_n(a) = W a + g_1(a)\,n_k$ on all 240 roots ($g_t(a) = \langle W^t a,\theta\rangle$ the tick's bits, $n_k$ the last link), $k_+(c\,a) = \lambda k_+(a)$, $W^{30}=1$, hence, **exactly in $\mathbb{Q}(\lambda_n)$ on all 240 roots, n = 10..14, 38**:
$$\boxed{k_+(a) = \frac{\kappa_n}{\lambda_n^{30}-1}\sum_{t=1}^{30}\lambda_n^{30-t}\,g_t(a),\qquad \ell_n = \kappa_n\,(\lambda_n W - 1)^{-1}\theta,\qquad \kappa_n = k_+(n_k)}$$
$\kappa$ = 0.390924, 0.279977, 0.198477 (E12), 0.140991, 0.100757 (E14), 8.9376e-5 (E38). The growing part reads a root's thirty bits as a polynomial in $\lambda$; one tick: $k_+(Wa) = \lambda k_+(a) - g_1(a)\kappa$.
By the resolvent the tick's four rings are weighted $1/|\lambda\zeta - 1|$: shares of $|\ell|^2$ at E12: fixed line 0.458, ring of two 0.092, of three 0.162, of five 0.288 (E10: 0.631, 0.062, 0.110, 0.197; E38: 0.367, 0.108, 0.190, 0.335). No ring is absent, none alone.

Older labels (B−L is the linear form $c_6 - \tfrac23 c_4$ on the 128 matter roots; the eight forms are independent), E12:
$$k_+ = -0.05418\,Y - 0.12783\,T_3 - 0.08157\,p_1 - 0.08811\,p_3 - 0.04801\,(B{-}L) + 0.00506\,c_6 - 0.03406\,c_7 - 0.02700\,c_8 .$$
(E10: −0.1319, −0.3231, −0.2091, −0.2207, −0.1583, +0.0462, −0.0953, −0.0811; E14 and E38 in `out.txt`.)
Label-free: $\ell$ = (part in the D5 of one generation, nodes 1..5) + (part in the span of $\alpha_7,\alpha_8,\theta$); the generation part has share 0.151, 0.214, **0.247 (E12)**, 0.267, 0.279 (E14), 0.307 (E38) of $|\ell|^2$.
**So the form does contain the generation forms**, with weights of the size of the charge weights ($c_7$, $c_8$; $c_6$ small).
Tick's labels, E12: $k_+ = \sum_i m_i y_i + \sum_p q_p y'_p$ with $m$ = (−0.0551, 0.0098, −0.1067 | 0.0321, 0.1199) on the still five and $q$ = (−0.0079, 0.0298, 0.0772, −0.0614, −0.0377) on the places 1, 2, 3, 4, X; the places carry 0.288 of $|\ell|^2$.
Lepton against down: yes on a single leg (section 4).

### 3. The seats (NEW)
**Older labels.** Seat j = seat 1 + one fixed root (the same three roots for all 16 states), so
$$k_+(\text{seat } j) = k_+(\text{seat } 1) + k_+(\text{carrier}_j),\qquad k_+(\text{carrier}_{2,3,4}) = -0.03406,\ -0.06106,\ +0.07489\ \ (E12):$$
**additive, not multiplicative.** Ratios between seats depend on the state, change sign, and run from 0.019 to 52 at E12 (the extremes are near-zeros of a difference). Exact test $k_+(\text{seat } j) = \pm\lambda^r k_+(\text{seat } i)$, r = 0..60, all 16 states and ordered pairs: 6 isolated hits at E10, 1 at E11, **none at E12**, 1 at E13, none at E14, E38. No rule.

**Tick's labels.** $W^6$ moves the place by one and keeps kind, colour state and $T_3$ (44 orbits of five, 20 fixed roots). Exact tests on the 220 steps place → next place, the same at every storey:
- **20 steps with exactly $\lambda^1$**: $e^c$ and its opposite are a pure geometric ladder on the five places, $k_+ \propto 1:\lambda:\lambda^2:\lambda^3:\lambda^4$ (E12: −0.0906, −0.1142, −0.1441, −0.1817, −0.2292), closing by $\lambda^{-4}$; reason: $e^c$ has one bit every five ticks ((E,Q) = (24,6)), so $k_+ = \kappa\lambda^{5-t_0}/(\lambda^5-1)$. The 20 singlets have three steps of $\lambda$ each.
- **2 steps with $\lambda^6$** (six empty ticks in a row).
- **20 steps with exactly $\lambda_n^{\,n-3}$** (7, 8, 9, 10, 11, 35 for n = 10..14, 38; $n-3$ is the length of the long arm, $E_n = T(2,3,n-3)$). Behind it one polynomial identity with no $\lambda$ in it, $B_a(x) = \sum_t g_t(a)x^{30-t}$:
$$B_{\text{this}}(x)\,(x^3+x^2-1) + B_{\text{next}}(x)\,x\,(x^3-x-1) = 0,$$
so $k_+(\text{next})/k_+(\text{this}) = -\dfrac{\lambda^3+\lambda^2-1}{\lambda(\lambda^3-\lambda-1)} = \lambda^{n-3}$ by CRY-1211's identity. The plastic polynomial $x^3-x-1$ divides the bit polynomial of exactly 30 roots of E8; on these the growing form goes to zero as the storey rises ($k_+/\kappa \sim \lambda^{-(n-3)}$). The 20 'this' roots: closed under sign, rank 4, kinds Q 4, Qbar 4, d^c 3, dbar 3, L 2, Lbar 2, u^c 1, ubar 1, two at each of the places 1, 2, 3, 4, X, 12, 23, 34, 4X, 1X; in older labels mostly non-matter (8 'other', 2 leptoquark, 2 Higgs-type).
- the other 178 steps: no whole power (irrational exponents, signs change).
- all ordered pairs of places of one state (880): hits only at r = 1, 2, 3, 4 (the ladders above), 6, $n-3$, $n-1$, $n$.
Spread max/min of $|k_+|$ over the five places of one state: E12 2.1 to 51, median 12.6 ($\lambda^6$ = 4.03, $\lambda^{30}$ = 1056); E14 median 17, max 126; E38 median 18793 (= $\lambda^{35}$), max 1.6e5.
A bound that explains the order-one sizes: every root has a bit at least every seventh tick (longest run of empty ticks: 6, on 30 roots), so an exact ladder $k_+,\lambda k_+,\dots$ along the tick is at most $\lambda^6$ long.

**Plain answer to the decisive question.** A periodic label and the growing factor do combine into exact whole powers of $\lambda$, but only in the tick's labels and only for particular states: one turn per place for $e^c$ (total $\lambda^4$ = 2.53 at E12 over five places), and $n-3$ turns for one step of 20 states ($\lambda_{12}^9$ = 8.07). There is no uniform shift by whole turns from one generation to the next, and no kind has a three-step ladder of large ratio. In the older labels the seats differ by an added constant.

### 4. The triangle (NEW relative to CRY-1755: the same statement for this form)
$k_+(a) + k_+(b) + k_+(h) = 0$ exactly (12 lepton, 36 down triangles, older labels). Lepton and down share h (reproduced, CRY-1755), so the sums of legs are equal and
$$k_+(a_L) - k_+(a_D) = -\big(k_+(b_L) - k_+(b_D)\big) = \langle a_L - a_D,\ell\rangle = 0.01203,\ 0.10667,\ 0.18171\ \ (E12,\ \text{three colours}),$$
with $a_L - a_D$ = (1,1,2,2,1,0,0,0), (1,1,1,2,1,0,0,0), (0,1,1,2,1,0,0,0): vectors of the D5 of one generation, the same for every pair of generations. So the difference lepton − down has no generation part, and the growing form sees it only on a single leg, exactly as own time does in CRY-1755. $k_+(h)$ on the six joining roots (E12): −0.1218, −0.0878, −0.0608, −0.0129, 0.0141, 0.0482.
What is not linear does tell them apart: the boost-plane product of the legs $k_+(a)k_-(b) + k_-(a)k_+(b)$ has |lepton/down| from 0.25 to 125 at E12. Not a mass; noted only.

### 5. Guide only, after 1 to 4 (not a result, nothing fitted)
Measured masses from `sims/run1926/pdg/*.json` (quark masses at their own scales). Turns = ln(ratio)/ln($\lambda$):

| pair | E10 | E11 | E12 | E13 | E14 | E38 | plastic |
|---|---|---|---|---|---|---|---|
| c/u | 39.29 ± 0.20 | 30.77 ± 0.16 | 27.49 ± 0.14 | 25.79 ± 0.13 | 24.79 ± 0.13 | 22.69 ± 0.12 | 22.68 ± 0.12 |
| t/c | 30.240 ± 0.024 | 23.680 ± 0.019 | 21.155 ± 0.017 | 19.849 ± 0.016 | 19.079 ± 0.015 | 17.461 ± 0.014 | 17.460 ± 0.014 |
| s/d | 18.38 ± 0.10 | 14.39 ± 0.08 | 12.86 ± 0.07 | 12.06 ± 0.07 | 11.60 ± 0.07 | 10.61 ± 0.06 | 10.61 ± 0.06 |
| b/s | 23.45 ± 0.05 | 18.37 ± 0.04 | 16.41 ± 0.03 | 15.39 ± 0.03 | 14.80 ± 0.03 | 13.54 ± 0.03 | 13.54 ± 0.03 |
| mu/e | 32.8386 | 25.7152 | 22.9723 | 21.5541 | 20.7180 | 18.9617 | 18.9602 |
| tau/mu | 17.3840 ± 0.0003 | 13.6131 | 12.1610 | 11.4103 | 10.9677 | 10.0379 | 10.0371 |
| tau/e | 50.2227 | 39.3283 | 35.1333 | 32.9644 | 31.6857 | 28.99957 ± 0.00018 | 28.9973 |

No storey has all its entries whole or simple. The quark hits within two errors (E13 s/d 12.06; E14 t/u 43.87; several c/u) have errors of 0.06 to 0.2 turns and say nothing. The leptons are sharp: mu/e and tau/mu are whole at no storey (E12: 22.972 and 12.161, not 23 and 12: off by 3e5 and 760 errors). The one sharp near-whole number is tau/e at E38, 28.99957 ± 0.00018 (2.5 errors from 29; chance of so close a value among the 21 lepton entries about 2 per cent), while mu/e and tau/mu at the same storey are 18.96 and 10.04, so it is not a ladder; at the plastic number it is 28.9973 (15 errors off). Kept as a curiosity, not a lead to build on. To be a result one would need: a rule from the structure that says which storey's rate, which states sit how many turns apart, and that a mass is $k_+$ (or its square); none of the three is here.
One line, a guide, not built on: $\log_{10}$(plastic) = 0.122123, so 122 orders of ten are 998.99 turns at the plastic number.

## Predictions
Held: 1 (reproductions); 2 ($k_+$ linear, $\ell$ generic with generation forms, the bits formula exact); 3 older labels (additive, order one, no powers); 4.
**Failed or missed:**
- 3, tick's labels: I guessed 'few or none' exact powers and expected an exact step to need six empty ticks ($\lambda^6$). Wrong on both: 42 of 220 steps are exact, and the commonest are $\lambda^1$ (the $e^c$ ladder, which I did not foresee: for a colourless singlet $W$ and $W^6$ act alike) and $\lambda^{n-3}$ (not foreseen at all; it uses the storey's own polynomial).
- 3: 'ratios below $\lambda^6$ for most states': wrong; the median spread at E12 is 12.6 and it grows with the storey through the $\lambda^{n-3}$ steps.
- 2: I expected all eight weights of the same order; $c_6$ is ten times smaller than the others at E12 and changes sign between E14 and E38.
- 5: held in substance; the tau/e value at E38 I did not expect.

## Slips
- First version of the fed-link check carried a redundant condition; harmless (it asserts one link coordinate $= \pm g_1$), left as is.
- A stray no-op line was inserted and removed before the final run; `out.txt` is from the final run.
- The 'Y-part' printed in (2c) is a loose aside, not used.

## Limits
- One element $c_n$ for sections 2 to 4; the form on E8 depends on the order of the reflections (and on where the day is cut: $t = 1$). The $\lambda^{n-3}$ and $\lambda^1$ steps were not tested in the other orders.
- 'Seat' in the tick's labels means the five places under $W^6$; three generations after a joining root (five minus two) were not singled out.
- Nothing says a mass is $k_+$. No Lean. Digits are for display; every identity quoted as exact was checked in integers.
- The 30 roots divisible by $x^3-x-1$ were not characterised (which sub-system); the set of 20 has rank 4 and products as listed. Not chased.

## STRUCTURE and READING
STRUCTURE: the formulas of sections 2 to 4. The growing coefficient is a linear form on E8, the tick's resolvent at $1/\lambda$ applied to $\theta$; it contains the generation directions (a quarter of its squared length at E12); on the older seats it adds; on the tick's places it multiplies by whole powers of $\lambda$ for $e^c$ (one turn a place) and for 20 single steps ($n-3$ turns); the lepton-down difference is a single-leg quantity without a generation part.
READING (mine, not claimed): the growing part is where orders of magnitude are made in TIME (a factor $\lambda$ a turn for a vector that leaves E8 along the links), not between the labels of E8: inside E8 a day is closed, every root has a bit at least every seventh tick, and the form can only add. The only exact multiplicative steps between places come from sparse bit strings ($e^c$) and from the plastic factor. A hierarchy would have to come from states that sit whole turns apart along the links (the same root m turns later is $c^m a = W^m a$ + link content, with $k_+$ exactly $\lambda^m$ times larger), that is from the stack above E8 and not from the seat. The $\lambda_n^{n-3}$ step is the one place where the structure itself makes a ratio that grows with the storey.

## Next (one computation)
The body, not the root: $c^m a$ for m = 1..30 is the same E8 state at the place m mod 5 plus link content; compute its frame on the four links and its $m^2$ at E12 against m, and whether three of the five places, m apart by 6, give $\lambda^{6}$, $\lambda^{12}$ in a quantity of the frame.
