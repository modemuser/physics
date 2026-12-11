# Run 1806: which (label, place) pairs are roots of E12

Exploration; a lead, not a result. Exact integers; not Lean. Run from repo root: `.venv/bin/python sims/run1806/run.py`.

## Searched first
`registry.py find` with "E12 real roots E8 part link part" (345 hits, all broad: CRY-417 and the like, nothing on the question), "label at a place root", "norm four vectors time-like";
`seen.py` "label at a place root". Known and read: run 1799 (norm-2 vectors of the link lattice: only the 12 steps n_i-n_j are real roots; positive combos of norm<0 are imaginary),
run 1804 (g, mixed roots (tau_a-tau_4)+n_j, n_a+n_b-2tau_4), CRY-878 (complement of E8 spanned by the four links, det -3), spine/null-links.md (frame number = minus link coordinate).
New here: the pair (E8 part, link part) over all E8 norms; the dependence of root status on the link part; the electron's set of places.

## Predictions (BEFORE computing; hand)
- P1 (0.95) E8 + L is the whole E12 root lattice (index 1): det Gram(E12) = -3 = det E8 * det(L); no glue.
- P2 (0.9) Root status of lambda + x depends only on the W(E8)-orbit of lambda (W(E8) is inside W(E12) and fixes links), so for lambda a root it is a function of x alone and the same for every E8 root, electron included; S_4 on the links and x -> -x also preserve it.
- P3 (0.6) lambda a root, x null: real iff x lies on a single link line (multiples of one n_j, the affine E8 along that link) or more generally iff <x,w>... unclear; guess: NOT all null x. The run-1799 result (lambda = 0: real iff sum c_j = 0) suggests the condition is on a pairing with w, e.g. root iff <x,w> in some set, or x in a "stack".
- P4 (0.5) lambda norm 4 (2160 vectors, one orbit), x norm -2: only some x are real (e.g. those with x = n_a+n_b type), not all.
- P5 (0.6) The naive statement "every (root, null place) pair is real" is wrong; the real-root set is a proper subset cut out by a condition on x.

## Results (all exact integers, in the box; `run.py` + `results.json`, `run2.py`/`results2.json`, `run3.py`/`results3.json`, `run4.py`/`results4.json`, `run5.py`)
Convention: Lean numbering (run 1799); $v=\lambda+x$, $\lambda\in E_8$ lattice, $x=\sum c_jn_j$; $\langle v,v\rangle=2k+\langle x,x\rangle$ for $\langle\lambda,\lambda\rangle=2k$. Real/imaginary root by Weyl reduction (run 1799's routine, rewritten for speed). Box $|c_j|\le 4$ (run.py), 5-7 elsewhere.
1. **Index/glue (exact).** $\det\mathrm{Gram}(E_{12})=-3$ and the change of basis (E8 simple roots, $n_1..n_4$) has determinant $1$: index 1, no glue; $\Lambda_{E_{12}}=E_8\oplus L$ with $\det L=-3$. Moreover $L=\langle n_1,n_2\rangle\oplus A_2$ ($\langle n_1,n_2\rangle=U$ unimodular; $A_2=\{x\perp n_1,n_2\}$, basis $n_3-n_4$, $n_1+n_2-n_3$, by hand), so $\Lambda=E_{10}\oplus A_2$.
2. **The pair rule (computed in the box; orbit invariance checked on 1600 + 1600 samples, 0 mismatches).** Status of $\lambda+x$ depends on $\lambda$ only through its $W(E_8)$-orbit, so for $\lambda$ a root it is the same for all 240 (electron included). Number of real $x$ (box 5, per orbit, $\lambda$ of norm $2k$, $x$ of norm $2-2k$):
   - $k=0$ ($\lambda=0$): 12, $x=n_i-n_j$ (support 2, $c=(1,-1)$).
   - $k=1$ (root, $x$ null): exactly $x=mn_j$, any $m\ne0$ (8 per $|m|$, 4 links, checked to $|m|=7); the other null $x$ (127 in box 4, e.g. $(2,2,-1,0)$, $(4,4,-4,-4)$) are never real.
   - $k=2$ (norm 4, $x$ norm $-2$): 12 of 216: $x=\pm(n_i+n_j)$, $i\ne j$.
   - $k=3$: 24: $x=\pm(2n_i+n_j)$. $k=4$: $2\cdot$root: 24 ($\pm(3n_i+n_j)$); the other norm-8 orbit: 32 (those 24 plus $\pm(n_i+n_j+n_k)$, 8).
   - $k=5$: 36 ($(4,1)$ 24, $(2,2)$ 12); $k=6$: 48 ($(5,1)$ 24; $(2,1,1)$ 24).
   - Rule found: (a) if $x$ is supported on two links $i,j$ ($E_{10}\subset E_{12}$), $\lambda+an_i+bn_j$ is real iff its norm is 2, i.e. $ab=k-1$, for every $\lambda$ (random test: 1828 cases, 0 failures; $\lambda=2\cdot$norm-4, $x=(7,1)$: real). This is the statement that every norm-2 vector of $E_{10}=II_{9,1}$ is a real root (known; here computed). (b) Support on 3 or 4 links: real only for some $\lambda$, which start at norm 8: $\lambda+(n_1+n_2+n_3)$ is real for all norm-8 $\lambda$ except $\lambda\in2E_8$ (4036 real, 64 not, all 64 in $2E_8$); more at norm 12, 14 (two four-link roots, $\lambda=\omega_2$), 18, 20 (8 four-link). I have no closed rule for (b); mod 2E8 class is NOT it (norm 18 root-class has 3-link roots, norm 4 class has none at norm 4). None exist for $\lambda$ of norm $\le6$ (nor for $x$ single link).
3. **Norm table.** Real roots: only $(\langle\lambda,\lambda\rangle,\langle x,x\rangle)=(2k,2-2k)$, $k\ge0$ (counts above); imaginary: total norm $\le0$ and a minority of vectors with that norm: for root $\lambda$, $x$ of norm $-2$ (total 0): 12 imaginary of 132 in box 4; norm $-4$ (total $-2$): 24; $-6$: 32. For $e_L$ ($x$ of norm $-2$, box 7): imaginary exactly for $x=\pm(n_i+n_j)$, $i\ne j$ (12), none otherwise (420 non-roots, all of mixed sign). So $\langle\lambda,\lambda\rangle=2-\langle x,x\rangle$ is necessary, far from sufficient: the places are a thin set (axes of stacks, pair-planes), not the whole mass-shell hyperboloid.
   **The electron** ($e_L$ = Lean coordinates `(1,2,3,2,1,0,0,0,0,0,0,1)`, from the tower's labels): real at null $x$ iff $x=mn_j$, all $m\in\mathbb Z$, $j=1..4$ (57 incl. 0 in box 7; the four lines through the origin along the links: lattice time $T=m$, place $m\vec s_j$; frame number $-m$ along link $j$, CRY-831). Imaginary (total norm 0) iff $x=\pm(n_i+n_j)$, $i\ne j$. Time-like $x$ (norm $-2,-4,\dots$): never real; imaginary only for the thin set above and further sporadic $x$ (counts in `results4.json`). Same for $e^c$, $\nu$, ... and for the positron $-e_L$ (symmetric: $(\lambda,x)\sim(-\lambda,-x)$, and $-1_{E_8}$).
4. **Meetings** ($\alpha=e_L$, $\beta$ with $\langle\alpha,\beta\rangle=p$, $x=mn_i$, $y=m'n_j$, both $\alpha+x$, $\beta+y$ real; sum $=(\alpha+\beta)+x+y$; $|m|,|m'|\le4$):
   | $\langle\alpha,\beta\rangle$ | label sum | same link ($i=j$) | two links ($i\ne j$) real | two links imaginary |
   |---|---|---|---|---|
   | $-2$ ($\beta=-\alpha$) | 0 | $(m+m')n_i$: imaginary (null) or 0 when $m'=-m$ | $m,m'=\pm(1,-1)$: the step $n_i-n_j$ (24) | $mm'>0$ (384) |
   | $-1$ | root | real for ALL $m,m'$ (256): $\alpha+\beta+(m+m')n_i$ | none | $mm'>0$ |
   | $0$ | norm 4 | never | $m=m'=\pm1$ ($n_i+n_j$; 24) | $mm'>0$ otherwise |
   | $1$ | norm 6 | never | $(m,m')\in\pm\{(2,1),(1,2)\}$ (48) | same sign otherwise |
   | $2$ | norm 8 | never | $\pm\{(3,1),(1,3)\}$ (48) | same sign otherwise |
   So electron + positron meet in a real root exactly when they sit on different stacks one frame apart in opposite directions (the sum is a step of space); on the same stack the sum is a pure multiple of $n_i$, imaginary (light-like, annihilation to nothing at $m'=-m$). Two imaginary-sum cases are where both are at positive (or both negative) frames on different links. Dynamics: none.
5. **Verdict (box evidence, rule (a) by hand + computed, (b) open).** "An E12 real root is an E8 root at a light-like place, or a step, or a heavier E8 vector at a time-like place" is right as a list of norms but WRONG as "any" pairing: (i) an E8 root is a real root only at the four axis places $mn_j$ (not at the other light-like places of the link lattice); (ii) a step is only $n_i-n_j$; (iii) a norm-$2k$ E8 vector sits only at places with $x$ on two links, $x=an_i+bn_j$, $ab=k-1$, plus an extra scattering of 3- and 4-link places for special $\lambda$ from norm 8 on. Time-like labels are not at "time-like places" of a continuous cone but on pair-planes.

## Predictions scored
P1 held (index 1). P2 held (checked). P3: "not all null x" held, and sharper than guessed: single link only (guess "or some others" was open). P4 half: only 12 of the x of norm $-2$ (not all), $x=n_i+n_j$; held in the "only some" sense; the lambdas are all 2160 (orbit-invariant), contrary to the worry "only special lambda". P5 held.
Unforeseen: the E10 argument makes two-link supports exactly solvable; the pattern $ab=k-1$; 3- and 4-link real roots appear only from norm 8 on and depend on the orbit finer than the class mod $2E_8$.

## Slips
- First `run.py` table prints thousands of rows for very negative $x$ (not needed). Run 2 first claims for all $|c|\le5$: "real only for pair patterns" which was extended by run 3/4 for $k\ge4$. Box edge: norm-16 $\lambda=2\mu$ showed 0 real in box 6 only because $(7,1)$ lies outside; fixed in run5 ($x=(7,1)$ real).
- `run2.py`/`run3.py` execute the top of `run.py` by `exec` (so they print its preamble checks too).

## Limits
Box-bounded, not a proof; rule (a) rests on "every norm-2 vector of $E_{10}$ is a real root" (known, by hand) plus the test; rule (b) open (no closed form). Imaginary roots: only classification, no multiplicities. $e_L$ from the tower's labels (put-in); all statements about it are for every root. No dynamics: "meet" here only means that the sum of two real roots is a root.
