# Run 2222: the three swaps of the quantum chain (i, sqrt2, sqrt5) and one observer

10 Dec 2026. Asked ("Pass the one-observer reading on to main"). Hypothesis: every choice left in the quantum
chain is a Galois-type swap the machine treats symmetrically, (1) $i\leftrightarrow-i$, (2) $\sqrt2\leftrightarrow-\sqrt2$,
(3) $\varphi\leftrightarrow-1/\varphi$; one fact on the observer's side breaks all three. Exact sympy over
$K=\mathbb Q(i,\sqrt2,\sqrt5)$ (polynomials in a, b, j as in run 2221), exact rational matrices for E8; mpmath (40
digits) only for J of E8's Coxeter element and to read signs of known non-zero numbers. 21 s, 79 MB. Files:
predictions.md (written first), run.py, out.txt, draft_record.json. Nothing outside this folder touched; no commit.

## Searched first
`registry.py find galois conjugation`, `find one i synchronised`; `seen.py complex conjugation hand`,
`seen.py complex structure J tick`. Found and read: run 2221 and CRY-2039; CRY-2030 (its twist $\tau:\zeta_8\to\zeta_8^3$),
CRY-2035, CRY-2037 (section H of run 2220: the one i is the half of P3's difference with $(I\otimes1)D=(1\otimes I)D$;
the other half is "one side mirrored"), CRY-854, CRY-857, **CRY-860** ($J=A(-A^2)^{-1/2}$, $A=(V-V^T)/2$: the one i is
the quarter turn of time of the one step; needs one sense of time, every walker of positive frequency), **CRY-1056**
(one i from the total step of a pair, in the sector of one frequency sign), CRY-692/705 (no commuting quarter turn for a
coin with one fixed line), CRY-724, CRY-670 (free tick real at every k), CRY-855/1118/1127, MAT-158, CRY-1568 (the
tick by the arms: commuting clocks 5, 3, 2), CRY-622. Not found: any record on the Galois group of the whole chain,
on complex conjugation as an inner symmetry, or on a turn's frequency relative to its own quarter turn.

## Tested and predicted
predictions.md, P1..P9: (a) independence of the three swaps and what ties them; (b) the order of the thirds against
$i\to-i$; (c) whether the synchronised tick supplies the one i and what fixes its sign.

## Results

**A. The field** (computed exactly). $[K:\mathbb Q]=8$, $\mathrm{Gal}(K/\mathbb Q)=\{\pm1\}^3\ni(s_i,s_2,s_5)$, abelian,
$c=(-1,1,1)$ central. On $\zeta_8=(1+i)/\sqrt2$:
$$c:\zeta_8\mapsto\zeta_8^{7}=\zeta_8^{-1},\qquad s_2:\zeta_8\mapsto\zeta_8^{5}=-\zeta_8,\qquad c\,s_2:\zeta_8\mapsto\zeta_8^{3},$$
$$\operatorname{sign}\cos\tfrac\pi4\mapsto s_2,\qquad \operatorname{sign}\sin\tfrac\pi4\mapsto s_2s_i .$$
So CRY-2030's $\tau$ ($\zeta_8\to\zeta_8^3$) is $c\,s_2$ and flips $i$, while run 2221's $s_2$ fixes $i$; on real Born
weights they agree ($\tfrac38+\tfrac{\sqrt2}4\mapsto\tfrac38-\tfrac{\sqrt2}4$ under both): Born cannot tell them apart.
The eigenvalues live in $\mathbb Q(\zeta_{40})$; restriction to $K$ has kernel $\{1,9\}$ ($k=9$ fixes $\zeta_8$, sends
$\zeta_5\to\zeta_5^{-1}$: it fixes every matrix over $K$ and only relabels eigenvalues). The field itself ties nothing:
the three swaps are independent.

**B. The machine treats all eight alike; c is inner** (computed exactly). Under each of the 8: $T\mapsto T^{1,5,7,3}$,
$S\mapsto S^{1,3}$, $H\mapsto\pm H$, the icosian unit $q$ stays unitary of det 1 (trace $\tfrac{1+\sqrt5}2\to\tfrac{1-\sqrt5}2$
under $s_5$): Clifford+T and the icosians are carried to themselves. Complex conjugation is **inner** by the Pauli $Y$:
$$\bar U=\zeta\,YUY^\dagger\quad(U=H,S,T,q;\ \zeta=\zeta_8^{4},\zeta_8^{6},\zeta_8^{7},1).$$
$s_2$ is **outer** on Clifford+T: of all $8^3$ phase triples, none admits $U\ne0$ with $US\propto SU$, $UH\propto HU$,
$UT\propto TZ\,U$. ($s_5$ is inner in W(E8), run 2221, cited.) On states $c$ is a mirror:
$$h(\bar\chi)=(h_1,-h_2,h_3),\qquad h(Y\bar\chi)=-h(\chi)$$
(the time reversal $YK$ is antipodal). For the singlet, $E=-a\cdot b$; global $c$ (state and both settings) gives the same
$E$: the conjugated setting is the mirrored one on both sides and $-a\cdot b$ is O(3)-invariant; $c$ on one side only gives
$-a_1b_1+a_2b_2-a_3b_3$ (run 2220's "one side mirrored"). So with one i, global $c$ changes no prediction of the chain.

**C. A turn's frequency relative to its own quarter turn is a cosine** (exact identity; new). For any $w$ with
$w^{n/2}=-1$ ($4\mid n$), $J=w^{n/4}$ is a rational complex structure commuting with $w$, and
$$-J\,\frac{w-w^{-1}}2=\frac{w^{\,n/4-1}+w^{-(n/4-1)}}2 ,$$
checked on companion matrices for $n=8,12,20,24,40$ and on elements of W(E8) of orders 12, 20, 24 (random words,
char. polys $\Phi_{12}^2,\Phi_{20},\Phi_{24}$, keeping the E8 form) and 8 ($\mathrm{diag}(R,R)$, $R$ the signed 4-cycle,
maps the 240 roots onto themselves, char. poly $\Phi_8^2$). Positive frequency of $w$ relative to $J$ is positivity of
the right side on the observer's plane:

| n | the cosine | embeddings $\zeta_n\to e^{2\pi ik/n}$ kept | signs fixed |
|---|---|---|---|
| 8 | $\cos45^\circ$ ($-R^2\frac{R-R^T}2=\frac{R+R^T}2$, square $\frac12$) | $k=\pm1$ | $\sqrt2$ (run 2221's first bit) |
| 20 | the clock of five $w^4$ at $72^\circ$ | $\pm1,\pm9$ | $\sqrt5$ (run 2221's second bit) |
| 24 | $\cos75^\circ$ | $\pm1,\pm5$ | $\sqrt6$ |
| 12 | $\cos60^\circ$ | all | none |

Jointly 8 and 20 in $(\mathbb Z/40)^*$: $\{1,9,31,39\}$, i.e. on $K$ only $\{\mathrm{id},c\}$. Jointly 8, 20, 24 on
$\mathbb Q(i,\sqrt2,\sqrt3,\sqrt5)$: only $\{\mathrm{id},c\}$, so CRY-2038's third sign ($\sqrt3$) is fixed too. Relative
to a fixed $i$ that is not the turn's own square, the eighth turn's sense fixes only $s_2s_i$ and leaves $\tau=c\,s_2$:
**conjugating $i$ forces $\sqrt2\to-\sqrt2$ exactly when the eighth turn must keep its sense against a given $i$**;
when the $i$ is the eighth turn's own square, $i$'s sign drops out and $\sqrt2$ is fixed. $R^3,R^5,R^7$ are conjugate to
$R$ inside Aut $\mathbb Z^4$ (signed permutations): the machine's rational eighth turn does not see which is which.
For the icosians: $w=L_{q^2}R_i$ (the clock of five on the left, the chronon's phase on the right) has $w^5=R_i$,
$w^{10}=-1$ and $\frac{w^4+w^{-4}}2=\frac{\sqrt5-1}4=\cos72^\circ$, going to $\cos144^\circ<0$ under $s_5$.

**D. The tick: (b) and (c)** (exact unless said). $\mathrm{res}(\Phi_8,\Phi_5)=\mathrm{res}(\Phi_8,\Phi_{10})=1$, so
no element of W(E8) has eigenvalues of orders 8 and 5 (or 10) together (the glue would be trivial and each eigen-lattice
even unimodular of rank 4, which does not exist; by hand on the computed resultants): no single E8 turn carries both
signs. Bipartite Coxeter element $c=P_{\rm even}P_{\rm odd}$, order 30: $P_{\rm odd}\,c\,P_{\rm odd}=c^{-1}$,
$\det P_{\rm odd}=+1$. Three thirds of commuting reflections, $P_1=s_1s_4s_6s_8$, $P_2=s_3s_5s_7$, $P_3=s_2$:
$W=P_3P_2P_1$ has order 30; **reversed order $P_1P_2P_3=W^{-1}$ exactly**; cyclic rotations are conjugate. Then
$J(W^{-1})=-J(W)$ (by hand: $A\to-A$) and $P_{\rm odd}JP_{\rm odd}=-J$ (digits, $10^{-40}$). $\Phi_{30}$ is
irreducible over $\mathbb Q(i)$: no rational $i$ commutes with the tick. The tick's uniform $J_c$ ($-JA$ has eigenvalues
$\sin12^\circ,\sin84^\circ,\sin132^\circ,\sin156^\circ>0$) has coefficients in $\mathbb Q(\zeta_{60})^+$; of the 16
automorphisms of $\mathbb Q(\zeta_{60})$ only $k\equiv\pm1\pmod{30}$ send $J_c$ to $\pm J_c$; every $k$ that flips
$\sqrt5$ gives a mixed structure (two planes forward, two backward). Synchronised pair: $V=R_{45}\otimes R_{45}$ is
rational ($\sqrt2$ cancels); $-A(V)^2$ is the projector on the moving sector (angle $90^\circ$) and
$$J(V)=A(V)=(J\otimes1)P=(1\otimes J)P,\qquad (J\otimes1)(1-P)=-(1\otimes J)(1-P)$$
on the frozen sector ($V=1$ there).

## Answers
(a) Independent for the machine: $\mathrm{Gal}=(\mathbb Z/2)^3$, all eight carry the chain to itself ($c$ inner by
$Y$, $s_5$ inner in W(E8), $s_2$ outer but set-preserving), and no E8 turn joins $\sqrt2$ and $\sqrt5$. Which composite
gives which: $\zeta_8^{-1}=c$, $\zeta_8^{3}=c\,s_2$ (CRY-2030's $\tau$), $\zeta_8^{5}=s_2$.
(b) Yes: reversing the order of the thirds (each a product of commuting reflections) inverts the tick, $J\to-J$: it acts
as complex conjugation on the tick's own i. It is inner ($P_{\rm odd}$), and with one i global $c$ changes no prediction
of the chain (a mirror of the projected space, $E=-a\cdot b$ O(3)-invariant). So the hand fixes the sign of i, but the
chain cannot see that sign; only something chiral could (not tested).
(c) The one i of a synchronised step is the shared $J$ on the sector where the frequencies add (CRY-860, CRY-1056,
here exact on a rational pair); on the frozen sector the two i's are opposite. So it is not tautological like "every 5
is the same": it follows from one step plus one sense of time. Its sign is the sense of the step.

## Verdict (a reading; a lead)
The chain's put-ins about numbers collapse on the observer's side to: one i (CRY-857, adopted; it makes the senses of
all turns one bit) + **one sense of time: every turn runs forward relative to its own quarter turn** (the positive
frequency CRY-860 already needs). By the identity of C this one rule is run 2221's two order bits ($\cos45>0$,
$\cos72>0$; and $\sqrt3$ with an order-24 turn) + a convention: which sense is called $+i$ (global $c$, the hand, the
sense of the tick), which no prediction of the chain sees. Not literally one fact: one i is still its own statement.
The identity and the tables are computed; reading "positive frequency relative to the turn's own quarter turn" as the
observer's sense of time is a reading, not derived.

## Failed predictions
- P1..P8 held. P9 held in the form above (one rule plus one i plus a convention), as predicted.
- Not predicted: $\sqrt3$ is fixed by adding an order-24 turn (n = 12 alone fixes nothing); the order-12 table is empty.
- Not predicted: random words in W(E8) found orders 12, 20, 24 at once but not order 8 in 200,000 words; the order-8
  element was then built by hand.

## Slips
- First run: $w^4$ of the icosian turn was computed as $w^5R_i^{-1}=1$ (a slip in run.py); fixed to $w^4$ directly.
- A print line for "V rational" printed False while the check passed (a sloppy expression); rewritten.

## Limits
- One round. The rule needs turns $w$ with $w^{n/2}=-1$, $4\mid n$; the chain's own $T$ has a
  fixed line, so the rule acts on its moving line only, and the icosian $q$ (order 10) needs the combined turn
  $L_{q^2}R_i$ with the chronon's phase: which turn of the machine is "the" eighth or twentieth turn is not decided here.
- E8 elements of orders 12, 20, 24 by random search (char. polys exact); the order-8 element in the coordinate model.
  Non-existence of even unimodular rank-4 lattices and the rationality of W(E8) are cited from memory.
- $J_c$ in digits; the Galois table for $J_c$ is the formula $\varepsilon_{k^{-1}m}\chi(k)$, by hand, not an exact
  twist of an algebraic matrix.
- Nothing chiral tested (weak labels, left and right chi, CRY-622): whether anything in the machine sees global $c$ is open.

## New relative to earlier records
- CRY-855/1118: the 600-cell swap is one of eight; it is fixed by the order-20 turn's frequency relative to its own
  quarter turn (identity C), not only by the observer's $\cos72>0$.
- CRY-857/860: the one i's sign is the sense of the step; global $c$ is inner (Y on the chronon, $P_{\rm odd}$ on the
  tick) and invisible to the chain; the tick has no rational i ($\Phi_{30}$ irreducible over $\mathbb Q(i)$) and its
  $J_c$ is uniform only at the places $k\equiv\pm1\pmod{30}$.
- CRY-2030: its $\tau$ is $c\,s_2$ (flips $i$), the composite that keeps the eighth turn's sense against a fixed $i$.
- CRY-2037: run 2220's "one side mirrored" half is one-sided complex conjugation.
- CRY-2039: its two adopted signs are one rule (positive frequency relative to each turn's own quarter turn); $\sqrt3$
  joins with an order-24 turn; no E8 turn carries both $\sqrt2$ and $\sqrt5$.
- MAT-158: on the new crystal, reversing three thirds of commuting reflections is the inverse tick, $J\to-J$: the order
  is the sign of the tick's i (inner in W(E8)), not a tetrahedron's label.
- CRY-670: the real tick's plain conjugation is the trivial one; the physical $i\to-i$ is $J\to-J$, time reversal.
