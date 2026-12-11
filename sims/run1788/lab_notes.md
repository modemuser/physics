# Run 1788: the copies and the links, one row of seven? (and the quaternions of the copies, part F)

Exact arithmetic throughout (fractions, sympy). Conventions: E12 as in run 1774 (`frames.py`, `cartan(n)`): Bourbaki E8
(1-3-4-5-6-7-8, node 2 on 4), node 9 (closing) on 8, 10 on 9, 11 on 10, 12 on 11; index k-1 for node k; $\langle x,y\rangle = x^TCy$.
$\delta_1 = (2,3,4,6,5,4,3,2,1,0,0,0)$, $\delta_{j+1} = \delta_j + \alpha_{9+j}$, $n_j = -\delta_j$ (CRY-552). The copies $\tau_j$ from run 1787
(`twelve.py`), embedded with zeros on nodes 9..12; $u = \tfrac12\sum\tau_j$, $t_j = \tau_j - \tfrac12u$, $w = \sum n_j$, $s_j = n_j - \tfrac14w$.

## Searched first

- `registry.py find`: "row of seven A6 nodes 7 to 12", "copies links one symmetry Weyl element", "four copies four links tetrahedron",
  "Hurwitz quaternion copies", "nodes 7 8 9 10 11 12 chain": nothing.
- `seen.py`: "A6 seven orthonormal", "copy four one frame on link", "reversal of the chain", "twenty-four cell D4": nothing relevant
  (run 1678 mentions chain-order forms of the star, another object). "Hurwitz units": the OLD map has it: BOT-398 (each of the roof's two
  fours is a D4, the Hurwitz units after $u(1+i)$), CRY-060 and `Mixed/Bridge/FourIsAChi.lean` (a four of the roof: 24 roots = doubled
  Hurwitz units; left multiplication by $\pm1,\pm i,\pm j,\pm k$ is in the four's Weyl group, by the sixteen half-units not, computed in
  Python there). Those fours are the roof's wire frame, not the copies' span; part F is the same textbook fact (D4 = the Hurwitz ring
  times $1+i$) on another four-space.
- Records read: CRY-851, 254, 250, 216, 231, 679, 552, 531, 532, 130, 541, 831. Key: CRY-254 the mirrors of nodes 7, 8 and the closing
  node swap copies 1-2, 2-3, 3-4, copy 4 one frame on; CRY-250/253 nodes 7, 8 and the top root give all 24 permutations;
  CRY-552 $\delta_j = -n_j$; CRY-679 pitch $(1,1,1,-3)$ = coefficient on node 6.

## Tested and predicted (written BEFORE computing; my predictions come after a hand derivation in the head, said plainly)

Hand derivation (before the machine): $\alpha_7 = \tau_2-\tau_1$, $\alpha_8 = \tau_3-\tau_2$, $\alpha_9 = \delta_1-\theta = \tau_4-\tau_3-n_1$,
$\alpha_{10} = n_1-n_2$, $\alpha_{11} = n_2-n_3$, $\alpha_{12} = n_3-n_4$. So with $E = (\tau_1,\tau_2,\tau_3,\tau_4-n_1,\tau_4-n_2,\tau_4-n_3,\tau_4-n_4)$
one has $\alpha_{6+a} = E_{a+1}-E_a$, and since $\tau\perp n$, $\langle\tau_4-n_j,\tau_4-n_k\rangle = 1+n_j\cdot n_k = \delta_{jk}$: SEVEN ORTHONORMAL vectors.

- **P1** (0.9) The row of seven holds exactly in this form: $E_a$ orthonormal, $\alpha_{6+a} = E_{a+1}-E_a$ ($\varepsilon_a = -E_a$, no shift).
  The shared one is $E_4 = \tau_4 - n_1 = \tau_4 + \delta$: copy 4 one frame on (CRY-254) = link 1 seen from copy 4.
- **P2** (0.95) $\langle s_7,s_8,s_9\rangle$ has order 24 and permutes $E_1..E_4$; $\langle s_7..s_{12}\rangle$ has order 5040 and permutes the seven faithfully.
- **P3** (0.9) $u$ is fixed by all of $W(A_6)$ ($\langle u,E_a\rangle = \tfrac12$ for all $a$); $w$ is not ($\langle w,E_a\rangle = (0,0,0,3,3,3,3)$).
- **P4** (0.8) No element of $W(A_6)$ carries $\{t_j\}$ onto $\{s_j\}$ or $\{-s_j\}$ (exhaustive); the reversal $w_0$ carries
  $t'_j = E_j - \tfrac14\sum_{a\le4}E_a$ to $-s_{5-j}$; with a translation $t_\beta$ of affine E8 ($\beta$ minus a root of copy 4) and $-1 = w_0(E_8)$,
  $g = w_0(A_6)\,t_\beta\,w_0(E_8)$ carries $t_j \mapsto s_{5-j}$ exactly.
- **P5** (0.8) $w_0(n_1) = w + P$, $P = \tau_1+\tau_2+\tau_3-3\tau_4$ (the helix vector, the projection of $\omega_6$ on the copies' span).
- **P6** (0.9) $\langle b,E_a\rangle = (1,0,-1,-2,-2,-2,-2)$: the day does not continue linearly onto the links.
- **P7** (0.9) the coefficient on node 6 (E12 coordinates) is $1$ on all seven: the pitch $(1,1,1,-3)$ becomes $(1,1,1,1)$ once copy 4 is one frame on.
- **P8** (0.7) the row does not extend orthonormally down the chain (6, 5, 4, 3, 1): $E_0 = E_1 - \alpha_6$ is not a unit vector.
- **P9** (0.8) Glue: the generator $g = n_1 - \tfrac13w$ of $E12^*/E12 = \mathbb Z/3$ has space part $s_1$; the helix's space part is $-4t_4$;
  under the reversal the copies' vertex $t'_4$ goes to $-s_1$: the "one apart" of the copies and of the glue are the shared middle $E_4$.
- Coordinator's hypothesis (scored, his 0.6): holds "in essentially this form". Mine: 0.85 that it holds, with the shared one being
  $\tau_4+\delta$, not $\tau_4$.

Part F (our quaternion remark; coordinator's 0.8 for F1-F3, 0.4 for F4). My predictions:
- F1 (0.95) yes, tautologically up to the choice of isometry: $\tau_j = \tfrac12(1\pm i\pm j\pm k)$, a third of a turn about a diagonal.
- F2 (0.9) $\tau_j - \tau_k$ are roots, the twelve carriers of CRY-216; the 24 form a D4 = $\{\pm e_a\pm e_b\}$ in the basis $(1,i,j,k)$.
- F3 (0.9) none of the 24 Hurwitz units is in E8's lattice; $\mathrm{span}(\tau)\cap E8 = D4$ exactly; the units are $\pm u$, $\pm e_a$, $\pm\tau_j$,
  $\pm(u-\tau_j)$ (odd half-units $= u-\tau_j$), one for each nonzero class of $D4^*/D4$ (plus $D4$ itself has none of norm 1).
- F4 (0.75) left multiplication by $\tau_j$ (identity on the complement) is NOT an automorphism of E8 (it moves the glue classes, triality);
  by $\pm1,\pm i,\pm j,\pm k$ it is; conjugation $x\mapsto\tau_4x\tau_4^{-1}$ (identity on the complement) IS $s_7s_8$ or $s_8s_7$ (CRY-679's P).
  $\tau_j^2 = \tau_j - u$, $\tau_j^3 = -u$.
- F5 (0.6) no reading of $7/30$ or $\pi/30$ as a quaternion angle here.

## Results

Scripts (all exact): `row.py` (A, B, C, D; output `row_output.txt`), `extra.py` (the eighth vector, the images under $g$;
`extra_output.txt`), `whole.py` (the whole object; `whole_output.txt`), `quat.py`, `quat2.py` (part F; `quat_output.txt`, `quat2_output.txt`).

### A. The row of seven (exact)

$$E_1,\dots,E_7 = \tau_1,\ \tau_2,\ \tau_3,\ \tau_4-n_1,\ \tau_4-n_2,\ \tau_4-n_3,\ \tau_4-n_4,\qquad \langle E_a,E_b\rangle = \delta_{ab},\qquad \alpha_{6+a} = E_{a+1}-E_a\ (a=1..6).$$

In root coordinates the row is a ladder: $E_a = (\tfrac12,1,1,\tfrac32,1,1,\underbrace{1,\dots,1}_{a-1},0,\dots)$ (ones on nodes 7 to $5+a$).
So with the coordinator's $\varepsilon_a$ (node $6+a$ = $\varepsilon_a-\varepsilon_{a+1}$): $\varepsilon_a = -E_a$, no shift needed.
- $E_4 = \tau_4 - n_1 = \tau_4 + \delta_1$: copy 4 one frame on (CRY-254) and link 1 at once. The four copies at E9 are $E_1..E_4$
  ($\tau_1,\tau_2,\tau_3$ at frame 0 and $\tau_4$ one frame on); the links are $n_j = \tau_4 - E_{3+j}$.
- Differences: $\tau_k-\tau_j = E_k-E_j$ for $j,k\le3$; $\tau_4-\tau_j = E_4-E_j-\delta_1$ (equal modulo $\delta$, exactly the E9 statement);
  $n_j-n_k = E_{3+k}-E_{3+j}$ exactly. The two index sets $\{1,2,3,4\}$ and $\{4,5,6,7\}$ share exactly one.
- Each $s_k$ ($k=7..12$) is the transposition $(k-6,\,k-5)$ of the seven. $\langle s_7,s_8,s_9\rangle$ has order 24 (all permutations of
  $E_1..E_4$), $\langle s_{10},s_{11},s_{12}\rangle$ order 24 (of $E_4..E_7$), $\langle s_7..s_{12}\rangle$ order 5040, acting as $S_7$.
- The orbit of $\tau_1$ under $W(A_6)$ is exactly the seven $E_a$. A copy-1 member $v$ at frame 0 has orbit under $\langle s_7,s_8,s_9\rangle$ of 4
  stack roots (labels $(1,0,0),(1,1,0),(1,1,1)$ at frame 0 and $(-3,-2,-1)$ at frame 1: CRY-254 recovered) and under $W(A_6)$ of 7:
  $v - \tau_1 + E_a$, $a = 1..7$ (the member carried along the row; the last three are copy 4's member one frame on along links 2, 3, 4).
- What pairs with the row: $\langle u,E_a\rangle = \tfrac12$ for all seven, so **$u$ is fixed by all of $W(A_6)$**;
  $\langle w,E_a\rangle = (0,0,0,3,3,3,3)$; $\langle b,E_a\rangle = (1,0,-1,-2,-2,-2,-2)$.

**The row is longer by one at the bottom (not predicted).** $E_0 = \tau_1-\alpha_6 = (\tfrac12,1,1,\tfrac32,1,0,0,0,\dots)$ has norm 1 and is
orthogonal to $E_1..E_7$, to every $\tau_j$, to $u$ and to every $n_j$; $\alpha_6 = E_1-E_0$. So nodes 6 to 12 are an $A_7$ on EIGHT orthonormal
vectors $E_0..E_7$ (Weyl group $S_8$). At node 5 it stops: $\langle E_0,\alpha_5\rangle = \tfrac12$, and $E_0-\alpha_5$ has norm 2.
$E_0$ is the same on all four copies: it reads $0$ on $u$, $-\tfrac12$ on $d$, $1$ on $\nu$, $\tfrac12$ on $e$ (conjugates opposite), i.e. on left members
$\tfrac12T_{3L}-\tfrac34(B-L)$ (a reading by hand of the table; exact table in `extra_output.txt`); $\langle b,E_0\rangle = 2$.

### B. The whole object (exact)

With $\nu = w - 3\tau_4$ ($\langle\nu,\nu\rangle = -3$, orthogonal to $E_0..E_7$):
$$u = \tfrac12\Big(\sum_{a=1}^7E_a + \nu\Big),\qquad \tau_4 = E_4+E_5+E_6+E_7+\nu,\qquad n_j = (E_4+E_5+E_6+E_7) - E_{3+j} + \nu,\qquad w = 3(E_4+\dots+E_7)+4\nu .$$
So the copies' common direction and the links' common time share one piece outside the row: **the part of $u$ outside the row is $\tfrac12\nu$
(norm $-\tfrac34$), the part of every link outside the row is $\nu$ (norm $-3$)**. The Lorentzian form of the links comes out of the row's
Euclidean one: for $x = \sum a_jn_j = (\sum a)S - \sum a_jE_{3+j} + (\sum a)\nu$ with $S = E_4+..+E_7$,
$x\cdot x = 4(\sum a)^2 - 2(\sum a)^2 + \sum a_j^2 - 3(\sum a)^2 = \sum a_j^2 - (\sum a_j)^2 = -2\sum_{i<j}a_ia_j$ (by hand from the checked identities). And
$$E12\otimes\mathbb Q = \underbrace{A_3}_{\text{nodes }1,3,4}\ \oplus\ \underbrace{\mathrm{span}(E_0,\dots,E_7)}_{\mathbb R^8,\ S_8 = W(A_7)\text{ on nodes }6..12}\ \oplus\ \underbrace{\langle\nu\rangle}_{\nu^2=-3}$$
(the complement of $E_0..E_7,\nu$ is exactly the span of nodes 1, 3, 4, Gram of $A_3$; 12 E8 roots in it). Node 5 is the one joint, and node 2 hangs on 4.

**The reversal** $w_0$ of $A_6$ (word $[7,8,7,9,8,7,10,9,8,7,11,10,9,8,7,12,11,10,9,8,7]$, length 21, rightmost first): $w_0(E_a) = E_{8-a}$, so
copy $j$ ($j\le3$) goes to copy 4 one frame along link $5-j$, and the middle $E_4$ stays. On coordinates:
- $w_0(u) = u$; $w_0(n_1) = w + P$ with $P = \tau_1+\tau_2+\tau_3-3\tau_4 = -4t_4$ (the helix vector: the projection of $\omega_6$ on the copies' span, $P^2 = 12$);
  $w_0(n_j) - w_0(n_1) = E_4 - E_{5-j}$; $w_0(w) = 4w - 3n_1 + 3P$ (norm $-12$, $\langle w_0w, w\rangle = -39$); $w_0(\tau_4) = \tau_4 + E_1+E_2+E_3-E_5-E_6-E_7$.
- Tetrahedra: the copies' row has mean $\tfrac14(E_1+..+E_4) = \tfrac12u + \tfrac14\delta_1$, the links' row $\tfrac14(E_4+..+E_7) = \tau_4-\tfrac14w$. With
  $t'_j = E_j - \tfrac14\sum_{a\le4}E_a = t_j + (\delta_{j4}-\tfrac14)\delta_1$ (same Gram as $t_j$; it differs by a null multiple of $\delta_1$):
  $$w_0(t'_j) = -s_{5-j}.$$
  Exhaustive over the 5040 elements of $W(A_6)$: carrying $\{t_j\}$ onto $\{s_j\}$: 0; onto $\{-s_j\}$: 0; $\{t'_j\}$ onto $\{s_j\}$: 0; onto
  $\{-s_j\}$: 144 (all $\sigma$ with $\sigma\{1,2,3,4\} = \{4,5,6,7\}$, $4!\,3! = 144$).
- **A Weyl element of E12 that carries the copies' tetrahedron onto the links' one.** $\beta = -(\text{a copy-4 member}) = (2,3,4,6,5,3,2,1)$ (a root),
  $\langle\beta,t_j\rangle = (\tfrac14,\tfrac14,\tfrac14,-\tfrac34)$; the translation $t_\beta = s_{\delta_1-\beta}s_\beta$ of affine E8 gives $t_\beta(t_j) = t'_j$; and $-1_{E8}$
  ($=w_0(E8)$, identity on $n$'s; integral, in $W(E12)$). Then
  $$g = w_0(A_6)\; t_\beta\; w_0(E_8):\qquad g(t_j) = s_{5-j}\quad(j=1..4),\ \text{exactly.}$$
  What $g$ does to the rest: $g(n_1) = w + \omega_6$ (E8 part exactly $\omega_6 = (6,9,12,18,15,12,8,4) = N\theta$ of CRY-679); $g(u) = \tfrac12w + y$ with
  $y = (3,4,6,9,8,6,4,2)$, $y^2 = 4$, $\langle y,\tau_j\rangle = (0,0,0,-2)$; $g(w) = 4w + (24,36,48,72,60,45,30,15)$. So $u$ (norm $+1$) goes to
  half the time vector (norm $-3$) plus an E8 vector of norm 4: as said before computing, $\tfrac12u$ ($+\tfrac14$) and $\tfrac14w$ ($-\tfrac34$) cannot map
  to each other; the copies' $u$ is fixed by the row's $S_7$ and is carried by $g$ into a vector with time part $\tfrac12w$.
- The six $r^+_{jk} = \tau_j+\tau_k$ go under $g$ to roots of norm 2 with $\langle\cdot,w\rangle = -6$ and pairings with the links in $\{-1,-2\}$
  (table in `row_output.txt`); none is $\pm(n_j+n_k)$ (those have norm $-2$; a Weyl image of a root is a root).

### B'. The day and the helix along the row (exact)

- $\langle b,E_0..E_7\rangle = (2,1,0,-1,-2,-2,-2,-2)$: the day is linear (one frame a step) along $E_0..E_4$ and does not move along the links
  ($b\perp n_j$; $b$ lives in E8). It does not continue linearly onto $E_5,E_6,E_7$ (P6 held).
- The coefficient on node 6 (E12 coordinates) is $1$ on all seven $E_a$ (and on $E_1..E_4$ it is $1,1,1,-3+4$): the helix pitch $(1,1,1,-3)$ of CRY-679
  is the E8 reading; once copy 4 is one frame on it is $(1,1,1,1)$, i.e. CRY-254's invariant $4n + \langle\cdot,\omega_6\rangle$. The node-6 weight is
  fixed by $W(A_6)$ (node 6 is not in the $A_6$), which is why it reads the same on the seven. (P7 held.)

### D. The glue of E12 and "three alike, one apart" (exact)

- $M^* = (1-J)^{-1}\mathbb Z^4 = (I-\tfrac13J)\mathbb Z^4$; the glue generator of $E12^*/E12\cong\mathbb Z/3$ is
  $g_3 = \tfrac13(2n_1-n_2-n_3-n_4) = n_1-\tfrac13w = s_1 - \tfrac1{12}w$, norm $\tfrac23$, pairing $-1$ with node 9 and $+1$ with node 10, 0 with the rest.
- The helix: $P = \tau_1+\tau_2+\tau_3-3\tau_4 = -4t_4$, $\langle P,u\rangle = 0$ (purely spatial).
- Exactly: both are "a vertex of the tetrahedron": in coefficients $(2,-1,-1,-1)/3 = e_1-\tfrac13\mathbf 1$ and $(1,1,1,-3) = -4(e_4-\tfrac14\mathbf 1)$; their space
  parts are $s_1$ and $-4t_4$; and the reversal of the row carries the copies' vertex to the links' one: $w_0(t'_4) = -s_1$. The vertex that is
  "apart" on the copies' side (copy 4) and on the links' side (link 1) is the same middle element $E_4$.
- Time parts: $g_3$ has time part $-\tfrac1{12}w$, i.e. component $-\tfrac1{\sqrt{12}}$ along the unit time vector $\hat w = w/\sqrt{12}$ and norm $-\tfrac1{12}$
  ("length $i/\sqrt{12}$"); $P$ has none. The modulus of the mixing slope, $|c_0| = 1/\sqrt{12}$, was read in run 1787 as $u$'s amplitude over the
  twelve; here the same number is the time component of E12's glue generator. Both are exact equalities; NO map of this run carries one to
  the other ($W(A_6)$ fixes $u$; $g$ sends $u$ to $\tfrac12w + y$). A lead, numerology-level, not a tie.

### C. (the row held, so C reduces to the search above) 

No element of $W(A_6)$ carries $t_j$ to $\pm s_\sigma$; the obstruction is not the norms of the fourth directions but the null offset
$(\delta_{j4}-\tfrac14)\delta_1$ between $t_j$ and $t'_j$ (removed by the translation $t_\beta$) and the sign (removed by $-1$ of E8). With both, an
element of $W(E12)$ does it (above). No 3 x 3 orthogonal map needed separately.

### F. The copies as quaternions (our remark; exact, `quat.py`, `quat2.py`)

Identification: $u\mapsto1$, $t_1,t_2,t_3,t_4\mapsto\tfrac12(i+j+k),\tfrac12(i-j-k),\tfrac12(-i+j-k),\tfrac12(-i-j+k)$ (an isometry, checked; also the other
orientation, $j\leftrightarrow k$; both give the same results up to labels).
- **F1 held.** $\tau_j = \tfrac12(1\pm i\pm j\pm k)$ (even number of minus signs) $=\cos\tfrac\pi3 + \sin\tfrac\pi3\,\hat d_j$: the conjugation $x\mapsto\tau_jx\tau_j^{-1}$ is a
  third of a turn (120°) about the body diagonal $\hat d_j$; the links' $s_j$ are the same four diagonals (halved) (run 1787's equal Gram, with $g$ above).
- **F2 held.** $\tau_j+\tau_k = r^+_{jk} = 1\pm i,\,1\pm j,\,1\pm k$ (and the opposites: $-1\pm\ldots$): $\sqrt2\,e^{\pm\hat e\pi/4}$, quaternion angle $\pi/4$, i.e. as
  conjugations a QUARTER turn about the axis (the quaternion angle is half the turn). $\tau_j-\tau_k = \pm i\pm j$ etc. (no real part) are roots and are
  **exactly the twelve carriers** of CRY-216 ($\tau_a-\tau_c$ carries every member of copy $c$ onto copy $a$; all 12, each once). The 24 E8 roots inside
  $\mathrm{span}(\tau)$ are exactly these: $\{\pm e_a\pm e_b\}$ in the basis $(1,i,j,k)$, a $D_4$ = $(1+i)\times$ the Hurwitz units = $\sqrt2\times$ a 24-cell. So
  **twelve neutral Higgs-shaped + twelve carriers = one $D_4$**.
- **F3 held.** None of the 24 Hurwitz units is in E8's lattice; $\mathrm{span}(\tau)\cap E8 = D_4$ (the three coset representatives of $D_4^*/D_4$ are not
  integral). The units are: $\pm1 = \pm u$; $\pm i,\pm j,\pm k = \pm e_a$ (run 1786's three axes); the eight even half-units $= \pm\tau_j$ (the copies and
  their negatives); the eight odd half-units $= \pm(u-\tau_j)$ (with $u-\tau_j = \tfrac12u - t_j$: the copy's quaternion with its space part reversed, the
  conjugate $\bar\tau_j$ up to labels). One class of $D_4^*/D_4$ each: $\{\pm u,\pm e_a\}$, $\{\pm\tau_j\}$, $\{\pm(u-\tau_j)\}$.
- **F4: partly.** Left or right multiplication by a unit $q$, extended by the identity on the complement of the copies' span in E8: an
  automorphism of E8 (maps the 240 roots to roots, so in $W(E8)$) for the 8 units $\pm1,\pm i,\pm j,\pm k$; NOT for the 16 half-units (they permute
  the three glue classes: triality). Conjugation $x\mapsto qxq^{-1}$ IS an automorphism for all 24. **The family cycle is a quaternion conjugation:**
  $s_8s_7$ (on all of E8) $=$ conjugation by $\tau_4$, and $s_7s_8 =$ conjugation by $\tau_4^{-1}$ (orientation as given; the reflected identification
  swaps them). $s_7s_8$ cycles copies $1\to2\to3\to1$ and fixes copy 4: a third of a turn about copy 4's diagonal, so $P = (s_7s_8)^2$ of CRY-679
  is conjugation by $\tau_4$ too (up to that orientation). Products: $\tau_j^2 = -(u-\tau_j) = \tau_j - u$, $\tau_j^3 = -u = -1$; $\tau_j\tau_k$ ($j\ne k$) is an odd
  half-unit $u-\tau_m$ (table in `quat_output.txt`, e.g. $\tau_1\tau_2 = u-\tau_4$): the product of two copies is a reversed copy.
  The eighth-turn elements: conjugation by $1\pm e_a$ (a quarter turn of the space) is NOT an automorphism of E8 with the identity on the
  complement: it carries the copies $\tau_j$ to the reversed ones $u-\tau_k$ (it swaps two glue classes); conjugation by $e_a$ (half turn) is, and
  swaps the copies in pairs ($e_1$: 1-2, 3-4; $e_2$: 1-3, 2-4; $e_3$: 1-4, 2-3: the three splits of four into two pairs).
- **F5.** $\langle b,(1,i,j,k)\rangle = (-1,2,1,0)$; the day on the twelve eighth-turn elements $\pm1\pm e_a$: $1+i: 1$, $1-i: -3$, $1+j: 0$, $1-j: -2$, $1\pm k: -1$
  (and opposites): these are the frames a day of the joining roots, $F = \mp1 + (2,1,0)$ (CRY-851). The projection of $b$ on the copies' space is
  the quaternion $-1+2i+j$, norm 6; its angle with $1$ is $\arccos(-1/\sqrt6) \approx 114.0948°$, which is NOT a rational multiple of $\pi$ (its cosine squared,
  $\tfrac16$, is not in $\{0,\tfrac14,\tfrac12,\tfrac34,1\}$; by hand, Niven). No reading of $7/30$ or $\pi/30$ as a quaternion angle found here: the angles
  present are $\pi/3$ (copies), $\pi/4$ (Higgs-shaped), $\pi/2$ (carriers, axes); the half tick $\pi/30$ is not among them.

## Verdict (sentences a paper could print)

1. (exact) Nodes 7 to 12 of $E_{12}$ act on seven orthonormal vectors $E_1..E_7$ as the permutations of seven things; the first four are the three
   generations' vectors $\tau_1,\tau_2,\tau_3$ and the fourth generation's one frame on ($\tau_4+\delta$), the last four are $\tau_4-n_j$, the fourth
   generation displaced along each of the four null links. The fourth generation one frame on is shared: $3+1+3 = 7$.
2. (exact) The row extends by one to eight orthonormal vectors on nodes 6 to 12 ($A_7$), and $E_{12}\otimes\mathbb Q = A_3\oplus\mathbb R^8\oplus\langle\nu\rangle$
   with $\nu^2 = -3$: the generations' common direction is $u = \tfrac12(\sum_1^7E_a+\nu)$ and every link is $n_j = \sum_{a=4}^7E_a - E_{3+j} + \nu$.
3. (exact) The copies' tetrahedron is carried onto the links' by an element of $W(E_{12})$: $g = w_0(A_6)\,t_\beta\,(-1_{E_8})$, $g(t_j) = s_{5-j}$; the same
   $g$ carries link 1 to $w+\omega_6$.
4. (exact) The twelve neutral Higgs-shaped roots and the twelve carriers between generations form one $D_4$ in the generations' four-space;
   identifying that space with the quaternions ($u = 1$), the generations are the four Hurwitz units $\tfrac12(1\pm i\pm j\pm k)$ with an even number
   of minus signs, the Higgs-shaped roots are $\pm1\pm i$, etc., the carriers $\pm i\pm j$, etc., and the family three-cycle $s_8s_7$ is conjugation
   by the fourth generation's unit.
5. (exact) The helix pitch $(1,1,1,-3)$ and E12's glue $(2,-1,-1,-1)/3$ are both a single vertex of the tetrahedron, and the row's reversal
   carries the one vertex onto the other; the "one apart" in each is the shared middle element.
What does not: no element of the row's own group carries $t_j$ to $s_j$ (0 of 5040); $u$ and $w$ are not images of each other; the
$1/\sqrt{12}$ of $u$ and the $1/\sqrt{12}$ time part of the glue are equal numbers with no map between them found; the half tick is not a
quaternion angle of this picture.

## Predictions scored

- P1 held (exactly in the predicted form). P2 held (24, 24, 5040). P3 held. P4 held in all parts (0 of 5040; $w_0(t') = -s$; $g$ works).
  P5 held. P6 held. P7 held. **P8 failed**: the row does extend orthonormally one step, to $E_0$ (node 6, $A_7$); it breaks at node 5, not at 6.
  (The line printed in `row_output.txt` "orthonormal extension would need −1" is my slip: the sign convention needs $+1$, which holds.) P9 held.
- **The coordinator's hypothesis (0.6): held**, in this precise form: the copies are $\varepsilon_1..\varepsilon_4$ with copy 4 taken one frame on, the links
  $\varepsilon_4..\varepsilon_7$ up to the common vector $\tau_4$ (each link is $\tau_4 - E$), shared one = copy 4 one frame on = link 1 seen from copy 4.
  $\tau_j-\tau_k = \pm(\varepsilon_a-\varepsilon_b)$ exactly among 1..3 and modulo $\delta$ with copy 4. Not predicted by him: the eighth vector, $\nu$, and $g$.
- Part F (coordinator 0.8 for F1-F3, 0.4 for F4): F1, F2, F3 held; the twelve differences are the twelve carriers (his "check" answered yes);
  F4: multiplication by the copies is NOT in the tower's symmetry (only by $\pm1,\pm i,\pm j,\pm k$), conjugation is, and the family cycle IS
  conjugation by $\tau_4$ (his second question: yes). Mine for F: all held except F5 nothing to score (no reading found, as predicted).

## Slips

- `row.py` prints "(orthonormal extension would need −1)" under B''; wrong sign convention in the comment (see P8). Not rerun; noted here.
- `row.py` builds `w0E8 = mat_of([])` (an identity, unused). Harmless.
- First identification in F printed for both orientations; the conjugation match ($s_8s_7$ vs $s_7s_8$) depends on it, as stated.

## Limits

- Exact arithmetic throughout; nothing in Lean. The word for $g$ is given as $w_0(A_6)$ (length 21), $t_\beta = s_{\delta-\beta}s_\beta$ (two root
  reflections) and $-1_{E8}$ (checked integral and form-preserving, = $w_0(E8)$, length 120); not reduced to one word in simple reflections.
- Whether the eighth-turn conjugations become automorphisms of E8 when combined with a matching map on the complement (the other $D_4$):
  likely by hand (E8 = $D_4\oplus D_4$ glued by triality), not computed.
- $E_0$'s reading as $\tfrac12T_{3L}-\tfrac34(B-L)$ is a fit of four values by hand, a reading.
- The tie of $1/\sqrt{12}$ (u over the twelve) with the glue's time part is a numerical coincidence of two exact numbers here, kept as a lead.
