# Run 2203: predictions (written before computing, 9 Dec)

So far the bracket is used
for counts (CRY-1887, CRY-1888, CRY-1867, CRY-1883) and for the mass tables (CRY-1848). Here: the bracket as P3's
difference channel, and as a hop on E8's lattice.

Notation. Roots in simple-root coordinates, Cartan matrix C. Frenkel-Kac sign on the whole lattice:
$$\varepsilon(x,y) = (-1)^{\sum_i x_i y_i + \sum_{i<j,\ C_{ij}=-1} x_i y_j},$$
bimultiplicative, $\varepsilon(x,y)\varepsilon(y,x) = (-1)^{x\cdot y}$, $\varepsilon(a,a) = (-1)^{a\cdot a/2}$.
Twisted lattice algebra $e_x e_y = \varepsilon(x,y)\,e_{x+y}$. Lie bracket $[e_a,e_b] = \varepsilon(a,b)e_{a+b}$ for
$a\cdot b = -1$.

## (1) Bracket and event of two
- P1 (exact, all 240 x 240 ordered pairs): $\varepsilon\varepsilon^T = (-1)^{a\cdot b}$; for $a\cdot b = -1$ the sign is
  antisymmetric, so $\varepsilon(a,b) = \tfrac12[\varepsilon(a,b) - \varepsilon(b,a)]$: the bracket's sign IS the
  antisymmetric part. For $a\cdot b$ even the antisymmetric part is 0. $a = b$: zero bracket.
- P2 (by hand, check exactly): in the twisted algebra the difference channel of the event on $(e_ae_b, e_be_a)$ is
  $\tfrac{1}{\sqrt2}(e_ae_b - e_be_a) = \sqrt2\,\varepsilon(a,b)\,e_{a+b}$ when $a\cdot b$ is odd, 0 when even.
  So the difference channel carries $a\cdot b = \pm1$ (2 x 13,440 ordered pairs): the $-1$ half is E8's bracket (to a
  root), the $+1$ half lands on norm 6 (no root). The sum channel carries $a\cdot b$ even: $a\cdot b = 0$ (to norm 4),
  $a = -b$ (to $e_0$), $a = b$ (to $e_{2a}$, with $\varepsilon(a,a) = -1$).
  Miss expected: $[e_a, e_{-a}]$ (Cartan) is not in this picture (symmetric $\varepsilon$, sum channel), so
  "bracket = difference channel" holds root-to-root only.
  Identity: the commutator is the difference channel (definition). Reading: that P3's event acts on the two orders.

## (2) The bracket as hop
- P3 (by hand): $A = \sum_a \varepsilon(a,x)|x+a\rangle\langle x|$ (left multiplication $L(e_a)$) is real ANTISYMMETRIC,
  since $L(e_a)^T = L(e_a)^{-1} = \varepsilon(a,a)L(e_{-a}) = -L(e_{-a})$. So $K = iA$ is the Hermitian hop.
  Flux through a triangle $x \to x+a \to x+a+b \to x$: $i^3\varepsilon(b,a)\varepsilon(a+b,a+b) = i\,\varepsilon(b,a)$,
  a quarter turn whose sign is the bracket's. A second Hermitian choice $H_s = \sum_{a>0}(L(e_a)+L(e_a)^T)$ depends on
  the positive system (not gauge-free); computed as a side.
- P4: ball of norm <= 4 = 2401 points (1, 240, 2160). Unsigned hop: degeneracies are dimensions of W(E8) irreducibles
  (1, 8, 28, 35, 50, 56, 84, 112, 160, 168, 175, 210, ...; list from memory). Signed K: spectrum symmetric $\pm\lambda$.
- P5: magic numbers: NO list (hydrogen, oscillator, spin-orbit, Madelung) is matched in order beyond 2 entries by any
  of unsigned, signed, well, harmonic. Chance single hits (e.g. 2 x (1 + 8) = 18) are expected and will be said so.
  Reason: the ball is 8-dimensional; the counts are W(E8) dimensions, much larger than 3D shells.
- P6: well V = -V0 on norm <= 2, large V0: the 241 inner points split off (1 + 240 regrouped), no magic. Harmonic
  V = w |x|^2: three shells 1, 240, 2160 at large w.

## (3) Point group
- P7: unsigned eigenspaces carry W(E8) irreps; on the 241 inner points and the 2160 shell the permutation
  representation contains 1 + 8 + 35 + 84 + 112 on the roots (from memory) ; identify by dimension and the character of
  a reflection, $\chi(s)$ (8: 6; 28 = $\Lambda^2 8$: 14; 35: 21; 56 = $\Lambda^3 8$: 14; 1': -1).
- P8: the signed hop does NOT commute with any lift $|x\rangle\mapsto\eta(x)|s_ix\rangle$ of a simple reflection
  ($\eta$ fixed by the cocycle up to a linear term, 256 choices each): it would need $\eta = 1$ on all 240 roots.
  So the bracket's signs break W(E8) and split its multiplets: a splitting like spin-orbit in that it comes from a
  sign attached to the turn of a step. Predict: yes, multiplets split; the signed spectrum has smaller degeneracies.
