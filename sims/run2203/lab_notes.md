# Run 2203: the bracket of E8 as P3's difference channel, and as a hop on E8's lattice (9 Dec)


So far the note uses the bracket for counts (how holons connect: CRY-1887, CRY-1888; the shell series CRY-1867,
CRY-1883) and the mass tables use it as a table (CRY-1848). Here it is tried as a tool for dynamics: (1) as the
difference channel of P3's event of two; (2) as the sign on each hop of a walk on E8's lattice; (3) what that sign does
to the point group's multiplets.

Files: `predictions.md` (before computing), `run.py` (66 s; exact integer checks for (1), numpy/scipy eigenvalues for
(2), (3)), `out.txt` (20 checks, all PASS), `results.json`, `run_b.py` + `out_b.txt` (which point maps lift to
symmetries of the signed hop, six cocycle conventions; 9 s).

## Searched first
`registry.py find bracket cocycle` (146 records hold half), `find E8 lattice ball spectrum shell`; `seen.py bracket
hop`, `seen.py lattice hop spectrum magic`. Read: CRY-969 (run 1818: along a link a hop is the bracket with a wire,
not the walk's uniform hop), CRY-991 (the walk's anticommuting hops are the lattice's own shift with the lattice's
signs), CRY-1182 (Lean: Frenkel-Kac eps bimultiplicative, eps eps^T = (-1)^<a,b>, 2-cocycle), CRY-1888 / run 2161
(the bracket as the raster's connection: triangles where the bracket is non-zero, Jacobi round tetrahedra; its
`make_eps` used as the model for mine), CRY-1887, CRY-1010 (exact cocycle lifts on C[E8 + L]), CRY-2000 (run 2199),
CRY-2006 (run 2202: exclusion as P3's difference channel). No record has the spectrum of a hop on E8's lattice signed
by the cocycle, nor the bracket as the difference channel of the twisted lattice algebra.

## Notation
Roots in simple-root coordinates (Bourbaki: chain 1-3-4-5-6-7-8, node 2 on 4), Cartan matrix C, x.y = x^T C y.
$$\varepsilon(x,y) = (-1)^{\sum_i x_iy_i + \sum_{i<j,\,C_{ij}=-1} x_iy_j},\qquad e_xe_y = \varepsilon(x,y)\,e_{x+y}$$
(the twisted group algebra of the lattice; associative because eps is bimultiplicative). E8's bracket on roots:
$[e_a,e_b] = \varepsilon(a,b)\,e_{a+b}$ when $a\cdot b = -1$. Event of two: $E(x,y) = ((x+y)/\sqrt2,\,(x-y)/\sqrt2)$.

## Results

### (1) The bracket and the event of two (computed exactly; the identities by hand)
- $\varepsilon(a,b)\varepsilon(b,a) = (-1)^{a\cdot b}$ on all 57,600 ordered root pairs; $\varepsilon(a,a) = -1$;
  bimultiplicative on 3000 random lattice triples. Pairs by $a\cdot b$: $-2{:}\,240,\ -1{:}\,13440,\ 0{:}\,30240,\ +1{:}\,13440,\ +2{:}\,240$.
- On $a\cdot b = -1$ the sign is antisymmetric, so
  $$\varepsilon(a,b) = \tfrac12\big[\varepsilon(a,b) - \varepsilon(b,a)\big],\qquad \tfrac12\big[\varepsilon(a,b)+\varepsilon(b,a)\big] = 0:$$
  **the bracket's sign is the antisymmetric part of the cocycle.** On $a\cdot b$ even the antisymmetric part is 0.
- In the twisted algebra, the event of two on the two orders $(e_ae_b,\ e_be_a)$:
  $$\frac{e_ae_b - e_be_a}{\sqrt2} = \sqrt2\,\varepsilon(a,b)\,e_{a+b}\ \ (a\cdot b\ \text{odd}),\qquad 0\ \ (a\cdot b\ \text{even});$$
  $$\frac{e_ae_b + e_be_a}{\sqrt2} = \sqrt2\,\varepsilon(a,b)\,e_{a+b}\ \ (a\cdot b\ \text{even}),\qquad 0\ \ (a\cdot b\ \text{odd}).$$
  So the event sorts root pairs by the parity of $a\cdot b$. Difference channel: $a\cdot b = -1$ (lands on a root:
  **this half is E8's bracket**, up to $\sqrt2$) and $a\cdot b = +1$ (lands on norm 6, no root). Sum channel:
  $a\cdot b = 0$ (norm 4), $a = -b$ (to $e_0$), $a = b$ (to $e_{2a}$, with $e_ae_a = -e_{2a}$).
- Like roots: $a = b$ gives an empty difference channel and a full sum channel with sign $-1$. Same shape as
  CRY-2006 (like chronons: difference channel empty).
- What is identity and what is reading. Identity: the commutator is the difference channel (definition); that the
  cocycle's antisymmetric part is the bracket's sign on $a\cdot b = -1$ (from $\varepsilon\varepsilon^T = (-1)^{a\cdot b}$).
  Reading: that P3's event acts on the two orders of a product. **Not covered**, as predicted: $[e_a,e_{-a}]$ lands
  in the Cartan part; in the lattice algebra $a = -b$ is a symmetric pair in the sum channel. And the difference
  channel holds a second half ($a\cdot b = +1$, norm 6) that the Lie bracket drops: going from the lattice algebra to
  the Lie algebra needs the vertex operator's factor $z^{a\cdot b}$ (from memory), not the event alone.

### (2) The bracket as hop (computed in digits on a ball of 2401 points)
- $A = \sum_a L(e_a)$, $L(e_a)|x\rangle = \varepsilon(a,x)|x+a\rangle$, restricted to the ball $|x|^2\le4$
  ($1 + 240 + 2160 = 2401$; degrees 240, 183, 78), is real **antisymmetric** (because $\varepsilon(a,a) = -1$:
  $L(e_a)^T = -L(e_{-a})$). The Hermitian hop is $K = iA$. **Flux through every triangle** $x\to x+a\to x+a+b\to x$:
  $$i^3\,\varepsilon(b,a)\,\varepsilon(a+b,a+b) = i\,\varepsilon(b,a) = -i\,\varepsilon(a,b),$$
  a quarter turn whose sign is the bracket's (55,782 sampled triangles, both signs about equally).
- **Unsigned hop:** 16 levels only; multiplicities $1^{\times3}, 8^{\times2}, 35^{\times2}, 84^{\times2}, 112^{\times2},
  50, 210, 400, 560, 700$. Lowest levels $E = -103.26\,(1), -69.34\,(8), -41.63\,(35), -23.16\,(1), -21.11\,(112),
  -8\,(210), \dots$ Cumulative counts at the largest gaps: $N = 1, 9, 44, 45, 157, 367, 459, \dots$; $2N = 2, 18, 88, 90, \dots$
- **Signed hop K:** spectrum symmetric, $|\lambda|\le 22.23$ (a fifth of the unsigned bandwidth: the quarter-turn
  fluxes frustrate the hop), **every level simple** except 19 zero modes. Cumulative counts at the largest gaps
  (at the band edges): $2, 4, 6, 29, 33$.
- **The signed spectrum does not depend on the convention:** four orders of the Dynkin edges (cohomologous cocycles,
  i.e. $e_a$ rephased by $(-1)^{Q(a)}$) give the same 2401 eigenvalues to $10^{-12}$.
- Side: $H_s = \sum_{a>0}(L(e_a)+L(e_a)^T)$ (real, depends on a positive system): all 2401 levels simple.
- **Magic numbers: none.** Hydrogen 2, 10, 28, 60; oscillator 2, 8, 20, 40, 70; spin-orbit 2, 6, 14, 28, 50, 82;
  Madelung 2, 10, 18, 36, 54. Unsigned: only $2N = 2, 18$ ($= 2(1+8)$, trivial plus vector of W(E8)), chance.
  Signed and $H_s$: hits only among small numbers at the band edge.
- GUIDE (wells; a guide, not a result): $V = -V_0$ on $|x|^2\le2$ ($V_0$ = 0.25 and 1 bandwidth), and $V = w|x|^2/2$.
  Unsigned: the same 16 multiplets reshuffle (cumulative 1, 9, 44, 241, 250, 285, ...). Signed, strong well: the
  counts at the 8 largest gaps among the lowest 159 states are $N = 1, 3, 5, 7, 22, 33, 98, 139$, so
  $2N = 2, 6, 10, 14, 44, \dots$ That covers the first three of the spin-orbit list and the first two of hydrogen and
  Madelung, and then 44 where 28 should be. Read as chance: 1, 3, 5, 7 are four odd numbers in a row in a spectrum
  with no degeneracy.

### (3) The point group (computed in digits; characters integer to 1e-6)
- Unsigned: every eigenspace carries one irreducible of W(E8). Read from dimension and characters
  $(\chi(s_1), \chi(s_1s_2), \chi(-1), \chi(c))$: $1\,(1,1,1,1)$; $8\,(6,4,-8,-1)$, the reflection representation;
  $35\,(21,11,35,0)$; $84\,(42,20,84,-1)$; $112\,(56,24,-112,1)$; $50\,(20,10,50,0)$; $210\,(84,26,210,0)$;
  $400\,(120,40,-400,0)$; $560\,(196,56,-560,0)$; $700\,(210,60,700,0)$. So the roots carry
  $240 = 1 + 8 + 35 + 84 + 112$ (as predicted from memory), and the norm-4 shell carries
  $2160 = 1 + 8 + 35 + 84 + 112 + 50 + 210 + 400 + 560 + 700$. The names $35_x, 84_x, 112_z, \dots$ (Frame) are from memory.
- Signed: **the bracket's signs break W(E8) almost completely.** No simple reflection and none of the 120 reflections
  lifts to a signed permutation commuting (or anticommuting) with $A$; nor do any of 300 random Weyl words. What does
  lift: $-1$, and **the Coxeter element whose order is the cocycle's own orientation of the Dynkin diagram** (and its
  inverse and all its powers): checked for six orientations; a Coxeter element in another order lifts only when its
  orientation happens to match (random C with the bipartite one). The one shared by every orientation is $c^{15} = -1$.
  So within the elements tested the symmetry is the cyclic group of order 30 of one Coxeter element. That group has
  only one-dimensional irreducibles, which fits the spectrum with no degeneracy.
- **Spin-orbit-like splitting: no.** The signs split every W(E8) multiplet completely, down to single levels. They do not
  split $l$ into $j = l\pm\tfrac12$ pairs. Nothing like the spin-orbit shell sequence appears.

## Predictions: held and failed
- P1, P2, P3 held (P2's expected miss, the Cartan part and the $a\cdot b = +1$ half, came out as predicted).
- P4 held: unsigned degeneracies are W(E8) dimensions. P7 held: $240 = 1+8+35+84+112$.
- P5 held for the plain hops. **It failed in letter** for the signed strong well: three of the spin-orbit list in order
  (2, 6, 14), against "none beyond 2". I read this as chance (see (2)).
- P6 in part: the strong well regroups the inner 241 states (241 is a level end), but the harmonic term at 0.25 does
  not leave three clean shells.
- P8 held and went further than predicted: the signed hop keeps no reflection at all. **Not predicted:** the Coxeter
  element of the cocycle's orientation survives, and the spectrum does not depend on the orientation.

## Slips
- First pass: magic numbers were tested against every level end. In a spectrum with no degeneracy every integer is a
  level end, so the test was empty and "hit" every list. Changed to the cumulative counts at the largest gaps.
- First pass: the zero-mode threshold was applied to $\sqrt{\lambda^2}$, so rounding noise of order $10^{-12}$ in
  $\lambda^2$ became $10^{-6}$ and the pairing check failed. Changed to the threshold on $\lambda^2$. It now passes:
  19 zero modes.
- Memory: the first two passes peaked at 0.6 GB (dense complex matrices). The final pass uses sparse matrices and
  real $A^TA$, but still peaked at 423 MB, above the 400 MB asked. Two of my own processes were stopped to keep the
  budget; no other process was touched.
- A "Jacobi" check in (1) only tests the cocycle identity on sampled triples. It is not evidence that the Lie bracket
  is the commutator restricted to roots, which it is not (the $a\cdot b = +1$ half).

## Limits
- A ball with an open boundary: the counts at the gaps include boundary states. The infinite lattice (where right
  multiplications $R(e_b)$ commute with every $L(e_a)$, a magnetic-translation group) was not done.
- "Symmetry of the signed hop" was tested only on lifts of single point maps (simple reflections, all 120 reflections,
  $\pm1$, Coxeter elements in several orders, 300 random words). The full stabiliser was not computed. That the
  orientation-independence of the spectrum comes from Coxeter elements being conjugate is a reading; the conjugating
  lift was not built.
- The W(E8) irreducibles are named from dimension and four character values, not from a character table (none at hand).
- One hop convention, $\sum_a L(e_a)$ with all coefficients +1 in a Frenkel-Kac normalisation. Other Hermitian
  choices ($H_s$) give other spectra.
- No Lean. Lean could hold (1) in a few lines: the parity sorting of the event on the twisted algebra, and the
  antisymmetry of $L(e_a)$.

## NEW relative to
- CRY-1888 / CRY-1887 (bracket as the raster's triangles and their signs, counts): NEW, the signs used as a hop. The
  flux through each triangle is $\pm i$, signed by the bracket. The hop's spectrum: the unsigned one is 16 W(E8)
  multiplets, the signed one has no degeneracy and keeps one Coxeter element of order 30.
- CRY-1182 (Lean: eps bimultiplicative, $\varepsilon\varepsilon^T = (-1)^{a\cdot b}$): NEW, the reading as P3's event.
  The event on the two orders sorts pairs by the parity of $a\cdot b$, and the bracket is the $a\cdot b = -1$ half of the
  difference channel.
- CRY-2006 (like chronons: the difference channel is empty): the same shape for like roots ($e_ae_a$: difference 0,
  sum $-e_{2a}$).
- CRY-969, CRY-991 (the walk's uniform hop is the lattice shift, not the bracket): consistent. The bracket-signed hop is
  a different operator with frustrated quarter-turn fluxes.
- CRY-1867 / CRY-1883 (shell closures as root counts): NEW, the bracket-signed hop gives no shell closures on the ball.
  The bracket stays a tool for counts and connections, not a shell model, in this form.
