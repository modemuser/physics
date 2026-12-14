# Run 2546: each axis of the cube as three points; the eleven kinematical algebras in code

## Searched first
- `registry.py find`: "Carroll" (none), "Galilei limit" (none), "contraction" (16: all about length contraction
  under boosts, CRY-075, CRY-149, CRY-592, CRY-733; none on contractions of algebras), "de Sitter algebra" (none),
  "classical limit hbar" (none), "strong coupling" (7, all the colour coupling alpha_s; none on G -> infinity),
  "Newton-Hooke" (1: CRY-2023, the Bohlin / Newton-Hooke duality of central forces, W W' = 2: a different use of the
  name), "Inonu Wigner" (none), "kinematical" (none relevant).
- `seen.py`: "Carroll", "hbar limit", "ultra-local", "cube of physics", "x to 1/x" (none); "Galilei" (CRY-173,
  Galileo's inertia); "de Sitter" (only cosmology targets: HL-95, H-072).
- Run 2545 (the cube in code, `physics/cube.py`) searched "Carroll" and "kinematical algebra contraction": none. Its
  corner laws multiply by XOR, so the cube's corners are F2^3.
- The package (`grep`): no Carroll, Galilei, Newton-Hooke, Bacry or Inonu-Wigner anywhere in `src/python/physics`.
- New here: the kinematical algebras as data and their limits; the axes of the cube as three points each.

## Sources (checked through Crossref or the arXiv API; no PDF fetched)
- H. Bacry, J.-M. Levy-Leblond, "Possible kinematics", J. Math. Phys. 9, 1605 (1968), doi:10.1063/1.1664490 (checked).
- C. Duval, G. W. Gibbons, P. A. Horvathy, P. M. Zhang, "Carroll versus Newton and Galilei: two dual non-Einsteinian
  concepts of time", Class. Quantum Grav. 31, 085016 (2014), arXiv:1402.0657, doi:10.1088/0264-9381/31/8/085016 (checked).
- E. Inonu, E. P. Wigner, "On the contraction of groups and their representations", PNAS 39, 510 (1953),
  doi:10.1073/pnas.39.6.510 (checked).
- C. J. Isham, "Some quantum field theory aspects of the superspace quantization of general relativity", Proc. R. Soc.
  Lond. A 351, 209 (1976), doi:10.1098/rspa.1976.0138 (checked).
- M. Henneaux, J. Pilati, C. Teitelboim, "Explicit solution for the zero signature (strong-coupling) limit of the
  propagation amplitude in quantum gravity", Phys. Lett. B 110, 123 (1982), doi:10.1016/0370-2693(82)91019-x (checked).
- J. E. Moyal, "Quantum mechanics as a statistical theory", Proc. Camb. Phil. Soc. 45, 99 (1949),
  doi:10.1017/s0305004100000487 (checked): the Moyal bracket goes to the Poisson bracket as hbar -> 0.
- L. B. Okun, "The fundamental constants of physics", Sov. Phys. Usp. 34, 818 (1991), doi:10.1070/pu1991v034n09abeh002475
  (checked), and "Cube or hypercube of natural units", arXiv:hep-ph/0112339 (checked): the c-G-hbar cube.
- From memory (not found in Crossref): J.-M. Levy-Leblond, "Une nouvelle limite non-relativiste du groupe de
  Poincare", Ann. Inst. H. Poincare A 3, 1 (1965); M. Henneaux, "Zero Hamiltonian signature spacetimes", Bull. Soc.
  Math. Belg. 31, 47 (1979); the fluctuation formula <dS^2> = k_B C_p (Einstein 1910; Landau-Lifshitz, Statistical
  Physics, section 112).

## The set-up
Ten generators J_i, K_i, P_i, H (i = 1, 2, 3). Rotations act as usual: [J_i, J_j] = e_ijk J_k, [J_i, K_j] = e_ijk K_k,
[J_i, P_j] = e_ijk P_k, [J_i, H] = 0. A kinematical algebra (space isotropic, parity and time reversal automorphisms)
has the five further brackets
  [K_i, K_j] = alpha e_ijk J_k,  [K_i, P_j] = beta delta_ij H,  [K_i, H] = gamma P_i,
  [H, P_i] = delta K_i,  [P_i, P_j] = eps e_ijk J_k.
Two algebras are the same kinematics when a rescaling K -> aK, P -> bP, H -> cH (a, b, c real, nonzero) carries one to
the other. de Sitter and anti de Sitter come from 5x5 matrices: so(g) for g = diag(g4, g0, g1, g1, g1) on (X4, t, x),
M_ab = E_ab g_bb - E_ba g_aa, H = M_40, P_i = M_4i, K_i = M_0i, J = M_jk. A contraction (Inonu-Wigner) rescales
generators by powers of a parameter and keeps the leading brackets.

## Predictions (written before the code)
1. Jacobi fixes alpha and eps from (beta, gamma, delta): alpha = +-beta gamma, eps = +-beta delta, and forbids no
   pattern of (beta, gamma, delta). So the algebra is fixed by its 1+1 part span(K_1, P_1, H), which closes.
2. Up to rescaling the classes are: the zero pattern of (beta, gamma, delta) and the signs of the products of the
   nonzero ones: 1 + 3 + 3*2 + 4 = 14. Boosts generate non-compact one-parameter groups iff beta gamma >= 0; that
   leaves exactly 11: dS, AdS, Poincare, NH+, NH-, para-Poincare (two), Galilei, Carroll, para-Galilei, static.
   The three excluded: so(5) and so(4,1) with compact boosts (all nonzero, beta gamma < 0) and Euclidean iso(4).
3. so(4,1) and so(3,2) from the matrices: all three of beta, gamma, delta nonzero, beta gamma > 0 in both; they
   differ by the sign of gamma delta (equivalently beta delta).
4. The cube of the three contractions (space-time: P, H small; speed-space: K, P small; speed-time: K, H small) on
   dS and on AdS gives 16 vertices; they fall on exactly the 11 classes (the four flat vertices coincide for dS and
   AdS, and para-Galilei loses its sign).
5. The c axis. In physical units (K the boost by a speed v) beta = -1/c^2, gamma = -1, so x = gamma/beta = c^2.
   c -> infinity at fixed v: Galilei (with curvature: Newton-Hooke, at fixed time radius tau = R/c).
   c -> 0 at fixed b = v/c^2 (the Carroll boost t' = t - b x): Carroll (with curvature: para-Poincare, at fixed R).
   The three points are the three nonzero vectors (beta, gamma) of F2^2 by zero pattern: P^1(F2).
6. x -> 1/x is the swap of time and space: in 1+1 the swap H <-> P sends (beta, gamma, delta) to (gamma, beta, -delta);
   it is an isomorphism of algebras (an exact change of basis) carrying Galilei to Carroll, NH+- to para-Poincare,
   dS to AdS (in 1+1, dS_2 and AdS_2 are one surface with the metric's sign flipped). In 3+1 it is not an
   isomorphism (H is a scalar, P a vector; Carroll has H central, Galilei has no centre), but it is an involution of
   the 11 classes, through the 1+1 part. And Carroll's boosts act on (H, P) by minus the transpose of Galilei's:
   the two are dual (contragredient), as Duval et al. say.
7. x -> 1 - x (Carroll <-> Lorentz, Galilei fixed) is realised by no map of algebras: Carroll and Poincare are not
   isomorphic (centre 1 against 0), and a contraction runs one way only. Of S3 the algebras carry the reflection.
8. The R axis. Only the sign of 1/R^2 and its vanishing are invariant: dS (>0), flat (0), AdS (<0). R -> 0 gives no new
   algebra beyond those R -> infinity gives (every limit as R -> 0 is one of dS/AdS, Poincare, para-Galilei, static).
   So the three points of this axis are 1/R^2 in {-, 0, +}, and R = 1 is a unit, not a point of the algebra.

## Results (`physics/spacetime/kinematics.py`; `tests/spacetime/test_kinematics.py`, 11 tests, red first on the import)
Exact throughout (sympy integers and symbols); about 2 s.

| algebra | [K,K] alpha | [K,P] beta | [K,H] gamma | [H,P] delta | [P,P] eps | (ad H)^2 |
|---|---|---|---|---|---|---|
| de Sitter so(4,1) | -1 | -1 | -1 | +1 | +1 | + (expands) |
| anti de Sitter so(3,2) | -1 | -1 | -1 | -1 | -1 | - (oscillates) |
| Poincare | -1 | -1 | -1 | 0 | 0 | 0 |
| Newton-Hooke expanding | 0 | 0 | -1 | +1 | 0 | + |
| Newton-Hooke oscillating | 0 | 0 | -1 | -1 | 0 | - |
| para-Poincare (dS) | 0 | -1 | 0 | +1 | +1 | 0 |
| para-Poincare (AdS) | 0 | -1 | 0 | -1 | -1 | 0 |
| Galilei | 0 | 0 | -1 | 0 | 0 | 0 |
| Carroll | 0 | -1 | 0 | 0 | 0 | 0 |
| para-Galilei | 0 | 0 | 0 | -1 (sign free) | 0 | 0 |
| static | 0 | 0 | 0 | 0 | 0 | 0 |

(Representatives up to rescaling; the signs of products are what is invariant.)

- Prediction 1 HELD, with a sign slip in the guess: Jacobi gives alpha = -beta gamma and eps = -beta delta (I wrote
  +beta delta first; the test was corrected before the module existed). No pattern is forbidden; the 1+1 part
  span(K_1, P_1, H) closes; parity (K, P -> -K, -P) and time reversal (K, H -> -K, -H) are automorphisms of all 27.
- Prediction 2 HELD: 27 patterns, 14 classes, 11 with beta gamma >= 0. The three dropped: so(5) and so(4,1) with
  compact boosts (all nonzero, beta gamma < 0), and iso(4) (delta = 0, beta gamma < 0).
- Prediction 3 HELD: the 5x5 matrices give dS (alpha..eps) = (-1, 1, 1, -1, 1) and AdS (-1, 1, 1, 1, -1); the matrix
  brackets equal the table entry by entry; so(5) (g = (1, 1, 1)) has beta gamma < 0 and no name. dS and AdS differ by
  the sign of gamma delta: (ad H)^2 = -gamma delta is +1 for dS (time translations expand), -1 for AdS.
- Prediction 4 HELD: the 16 vertices (dS and AdS, three contractions each on or off) fall on exactly the 11; the four
  flat vertices coincide; para-Galilei loses its sign (K -> -K absorbs delta).
- Prediction 5 HELD: in units (K the boost by v), physical(c, R, sigma) = (-1/c^2, -1/c^2, -1, sigma c^2/R^2,
  sigma/R^2); x = gamma/beta = c^2 exactly. Flat: c -> 0 at fixed b = v/c^2 (K_b = c^2 K_v:
  (-c^2, -1, -c^2, sigma/R^2, sigma/R^2)) gives Carroll; c = 1 Poincare; c -> infinity gives Galilei. Curved: c -> 0
  at fixed R gives para-Poincare, c -> infinity at fixed tau = R/c gives Newton-Hooke (dS: expanding, AdS:
  oscillating). The three flat points are (beta, gamma) zero patterns (1,0), (1,1), (0,1): the three nonzero vectors
  of F2^2, P^1(F2).
- Prediction 6 HELD: the swap H <-> P_1 is an exact isomorphism of every 1+1 algebra onto (gamma, beta, -delta), and
      swap(physical(c, R, sigma, "v")) = physical(1/c, R/c, -sigma, "b")
  exactly: c -> 1/c, the Galilei side's time radius tau = R/c becomes the Carroll side's space radius, dS <-> AdS. As
  an involution of the 11 classes (through the 1+1 part): Galilei <-> Carroll, dS <-> AdS, NH expanding <->
  para-Poincare (AdS), NH oscillating <-> para-Poincare (dS); Poincare, para-Galilei, static fixed. On the modem
  x = c^2 = e^(2 phi), so phi = ln c and u = (c^2 - 1)/(c^2 + 1): Carroll u = -1, Lorentz u = 0, Galilei u = +1,
  and x -> 1/x is u -> -u, exact. In 3+1 Carroll and Galilei are not isomorphic (centres 1 and 0: H is central in
  Carroll), while in 1+1 both have a one-dimensional centre. Carroll's ad K_i on span(H, P) is the transpose of
  Galilei's (in these frames +transpose: the contragredient up to H -> -H, which is time reversal). That is the
  Duval et al. duality in algebra form.
- Prediction 7 HELD: no map realises x -> 1 - x (Carroll <-> Poincare, Galilei fixed): the centres differ (1 against 0,
  in 1+1 and 3+1), and every contraction of Carroll is Carroll or static. Of S3 = GL(2, F2), the algebras carry the
  reflection x -> 1/x (an isomorphism in 1+1) and the one-way contractions; the rest of S3 permutes the three zero
  patterns and nothing more.
- Prediction 8 HELD in a sharper form: every finite R gives the same class (dS at sigma = +1); at R -> 0 in units the
  brackets [H, P] = c^2/R^2 K and [P, P] = J/R^2 diverge, no limit. With the translations rescaled by R^n
  (n = -3..3) both ends reach the same two algebras, {de Sitter, Poincare}: R -> 0 is R -> infinity with the unit of
  length moved. The axis's three points are the signs of 1/R^2: R_AXIS = {-1: AdS, 0: Poincare, +1: dS}. "R = 1" is
  a unit, not a point of the algebra: nothing here fixes it (open; the machine's own curvature scale would).
- So the cube's three contractions are one for R (space-time) and two for c (speed-space at c -> infinity, speed-time
  at c -> 0). Both axes are three points u = -1, 0, +1: c gives Carroll, Lorentz, Galilei; 1/R^2 gives AdS, flat, dS;
  and the swap of time and space reflects both at once (in 1+1: c -> 1/c with dS <-> AdS).

## The constants at 0 and infinity (data: `kinematics.LIMITS`)

| constant | at 0 | status | at infinity | status |
|---|---|---|---|---|
| c | Carroll (para-Poincare curved) | computed | Galilei (Newton-Hooke curved) | computed |
| R | no kinematics in units; dS again in units of R | computed | Poincare (flat) | computed |
| hbar | classical: Moyal bracket -> Poisson bracket | literature, checked (Moyal 1949) | ? | open |
| G | flat, matter decoupled (the c-G-hbar cube) | literature, checked (Okun 1991, 2001) | ultra-local: strong coupling, light cones close, the Carroll limit | literature, checked (Isham 1976; Henneaux, Pilati, Teitelboim 1982); Henneaux 1979 from memory |
| k_B | no fluctuations: <dS^2> = k_B C_p -> 0 | literature, from memory | ? | open |

"Checked" means the citation was found through Crossref or arXiv; what the paper says is from memory (no PDF read).

## Slips
- The sign of eps = -beta delta was guessed wrong in the first draft of the test (fixed before any code ran green).
- The first matrix extraction read brackets against the generators before rotations were normalised ([J1, J2] = -J3
  in the raw basis); the module's own entry-by-entry check caught it.
- In 3+1 the Carroll boost on translations comes out as the plain transpose of Galilei's, not minus it: the sign is
  the frame's (H -> -H).

## Limits
- The swap H <-> P is an isomorphism only in 1+1; in 3+1 it acts on classes through the 1+1 part, which fixes the
  whole algebra (Jacobi), but is no map of the ten generators.
- Classes are up to rescaling of K, P, H (Bacry and Levy-Leblond's sense); as abstract Lie algebras one para-Poincare
  is iso(3,1) again and the other iso(4): the roles of K, P, H are what tells them apart.
- hbar -> infinity and k_B -> infinity: nothing found; open. The G -> infinity link to Carroll is from the
  literature, not computed here (the module has kinematics, not Einstein's equations).
- R = 1 is a unit choice; what would fix it on the machine side is open.
- The test module is not yet listed in `tests/run_all.py` (shared file; left to the coordinator).
