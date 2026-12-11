# Run 2195: hydrogen's higher levels across pixels; Pauli's energies; Dirac's labels; Fock's sphere against the modem (9 Dec)



## Searched first
`registry.py find`: hydrogen levels (CRY-1986 only), Fock SO(4) (none), Rydberg excitation (none), hydrogen shells
(CRY-165 parked old Coulomb shells; CRY-1569, CRY-1706 the net atom; QUA-108). `seen.py`: Fock stereographic (none),
Runge-Lenz (classical orbit only, Reached/NewtonAndRedshift.lean; CRY-083), Pauli hydrogen (none), stereographic
(CRY-1314 in Lean: Mercator = stereographic + log, e^phi the stereographic radius; CRY-1316, CRY-1341, CRY-1813).
No record has Pauli's algebraic solution, Fock's projection, or levels across several E8s.

## Tested, predicted
See predictions.md (written before any computation). run.py, out.txt (22 s, 81 MB peak).
Embedding for part 1a to 1e: run 2193's, so(4) on Cartan coordinates 0, 1 of so(16) in E8, m_L = (r0+r1)/2, m_R = (r0-r1)/2.

## Results

### Part 1: across pixels (all computed exactly: Fractions and integer weight counts)
- 1a. The 12 copies of the 4-vector (1/2,1/2) are the 48 roots s e_a + t e_b, a in {0,1}, b in {2..7}; a copy is
  (b, t), a vector of the commutant so(12); (b,+) and (b,-) are Killing duals: 6 conjugate pairs. HELD.
- 1b. Under so(4)^4 in so(16) (Cartan pairs (0,1),(2,3),(4,5),(6,7), the sixteen as four fours) the 12 copies are
  3 sets of 4: set i is the bi-vector (1/2,1/2)_first (x) (1/2,1/2)_i, i.e. a 4-vector of each of the other three fours.
  HELD. The whole 248 under su(2)^8 = six (4,4) + eight 16-dim spinor pieces + eight triplets. The cut of so(12)
  into three fours is the frame's pairing, not forced (reading: if the four fours are the four links, level 2 is the
  first four's vector tied to each of the other three links).
- 1c. k copies, one per pixel: V^(x)k holds (k/2,k/2) exactly once (k = 1..5); Sym^k V = (k/2,k/2) + ((k-2)/2,(k-2)/2) + ...;
  the harmonic (symmetric traceless) part is (k/2,k/2), dimension (k+1)^2 = n^2. HELD (textbook, checked).
- 1d. Whole pixels: 248^(x)k holds (j,j) for j <= k/2 only, so level n first appears with k = n - 1 pixels;
  multiplicity of the top level (k/2,k/2): 12, 146, 1800, 22470, 283752 for k = 1..5. HELD.
  Full lists in out.txt (e.g. k = 2: (0,0) x6550, (1/2,1/2) x3680, (1,1) x146).
- 1e. The pixel's own bracket on two copies (rank counted sign-free; exact): conjugate pair V_b (x) V_-b -> e8 has
  rank 7, image (1,0)+(0,1)+(0,0) (so(4) itself and one Cartan direction), KERNEL EXACTLY (1,1), the 9 states of n = 3.
  Non-conjugate pair: rank 1 (the trace into so(12)), kernel (1,1)+(1,0)+(0,1). Same copy twice: rank 0.
  Over all 144 ordered pairs: rank 7 x12, rank 1 x120, rank 0 x12. HELD as predicted.
  So for a copy and its dual, the symmetric traceless part is exactly what one pixel cannot absorb: the n = 3 level is
  what a conjugate pair holds beyond the pixel. That (1,1) is in the kernel at all is Schur (proven by hand: no (1,1)
  in 248). For k >= 3 copies only the Schur statement was checked (no (k/2,k/2), k >= 2, maps into one pixel);
  whether nested brackets single out the harmonic part was NOT computed.
- 1f. Other so(4) in so(16) in E8 (NEW; answers part of CRY-1986's open): all 596 nontrivial real 16-dim
  representations of so(4), both spinor chiralities (1192 embeddings). Largest N with levels 1..N all present in one
  E8: 4 (44 embeddings), never 5. E.g. 16 = (1/2,1/2) + (1,1) + 3(0,0) (the sixteen as levels 2 and 3 plus three
  singlets) gives one E8 holding n = 1, 2, 3, 4 with multiplicities 3, 4, 3, 1. Largest single level ever present: 7,
  as (3,3) x3, from 16 = (3,0) + (0,3) + 2(0,0) (with no levels 2..6). 16 = (3/2,3/2) gives no (j,j) at all.
  Run 2193's embedding: n = 1, 2 only (reproduced). Prediction "4 or 5": 4 HELD. So "one E8 holds only n = 1, 2" is a
  property of the four's embedding, not of E8. Only so(4) inside so(16) was searched.

### Part 2: energies
- 2a. Pauli (sympy, exact): 2(C_L + C_R) hbar^2 = -m k^2/(2E) - hbar^2 with C_L = C_R = j(j+1) gives
  E = -m k^2 / (2 hbar^2 (2j+1)^2) = -E_0/n^2, (2j+1)^2 = 1 + 4j(j+1). HELD.
- 2b. Pauli's identity, which turns the Casimir into the energy: classically A.A = m^2 k^2 + 2 m H L.L (sympy, 0);
  quantum, symmetrised A = (p x L - L x p)/2 - m k r/|r|: A^2 = m^2 k^2 + 2 m H (L^2 + hbar^2), residual exactly 0 on
  three test functions at four Pythagorean points each (exact radicals; not a symbolic proof for all functions).
  WHAT IS PUT IN: the 1/r field (the identity and the closure of {L, A} into so(4) hold for 1/r only), m and
  k = Z alpha (E_0 = m (Z alpha)^2 / 2). WHAT THE MULTIPLET ALONE GIVES: the labels (j,j), the n^2 degeneracy and the
  Casimir 2j(j+1); NOT the 1/n^2 law, which needs the identity. The net supplies the 1/r (CRY-1204), not alpha.
- 2c. Dirac's labels from the multiplet (exact counts, n = 1..8): (J,J) under the diagonal SU(2) is l = 0..n-1; with
  spin 1/2, |kappa| = j + 1/2 runs 1..n, n_r = n - |kappa|; states 4|kappa| for |kappa| < n and 2n at |kappa| = n,
  total 2n^2. HELD. Series (sympy): E/m = 1 - (Za)^2/(2n^2) - (Za)^4/(2n^4)(n/|kappa| - 3/4) + O(Za^6), residuals 0;
  (Za)^6 coefficient -(5K^3 - 12K^2 n + 6K n^2 + 2n^3)/(16 K^3 n^6), K = |kappa|. kappa cos psi = sqrt(kappa^2 - (Za)^2)
  exactly. So: the multiplet fixes the integers (n, |kappa|, n_r) and the order (Za)^2 term (SO(4) intact); Z alpha
  (put in) fixes the turn psi, which splits |kappa| at (Za)^4; +-kappa stay paired (2s1/2 = 2p1/2). The
  Johnson-Lippmann operator was NOT written out (not trusted from memory).

### Part 3: Fock's sphere against the modem's projection (exact identities; the identification is a reading)
- Fock: xi_4 = (p0^2 - p^2)/(p0^2 + p^2) = cos chi, |xi| = 2 p p0/(p^2 + p0^2) = sin chi, tan(chi/2) = p/p0 (checked).
- (a) Read chi as the modem's colatitude, chi = pi/2 - theta: then p/p0 = e^{-phi}, phi = ln(p0/p), and
  u = sin theta = tanh phi = xi_4, cos theta = sech phi = |xi|, exactly (sympy 0). The modem's u IS Fock's fourth
  coordinate. dchi/dphi = -sin chi and sin chi = sech phi: S^3 minus two poles is conformal to the cylinder R x S^2
  with factor sech^2 phi, Mercator's map one dimension up (consistent with CRY-1314: e^phi the stereographic radius).
- (b) The brief's guess, p/p0 = sinh phi, gives chi = 2 theta: also exact (tan theta = sinh phi is the Gudermannian),
  but then xi_4 = 1 - 2u^2: a half-angle reading, less natural than (a). Both hold; (a) is the one where the modem's u
  is Fock's coordinate itself.
- s-states: sin(n chi)/sin chi = U_{n-1}(u) (Chebyshev, second kind) with S^3 Laplacian eigenvalue -(n^2 - 1), n = 1..6
  (sympy 0). U_{n-1}(u): 1, 2u, 4u^2 - 1, 8u^3 - 4u, ...
- Each level has its own p0 = m Z alpha/n, so on the modem's cylinder level n is level 1 shifted by ln n:
  phi_n = ln(m Z alpha/p) - ln n (exact by the definition). A reading: the ladder of levels is a ladder of
  translations along Mercator's cylinder, the dilation p -> n p.
- Limit: the modem's sphere is S^2 (theta, beta); Fock's is S^3. Only the polar angle is matched; the S^2 of p's
  directions stands where the modem has beta. The S^3 harmonic for level n and Fock's integral equation are from memory.

### Part 4: the net
Not computed (skipped as allowed). The n = 4 shell needs L >~ 330 at a_B = 4 (4f <r> = 18 a_B), several GB.
CRY-1569's levels against -E_0/n^2 (a_B = 4, L = 192; reused, no new numbers): 1s +50.1 %, 2s +27.6 %, 2p +1.5 %,
3s +18.4 % (box not converged), 3p +1.1 % (n.c.), 3d +0.8 % (Eg) / +0.4 % (T2g). Groupings 1, 4, 9 present.
The states with l > 0 sit at 1/n^2 to about 1 per cent; the s states carry the net's core shift.

## Failed predictions
None of the written predictions failed. Note on P1f: the largest single level (7) was not predicted, and N = 4 is the
lower of the two guesses.

## Slips
- Two code slips, fixed before reading results: a 1-tuple/scalar mix in the Dirac peel; a sympy truth-value error in a
  numeric max; a dchi/dphi simplification sympy could not close in complex form (redone through t = e^{-phi}, exact).
- run.py's line "nontrivial: 597" counts the all-singlet case too: 596 nontrivial representations, 1192 embeddings.

## Limits
- Part 1 rests on one way of reading "level n spread over pixels": k copies of the 4-vector in k pixels, symmetrised;
  what in the tower symmetrises across pixels (pixels identical: a reading) and what removes the trace beyond the
  conjugate-pair case is not shown.
- 1f searches so(4) in so(16) only; E8 has other SU(2) x SU(2) (e.g. inside su(2) x e7, e6 x su(3), the principal
  SU(2)); not searched.
- The energies are textbook (Pauli 1926, Fock 1935, Dirac; from memory) checked exactly here; the tower supplies the
  labels and counts, not alpha, m or the 1/r dynamics' identity.

## NEW relative to earlier records
- vs CRY-1986 (run 2193): the copies identified as roots and as 3 sets of 4 under four fours; tensor powers across
  1..5 pixels with exact multiplicities; the conjugate pair's bracket kernel is exactly the n = 3 multiplet; other
  so(4) in E8 give n = 1..4 in one E8 (never 1..5), so the "n = 1, 2 only" is the four's embedding's.
- vs CRY-1985 (run 2192): (n, |kappa|, n_r) read off (J,J) (x) spin 1/2, counts 2n^2 for n <= 8; the series to
  (Za)^6; psi is the only thing put in beyond the labels.
- vs CRY-1569: no new net numbers; the per-level misses against -E_0/n^2 listed.
- vs CRY-1314: Fock's S^3 read through Mercator: u = tanh(ln(p0/p)) = xi_4; levels as shifts by ln n.

## Answer to us, short
The multiplets pin the labels and counts of every level exactly (n^2 states, 2n^2 with spin, the |kappa| ladder),
and where in the stack they can sit (level n needs n - 1 copies of the 4-vector; for a conjugate pair level 3 is
exactly what one pixel cannot hold). They do not pin the energies by themselves: -E_0/n^2 needs Pauli's identity,
which is the 1/r field's (the net has the 1/r), plus alpha and m put in; Dirac's fine structure then needs only the
turn psi (Z alpha). Fock's sphere maps onto the modem's projection with u = xi_4 exactly, the levels being shifts by
ln n along Mercator's cylinder: a reading.
