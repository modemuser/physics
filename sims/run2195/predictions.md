# Run 2195: pinning hydrogen's higher levels through SO(4) across pixels (predictions, written before any computation)



Searched first: `registry.py find hydrogen levels` / `Fock SO(4)` / `Rydberg excitation` / `hydrogen shells`;
`seen.py Fock stereographic` / `Runge-Lenz` / `Pauli hydrogen` / `stereographic`. Found: CRY-1986 (run 2193: one E8 under
the four's so(4) holds (0,0) x66 and (1/2,1/2) x12 only), CRY-1985 (run 2192: Dirac's level as cos of an angle),
CRY-1569 / CRY-1706 (run 1933 / 1971: net atom, shells 1, 4, 9), CRY-165 (old Coulomb shells, parked), CRY-1314 (Lean:
Mercator = stereographic + log, e^phi the stereographic radius), Runge-Lenz only in Reached/NewtonAndRedshift.lean
(classical orbit). No record has Fock's projection, Pauli's algebraic solution, or the levels across pixels.

Embedding used throughout part 1 unless said: run 2193's, so(4) on Cartan coordinates 0, 1 of so(16) inside E8,
m_L = (r0 + r1)/2, m_R = (r0 - r1)/2.

## Part 1: across pixels
P1a. The 12 copies of (1/2,1/2) are the 48 roots s e_a + t e_b, a in {0,1}, b in {2..7}; a copy is labelled by (b, t),
     i.e. by a vector of the so(12) commutant (12 = 6 coordinates x 2 signs); copies (b,+) and (b,-) are conjugate
     (Killing duals): 6 conjugate pairs.
P1b. Under so(4)^4 in so(16) (Cartan pairs (0,1), (2,3), (4,5), (6,7): the 16 as four fours) the 12 copies fall into
     3 sets of 4, each set one 4-vector of another four: 12 = (4,4,1,1) + (4,1,4,1) + (4,1,1,4) read from the first four.
     That is a choice of cut of so(12) into three fours (the frame's natural pairing); a reading, not forced.
P1c. Across k distinct pixels, one copy each: V^{(x)k} holds (k/2,k/2) exactly once; Sym^k V = sum_i ((k-2i)/2, (k-2i)/2);
     the harmonic (symmetric traceless) part is (k/2,k/2), dimension (k+1)^2. Level n needs k = n - 1 copies.
P1d. Whole pixels: 248^{(x)k} holds (j,j) only for j <= k/2 (largest spin in 248 is 1, from (1,0) and (0,1)), so level
     n first appears at k = n - 1 pixels; multiplicities grow fast (no number predicted).
P1e. The bracket inside one pixel: by Schur, no equivariant map takes (1,1) into the 248, so the pixel's own bracket kills
     the (1,1) part of any two copies. Ranks (sign-free count): V_b (x) V_-b -> e8 rank 7 (so(4)'s 4 roots + 3 Cartan
     directions), kernel exactly the 9 of (1,1); V_b (x) V_c, c != +-b: rank 1 (the trace into so(12)), kernel 15;
     V_b (x) V_b: rank 0. So for a conjugate pair the harmonic part is EXACTLY what one pixel cannot absorb: the n = 3
     level is what two copies hold that one pixel throws out. Prediction: this generalises (the (k/2,k/2) of k copies is
     outside any single pixel, by Schur, for k >= 2) but the bracket does not by itself select the trace-free part for
     non-conjugate copies (there it kills (1,0)+(0,1) too).
P1f. Other so(4) inside so(16) inside E8 (all real 16-dim representations of so(4), both spinor chiralities): some carry
     larger (j,j) in a single E8; I expect 16 = (1,1) + (1/2,1/2) + 3(0,0) to hold (3/2,3/2) (level 4) and the levels
     n = 1..4 at once; the largest n in one E8 over this family: 4 or 5. (Only so(4) inside so(16) is searched.)

## Part 2: energies
P2a. Pauli: on (j,j), 2(C_L + C_R) = L^2 + A'^2 = -m k^2/(2E) - hbar^2 with C = j(j+1) gives E = -m k^2/(2 hbar^2 (2j+1)^2)
     = -E_0/n^2 exactly; (2j+1)^2 = 1 + 4j(j+1). Check by sympy.
P2b. Pauli's identity A^2 = m^2 k^2 + 2 m H (L^2 + hbar^2) (quantum, A symmetrised) holds exactly on test functions;
     classically A^2 = m^2 k^2 + 2 m H L^2. This identity is the 1/r dynamics; the multiplet alone gives the n^2
     degeneracy and the Casimir, NOT the 1/n^2 law. Put in: E_0 = m (Z alpha)^2/2 and the 1/r field.
P2c. Dirac: (J,J) (x) spin 1/2 decomposes under the diagonal SU(2) into l = 0..n-1 with j = l +- 1/2; |kappa| = j + 1/2
     runs 1..n; n_r = n - |kappa|; dimension check sum = 2 n^2 (4|kappa| states for |kappa| < n, 2n for |kappa| = n).
     E/m = cos theta, tan theta = Z alpha/(n_r + sqrt(kappa^2 - (Z alpha)^2)); series: 1 - (Za)^2/(2n^2)
     - (Za)^4/(2n^4)(n/|kappa| - 3/4) + O((Za)^6). The labels fix (n, |kappa|); Z alpha fixes psi.
     The Johnson-Lippmann operator is not written out (not trusted from memory); the +-kappa degeneracy is the remnant.

## Part 3: Fock against the modem
P3a. Fock: xi_4 = (p0^2 - p^2)/(p0^2 + p^2) = cos chi, |xi| = 2 p p0/(p^2 + p0^2) = sin chi, tan(chi/2) = p/p0.
     Identify chi with the modem's colatitude (chi = pi/2 - theta): p/p0 = e^{-phi}, phi = ln(p0/p), and then the modem's
     u = sin theta = tanh phi = xi_4 exactly; cos theta = sech phi = |xi|.
P3b. The brief's guess p/p0 = sinh(phi) gives chi = 2 theta: holds exactly too (tan theta = sinh phi is the Gudermannian),
     but it is a different identification (half-angle); I expect (P3a) to be the natural one (the conformal factor of
     S^3 minus poles to the cylinder R x S^2 is sin^2 chi = sech^2 phi, Mercator's one dimension up).
P3c. s-states on Fock's sphere: f_n = sin(n chi)/sin chi = U_{n-1}(u), Chebyshev of the second kind in the modem's u,
     eigenvalue -(n^2 - 1) of the S^3 Laplacian. Exact sympy. All of part 3 is a reading (the modem's sphere is S^2,
     Fock's S^3: only the polar angle is matched).

## Part 4: the net
P4. Levels n = 4, 5 on the net need boxes of L >= 384 at a_B = 4 (the 4f has <r> = 18 a_B; run 1933 needed L/2 ~ 2.3 <r>);
    that is far above 500 MB. Skip, report CRY-1569's per-level misses for n = 1..3 only (no new numbers).
