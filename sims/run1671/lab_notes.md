# Run 1671: do the two objections of Truini et al. against E12 apply to the position reading?

Diamond test, hostile. Exact integer/sympy arithmetic; descent test for real roots; BFS of the Weyl orbit to height 40. Not Lean. No comparison with measurements. Files: `run.py`, `out.txt` (full output), `results.json`.

## Searched first
`registry.py find` (imaginary roots E12; four null links; delta nine null rotation day) and `seen.py` (real roots non-negative link coefficients; tachyon Serre Borcherds). Read CRY-531, CRY-541, CRY-576, CRY-550 (run 1620, already has the catalogue of real roots by displacement: (t, Q_M, Q_L, e.e) with counts 960, 12960, 69120, 181440 ...), CRY-552 (day = Eichler transformation, delta = -n_1 in the Lean sign), CRY-288 (mult 8 on light, E10). Note `notes/papers/e12-and-no-go-papers-read-2026-12-01.md` section 1 read in full, with its "could not open" list (it says the (5.1) matrix was read from pdftotext and a human should check page 20).
Not found: any record on "tachyon-like" simple roots; the shells-over-displacements idea is in part in CRY-550 (counts per displacement, e.e column) but not stated as "charge norm = 2 + proper time squared".

## Predictions (written before the probes)
P1 (coordinator): E12 nodes 9..12 (our indices 7..10) = null node + A3 of pure space steps n_{i+1} - n_i with E8 part 0. Expected to hold.
P2: their alpha_{-1}, alpha_000, alpha_00 are our nodes 10, 9, 8; alpha_0 is node 7. Expected.
P3: every norm-2 vector of M is a real root (tower of shells complete). Expected, naively.
P4: every E8 vector of norm 2+2j, added to a displacement of norm -2j, gives a real root. Expected, naively.
P5: no real root with E8 part nonzero has a space-like M part (norm argument).
P6: fusion rule is lattice-level (no Serre relation).

## Results
Conventions: Q(E12) = Q(E8) + M exactly (E8 unimodular), M = Z n_1..n_4, Gram 1 - J, det -3 = det G12 (checked). Positive-coefficient convention: delta = n_1 (the Lean/CRY-552 sign delta = -n_1 is the opposite sign convention; same vector up to sign). Index order: E8 = 0..6 and 11; chain 7, 8, 9, 10 added.

### Task 1: twelve simple roots (E8 part on the E8 simple roots; M part a in n_1..n_4; M norm with roots of norm 2)
| idx | E8 part | norm | M part | norm | character |
|---|---|---|---|---|---|
| 0-6, 11 | the E8 simple root itself | 2 | 0 | 0 | zero |
| 7 | -theta (coeffs -2,-4,-6,-5,-4,-3,-2 and -3 on node 11) | 2 | n_1 (= delta) | 0 | null |
| 8 | 0 | 0 | n_2 - n_1 | +2 | space-like |
| 9 | 0 | 0 | n_3 - n_2 | +2 | space-like |
| 10 | 0 | 0 | n_4 - n_3 | +2 | space-like |

P1 confirmed. M-parts of nodes 7..10 have Gram [[0,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]], det -3: an A3 chain (nodes 8,9,10) with the null node 7 hung on node 8 (n_1.(n_2-n_1) = -1). Also n_2 = s_8 n_1, n_3 = s_9 n_2, n_4 = s_10 n_3 (checked): the four links are one Weyl orbit; reflection in n_{i+1} - n_i swaps links, so s_8, s_9, s_10 generate S4 = W(A3) acting on the links as permutations. In the frame n_i = (tau0; s_i) with s_i tetrahedral (CRY-550: tau0^2 = 3/4), the A3 vectors are (0; s_i - s_j). I did not recompute the lattice of places: from the identity sum a_i s_i, differences s_i - s_j generate the FCC (A3) lattice; a time slice is a coset of it; the projection of M to space over all times is BCC (by hand, not run).

Matching their labels. Their e12 chain is alpha_{-1}, alpha_000, alpha_00, alpha_0, alpha_1 ... so alpha_0 = node 7, alpha_00 = 8, alpha_000 = 9, alpha_{-1} = 10. Check: I built the frame k_000 = (m_9 - delta)/sqrt2, k_00 = (2/sqrt6)(m_10 + k_000/sqrt2 - sqrt3 delta), delta~ the null vector with delta.delta~ = 1/2 orthogonal to both (unique solution, irrational: n-coordinates (-1/2 - sqrt3/6, -1/2 - sqrt3/6, -sqrt3/6, sqrt3/3)), k_0 = delta + delta~, k_{-1} = delta - delta~ (norms 1 and -1 confirmed). Then in their coordinates (k_{-1}, k_000, k_00, k_0):
- node 7 (delta) = (1/2, 0, 0, 1/2) = (k_0 + k_{-1})/2, as in their (3.4).
- node 9 = (1/2, sqrt2, 0, 1/2) = sqrt2 k_000 + delta: EXACTLY their alpha_000.
- node 10 = (sqrt3/2, -sqrt2/2, sqrt6/2, sqrt3/2) = -(sqrt2/2) k_000 + (sqrt6/2) k_00 + sqrt3 delta: EXACTLY their alpha_{-1}.
- node 8 = (1, 0, sqrt2, -1) = k_{-1} + sqrt2 k_00 - k_0 = sqrt2 k_00 - 2 k_0 + 2 delta. The note has "sqrt2 k_00 - sqrt2 k_0 + 2 delta": that does NOT give norm 2 (it gives 4 - 2 sqrt2) and its products with alpha_000 (-sqrt2/2) and alpha_{-1} (sqrt3 - sqrt6/2) are not the chain's -1 and 0. So the note's transcription of (3.20) for alpha_00 is off (typo in the paper or in the pdftotext); my frame reproduces the other two exactly, which also confirms the identification. Flag for a person to check page of (3.20).
- Basis change (columns = k_{-1}, k_000, k_00, k_0 in our n-coordinates) is in results.json; det -sqrt3/3 (so det of the k form -1 = (1/3)(-3)); the n_i in their coordinates: n_1 = (1/2,0,0,1/2), n_2 = (3/2,0,sqrt2,-1/2), n_3 = (2,sqrt2,sqrt2,0), n_4 = (2+sqrt3/2, sqrt2/2, sqrt(7/2+2 sqrt3), sqrt3/2); Gram 1 - J confirmed. No rational basis change exists (irrational entries): their k-lattice has det -1, ours -3.
- Their B12 4x4 block (5.1): Gram [[-1,-1,-1,-1],[-1,0,-1,-1],[-1,-1,0,-1],[-1,-1,-1,0]] (from the note), det -1. It is NOT the M-part Gram of the e12 nodes (chain, det -3). It keeps three null vectors with products -1 (like n_1, n_2, n_3) and replaces n_4 by u with u^2 = -1, u.n_i = -1: u = n_4 + beta v, v = n_1+n_2+n_3-2n_4 (v.n_i = 0 for i<=3, v.n_4 = -3, v^2 = 6), 6 beta^2 - 6 beta + 1 = 0, beta = (3 +- sqrt3)/6: irrational (by hand, algebra only). That is the irrational momentum P.1 of their Sec. 4; B12 is a different lattice from M.
- "Tachyon-like" in their text: positive norm 2 of the simple root (P.3, "due to their positive norm"): the momentum part is space-like, E < |p| in their momentum reading. In position reading the same three vectors are n_{i+1} - n_i: pure space displacement, zero elapsed time, no charge.
- Also in E10 their own alpha_{-1} (e10 labelling, 1/2(k_{-1} - 3k_0)) is node 8 = n_2 - n_1: the parity swap of the two movers in 1+1; in E11 the node 9 gives S3; E12 gives S4. (Their label alpha_{-1} means node 8 in e10 and node 10 in e12.)

### Task 2: what the tick uses (all checked by descent: v of norm 2 reduced by simple reflections; a real root reduces to a simple root)
| class | E12 norm | M part character | status |
|---|---|---|---|
| e, E8 root (inner hops) | 2 | zero | real root (120 positive found, complete) |
| +-(n_j + e), the 1920 light roots | 2 | null | real root: 960/960 positive (all e) |
| +-n_i alone (e = 0) | 0 | null | imaginary root: reduces to delta in K; mult 8 (below) |
| k n_i + e (day's translations b + k delta, root b) | 2 | null | real root for k = 2, 3 (240/240); k = -1 as -(n_1 - e) 240/240 |
| fused (n_i + e1) + (n_j + e2), i != j | 2 iff e1.e2 = 0 | time-like (norm -2), e of norm 4 | real root exactly when e1.e2 = 0: 2160 of 2160; e1.e2 = 2, -1, -2: 0 of (240, 240, 1); e1.e2 = 1 (6720 distinct sums): 0 of 300 tested |
| fused i = j: 2 n_i + e1 + e2 | 2 iff e1.e2 = -1 | null | real root: 240/240 for -1; 0 of 2160 for 0; 0 of 300 for 1 |
| n_i + n_j + e, e root | 0 | time-like | imaginary root (60/60 sampled reduce to delta) |
| n_i - n_j (pure space) | 2 | space-like | real root, e = 0, 12 in all |
| mixed-sign null m + e | 2 | null | NOT a root: 32 primitive null m in the box |a|<=3 with mixed signs, each carries 0 of 240 E8 roots; the 8 single-signed ones (+-n_i) carry 240 |
| other norm-2 vectors of M | 2 | space-like | 180 in the box |a|<=3, only the 12 (+-(n_i - n_j)) are real roots |
Hence P3 FAILED: norm 2 does not make a real root (E12 is not unimodular; other W-orbits of norm-2 vectors exist; consistent with CRY-550: the boost g of O(M) is not a symmetry of the real roots).

State labels: a walker with forward steps only has a_i >= 0, so M-norm = -2 sum_{i<j} a_i a_j <= 0 (CRY-541, interval_nonpos): null or time-like, never space-like. Space-like M-parts arise only for a difference of two states (a forward and a backward step, or two events at equal time): a spatial separation of two points, not a step.
Is any state or step a space-like M with E12 norm <= 0, or does any root with E8 part nonzero have space-like M? No: for a real root m^2 = 2 - e^2 <= 0 when e != 0, so e != 0 forces m null or time-like (one line, P5 confirmed). BFS (all positive real roots up to height 40, 2979 of them): (M null, E8 != 0) 750; (M time-like, E8 != 0) 2103; (M zero) 120; (M space-like, E8 = 0) 6 (the six positive roots of A3). The space-like ones are the only ones with a negative link coefficient; every root with E8 part nonzero has all a_i >= 0 (True). So the registry's statement "real roots lie on the cone of non-negative link combinations" is true for every root carrying a charge and false for the 12 pure-space roots, which have a_i of both signs. (If CRY-550's sentence is meant for all real roots, it needs that qualifier.) Null roots with E8 != 0 by link: a = e_1: 188, e_2: 182, e_3: 176, e_4: 170, 2 e_1..2 e_4: 14, 10, 6, 4 (counts depend on the height cut, not on the structure). Time-like by M norm: -2: 1444, -4: 78, -6: 558, -10: 4, -12: 19 (height cut).

Shells over displacements. A real root m + e has m.m + e.e = 2, so a displacement m with Q_M(m) = -2j carries E8 vectors of norm e.e = 2 + 2j: shells 240, 2160, 6720, 17520, 30240 (E8 theta 240 sigma_3). Computed for forward displacements a (tested vs whole shell or 1500 random):
- a = (0,0,0,k) null, k = 1..4: 240 of 240 (shell 2).
- a = (0,0,1,1), norm -2: 2160 of 2160 (shell 4); so each of the six pairs gives 2160, 12960 total (agrees with CRY-550).
- a = (0,0,1,2), norm -4: 6720 of 6720 (shell 6).
- a = (0,1,1,1), norm -6, shell 8 (full shell, 17520): 17280 are roots, 240 are not, and the 240 failures are exactly 2e, e a root (240 of 240). Agrees with CRY-550's 69120 = 4 x 17280.
- a = (0,0,1,3), norm -6: 1500 of 1500 sampled (17520 est): here no doubled-root deficit; so two displacements of the same norm differ.
- a = (0,0,2,2), norm -8, shell 10: 1500 of 1500 (30240 est; CRY-550 181440 = 6 x 30240).
Reading: e.e - 2 = -m.m is the squared proper time of the displacement in lattice units; the E8 charge norm grows with elapsed proper time: a body that has travelled one pair-step carries an E8 vector of norm 4 (one of 2160 = the sums e1 + e2 with e1.e2 = 0). The mass-like content would be the shell reached. This is an exact lattice identity (e.e = 2 + tau^2, tau^2 = -m.m); that it is a mass is a reading, untested; it is the same shells as the Theta tables of run 1661/CRY-576 (240, 2160, 6720, 17520) but I did not tie Theta's weights to the roots counted here. CRY-550 already has the counts per displacement and its e.e column; new here: the identity as a statement, the 2e deficit, the (0,0,1,3) comparison. Not run: norm >= 12 shells, displacements with t >= 5.

Imaginary roots: k n_i reduces to k delta (k = 1, 2, 5; all four i reduce to the same vector), so it is an imaginary root; n_2 = s_8 n_1 etc. shows the four links are in one Weyl orbit, so they share a multiplicity. The support of n_1 is the affine E9 subdiagram (nodes 0..7 and 11), (n_1, alpha_i) = 0 except (n_1, alpha_8) = -1; the multiplicity of delta in E12 is that of the affine algebra: 8 (Kac; also CRY-288's Shapovalov rank for E10 light: 8). So "each link carries 240 roots + 8 Cartan states" is exactly "n_i is an imaginary root of multiplicity 8, and n_i + e (e root) are the 240 real roots" (248 = 240 + 8 as in E8's adjoint). Multiplicity 8 is cited from Kac and CRY-288, not recomputed here. Vectors n_i + n_j + e (e root) are also imaginary roots (W-conjugate to delta), multiplicity 8 on the same argument.

### Task 3: Serre relations
From the note: P.2: for e12/de12 "one needs to further modify the Serre relations" so that roots with opposite 3-momentum can be paired; their auxiliary roots alpha + m delta~, delta~ = (k_{-1} - k_0)/2, not a root of e9, are added by hand (3.15)-(3.19); the Borcherds fix keeps Serre only for positive-norm simple roots and P.2 "still remains" there. Their interactions are the Lie product (Part II (2.10)) with N a structure constant.
My finding: delta~ lies at irrational n-coordinates (above), i.e. not in M or M tensor Q: the opposite-momentum partners are outside the lattice. The framework's analogue is CRY-541 `mirror_not_int`: the scattering image of a link, w/2 - n_i (space-reversed link at the same time), is null but not an integer vector for q >= 3. So P.2 re-appears as a recorded fact (proven) and is not used.
What the framework has computed: (a) root lattice with form (CRY-531, 541, 576); (b) reflections (day, turn, S4); (c) E8's finite Lie algebra only in old/parked records (CRY-417 etc.), none in the clean crystal's tick. The fusion rule: for i != j, (n_i + e1).(n_j + e2) = -1 + e1.e2, so the sum has norm 2 iff e1.e2 = 0; computed: exactly those 2160 sums are real roots, all other e1.e2 give none. For i = j the product is e1.e2 and the sum is a root iff e1.e2 = -1 (240/240). This is lattice-level (Weyl-orbit membership of a sum), no Serre relation, no bracket. In the Kac-Moody algebra, [e_alpha, e_beta] != 0 whenever alpha, beta, alpha + beta are real roots, with no modification, so a vertex rule "alpha + beta -> alpha + beta" on the fusion rule is supplied by plain E12; what is not available is a state of opposite spatial momentum on a single link.
Nothing computed depends on the Serre relations of the full algebra, except multiplicity 8 of delta (affine algebra's own Serre relations, standard).

### Task 4
(a) True with the qualifier above. (b) Real roots have multiplicity 1 (standard; not computed).

## Verdicts
Objection 1 (three tachyon-like simple roots): ESCAPED. Reason: the three roots are n_{i+1} - n_i, pure space displacement with E8 part 0 (they carry no charge), and a root with a charge has m^2 = 2 - e^2 <= 0 so can never be space-like; the tick's steps are the 1920 null light roots, its states are on the cone a_i >= 0 (null or time-like), and the space-like roots are exactly 12 (A3), acting as the S4 permutation of the four links. Put in: that the tick's steps are the light roots only, and the reading of A3 as the point group (not derived; that the walk never uses s_8..s_10 as steps is by construction). Residual: their E12 algebra still contains the three root vectors e_{alpha_8..10} as generators of an sl(4) acting as instantaneous space translations in a position reading; the framework never forms them.
Objection 2 (Serre relations would need modifying): EVADED BY INCOMPLETENESS. Reason: nothing computed uses the bracket (only lattice, reflections, shells), and the thing their modification supplies, a partner of opposite spatial momentum, is absent in the framework (CRY-541 mirror link not integer) and simply not asked for; the fusion rule is lattice-level and plain E12 gives its brackets. Would become APPLIES if an interaction rule or a particle/antiparticle pairing needs a root with the spatial direction reversed on one link at equal time.

Suggested diamonds entry: "E12's tachyon-like roots": state ESCAPED (position reading: pure-space charge-free reflections, S4); sub-entry "Serre relations / opposite momentum": evaded by incompleteness.

## Failed predictions and slips
- P3 and P4 failed: only 12 of 180 norm-2 vectors of M are real roots; the shell is full for most displacements but 240 short (the doubled roots) for (0,1,1,1).
- Slip: first run of the root test mishandled all-negative vectors with zero entries (used strict < 0): it gave 0 of 240 for -n_1 + e and a spurious "225" row; fixed (<= 0) and rerun; final numbers above are from the fixed run.
- The note's alpha_00 formula does not satisfy the E12 Gram (see above).
- Coordinator's sign: delta = +n_1 in the positive convention (Lean's delta = -n_1 is the other sign).
- The A3 time-slice lattice (FCC), BCC projection: by hand.

## Limits
Descent test of "real root" assumes the standard criterion (positive vector that reduces to a simple root by simple reflections); imaginary-root claims rely on reduction into K and on Kac's multiplicity 8; heights capped at 40 (the 12 space-like roots are the only ones found; not proven that no further ones exist at greater height, although a root subsystem of the span would be needed). Shells beyond norm 10 not tested; sampling 1500 for shells 8 and 10 in three of the rows. Their paper was read only through the note; the note itself is unsure about (5.1) and (3.20). Not Lean.
