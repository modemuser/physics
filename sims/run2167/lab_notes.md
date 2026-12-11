# run2167: is the closed four's worth a four-body or place-mediated term of E8's algebra? (9 Dec 2026)

A subagent's run to a brief. `predictions.md` (closed before `run.py` was written), `run.py` (about 250 s;
`PYTHONPATH=. .venv/bin/python sims/run2167/run.py > sims/run2167/out.txt`), `out.txt`, `out_first_pass.txt` (first
pass: one check failing, see FAILED), `results.json`, `err.txt` (exit 0), `draft_record.json` (a list of three drafts).
Nothing outside `sims/run2167/` touched; nothing filed; no git. 30 checks in the final script, none failing.
Labels: the tick's frame (places, proton and neutron roots as in runs 2160 to 2164); standard order.
Normalisation: the invariant form with (theta, theta) = 2 (Killing form / 60); Frenkel and Kac's basis,

    [e_a, e_b] = eps(a,b) e_(a+b),   [e_a, e_-a] = -a,   (e_a, e_-a) = -1,
    Omega = sum_k t_k (x) t^k - sum_a e_a (x) e_-a,     X_S = sum over members (e_a - e_-a)  (hermitian).

Exactness: all structure constants are integers or halves; traces and walk counts are exact integers (float matrices
with integer entries, bounds asserted); eigenvalues are floats, and every one of the invariant spectra is checked to be
(C - C_adj A)/2 with C an even integer, operator symmetric, trace matching. The measured column is a GUIDE.

## Searched first
`registry.py find` and `seen.py`: 'Casimir four adjoint', 'four-body invariant', 'closed walks bracket', 'Pfaffian
triality', 'quartic trace': one record, CRY-1898 (which names part 1 as its open point); nothing on walks, traces of
degree 4, 6, 8, triality or the Pfaffian. Built on CRY-1898, CRY-1899, CRY-1900, CRY-1888, CRY-1886, CRY-1890.

## STRUCTURE

**1. The two-body Casimir summed over pairs.** On A adjoints sum_(i<j) Omega_ij = (C_total - 60 A)/2, C(l) = <l, l + 2 rho>.

    spectrum on the weight space (value: multiplicity)
    E8, A = 2, weight h (72):        -30: 1, -12: 7, 0: 35, +2: 29      p (x) n symmetrised: mean -1, weight 3/14 on -12, 11/14 on +2, none on -30
    E8, A = 2, weight 2h (1):        +2                                  (only e_h (x) e_h)
    E8, A = 2, weight n + n' (14):   -12: 1, 0: 7, +2: 6                 n (x) n' symmetrised: 1/7 on -12, 6/7 on +2
    D4, A = 2, weight h (16):        -6: 1, -4: 3, 0: 7, +2: 5
    E8, A = 3, triton weight (2184): -42: 3, -30: 28, -28: 18, -18: 58, -10: 399, 0: 350, +3: 1104, +6: 224
                                     p n n' symmetrised: mean 0; 1/120 on -30, 0.356 on -10, 0.635 on +6, none on -42
    D4, A = 4, weight 2h (1120):     -10: 30, -8: 72, -6: 54, -4: 9, -3: 256, 0: 177, 2: 162, 4: 144, 6: 58, 8: 141, 12: 17
    E8, A = 4, weight 2h (49,696):   lowest -58 (four times), then -40; highest +12   (sparse, lowest and highest only)

    lowest value on the weight mu of a cluster:  E_min = (|mu|^2 + 2 <mu_dom, rho> - 60 A)/2     (checked at A = 2, 3, 4)
    d -30;  t, He-3 -42;  closed four -58;  four + fifth AT the place -57;  four + fifth elsewhere (one link) -70;
    four + two: -90 at best;  two fours: -108 (one place), -114 (two places).
    bound: |sum Omega_ij| <= 30 A (the trivial representation), so no state of A bodies is worth more than A pairs.

- Where the closed four sits (D4, symmetrised p p' n n'): mean 0, NOT an eigenvector: weight 0.1385 on -10 (the
  lowest), 0.0833 on -4, 0.3657 on -3, 0.2133 on +2, 0.1991 on +12. The complementary four: the same. The re-paired
  state 'two mass triangles' p (h-p) p' (h-p'): mean +2; 0.0346 on -10, 0.0833 on -6, 0.1667 on -4, 0.45 on +2, 0.2273 on +12.
- The re-pairing: <four| M |two triangles (a,b)> = 2 for each of the six pairs (a,b) of members (normalised
  symmetrised states), the same for the complement, <four|M|complement> = 0. The 2 is 1 + 1: the two re-pairings add
  (CRY-1888's statement, now as a matrix element). On {four, complement, six two-triangle states} the operator is
  0 on the fours, 2 on a two-triangle state, 1 between two-triangle states sharing a mass pair; lowest value
  3 - sqrt(57) = -4.55. In E8 the same three numbers (0, 2, 2).
- The lowest states are not nucleon-like: -30 on weight h is the bracket itself (sum over all 56 pairs a + b = h of
  N(a,b) e_a (x) e_b); -58 on 2h is e_h (x) e_h times a singlet pair (+2 - 60).
- Compressed to tensors of the 20 nucleon root vectors (not an invariant operation; the places add nothing):
  d -6 (12 states), t -9 (108), closed four's weight -10 (540), five at the place -8 (3100), five elsewhere -13 (11,700).
  With places, opposites and the Cartan allowed: -8, -12.27, -15.88 (not integers).
- EXACT 'no fifth' of a limited kind: at the place the fifth RAISES the lowest value, in the full space (-57 > -58)
  and in the nucleon-only compression (-8 > -10); a fifth elsewhere gains (12 in full, 3 compressed), less than a
  free pair (30, 6). The fourth gains 16 (full), 1 (compressed).

**2. Closed walks**, W_k(S) = sum over members a of <e_a| ad(X_S)^k |e_a> (walks a -> a + x_1 -> .. -> a, steps
members and their opposites, signs from the bracket), with the place(s) the cluster sums to added as members or not:

    cluster         no place: W2, W4      with place: W2, W3, W4     at the place: W2, W4
    d                  6,  36                 8,  0,  72                 4,  36
    t                 12,  90                16, -+4, 206                5, 61 (each of two)
    closed four        8,  32                12,  0,  84                 6,  84
    five (1,1,1,-1)   18, 168                23, +-6, 258                7, 108
    two fours, 2 places, 4 links: 40, 528    56, +-8, 968

- W3 is zero without the place and changes sign with the place's sign; W2, W4 do not depend on it.
- The closed four is the LEAST of all classes of fours 2p + 2n without the place: (W2, W4) = (8, 32) against (10, 52)
  .. (18, 160). Signed walks of length four do not single it out upward; the factor 2^2 is not in W4.
- The main finding of this part: ad X_S (ad X_S^2 - A)(ad X_S^2 - 4A) = 0 exactly for d, t, He-3 and the closed four
  (also five (1,1,1,-1), and the eight nucleon roots of the D4 with or without the place): X_S has the eigenvalues of sqrt(A) times ONE root's
  element. So every invariant polynomial of degree k takes the value A^(k/2) x (its value on one root) on these
  clusters: Tr ad X^8 = 624 A^4 = 9984, 50544, 159744. With the place added this fails (X is no longer root-like).
  For the closed four the reason is by hand (four commuting sl2: X ~ the Cartan element 2h); for d it is the 3 x 3
  matrix with eigenvalues 0, +-sqrt2.

**3. Invariant traces.**
- E8, degree 4 and 6: Tr ad X^4 = (Tr ad X^2)^2/100, Tr ad X^6 = (Tr ad X^2)^3/7200 (six random elements and every
  cluster). The symmetrised four-trace on (e_a, e_-a, e_b, e_-b) is 288 summed over orderings (12 = 288/4!) for an
  orthogonal pair of the four and for a linked pair alike. The connected four-trace is ZERO on every set: it is not
  'non-zero exactly on closed fours'. The six-trace (e_p, e_p', e_n, e_n', e_-h, e_-h) is 0 in E8's adjoint.
- The three eights. The 216 roots outside the four's D4: 24 orthogonal (the other D4) and three blocks of 64 = 8 (x) 8,
  one for each way of PAIRING the four members: (pp')(nn'), (pn)(p'n'), (pn')(p'n). Triality of the D4 permutes the
  three pairings. Symmetrised four-traces per eight (1/4! sum over orderings, 1/8 for the copies):

      (e_p, e_-p, e_p', e_-p')                 (1, 0, 0)        traceless part (2/3, -1/3, -1/3)
      (e_p, e_-p, e_n, e_-n)                   (0, 1, 0)
      (e_p, e_-p, e_n', e_-n')                 (0, 0, 1)
      one root (e_p, e_-p, e_p, e_-p)          (2/3, 2/3, 2/3)  traceless 0
      through the place (e_p, e_(h-p), e_-p', e_-(h-p'))   (2/3, -1/3, -1/3): mean 0, no Killing pairing: purely connected
      four against complement (e_p, e_p', e_-(h-n), e_-(h-n'))   (-2/3, 1/3, 1/3)
      (e_p, e_-p, e_h, e_-h)                   (1/3, 1/3, 1/3)

  So the Pfaffian-type invariants (the traceless part over the three eights; two independent ones) are non-zero on a
  PAIR of members (they say which pairing the pair belongs to) and on the place-mediated terms; on the closed four as
  a whole, Tr_8 X^4 = (64, 64, 64) and with the place (100, 100, 100): traceless part ZERO. On the re-paired state
  (two mass triangles) (128, 32, 32): non-zero. Sum of the three eights' quartic is a Killing square (D4's adjoint
  has no quartic of its own: N - 8 = 0).
- Degree 6 in D4: the symmetrised six-trace of the closed four with its place twice is 1/15 in each eight and -8/5 in
  D4's adjoint: the place-mediated invariant exists in D4 and is not zero; in E8 it is zero.
- Degree 8, E8's first primitive degree: the multilinear coefficient T8 of (e_a, e_-a: a in S) in Tr(ad X^8):

      closed four                      40320 = 8!     (2520 x 16: the 16 half sums, the only roots charged under all four)
      four orthogonal roots, no half sum a root        0
      other fours 2p + 2n              8064 .. 18048  (D4 classes 8448, 12672, 14976; A4 10368, 11904; A3 18048)

  Among orthogonal fours the eighth trace is non-zero EXACTLY on closed fours, and the closed four has the largest
  value of all fours of nucleon roots (2.2 times the next). This is the one four-body quantity found that singles the
  closed four out. It has no analogue for two or three bodies of the same kind (degree 4 and 6 are Killing powers),
  so it gives no ratio to d and t.

## GUIDE (measured from registry/data/iaea_ground_states.csv with run 2162's loader: B = 2.2246, 8.4818, 28.2957,
27.5607 (He-5), 56.4995 (Be-8) MeV; ratios to d: 3.813, 12.720, 12.389, 25.398; nothing fitted)

    quantity                                         d      t     He-4     t/d   (dev)     He-4/d  (dev)    He-5/d   Be-8/d
    1a  -E_min, all of E8                            30     42     58      1.400 (-63%)    1.933 (-85%)     2.333    3.800
    1b  nucleon roots only                            6      9     10      1.500 (-61%)    1.667 (-87%)     2.167      -
    1b  with places, opposites, Cartan                8   12.27  15.88     1.534 (-60%)    1.985 (-84%)       -        -
    2   W2, no place / with place                  6 / 8  12 / 16  8 / 12  2.000           1.333 / 1.5      3 / 2.9  8 / 7
    2   W4, no place                                 36     90     32      2.500 (-34%)    0.889 (-93%)     4.667   21.33
    2   W4, with place                               72    206     84      2.861 (-25%)    1.167 (-91%)     3.583   13.67
    2   W4 at the place(s)                           36    122     84      3.389 (-11%)    2.333 (-82%)     5.250   15.83
    3   Tr ad X^8 = 624 A^4                        9984  50544  159744     5.063 (+33%)   16.000 (+26%)    39.06   256
    3   -I8 with place (one root removed)         10368  69120  69120      6.667 (+75%)    6.667 (-48%)    32.0    209
    3   any invariant of degree k                  2^(k/2) 3^(k/2) 4^(k/2):  k = 6: 3.375, 8 (-11%, -37%); k = 8: 5.06, 16
        (a degree 7, which E8 does not have, would give 4.13, 11.31: +8%, -11%; shown only to place the data between 6 and 8)

NOTHING is within 10 per cent on both ratios. The two-body Casimir cannot reach 12.72 at all (bound A = 4). The
homogeneous invariants would need degree 6.6 for the triton and 7.3 for helium-4: no one degree. T8 singles out the
closed four but has no d or t to compare with.

## READING (kept apart)
- In the eyes of every invariant of E8 a deuteron, a triton and a closed four are one root made sqrt(A) times larger.
  An invariant cannot tell 'four nucleons closed at a place' from 'one nucleon, twice the amplitude'. The measured
  ratios therefore ask for a term that is NOT an invariant function of the members alone: something that knows a
  frame (the place as a distinguished member, the tick's own Cartan, the modem's projection), or a count of states
  (multiplicities), or a dynamics with a range. With the place put in as a member the invariants do separate the
  clusters (I8: 1 : 6.67 : 6.67), though not at the measured values.
- The closed four is the triality-neutral configuration: each pair of its members picks one of the three eights, the
  four holds all three pairings equally, and the Pfaffian-type invariants vanish on it. 'Closed' in a third sense.
- 'No fifth' appears a second time, independent of exchange (CRY-1899): at the place a fifth raises the Casimir's
  lowest value. It is a statement about a weight (norm 14 against 8), not about a mechanism.

## Predictions: held and FAILED
Held: the spectrum values -30, -42, -58 and 1 : 1.4 : 1.933; the bound A; D4's -10 and -6; the closed four not an
eigenvector, with some weight on the lowest value (0.1385); E8's four- and six-traces Killing powers, so the connected
four-trace zero on every set; D4's quartics in the three eights, non-zero on the place-mediated terms; T8 non-zero on
closed fours, zero on open orthogonal fours, non-zero on non-orthogonal fours; nothing within 5 per cent on both.
**FAILED**: (1) 'no exact no-fifth from this operator: every fifth gains': FALSE for a fifth at the place (-57 > -58;
compressed -8 > -10); true only for the fifth elsewhere. The first pass asserted it as a check and failed
(`out_first_pass.txt`); reworded. (2) 'W2 ratios of order 1 : 2 : 2': it is 1 : 2 : 1.33; 'with the place the closed
four gains most': no, the triton does (W4 206 against 84). (3) 'the factor 2^2 in one term of W4': not found in W4;
the 2 is in the Casimir's matrix element instead. (4) guess 'nucleon-only He-4/d between 2 and 4': 1.667.
(5) guess for the D4 dimension 1500 to 3000: 1120.
Did not know, now known: X_S root-like (not predicted; found from I8 = 0 in the first pass, then checked as a matrix
identity); the three eights are the three pairings; T8 = 8!; the six-trace -8/5; the eight-state block.
Slips: first pass printed an empty |mu|^2 column and a 300-value spectrum of the third compression; table columns for
missing He-5, Be-8 misprinted. A dead line calling a shift-invert solver removed. The table row 'degree 7' is a guide
only (E8 has no invariant of degree 7).

## Limits
- Eigenvalues are floats checked against the exact Casimir values; multiplicities are counts of floats within 1e-6.
  E8 at A = 4: only the six lowest and three highest values (sparse); the full spectrum there not computed.
- A = 5, 6 and two fours in the full space: by the formula, not by an explicit matrix.
- X_S uses equal real amplitudes; for linearly independent members phases can be removed by the Cartan torus, for
  five and more members (dependent roots) they were not varied. W3's sign is the place's sign.
- T8 for the classes of fours: up to three members of each class (one class gave two values, 8064 and 11904).
- The compression to chosen root vectors is not an invariant operation; its numbers depend on the set allowed.
- The primitive invariant of degree 8 itself (Tr ad X^8 minus a multiple of the Killing fourth power) is fixed only up
  to that multiple; statements here are about T8 and about differences between sets, which do not depend on it.
- Published (from memory, not opened): E8's invariant degrees 2, 8, 12, .., Tr ad X^4 = (Tr ad X^2)^2/100 (Okubo),
  E8 over D4 x D4 with (8,8) three times and triality: textbook. Nothing here is new mathematics. No hostile read.

## New relative to which record
CRY-1898 (its open point): done: the Casimir's spectrum on four adjoints; the closed four's place in it; the bound.
CRY-1888 (two re-pairings add): now the matrix element 2 = 1 + 1 of sum Omega_ij between the four and a re-paired state.
CRY-1899 ('no fifth' as exchange): a second form, on the weight: the fifth at the place raises the lowest value.
New outright: the clusters are one root scaled by sqrt(A) (all invariants blind); the three eights as the three
pairings and the closed four triality-neutral; T8 = 8! exactly on closed fours; D4's six-trace with the place.

Next computation: the closed four with its place as a member is no longer root-like; classify the element
X_F + z (e_h - e_-h) (its orbit as z varies, and which z the tick's frame fixes), since that is where an invariant
first tells a four from a single root.
