# Run 2219: predictions (written before run.py was run)

10 Dec 2026. Asked through the measurement discussion: can meetings with a reading
supply the far turns that run 2218 found missing (CRY-2034: 4,329 of 29,330 rank-2 groups of two chronons split
under the machine's far turns U2(R), R = Z[zeta8, 1/2]; joining turns have odd denominators, 52 primes from 3 to
105,913, none = 7 mod 8)?

## Searched first
`registry.py find`: Z0L (CRY-2029, CRY-2030, CRY-2031, CRY-2034), "repeat until success", "postselection heralded",
"ancilla reading far", "norm equation prime": nothing beyond those. `seen.py`: "repeat until success", "Paetznick",
"hermitian lattice overlattice": nothing; "7 mod 8": only run 2218 (BOXES, CRY-2034). The brief's own search found
'ancilla' only in CRY-115/CRY-429 (old reversible-gate records). Two things on the map bear on this directly:
- CRY-2034 says "a far ancilla does not help": a far UNITARY W with W(b x e) = (Vb) x e' cannot give V. That is the
  case without a reading; here the reading is the new ingredient.
- CRY-2029 (C): "a far reading kept and conditioned on steers" (on the singlet rho_A goes to a projector), and
  QUA-089 closes that route. So the protocol must be checked against QUA-089: its reading must write nothing of
  the pair.

## The protocol (stated before computing)
B is the far chronon, E a fresh ancilla chronon at B in its start state |0>. A meeting of B and E is a unitary W on
their 4 joint lines (b, e) made of the machine's own operations (run 2212/2218: H on any two joint lines, swaps,
the phases i and zeta8 on one line). Then E is read. With Kraus blocks M_m = (1 x <m|) W (1 x |0>):
  W = [[M, -conj(n) I], [n I, M^+]]   (block rows/cols = E's line 0, 1),
  M = c V / sqrt2^k, c real in Z[sqrt2] with c V integral, n in R with n conj(n) = 1 - c^2/2^k.
W is unitary for any such c, n (by hand: the columns are orthonormal because M^+M = MM^+ = p I, p = c^2/2^k).
Outcome 0 ("success"): B gets V exactly, with the branch sqrt(p) (1 x V) psi, so the normalised post-reading state is
the reached state phi itself (no phase outside the machine, because c is real). Outcome 1 ("failure"): B gets n I,
i.e. nothing happens to B: the failure turn is the identity, trivially undone; meet a fresh ancilla and repeat.
Success chance per attempt p = c^2 / 2^k, expected number of meetings 1/p.

## Predictions
- **P1 (a, the 3).** V3 = diag((-1 + 2i sqrt2)/3, 1) = diag(pi/conj(pi), 1), pi = 1 + i sqrt2 (pi^2 = -1 + 2i sqrt2,
  pi conj(pi) = 3). With real c = 3: 2^k - 9 must be a norm n conj(n) from Z[zeta8]; 2^k - 9 = 7 mod 8 for k >= 3,
  so k = 4 (7) and k = 5 (23) fail (the inert primes above 7 and 23 to odd power) and k = 6 (55 = 5 x 11) works:
  predicted p = 9/64, 64/9 = 7.1 meetings on average. With a complex c = conj(pi) (phase pi/|pi| left on the state,
  not one of the machine's phases) p = 3/4, n = 1/2, and the meeting is controlled by B: on B's line b, E is turned
  by [[a_b, -1/2], [1/2, conj(a_b)]], a_0 = (1 + i sqrt2)/2, a_1 = (1 - i sqrt2)/2. Both W are predicted to be words
  in the machine's gates (exact column reduction on 4 lines, checked, not cited).
- **P2 (a, the other 51 primes).** For every prime p of 2218's list there is a transition V in the split groups
  with p in its denominator; each is realised exactly by the protocol for some k; success chance p = c^2/2^k
  falls with the prime (roughly 1/p^2 for a denominator p with real c, 1/p for the complex choice).
- **P3 (b).** The joining turns needed are integral at every prime above p = 7 mod 8. By hand: at a prime Q above
  p = 7 mod 8, Q = conj(Q) (inert over Q(sqrt2)); the lattice L spanned by B's relative states (rows of Psi) has
  L#/L cyclic (its Gram matrix is rho_A, trace 1, primitive), so L has at most one unimodular overlattice, and V must
  carry O^2 to O^2. At a split pair q != conj(q) (p = 1, 3, 5 mod 8) L#/L has several self-dual submodules and V can
  be non-integral. So the 7-mod-8 gap of 2218 is a theorem about what is NEEDED. But the protocol itself REACHES
  denominators 7 too: V7 = [[6 + 3i, -2], [2, 6 - 3i]]/7 (49 = 45 + 4) is unitary over Q(i); c = 7, 2^6 - 49 = 15 =
  3 x 5 a norm, p = 49/64. So the brief's prediction "reachable = exactly the primes not 7 mod 8" will FAIL as a
  statement about reach; it HOLDS for (i) the joiners of reached states, (ii) one-line phase turns diag(u, 1)
  (u = z/conj(z) by Hilbert 90 needs q != conj(q)). 7 mod 8 returns as the obstruction of the norm equation for n
  (inert primes to odd power), which is why some k fail.
- **P4 (c).** All 4,329 split groups join into one orbit each once the protocol's turns are allowed (every
  transition V realised, computed). With only the meeting and one reading (no repetition) the Z0L argument already
  closes: (1 - p) p_A(psi) + p p_A(phi) = p_A(psi) forces p_A(phi) = p_A(psi) whenever p > 0.
- **P5 (QUA-089).** In each branch m, rho_A is unchanged exactly (M_m^+ M_m = p_m I), stronger than no-signalling
  (which needs only the average); the reading's outcome chance p_m is the same for every state of the pair: the
  far reading writes nothing of the pair, so it is consistent with QUA-089, unlike the steering reading of
  CRY-2029 (C). Checked exactly on every realised instance.
- **P6 (put-ins).** Not postselection: no branch is discarded; failure leaves B as it was. What is put in: (i) a fresh
  ancilla chronon at B in the start state, (ii) the normalised branch is the post-reading state (the state update
  that goes with a reading), (iii) for the deterministic repeat only: acting on the mark (stop on success),
  (iv) QUA-089 read as covering readings at B that write nothing of the pair. Z0L then follows from Z0 + QUA-089
  (so read) + counting, with no continuum. The continuum stays needed for Z4 / the Galois twist (CRY-2030).

## Limits foreseen
B one chronon; reach capped at depth 7 as in 2218 (rebuilt identically); the protocol's W is one meeting of two
chronons on 4 joint lines; synthesis is a greedy column reduction (if it fails on some W, that is reported, not
hidden). The quaternion-algebra argument that a norm equation is always solvable for some k is from memory.
