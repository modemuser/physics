# Run 2244: taking out the one i (CRY-857)



## Searched first

`registry.py find` and `seen.py` with: one i, shared i, real quantum, Renou, quaternionic, CRY-857, CRY-854.
What is there already:
- CRY-857 (put-in, 2 Dec): one i for all walkers; independent pairs combine over C.
- CRY-854 (run 1790): Renou functional. Records as written (real Bell measurement) 4 + 2 sqrt2 = 6.828;
  one i per walker from the other hand's spin 4 sqrt2 = 5.657; one i per walker, each source in its own agreeing
  sector 4 sqrt3 = 6.928 (lower bound); one central i: 6 sqrt2. Published real bound 7.66 cited from memory.
- CRY-866 (second read): 6 sqrt2 is the quantum maximum (sum of squares); real bounds confirmed; 7.6605 cited.
- CRY-860 / CRY-874 (Lean): the one i made definite as the quarter turn of time J = A(-A^2)^{-1/2} of the one step.
- CRY-875 (Lean): Bell on the light band; puts in CRY-857 for the complex tensor product.
- CRY-1043, CRY-1056, CRY-1071, CRY-1090, CRY-1095, CRY-1131: the tick's own J is i sign(sin 2 pi k/60), not a
  scalar; the two walkers' units agree only on P_eq = (1 - J1 J2)/2, value 6 sqrt2 there, at most 4 sqrt3 elsewhere;
  local meetings leak out of the one-sign sector.
- CRY-724: the mass law (Dirac dispersion) needs only a real K with K^2 = -1, K U K^-1 = U^-1; no commuting i.
- CRY-2029 (B): no-signalling holds over the reals without the one i.
- CRY-2037 (H): without the one i, P3's real difference gives E = -a1 b1 - a3 b3 (y dead); the one-i half gives -a.b,
  the conjugate half -a1 b1 + a2 b2 - a3 b3.
- CRY-2062: Born's (iv) by envariance, phases diag(u, 1), u in U_1(Q(zeta8)), made with the one i.
- CRY-2064: the dictionary chi = (sqrt omega, sqrt alpha) rests on chi in C^2 with its i (per chronon).
- CRY-1186: the exchange sign lives in the many-walker Fock space of CRY-857.
- H-012 in notes/HOLLOW-DIAMONDS.md: dispute Hoffreumon and Woods (2026) "cannot be falsified" with another composition.

New here relative to these: one place that lists every meaning of "removed", the per-pair-i model's network value
by see-saw against Renou's Theorem 3 (7.6605), the quaternionic composite as a real algebra, Born's envariance by
sector, and the experiments' numbers checked at source.

## Meanings the structure offers (none invented)

(a0) one i per pair: each source's two chronons agree (I_A = I_B on the pair, CRY-785's identification inside one
     pair), independent pairs combine over R (no identification between sources).
(a1) one i per walker, none shared even inside a pair: the pair lives in R^4 (x)_R R^4 = agree sector (+) conjugate
     sector; P3's real difference is the state (CRY-2037 H).
(a2) the tick's own i per walker, J = i sign(sin 2 pi k / 60) (CRY-1043): not a scalar; already computed there.
(b)  no chosen i at all: the chronon a quaternion line, readings must commute with all of H acting as scalars.

## Predictions (written before running)

P1. Every meaning above combines independent sources over R, so each is a sub-theory of real quantum theory in
    Renou's sense and T <= 7.6605 (their Theorem 3). See-saw for (a0): between 4 sqrt3 = 6.928 and 7.6605.
P2. Chen et al. (8.09(1), 43 sd above 7.66, checked at source) excludes every meaning; Li et al. (> 4.5 sd) too.
P3. Bell inside one pair: (a0) keeps -a.b exactly; (a1) gives the sector mixture -a1 b1 - a3 b3; CHSH 2 sqrt2 kept in
    both (x-z plane).
P4. Born (CRY-2062): envariance holds inside each definite sector (counter-phase u in the agree sector, conj u in the
    conjugate one), fails on a superposition of the two sectors (rho_A not invariant under the phase).
P5. Dirac/Weyl dispersion: unchanged, single walker, real K suffices.
P6. (b): a lone chronon has no nontrivial reading; the pair's readings form M_4(R) (real); network capped as P1.

## Sources checked (at source, 10 Dec)

- Renou et al., arXiv:2101.10873 (PDF text): T(P-bar) = 6 sqrt2 = 8.4852 in complex QT; Theorem 3: for real states and
  real measurements on real Hilbert spaces of any dimension, T <= 7.6605 (NPA-type relaxation, numerical; "it remains
  open whether this upper bound is tight"). Robust: holds with shared randomness.
- Chen et al., PRL 128, 040403 (2022), arXiv:2103.08123 (PDF text): superconducting qubits; "the obtained game score
  ... is 8.09(1) ... 43 standard deviations above the upper bound of the score (7.66)".
- Li et al., PRL 128, 040402 (2022), arXiv:2111.15128 (abstract only; the PDF was too large to fetch): photonic, two
  independent EPR sources, "violate the constraints of real quantum theory by over 4.5 standard deviations". The
  measured T was not retrieved.
- Not checked: Wu et al. 2022 (strict locality); Hoffreumon and Woods (2026), cited in H-012 from snippets, who argue a
  real theory with another composition rule escapes.

## Results (run.py -> out.txt; checkD2.py -> outD2.txt)

A (exact). R^4 (x)_R R^4 = agree sector (I x 1 = 1 x I, rank 8, = C^2 (x)_C C^2) + conjugate sector (rank 8); the
  C-linear readings keep each sector.
B (exact). P3's difference D = 1 (x) j - j (x) 1 has weight 1 in each sector. Agree: E = -a.b; conjugate:
  E = -a1 b1 + a2 b2 - a3 b3 (a mirror at one end); both (no identification): E = -a1 b1 - a3 b3 (y dead). CHSH maximum
  2 sqrt2 in all three (Horodecki, exact). Reproduces CRY-2037 (H); new: the CHSH maxima.
C (see-saw, digits, lower bounds). complex (one i) 8.485281 = 6 sqrt2; rebits 6.828427 = 4 + 2 sqrt2; (a0) one i per
  pair, sources combined over R, Alice/Charlie C-linear, Bob any real equal-rank projective measurement: 6.928203 =
  4 sqrt3 (30 starts); (a1) no identification inside a pair either: 6.928203 (30 starts). Upper bound for every one of
  these: 7.6605 (Renou Thm 3; each is a real model: real spaces, real measurements, real tensor product). Measured
  8.09(1). So every meaning of "no one i" is excluded by Chen et al. at 43 sd (by 8.09 - 7.66 = 0.43 = 43 x 0.01).
D (exact). CRY-2034's pair and the singlet: in either definite sector rho_A is blind to diag(u, 1), u = (-1 + 2 sqrt2 i)/3,
  and a far real map undoes it (diag(u, 1) on B in the agree sector, diag(conj u, 1) in the conjugate one; conj u is
  in U_1(Q(zeta8)) too, so CRY-2062's meeting makes it). On a superposition of the two sectors (P3's real difference is
  one) the full real rho_A sees the phase and no far real map undoes it: the envariance route fails. But the C-linear
  part (rho_A - I rho_A I)/2, all that C-linear readings see, is blind to the phase in every case tried. So Born's (iv)
  as a conclusion survives with per-chronon C-linear readings; CRY-2062's derivation needs a definite sector per pair.
E (exact). One walker, real form: K^2 = -1, K U K^-1 = U^-1, W = (cos m - sin m K) U orthogonal, W + W^-1 = 2 cos m cos k,
  char poly (lambda^2 - 2 lambda cos m cos k + 1)^2: Dirac's dispersion needs no shared i (CRY-724 restated exactly).
F (exact). No chosen i (all of L_i, L_j, L_k scalars): a lone chronon's symmetric H-linear readings are real multiples
  of 1 (no reading at all); the pair's algebra span{R_p x R_q} has dimension 16, holds a rank-4 symmetric idempotent,
  so it is M_4(R) (not M_2(H)); 10 symmetric generators: the pair is a real 4-level system. By hand: with readings
  that are scalars at Alice, T <= 6 (each CHSH-type bracket <= 2); with quaternionic parties of any size the composite
  is real, T <= 7.6605. Excluded likewise.

## Predictions against results
P1 held (4 sqrt3 found, below 7.6605; the see-saw did not get above CRY-854's 4 sqrt3). P2 held for Chen (43 sd checked
at source); Li's value not retrieved (> 4.5 sd from the abstract). P3 held. P4 held for the envariance route; the
extra finding is that the C-linear chances stay blind on cross-sector states anyway. P5 held. P6 held.

## Slips
- First run: the C-linear sign function by real eigh lost C-linearity at zero eigenvalues (assertion caught it);
  replaced by the sign computed on C^2.
- The singlet's far undo prints "diag(?, 1)": its matching line is swapped, the undo is diag(1, u)-type; not a failure.

## Limits
- See-saw values are lower bounds; Bob's measurement equal-rank projective; dimension 4 per chronon only.
- 7.6605 is Renou's numerical relaxation bound, cited, not re-derived.
- Born: two states and their sector mixtures, not a theorem for all states.
- The exchange sign in a real Fock space (CRY-1186) and the light-band Bell file (CRY-875) were not recomputed.
- A different composition rule (not the real tensor product) is not one the records offer; not treated.
