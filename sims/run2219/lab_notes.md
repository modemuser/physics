# Run 2219: far turns from a meeting with a reading supply the joiners run 2218 found missing; Z0L without the continuum

10 Dec 2026. Asked through the measurement discussion: can a meeting with a reading
supply the far turns that run 2218 (CRY-2034) found missing? Exact integer arithmetic in Z[zeta8] and Z[sqrt2],
Fractions in Q(zeta8). One round, 227 s, 172 MB. Files: predictions.md (written first), run.py, out.txt,
results.json, progress.log, draft_record.json. No .lean file; nothing outside this folder touched.

## Searched first
`registry.py find`: Z0L (CRY-2029, 2030, 2031, 2034); "repeat until success", "postselection heralded", "ancilla
reading far", "norm equation prime": nothing. `seen.py`: "repeat until success", "Paetznick", "hermitian lattice
overlattice": nothing; "7 mod 8": only run 2218. Two records bear on it directly: CRY-2034 ("a far ancilla does not
help": true for a far UNITARY with no reading, which this run keeps) and CRY-2029 (C) (a far reading kept and
conditioned on steers; QUA-089 closes that route), so the protocol had to be checked against QUA-089.

## The protocol
B the far chronon, E a fresh ancilla chronon at B in the start state |0>. The meeting is one unitary W on the 4
joint lines of B and E (index 2e + b), then E is read. For a target far turn $V\in U_2(\mathbb Q(\zeta_8))$:
$$W=\begin{pmatrix} M & -\bar n\,I\\ n\,I & M^\dagger\end{pmatrix},\qquad M=\frac{c}{\sqrt2^{\,k}}\,V,\qquad n\bar n = 1-\frac{c^2}{2^k},$$
c real in $\mathbb Z[\sqrt2]$ with $cV$ integral, $n\in R=\mathbb Z[\zeta_8,\tfrac12]$. W is unitary for any such c, n
(by hand: $M^\dagger M = MM^\dagger = pI$, $p = c^2/2^k$, so the two block columns are orthonormal). Reading E:
- outcome 0: branch $(1\otimes M)\psi\otimes|0\rangle = \tfrac{c}{\sqrt2^k}\,(1\otimes V)\psi\otimes|0\rangle$; normalised it is the target state itself
  (c real, so no phase outside the machine's);
- outcome 1: branch $n\,\psi\otimes|1\rangle$: B is not touched. The failure turn is the identity; meet a fresh E and repeat.
Success chance per meeting (Born, used only to report cost) $p = c^2/2^k$, expected meetings $1/p$.
c is the smallest real denominator-clearer $c_0$ times a unit $\lambda^m$ ($\lambda = 1+\sqrt2$, m in -8..8); the run takes
the largest p over m and k for which $2^k - c^2$ is a norm. Every W is reduced exactly to the machine's gates on
4 lines (two-level H, swaps, zeta8 on one line) by a column reduction, and rebuilt from the word and compared.

## Results (computed exactly unless marked by hand)

**(a) The denominator-3 turn.** $V_3 = \mathrm{diag}\big(\tfrac{-1+2i\sqrt2}{3},1\big) = \mathrm{diag}(\pi/\bar\pi, 1)$, $\pi = 1+i\sqrt2$, $\pi^2 = -1+2i\sqrt2$,
$\pi\bar\pi = 3$; it is the unique joiner of 2218's pair $\tfrac{1-i\sqrt2}{2}|00\rangle+\tfrac12|11\rangle$ and its conjugate (checked).
- Real c = 3: $2^k - 9$ = 7 (k = 4), 23 (k = 5), 119 = 7 x 17 (k = 7) are not norms (inert prime above 7 or 23 to odd
  power); k = 6 gives 55 = 5 x 11, $n = 6 - 3\zeta - 3\zeta^2 - \zeta^3$: **p = 9/64, 7.11 meetings**, as predicted.
- With the unit: $c = 3\lambda^3 = 21 + 15\sqrt2$, k = 11: **p = (891 + 630 sqrt2)/2^11 = 0.870, 1.149 meetings**; W a word
  of 42 H, 84 eighth turns, 1 swap; the success branch is $(c/\sqrt2^k)\,\varphi$ exactly; $\rho_A$ of branch 0 is $p\rho_A$,
  of branch 1 is $(1-p)\rho_A$, exactly.
- Complex $c = \bar\pi$: $M = \mathrm{diag}(\pi,\bar\pi)/2$, $n = 1/2$, **p = 3/4, 4/3 meetings**, word 6 H, 32 eighth turns. It is a
  turn of E controlled by B's line: $\begin{pmatrix}a_b & -1/2\\ 1/2 & \bar a_b\end{pmatrix}$, $a_0 = \tfrac{1+i\sqrt2}{2}$, $a_1=\bar a_0$. It leaves the phase
  $\bar\pi/\sqrt3$ on the state (not one of the machine's $\zeta^j$), so the real-c protocol is the one used below.

**(a) All 52 primes, (c) all split groups.** The 4,329 split groups of T1b were rebuilt with 2218's code and
parameters (250,006 states, same 4,329, orbit counts 2: 4,094, 3: 164, 4: 71). Every transition between orbit
representatives, 4,635 of them, was realised: W unitary over R, a word in the gates (mean 39 H, 84 eighth turns,
1.8 swaps), success branch = the target state, branches' $\rho_A$ as above: **4,635 of 4,635, 0 failures**. So
**all 4,329 split groups join into one orbit each** under U2(R) plus the protocol's turns. All 52 odd primes of
2218 occur in these transitions (34 = 1, 7 = 3, 11 = 5 mod 8; none 7). Success chance per meeting: min 0.10,
median 0.83, max 0.994; expected meetings median 1.21, max 9.9. Per prime the best p ranges 0.18 (109) to 0.99
(193; 3 and 5 together at 0.99); 105,913: p = 0.843, k = 28. With the plain choice (m = 0) p scatters from
8e-9 to 0.92 and 87 transitions find no k within 14 steps; the unit $\lambda^m$ is what makes p high, at the cost of
longer words ($p\,\sigma(p) = N(c_0)^2/4^k$ is fixed by k, the unit moves weight between the two embeddings).
The norm equation rejected candidates only for inert primes above p = 7 mod 8 to odd power (7: 10,324 times, 23,
47, 31, 2551, ... up to 231,986,905,399): 7 mod 8 returns as the obstruction of the completion.

**(b) Which primes.**
- b1, one-line phases $\mathrm{diag}(Q/\bar Q, 1)$, odd p < 120: realised for every p not 7 mod 8 (real c and complex c;
  complex c gives p 0.52 to 0.97). For p = 7, 23, 31, 47, 71, 79, 103 the prime above is real and self-conjugate,
  $\pi/\bar\pi = 1$: no phase with that denominator exists (computed; by hand: $u\bar u = 1$ gives $u = z/\bar z$, Hilbert 90,
  and $v_Q(z/\bar z) = 0$ when $Q = \bar Q$).
- b2, SU(2) turns with a 7-mod-8 denominator, $V = \tfrac1p\begin{pmatrix}x+iy & -(z-iw)\\ z+iw & x-iy\end{pmatrix}$, $x^2+y^2+z^2+w^2 = p^2$:
  p = 7 ((3, 2, 0, 6), protocol p = 0.863), 23, 31, 47, 71, 79, 103: **all realised**. The protocol REACHES denominators
  7 mod 8.
- b3, by hand (the lattice argument): the joiners NEEDED never have them. Let Q be a prime above p = 7 mod 8;
  $Q=\bar Q$, unramified, O the local ring. The rows $\beta_a$ of $\Psi$ (B's relative states) span a lattice $L\subset O^2$ with
  Gram matrix $\rho_A$; $\mathrm{tr}\,\rho_A = 1$, so the Gram matrix is primitive and $L^\#/L\cong O/(\det\rho_A)$ is cyclic. A
  cyclic module over a DVR has one submodule of each length, so L has at most one unimodular overlattice. $O^2$
  and $V(O^2)$ are both unimodular overlattices of $L' = VL$ (rows of $\Phi$), hence $V(O^2) = O^2$: V is integral at Q.
  At a split pair $q\ne\bar q$ (p = 1, 3, 5 mod 8) the form pairs the q-part with the $\bar q$-part and $L^\#/L$ has several
  self-dual submodules, so V can be non-integral (it is, 52 primes). This is why 2218 saw no 7 mod 8 (stated for
  dim B = rank = 2).

**QUA-089 and no signalling (exact, all 4,635 + examples).** In each branch m the state is a far turn of $\psi$ times a
constant independent of $\psi$ ($M_m = \sqrt{p_m}\,U_m$), so $\rho_A$ given each outcome equals $\rho_A$ before: stronger than
no signalling, which needs only $\sum_m \mathrm{tr}_B(M_m\psi\psi^\dagger M_m^\dagger) = \rho_A$. The outcome chance $\|(1\otimes M_m)\psi\|^2 = p_m$
is the same for every state of the pair: the reading at B writes nothing of the pair. That is the line between this
reading and the steering reading of CRY-2029 (C), whose blocks are not proportional to unitaries.

**Z0L without the continuum (by hand).** One meeting and one reading suffice for the argument, no repetition:
$$p_A(\psi) \overset{\text{QUA-089}}{=} (1-p)\,p_A(\psi\otimes|1\rangle) + p\,p_A(\varphi\otimes|0\rangle) = (1-p)\,p_A(\psi) + p\,p_A(\varphi),$$
the first step being invariance of A's chance under B's meeting and reading plus additivity of shares over B's
outcome (counting, CRY-2028), the second X on E (a far machine turn). Hence $p_A(\varphi) = p_A(\psi)$ whenever p > 0. Only
$p > 0$ is used, not its value; under the Galois-twisted chance of CRY-2030 the success chance is $\sigma(p)$, also > 0
(required: $2^k - c^2$ totally positive), so the step holds for every chance in that family. With 2218's rank-1 and
B-trivial proofs: **Z0L follows from Z0, QUA-089 (read as covering readings at B that write nothing of the pair),
counting and the state update, for every pair of two-chronon states over R whose joiner the protocol realises (all
4,329 reached split groups).** The continuum is then needed only for Z4 / the Galois twist (CRY-2030), in its
minimal form (continuity at one point), not in 2218's full "continuous in psi".

**Is it postselection? What is put in.** No branch is discarded: the failure branch is the untouched state, so the
repeat ends with chance 1 and the machine does V. Put in, counted once each: (i) a fresh chronon at B in the start
state; (ii) the state after a reading is the normalised branch (the update that goes with a reading); (iii) for the
deterministic repeat only, acting on the mark (stop on success); not needed for the Z0L step above; (iv) QUA-089
read as covering a reading at B that writes nothing of the pair (adopted text says "only turn"; this widens it to
turns plus such readings).

## Predictions against results
- P1 held (9/64 with c = 3, k = 6; k = 4, 5 fail at 7, 23; complex c 3/4). Not predicted: the unit raises p to 0.870.
- **P2 failed in part**: every prime realised (held), but "p falls roughly as 1/p^2 (real c)" is wrong: with the
  unit freedom p does not fall with the prime (105,913 at 0.84); even the plain choice scatters (59 at 0.85, 89 near 0).
- **The brief's prediction for (b), "reachable = exactly the primes not 7 mod 8", failed** as a statement about
  reach: the protocol reaches denominators 7, 23, 31, 47, 71, 79, 103 (SU(2) turns). It **holds** for what is needed
  (joiners of states over R, lattice argument, and the data) and for one-line phases (Hilbert 90). This is P3.
- P4, P5 held exactly. P6 is a reading.

## Slips
- First launch crashed in the 7th transition group: float cancellation in $a - b\sqrt2$ for large c (log of 0);
  embeddings recomputed with 120-digit Decimals, whole run repeated.
- Second launch crashed after (c) on sorting the plain-choice p with None entries (87 transitions with no plain k);
  fixed, whole run repeated (deterministic; (c) numbers identical).
- predictions.md wrote "the meeting is controlled by B" for the complex-c W only; the real-c W are general words.

## Limits
- B one chronon, A one chronon; the reach capped at depth 7 (as 2218). Larger B (V not unique) not tested.
- Only representative transitions realised (4,635); other members of an orbit differ by U2(R), so this joins the
  groups, but not every pair's V was built.
- m limited to -8..8 and k to 14 steps above its minimum: 305 transitions took m = 8, so higher p exists.
- That $2^k - c^2$ (or a sum of two norms) is always solvable for some k: computed in every case met (4,635 + 50
  examples), by hand only from memory (the quaternion algebra (-1,-1) over Q(sqrt2) is ramified only at the two
  infinite places, its maximal order of class number one: every totally positive element of Z[sqrt2, 1/2] a sum of
  two norms from R). Not opened.
- The lattice argument is by hand for dim B = 2 = rank. The Z0L step is by hand. Mixed global states, as in 2218,
  not covered.
- References from memory, not opened: Paetznick and Svore 2014 (repeat-until-success), Kliuchnikov, Maslov and
  Mosca 2013, Giles and Selinger 2013 (two-level decomposition over Z[1/sqrt2, i]), Ross and Selinger 2016
  (the norm equation in gridsynth).

## Lead: the primes
Which primes a far turn needs: exactly $p = 2$ and the odd $p\not\equiv 7 \pmod 8$, i.e. the primes that split into a
conjugate pair $q\bar q$ in $\mathbb Q(\zeta_8)$ over $\mathbb Q(\sqrt2)$; equivalently $p = x^2+y^2$ (1 mod 4) or $p = x^2+2y^2$ (1, 3 mod 8).
Each gives a turn by an angle that is no rational part of a turn: $\pi/\bar\pi$. The first two are angles a geometer
knows: $\tfrac{-1+2i\sqrt2}{3}$ has cosine $-1/3$, the **tetrahedral angle** 109.47 degrees (A3, the angle between two
bonds of a tetrahedron); $\tfrac{-3+4i}{5}$ has cosine $-3/5$, the 3-4-5 angle. 7 mod 8 (7, 23, 31, 47, ...) is never
needed, and returns as the only obstruction to the completion's norm equation. In the tower (guides, not results):
the day's primes 2, 3, 5 (30 = 2 x 3 x 5, the hidden period-3 and period-5 clocks of CRY-1829) are all among the
needed ones, and 3 and 5 are the two smallest; 7, the first excluded prime, is also the prime absent from the tick's
normaliser (|N| = 2^5 3 5, CRY-2031: count-keeping relabellings never on 7 places). Whether the tetrahedral angle of
the 3 is the angle of the tower's triangle storey or of the row-of-seven tetrahedron is open; a lead only.

## NEW relative to which records
- **CRY-2034**: its 4,329 split groups all join (4,635 of 4,635 transitions realised); its "a far ancilla does not
  help" holds for far unitaries only, not for a meeting with a reading; its verdict "Z0L needs continuity in psi"
  is replaced: Z0L needs no continuum, given QUA-089 widened to readings that write nothing. Its observation "no
  prime 7 mod 8" is now a theorem (lattice argument) and is shown to be about need, not reach.
- **CRY-2029 (C)**: the far reading that does not steer is characterised: blocks proportional to unitaries, outcome
  chance independent of the pair; such readings are compatible with QUA-089.
- **CRY-2030**: its continuum premise is needed only for Z4 / the twist, in its minimal form; the Z0L step holds for
  the whole twisted family (only p > 0 used).
- **CRY-2028**: its additivity over outcomes is used at B's reading.
- **CRY-2031**: the 7 absent there and the 7 never needed here are noted side by side (lead only).
- **QUA-089**: widened by reading, counted: "the far place writes nothing of the pair" taken to allow a reading at
  B whose record is independent of the pair.

## Lean statement draft (text only)
```lean
/-- The repeat-until-success block: W unitary when M†M = MM† = p•1 and n*conj n = 1 - p. -/
theorem rus_block_unitary (M : Matrix (Fin 2) (Fin 2) ℂ) (n p : ℂ) (hM : Mᴴ * M = p • 1) (hM' : M * Mᴴ = p • 1)
    (hn : n * star n = 1 - p) : (Matrix.fromBlocks M (-(star n) • 1) (n • 1) Mᴴ)ᴴ *
      Matrix.fromBlocks M (-(star n) • 1) (n • 1) Mᴴ = 1
/-- Z0L step: invariance plus additivity over B's outcome and p > 0. -/
theorem z0l_of_reading (pψ pφ : ℝ) (p : ℝ) (hp : 0 < p) (h : pψ = (1 - p) * pψ + p * pφ) : pφ = pψ
```
The lattice lemma (unique unimodular overlattice when the discriminant module is cyclic) has no Mathlib home; a debt.
