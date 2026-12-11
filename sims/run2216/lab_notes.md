# Run 2216: Z4 (monotonicity / continuity) of the Born derivation: the sandwich, the Galois twist, the growing tape

9 Dec 2026. Asked through the measurement discussion: reduce the put-ins of run 2212's Born derivation, one
premise a run. Done before: Z3 by counting (CRY-2028, run 2213), Z2 merged with Z0 into Z0L (CRY-2029, run 2214).
This run: Z4, the premise that carries Born from the dyadic weights (where envariance gives it exactly) to the
weights the events reach only irrationally, (3 +- sqrt5)/8 and 3/8 +- sqrt2/4 (CRY-2027). Exact sympy plus the exact
Z[zeta8, 1/2] class of run 2212; 7 s, 86 MB. Files: predictions.md (written first), run.py, out.txt,
draft_record.json. No .lean file; nothing outside this folder touched.

## Searched first
`registry.py find monotonicity continuity Born`, `find irrational weight growth limit`, `find reals enter continuum
observer angle`; `seen.py monotone continuity chance`, `seen.py Galois twist Born chance`, `seen.py Clifford T dense
Hadamard eighth turn`. Found:
- **CRY-2026 / CRY-2027** (run 2212): Z4 named; the reach theorem (rational weights dyadic; irrational ones in
  Q(sqrt2), Q(sqrt5)); "the dyadics being dense, a monotone p equals alpha everywhere".
- **CRY-2028** (run 2213): Z3 from counting; "a limit on a growing tape for irrational weights ... replaces Z4 by a
  statement about the tape, but does not remove it". **CRY-2029** (run 2214): Z0L.
- **BOT-115** (open question, we 26 Nov): "Where do the reals enter?" This run answers it for the Born rule.
- **BOT-116 / BOT-117** (Lean): a finite box gives fractions only; an irrational mean needs infinitely many states;
  a whole-number rule on the tick count, Nat.sqrt(2(n+1)^2) - Nat.sqrt(2n^2), reaches sqrt2 - 1.
- **BOT-255** (Lean): exact turns of stream means are quarter turns only. **BOT-319**: the golden share is irrational.
- **CRY-1118** (Lean): the 240 roots split into a 600-cell and its Galois conjugate. **WAL-192**: the quarter-turn box
  is Clifford; with an eighth-turn latch no finite order.
- Memory line "angles continuous, stage counted" (1 Dec): the stage is counted; angles are the observer's,
  continuous. A working line, not a record.
Nothing on the map asks whether Born's monotonicity follows from counting, or names a Galois twist of the chance.

## What was tested (predictions.md, Q1 to Q5)
(a) the dyadic sandwich; (a') whether it works on the reached set alone; (b) what must be put in; (c) growing tapes.

## Results

**A. The sandwich: on the continuum, monotonicity is a theorem** (proven by hand; every step checked exactly for
$x = (3+\sqrt5)/8$ and $3/8+\sqrt2/4$, $k = 1..4$). For weight $x$, $n = \lfloor 2^k x\rfloor$, $r = x - n2^{-k}$,
$r'' = 2^{-k} - r$, take
$$\Psi_k=\sum_{j<n}2^{-k/2}|0,0\rangle_{AF}|j\rangle_C|e_j\rangle+\big(\sqrt r\,|0,0\rangle+\sqrt{r''}\,|1,1\rangle\big)|n\rangle_C|e_n\rangle+\sum_{j>n}2^{-k/2}|1,0\rangle_{AF}|j\rangle_C|e_j\rangle .$$
Computed: norm 1; $\rho_A=\mathrm{diag}(x,1-x)$ with off-diagonal exactly 0 (the qubit F is what kills it; without F the
mixed cell leaves $\sqrt{rr''}$); every C-cell has weight $2^{-k}$; the cell swap $U=\sum_j|\pi j\rangle\langle j|\otimes V_j$
(V a Householder reflection inside the 4-dimensional cell, $R^TR=1$ symbolic) is undone by swapping $e_0, e_n$ (and
$e_{n+1}, e_n$). Then
- Z0L: $p_{\Psi_k}(A=0)=p_{\Psi_x}(A=0)$ (same $\rho_A$ as the plain state);
- Z1 + Z0L: every cell $C=j$ has chance $2^{-k}$;
- Z3 (counting; A and C are coarse readings of the joint (A, C) mark): $p(A=0)=\sum_j p(A=0,C=j)$;
- zero weight, zero count: $p(A=0,C=j)=p(C=j)=2^{-k}$ for $j<n$;
- positivity of a share: $0\le p(A=0,C=n)\le p(C=n)=2^{-k}$.
$$\frac{n}{2^k}\le p(A=0)\le\frac{n+1}{2^k}\quad\forall k\qquad\Longrightarrow\qquad p(A=0)=x .$$
(Computed brackets for $(3+\sqrt5)/8 = 0.65451$: [1/2, 1], [1/2, 3/4], [5/8, 3/4], [5/8, 11/16].) No monotonicity or
continuity is used: positivity of a count does the work Z4 did. **But** the auxiliary state has amplitudes $\sqrt r$
with $\sigma(r)<0$ (computed for every k: $\sigma(r) = -0.40 \dots -0.67$), so $\sqrt r$ is in no field the events
reach (by hand: $\tau$ commutes with conjugation, so $\sigma(|z|^2)=|\tau z|^2\ge0$ for every reached amplitude). The
sandwich needs the premises on states the stage never produces.

**B. On the reached set alone, monotonicity does NOT follow: the Galois twist** (computed exactly; by hand in
general). $\tau:\zeta_8\mapsto\zeta_8^3$ ($\sqrt2\mapsto-\sqrt2$, $i\mapsto-i$) is a field automorphism of $\mathbb Q(\zeta_8)$
commuting with complex conjugation ($\tau(H)=-H$, $\tau$(phase $i$) = phase $i^3$, $\tau$(phase $\zeta$) = phase $\zeta^3$).
Define
$$p_\tau(\Psi)(k)=\big|(\tau\Psi)_k\big|^2=\sigma\big(|\Psi_k|^2\big),\qquad p_t=t\,|\Psi_k|^2+(1-t)\,\sigma(|\Psi_k|^2).$$
On every reached state (2 lines depth 12: 2,344 states; 3 lines depth 7: 57,117 states): $|\tau z|^2=\sigma(|z|^2)$,
$\sigma$-weights $\ge0$ and summing to 1, 0 failures. By hand $p_t$ satisfies Z0L (a function of the diagonal of
$\rho_A$; a far turn V goes to the far turn $\tau V$), Z1, Z3, positivity, normalisation, and equals Born on every
rational, hence every dyadic, weight; it is a share of counts as well as Born is. It is Born only at $t=1$:
$$p_\tau\big(\tfrac38+\tfrac{\sqrt2}4\big)=\tfrac38-\tfrac{\sqrt2}4=0.0214\quad(\text{Born }0.7286),\qquad
\text{and }0.5<0.7286\text{ goes to }0.5>0.0214 .$$
In Born order of the 419 reached bundle weights the twisted chance falls at 174 of 418 steps.
Icosians (E8's turns): $\sqrt5\mapsto-\sqrt5$ gives $p_\tau$ = 0.6545 for Born 0.0955 and 0.9045 for 0.3455, etc.; all 120
pass. The conjugate icosians are another group of 120 sharing 24 elements (2T) with the first: E8's 240 roots are
the 600-cell and its Galois conjugate (CRY-1118), so E8 carries both embeddings of $\mathbb Q(\sqrt5)$ (a reading: the
counting on E8 cannot tell the twist from Born). With $\sqrt2$ and $\sqrt5$ together the twists form a group of four
and the valid assignments a simplex of mixtures (by hand).

**C. What must be put in (candidate b)** (computed in digits; by hand). The reached pairs $(w,\sigma w)$ fill the
square: 98 of the 100 cells of a 0.1 grid; within $|w-\tfrac12|<0.05$, $\sigma w$ runs from 0.0005 to 0.9995 (and
similarly near 1/4, 3/4). So $p_t$ for $t<1$ jumps at every point. Positivity alone allows
$t\in[-0.0009, 1.0009]$ on this reach, $[0,1]$ in the limit (for $p(a+b\sqrt2)=a+b\lambda$: $|\lambda|\le\sqrt2$).
Each one of the following alone picks $t=1$:
1. the premises Z0L, Z1 hold on the continuum of amplitudes (then A's sandwich applies), or
2. p is continuous at one point (in the observer's real angle, $x=\sin^2\theta$), or
3. p is monotone (the old Z4).
Positivity, boundedness, additivity, envariance and Born on the dyadics do not. In the angle: on the reached angles
$\tau$ sends the eighth turn $e^{i\pi/4}$ to $e^{3i\pi/4}$, so the twisted chance is Born read at the angle tripled on the
eighth-turn phases: a relabelling of angles that is nowhere continuous.

**D. The growing tape (candidate c)** (computed exactly). Substitution tapes: Fibonacci (a -> ab, b -> a; marks per
letter [0, 0, (0 if a), 1]) and Pell (a -> aab, b -> a; [0,0,0, (0 if a) x 4, 1]):
$$\text{share}\to\tfrac12+\tfrac1{4\varphi}=\tfrac{3+\sqrt5}8,\qquad \text{share}\to\tfrac38+\tfrac12\cdot\tfrac1{\sqrt2}=\tfrac38+\tfrac{\sqrt2}4 ,$$
with error ratio per frame exactly $\lambda_2/\lambda_1=-1/\varphi^2=-0.381966$ and $-(\sqrt2-1)^2=-0.171573$; error
4e-13 at frame 27 (2,056,916 marks) and 3e-22 (2.1e11 marks); zeros minus $Nx$ bounded and shrinking (Pisot). The
Pell tape's letter share is $1/\sqrt2$, the eighth turn's own amplitude. The growth picks the dominant root, so the
limit is $x$ in the observer's embedding; the conjugate $\sigma x$ sits in the decaying mode. Whole-number rules on the
tick count (BOT-117's kind), $c(N)=\lfloor(3N+\mathrm{isqrt}(8N^2))/8\rfloor$, give bits in {0, 1}, share 0.7285530 at
$N=10^6$ and $|c(N)-Nx|<1$; the same rule with $-\mathrm{isqrt}$ gives $\sigma x$ just as well (likewise for $\sqrt5$).
**So the limit exists and equals the weight for the tape built to approach it, but it is not forced**: a tape for
$\sigma x$ is as simple; the substitution or the sign of the root is chosen per weight; and saying that the limit of
shares is the chance of $\Psi_x$ is continuity again (2 above).

## Verdict: is Z4 supplied?
**Reduced, not removed; and shown irreducible on the counted stage.**
- Monotonicity is no longer a premise: given Z0L, Z1, Z3 by counting, positivity of a share and zero-weight-zero-count
  holding for every state of the continuum, $p=x$ for every weight, by the dyadic sandwich (A). (Candidate a: works,
  with the continuum.)
- On the states the events reach (amplitudes in $\mathbb Z[\zeta_8,1/2]$, the icosians' $\mathbb Q(\sqrt5,i)$), no premise
  of runs 2212-2214 can supply it: the Galois twist $p_\tau=\sigma(w)$ and its mixtures satisfy them all and are not
  Born (B). (Candidate a on the reached set: fails, proven.)
- What remains put in, in its smallest form: **the chance is defined on the continuum of amplitudes (the observer's
  real angle), or equivalently it is continuous at one point.** This is exactly where the reals enter (BOT-115): the
  stage is counted and Galois-symmetric; the observer's embedding breaks the symmetry. It is the "angles continuous"
  line made into one stated premise. (Candidate b: this is the put-in.)
- The growing tape gives existence of an irrational chance as a limit of shares (BOT-117's growth), selecting the
  dominant embedding when growth is a Pisot substitution, but the tape is chosen, not forced (D). (Candidate c: partial.)

## Failed predictions
- None of Q1 to Q5 failed. Q3's spread held more strongly than predicted (0.0005 to 0.9995 against "> 0.5").
- Not predicted: the conjugate icosian group shares exactly 24 elements with the original; the Pell tape's letter
  share is 1/sqrt2 itself; positivity on a finite reach allows t slightly outside [0, 1] (-0.0009, 1.0009).

## Slips
- The first draft of the "-isqrt" tick-count rule in section D was garbled (a dead conditional expression); rewritten
  as floor((3N - isqrt(D N^2) - 1)/8) before the first run. Nothing else.
- tau's ring-homomorphism property is checked on 3,000 random pairs, not exhaustively; it is a Galois automorphism by hand.

## Limits
- A's sandwich is checked for k <= 4 and two weights; the bound for all k is by hand.
- A uses Z1 for cell turns with entries sqrt r (not reached); that is the point, and it is what is put in.
- "Zero weight, zero count" (run 2213) is still used; positivity is the share's own.
- The twisted chance's Z0L and Z1 for two-party states are by hand (tau of a unitary is unitary because tau commutes
  with conjugation); the BFS checks single-system states.
- p must exist as a real number at irrational weight. Under run 2213's counting on periodic tapes it does not exist
  at all (rationals only); D shows how growth gives it, not that the machine's growth does.
- Published relatives, from memory, not opened: the Galois conjugate ("sqrt2-conjugation") in exact synthesis of
  Clifford+T (Kliuchnikov, Maslov, Mosca 2013; Ross and Selinger 2016); Clifford+T unitaries are exactly those over
  Z[1/sqrt2, i]; Zurek's own continuity step (PRA 71, 052105, 2005); Gleason needs the continuum and dim >= 3.

## NEW relative to
- **CRY-2026 / CRY-2027**: their "the dyadics being dense, a monotone p equals alpha" is replaced by the sandwich, which
  needs no monotonicity but needs the continuum; and the reach theorem gains its converse: on the reached field every
  premise is Galois-symmetric, so density of dyadics plus the premises cannot fix p (new, proven by counterexample).
- **CRY-2028**: its item 3 ("a limit on a growing tape ... does not remove Z4") made exact: the tape exists (D) but is
  not forced, and its link to the state is continuity.
- **CRY-2029**: Z0L is the premise the sandwich applies on auxiliary states outside the reach.
- **BOT-115**: a concrete answer for the Born rule: the reals enter as the observer's embedding of the stage's field,
  and nowhere earlier is needed.
- **BOT-116 / BOT-117**: used; new: a substitution with Pisot growth reaches the icosian and P3 weights with bounded
  discrepancy, and a tick-count rule reaches the Galois conjugate just as easily.
- **CRY-1118**: E8's two 600-cells as the two embeddings of Q(sqrt5): a reading that E8's counting is twist-symmetric.

## Lean statement draft (text only; for the queue)

```lean
/-! Born's Z4 (run 2216). Rests on: MATH (and the premises of runs 2212-2214 as hypotheses).
Shows: (1) the dyadic sandwich: a chance on all complex states with Z0L, Z1, share-additivity, positivity and
zero-count equals the Born weight; (2) the Galois twist: on states over Q(ζ8) the twisted chance meets every premise
and is not monotone. Does NOT show: that the chance is defined on the continuum (put in). -/

/-- (1) the sandwich, as a real-number lemma. -/
theorem sandwich (x p : ℝ) (h : ∀ k : ℕ, (⌊2 ^ k * x⌋ : ℝ) / 2 ^ k ≤ p ∧ p ≤ (⌊2 ^ k * x⌋ + 1) / 2 ^ k) : p = x

/-- (1') the bracket from the premises (finite, for each k): with `P : EnvChance` on (A × F × C) ⊗ E over ℂ,
`Ψk x k` as in lab_notes, additivity `Z3` and `0 ≤ P.p _ _`, the A = 0 chance lies in [n/2^k, (n+1)/2^k]. -/
theorem bracket (x : ℝ) (hx : 0 < x ∧ x < 1) (k : ℕ) (P : EnvChance _ _) (Z3 : …) (pos : …) :
    (⌊2 ^ k * x⌋ : ℝ) / 2 ^ k ≤ pA P x ∧ pA P x ≤ (⌊2 ^ k * x⌋ + 1) / 2 ^ k

/-- (2) the twist: τ : CyclotomicField 8 ℚ ≃ₐ[ℚ] CyclotomicField 8 ℚ with τ ζ = ζ ^ 3 commutes with conj. -/
theorem tau_conj (z : CyclotomicField 8 ℚ) : τ (star z) = star (τ z)
theorem twisted_weight (z : CyclotomicField 8 ℚ) : τ (z * star z) = (τ z) * star (τ z)
/-- 3/8 + √2/4 and 1/2 are reached; the twisted chance reverses their order. -/
theorem twist_not_monotone : τ' (3/8 + √2/4) < τ' (1/2) -- τ' the induced map on ℚ(√2): 3/8 - √2/4 < 1/2
```
`sandwich` is `le_antisymm` with `Int.floor` bounds and `tendsto_pow_atTop`; `tau_conj` is that Gal(Q(ζ8)/Q) is
abelian; `bracket` is the finite bookkeeping of A.
