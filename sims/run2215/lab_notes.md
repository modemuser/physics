# Run 2215: Z1 of the Born derivation (outcome labels carry their chances) as a symmetry the tower does itself

9 Dec 2026. Asked through the measurement discussion: reduce the put-ins of run 2212's Born derivation
(CRY-2026, CRY-2027), one premise a run. Done before: Z3 by counting (run 2213, CRY-2028), Z2 merged with Z0 into Z0L
(run 2214, CRY-2029). This run: Z1. Exact sympy and integer matrices from `src/python/physics/`; one round; 48 s, 155 MB.
Files: predictions.md (written first), run.py, out.txt, draft_record.json. No .lean file; nothing outside this
folder touched.

## Searched first
`registry.py find relabel outcome permutation`, `find covariance labels chances`, `find tick exchanges two weak swap
involution`; `seen.py relabelling outcomes symmetry`, `seen.py permutation of places Weyl group`, `seen.py
centralizer of the tick`; a scan of crystal.jsonl for "commut* with the tick" and "centraliser". Found and used, not
redone as new:
- **CRY-1119** (Lean): the centraliser of the tick in W(E8) is $\langle W\rangle\times\langle-1\rangle$, order 60; **CRY-1093**
  (|C| = 60); **CRY-1001**, **CRY-1568**: $W^{15} = s_\gamma$, the reflection in the W root; **CRY-1633** (Lean): the charpoly
  $(x-1)(x+1)\Phi_3\Phi_5$; **CRY-1107**: 60 elements invert the tick, all involutions (part of the normaliser below).
- **CRY-975 / CRY-978**: the tick on the still five is a (3, 2) permutation, on the turning five a 5-cycle.
- **CRY-1733**: every permutation of the five chi is one element of W(E8) fixing the gluon and W roots (S5).
- **CRY-1867 / CRY-1872**: places (roots pairwise +1), two sets of eight; the five places the tick keeps.
- **CRY-692, CRY-705, CRY-1491**: no quaternionic or complex structure commutes with the tick (walk's tick and E8's).
- **CRY-1160**: alpha = 126/240 over all roots, not 1/2 (recomputed here: 3780/7200 = 21/40).
- **CRY-2007**: the half turn m. **CRY-856**: the day as a relabelling keeps 28 of 960 hops (walk; not used).
- BOT-218 (old map, gates: relabelling one and nought on a ring keeps only the parity): seen, not used (gates parked).
Nothing on the map states which relabellings of outcomes the tower realises as symmetries of what it counts, or the
normaliser of the tick.

## What was tested
Z1 (run 2212): $p_{(U\otimes1)\Psi}(\pi k) = p_\Psi(k)$ when $U|k\rangle \propto |\pi k\rangle$. Split into two parts:
- (N) names carry no chance: a tape relabelled by a bijection $\pi$ has the relabelled shares;
- (E) equivariance: the run from the turned state with the reader is the turned image of the run (joint turn of
  state and reader gives the same tape; the reader turned by $U^{-1}\in N(T)$ is the same reader with names permuted).
Then $\text{tape}(U\Psi, R) = \text{tape}(\Psi, U^{-1}R) = \pi(\text{tape}(\Psi, R))$ and (N) gives Z1. Tested: which turns
satisfy (E), in P3's world (the chronon, the event of two) and on the tick's tape; which permutations of M outcome
labels they realise.

## Results

**A. The chronon (computed exactly, symbolic).** For $U = \begin{pmatrix}a&-\bar b\\ b&\bar a\end{pmatrix}\in SU(2)$:
$$|(Uz)_1|^2 = |z_1|^2\ \forall z \iff b = 0,\qquad |(Uz)_1|^2 = |z_2|^2\ \forall z \iff a = 0 .$$
So the turns that permute the outcome split $\{z_1, z_2\}$ are exactly $N(T) = T\cup mT$, inducing all of $S_2$; $m$ swaps
$\alpha\leftrightarrow\omega$ identically, $m^2 = -1$ (a phase), $m\,\mathrm{diag}(e^{ia},e^{ib})\,m^{-1} = \mathrm{diag}(e^{ib},e^{ia})$ (m normalises
the torus). As quaternions ($\chi = a + bi + cj + dk$, $\alpha = a^2+b^2$): left $i$ keeps $\alpha$, left $j$ and $k$ swap.
P3's event $H\otimes 1$ commutes with $m$ applied to both lines' chronons (computed); with $m$ on one line only it does not.

**B. m inside E8 (computed exactly).** In the even frame of the $D_8$ inside E8 (extended diagram minus node 1; Gram of
$e_1..e_8$ the identity; 112 integer and 128 half-integer roots), left multiplication by a Hurwitz unit on the first
quaternion half (identity on the second) is in W(E8) for exactly 8 of the 24 units, $Q_8$: $\pm1, \pm i$ keep $\alpha$,
$\pm j, \pm k$ swap it. m = left $j$ is an integer matrix of order 4 in W(E8). **None of them (but 1) commutes with the tick
or normalises $\langle W\rangle$.** (Aside: the same unit on both halves at once: also 8 of 24 in this frame.)

**C. Dyadic fine-graining (computed exactly, k = 1..4).** On $k$ singlets (C_i, E_i):
$$(m^{s}\otimes m^{s})\,S^{\otimes k} = S^{\otimes k}\quad\forall s\in\{0,1\}^k,\qquad m^{s}|j\rangle_C = \pm|j\oplus s\rangle_C .$$
The realised relabellings are $(\mathbb Z_2)^k$, regular and transitive on the $2^k$ fine labels. Transpositions:
$(\mathbb Z_2)^k$ has 1, 0, 0, 0 for k = 1..4; with exchanges of chronons ($B_k$, orders 2, 8, 48, 384) 1, 2, 0, 0; $S_{2^k}$
would have 1, 6, 28, 120. **By hand: Zurek's step needs only a transitive envariant group** (if $g$ maps fine label $i$
to $j$ and is undone by a far turn, $p(i) = p(j)$; transitivity makes all equal). So the transpositions of run 2212's
text are not needed and, for $k\ge 3$, not realised; transitivity is, for every dyadic weight, the only weights P3
reaches (CRY-2027).

**D. The tick's own relabellings (computed exactly).** Charpoly $(x-1)(x+1)(x^2+x+1)(x^4+x^3+x^2+x+1)$, all eigenvalues
distinct, so the commutant is $\mathbb Q[W]$ and intertwiners $gW = W^kg$ are fixed by the image of one cyclic root.
- $|C(W)| = 60 = \{\pm W^t\}$ (as CRY-1119). $W^{15}$ has rank$(W^{15}-1) = 1$, det $-1$: the reflection in the root
  $\pm(1,2,2,3,2,2,1,1)$ (as CRY-1001).
- **New: $|N(\langle W\rangle)| = 480$**, 60 for each $k\in(\mathbb Z/30)^\times = \{1,7,11,13,17,19,23,29\}$: every Galois twist
  $W\mapsto W^k$ is realised. Element orders: 1 (1), 2 (95), 3 (2), 4 (160), 5 (4), 6 (46), 10 (60), 12 (80), 15 (8), 30 (24).
  No element with $g^2 = -1$ (no complex structure normalises the tick, extending CRY-1491).
- Every element acts on both fives (the $5c_i$ of `src/python/physics/labels.py`) as $\pm$ a permutation. Induced on the still five:
  order 12 = $S_3\times S_2$ (each colour transposition and the weak swap occur); on the turning five: order 20, cycle
  types 5 (4), 4+1 (10), 2+2+1 (5), identity: the Frobenius group $F_{20}$, no transposition. $C(W)$ alone: $\mathbb Z_6$ and $\mathbb Z_5$.
  The clocks: $W^{15}$ swaps the two weak objects, $W^{10}$ cycles the three colours, $W^6$ cycles the five.
  A colour transposition occurs with the turning five fixed (k = 11), as a double swap (k = 29), a 4-cycle (k = 17, 23)
  or a 5-cycle (k = 11).
- Orbit sizes on the 240 roots: $\langle W\rangle$ {2, 3 (x2), 5 (x6), 6 (x2), 10 (x4), 15 (x6), 30 (x2)}; $C(W)$ {2, 6, 10 (x3), 12,
  20 (x2), 30 (x3), 60}; $N$ {2, 6, 10, 12, 20, 30, 40, 60 (x2)}. Cyclic subgroups: in $C(W)$ sizes 1, 2, 3, 5, 6, 10, 15, 30;
  in $N$ also 4 and 12. All 2-generated subgroups of $N$ (240 cyclic subgroups, all pairs): 1, 2, 3, 4, 5, 6, 8, 10, 12, 15,
  20, 24, 30, 60; with $N$'s own orbit, 40. Divisors of 480 up to 60 not met: 16, 32, 48 (subgroups needing three
  generators not searched).

**E. Places and all of W(E8) (computed exactly; bound by hand).** A root has 56 roots at +1; the largest set of roots
pairwise +1 has 8 (Gram $I + J$); nine would need rank 9 > 8. Each mover mirror exchanges its two places and fixes the
other six, so W(E8) realises $S_M$ on $M$ places for every $M\le 8$; it is in no case in $N(\langle W\rangle)$. Any transitive
relabelling by a subgroup of W(E8) has $M \mid 696729600 = 2^{14}3^55^27$; by a subgroup of $N$, $M \mid 480 = 2^5\cdot3\cdot5$.

**F. Counting (by hand; checked).** $\text{share}(\pi\circ\text{tape}, \{\pi k\}) = \text{share}(\text{tape}, \{k\})$: 19,656 checks, no
failure. On the tick's tape $\langle W^t a, b\rangle$, all 57,600 pairs:

| relabelling $g$ | same tape tick by tick | same day's shares |
|---|---|---|
| $-1$ (each root to its opposite) | 57,600 | 57,600 |
| $W^{15}$, $W^{10}$, $W^{6}$ (the three clocks) | 57,600 | 57,600 |
| every $g\in N$, $gWg^{-1} = W^k$ | 6,416 to 38,136 for $k\ne1$ | 57,600 (all 480) |
| $s_1$ (the first storey's mirror) | 16,656 | 18,616 |
| m (left $j$ on one quaternion half) | 1,648 | 4,664 |
| a mover mirror of two places | 16,104 | 18,064 |
| a mover mirror of the turning five (CRY-1733's $S_5$) | 21,864 | 50,656 |

For all 480 $g\in N$: the tape of $(ga, gb)$ at tick $t$ is the tape of $(a, b)$ at tick $k't$, $k' = k^{-1}$ mod 30, exactly
(by hand: $\langle W^tga, gb\rangle = \langle g^{-1}W^tg\,a, b\rangle$). So **a relabelling keeps what is counted over whole days
exactly when it normalises the tick** (sufficient by hand; the elements tested outside $N$ all fail on many pairs).

**G. Empty against full ticks (computed exactly; by hand).** Over all roots and ticks the share of empty ticks is
3780/7200 = 21/40 (CRY-1160's 126/240), so **no permutation of the roots sends every root's $\alpha(a)$ to $1-\alpha(a)$**
(that needs 3600). Classes: $\alpha$ = 0 (2), 1/3 (6), 7/15 (60), 1/2 (52), 8/15 (60), 3/5 (50), 4/5 (10); 68 roots have no
class at $1-\alpha$. The tick's 0 | 1 is not a relabelling the tower does; the chronon's $z_1 | z_2$ is (A).

## Verdict: is Z1 supplied?
**Yes for what the derivation uses, given the counting definition; as a general premise it is false on the tick's
tape and is replaced by a checkable condition.**
1. (N), "no chance is attached to a name", is a theorem of Z3's counting definition (CRY-2028): a relabelled tape
   has the relabelled shares. Nothing put in.
2. (E) holds for a turn exactly when it is a symmetry of the rule: it normalises the step and keeps the reader's split
   as a set. Then the turned run is the image run (over whole days, ticks reordered by $t\mapsto k't$) and Z1 follows.
3. In P3's world, the only relabellings the derivation needs on the weights P3 reaches are the half turns $m$ on
   $k$ chronons, $(\mathbb Z_2)^k$, transitive on $2^k$ fine labels (transitivity is all Zurek's step needs). $m\in N(T)$
   keeps the split, commutes with P3's event when applied to every line's chronon, and its local use is undone by the
   partner. **So Z1 is supplied there: it reduces to "the tower's symmetries do not change what is counted", which is
   the counting definition plus equivariance, both proven for these turns.**
4. On the tick's own tape the count-keeping relabellings are exactly $N(\langle W\rangle)$, order 480: swaps of two are $-1$
   (a root and its opposite, the two members of a chi pair; central, so it keeps every count) and $W^{15}$ (the weak
   pair), and transitive groups on 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60 roots. No count-keeping relabelling
   of 7 or of any prime >= 11 outcomes exists in one E8 register (orders 2^5 3 5); with several registers $M = 2^a3^b5^c$.
   $S_M$ on M places ($M\le 8$) is realised by W(E8) but changes the counts. m read in E8 (left $j$ on a quaternion
   half) is not count-keeping on the tick's tape (day's shares change for 52,936 of 57,600 pairs).
What stays a reading: which tower object the chronon's two outcome lines are. Read as $z_1|z_2$ in P3's world, m is the
swap and is supplied; read as a root and its opposite, $-1$ is the swap and is supplied; read as the tick's empty and full
ticks, no relabelling exists (G), and that reading cannot carry Z1.

## Failed predictions
- P4: I predicted colour transpositions would come only with a reflection of the ring of five; they also come with the
  ring fixed (k = 11), with a 4-cycle and with a 5-cycle.
- P4: orbit sizes of $C(W)$: I listed 4? and 12?; 4 does not occur, 12 does, and 20 (not listed) does.
- P5: "M = 4 not in one register": wrong for $N$ (order-4 elements, $gWg^{-1} = W^{7}$ or $W^{13}$, give orbits of 4; 2-generated
  subgroups give 8 and 24). Right for $C(W)$ alone (tick by tick).
- P1, P2, P3, P6 held exactly; $|N| = 480$ held (it was a guess); $F_{20}$ on the turning five held.
- Not predicted: the empty/full swap is impossible for any permutation of roots (G); no element of $N$ squares to $-1$.

## Slips
- First pass: `CS5` and `CSB5` are $5c_i$ (Gram 20 and $-5$), not roots; the "mover mirror of the turning five" was built as a
  reflection in a vector of norm 50, which is not a reflection. Fixed by dividing the difference by 5 (the movers are roots,
  checked); its row in F changed (now 21,864 / 50,656). No other result used it.
- A dead loop in section B (`for s in ...: pass`) and an unused name `unit` in A; harmless, left.

## Limits
- The tick's tape here is the meetings of two roots $\langle W^ta, b\rangle$ (as in CRY-2028); nothing identifies a chronon's
  reading with a label of those meetings. The m of B depends on a chosen even frame and quaternion split; other frames
  are W(E8)-conjugate, and the conjugate of m is still outside the normaliser of the same tick unless the conjugator
  normalises it (not searched over all frames).
- "Count-keeping iff in $N$": sufficiency is by hand; necessity is only sampled (the elements in the table), not proven.
  The orbit sizes 16, 32, 48 were not searched beyond 2-generated subgroups.
- The equivariance argument uses Z0L (CRY-2029) to drop the partner's turn, as run 2212's chain did; not new.
- Reach is untouched: non-dyadic weights are not made by P3 (CRY-2027), so the relabellings for M = 3, 5, ... are
  available but the states are not; those weights still need Z4 or a limit (CRY-2028, item 3).
- References (Zurek 2003, 2005; Schlosshauer and Fine 2005) from memory, as in run 2212.

## NEW relative to which records
- **CRY-2026**: Z1 is no longer a free premise: split into (N), a theorem of counting, and (E), a theorem for turns that
  normalise the rule; checked for every relabelling the dyadic derivation uses. Zurek's step needs transitivity, not
  transpositions (k >= 3 has none). **CRY-2027**: its dyadic weights need exactly $(\mathbb Z_2)^k$ of half turns.
- **CRY-2028**: its counting definition is what makes (N) a theorem; new: shares over whole days are invariant under the
  480 elements of the normaliser (ticks reordered by $t\mapsto k't$), and change under elements outside it.
- **CRY-2029**: Z0L is used, not changed.
- **CRY-2007**: m is shown to be exactly the non-trivial coset of the normaliser of the torus (the only label swaps), in
  W(E8) as left $j$ on a quaternion half, but not a symmetry of the tick's counts.
- **CRY-1119 / CRY-1093**: centraliser 60 reproduced; **new: the normaliser has order 480**, every $k$ coprime to 30 realised;
  it induces $S_3\times S_2$ on the still five and $F_{20}$ on the turning five, no complex structure.
- **CRY-1733**: its $S_5$ is in W(E8), but the normaliser induces only $F_{20}$ (20 of 120 permutations) on the turning five,
  so at least 100 of its 120 elements are outside the normaliser; a mover mirror changes the day's shares of 6,944 pairs. **CRY-1867**: eight places is the maximum (Gram $I+J$), $S_8$ on them by mover mirrors.
- **CRY-1160**: 21/40 recomputed and read as: the tick's 0 | 1 is not a symmetry of the roots.

## Lean statement draft (text only; for the queue)

```lean
/-! Z1 of the Born derivation from counting and equivariance (run 2215).
**Rests on:** TOWER, MATH, MEETINGS, UNDO.
Shows: a relabelled tape has relabelled shares; a turn normalising the tick keeps every pair's day shares;
the label-swapping turns of a chronon are the antidiagonal ones; k half turns fix k singlets.
Does NOT show: that a chronon's reading is such a tape; that elements outside the normaliser always change counts. -/

open Finset

/-- (N): names carry no chance. -/
theorem share_relabel {Ω : Type*} [DecidableEq Ω] (π : Ω ≃ Ω) (tape : List Ω) (k : Ω) :
    share (tape.map π) {π k} = share tape {k}

/-- (E) on the tick: a turn with g W = W^k g (k a unit mod 30) reorders the day's tape. -/
theorem tape_normaliser (g : Matrix (Fin 8) (Fin 8) ℤ) (k k' : ℕ) (hk : g * W = W ^ k * g)
    (hk' : k * k' % 30 = 1) (hg : ∀ a b, pair (g *ᵥ a) (g *ᵥ b) = pair a b) (a b : Vec8) (t : ℕ) :
    pair ((W ^ t) *ᵥ (g *ᵥ a)) (g *ᵥ b) = pair ((W ^ (k' * t % 30)) *ᵥ a) b

theorem dayShare_normaliser (…same hypotheses…) (v : ℤ) :
    ((Finset.range 30).filter (fun t => pair ((W ^ t) *ᵥ (g *ᵥ a)) (g *ᵥ b) = v)).card
      = ((Finset.range 30).filter (fun t => pair ((W ^ t) *ᵥ a) b = v)).card

/-- The chronon: a unit turn sends |z₁|² to |z₂|² for all z iff it is antidiagonal. -/
theorem swap_iff_antidiag (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (∀ z : Fin 2 → ℂ, ‖((U : Matrix _ _ ℂ) *ᵥ z) 0‖ ^ 2 = ‖z 1‖ ^ 2) ↔ (U : Matrix _ _ ℂ) 0 0 = 0

/-- Half turns on k singlets. -/
theorem halfturns_fix_singlets (k : ℕ) (s : Fin k → Bool) :
    (⨂ i, (if s i then m ⊗ₖ m else 1)) *ᵥ singletPow k = singletPow k

/-- The normaliser of the tick has 480 elements (finite check over the cyclic-root images). -/
theorem normaliser_card : (tickNormaliser).card = 480

/-- No relabelling of the roots swaps empty and full ticks: the total of empty ticks is 3780 ≠ 3600. -/
theorem no_empty_full_swap : ¬ ∃ σ : Equiv.Perm Root240, ∀ a, emptyTicks (σ a) = 30 - emptyTicks a
```
`share_relabel` is `List.countP_map` with injectivity; `tape_normaliser` rewrites $W^t g = g W^{k't}$ from `hk` and
`W_pow_30`; `swap_iff_antidiag` is the coefficient comparison of section A; `normaliser_card` is a `decide` over 8 x 240
candidates (heavy; or cite the computation); `no_empty_full_swap` sums both sides over the 240 roots.
