# Run 2212: Born's rule from the event of two, by the swap symmetry (envariance)

9 Dec 2026. Asked through the discussion on measurement. Exact sympy, plus exact integer
arithmetic in Z[zeta8, 1/2] and Q(sqrt5). One round. Files: predictions.md (written first), run.py, out.txt,
draft_record.json. No Lean file written; nothing outside this folder touched.

## Searched first
`registry.py find envariance swap Born`, `find fine-graining equal odds singlet probability`,
`seen.py envariance Born symmetry`, `seen.py Zurek Deutsch Wallace decision`. Found:
- QUA-023 (Born as the race of two forgetting clocks, small-step limit), QUA-074 (the race is put in),
  QUA-112 and QUA-116 (ties bend Born at finite step: first order (w^2 - w S2)/(2T) with ties thrown away,
  -w1 w2 (w1 - w2)/(12 T^2) with ties split evenly), WAL-193 (p = cos^2(theta/2) in the box; Born put in by
  squaring; only dyadic rational odds), BOT-062 (a reading of m cells has chances a/2^m).
- CRY-642 and diamond H-025 (on the 120 lines frame-additive weights are u^T M u; positivity not forced).
- CRY-2006 (the singlet is the difference channel of P3's event on a pair), CRY-2007 (the half turn m: m chi1 = chi2
  gives m chi2 = -chi1), QUA-089 and QUA-096 (far places only turn; a reading is where two meet), CRY-1829 (equal
  weight over hidden values is an assumption of the plate's count; not a Born form).
- Envariance and Deutsch-Wallace appear on the map only as names in notes/HOLLOW-DIAMONDS.md (H-025 source line:
  "Zurek envariance and Deutsch-Wallace: memory, not searched") and line 963. Nothing on the map derives Born by
  the swap symmetry.
- PREMISES.md, P3: "the squares are kept and are the only power kept; so a wire's share is its square" (by hand).
  So P3 already gives |z|^2 as the conserved share; what is owed is that the share is the chance of a reading.

## What was tested, and the predictions
predictions.md, P1 to P7: the singlet's envariance under every turn; equal odds from Z0-Z2; phases invisible;
the swap undone only at alpha = 1/2; fine-graining to m/M; what P3 alone reaches (dyadic rationals only);
the race is not fine-graining invariant.

## The premises, named once (the argument uses these and nothing else)
- Z0  The chance p_Psi(k) of reading k on the near chronon A is fixed by the joint state Psi (blind to a global
      phase), and sums to 1. (Not p >= 0: positivity comes out, see below.) In the machine's words this is the
      plate's "equal weight over hidden values" (CRY-1829): nothing beyond the state decides the odds.
- Z1  Covariance: a turn on A that permutes the outcome labels carries the chances with them,
      p_{(U x 1)Psi}(pi k) = p_Psi(k). The outcomes are the modem's split z1 | z2.
- Z2  A far turn changes nothing here: p_{(1 x V)Psi}(k) = p_Psi(k). Read off QUA-089 / QUA-096 (the far place only
      turns, writes nothing). See the limit below: under QUA-089 the reading is at the meeting, so Z2 is the
      statement that A's marginal at the meeting does not depend on B's turn (no-signalling), a premise.
- Z3  Additivity: p_Psi(A = k) = sum_j p_Psi(A = k, C = j) when an ancilla C is read beside A.
- Z4  Monotonicity of p in alpha (continuity also does), for weights not reached exactly.

## Results (computed exactly unless marked by hand)

**1. Equal odds on P3's pair.** The difference channel of a = |0>|1>, b = SWAP a is
$S = (|01\rangle - |10\rangle)/\sqrt2$ (as CRY-2006). For every unit quaternion U (symbolic w, x, y, z):
$$(U\otimes U)\,S = \det U\; S = S,\qquad (U\otimes 1)\,S = (1\otimes U^\dagger)\,S .$$
The swap of the two outcomes is the half turn of CRY-2007, $m = \begin{pmatrix}0&-1\\1&0\end{pmatrix}$,
$m|0\rangle = |1\rangle$, $m|1\rangle = -|0\rangle$, and $(m\otimes m)S = S$ with no phase left. The chain:
$$p_S(0) \overset{Z2}{=} p_{(1\otimes m^{-1})S}(0) = p_{(m\otimes 1)S}(0) \overset{Z1}{=} p_S(1),\qquad
p_S(0) + p_S(1) = 1 \;\Rightarrow\; p_S(0) = p_S(1) = \tfrac12 .$$
The swap is a turn of one chronon, and it is undone by the same turn of the other. Every turn of SU(2) is an
envariance of the singlet, so the same holds in every basis.

**2. Phases are invisible.** For $\Psi = \sqrt\alpha\, e^{ia}|0\rangle|e_0\rangle + \sqrt\omega\, e^{ib}|1\rangle|e_1\rangle$:
$D_A = \mathrm{diag}(e^{-ia}, e^{-ib})$ gives the phase-free state and $(1\otimes D_A^{-1})$ on the partner undoes it.
So $D_A\Psi = (1\otimes D_B^{-1})\Psi$ and by Z2 alone p depends on $(\alpha, \omega)$ only, not on the chronon's
phases a, b. This is where the partner earns its place: for one chronon alone, phase-blindness would be a further premise.

**3. Unequal weights break the swap.** $\rho_A(\Psi) = \mathrm{diag}(\alpha, \omega)$,
$\rho_A((X\otimes1)\Psi) = \mathrm{diag}(\omega, \alpha)$; a far turn keeps $\rho_A$, so $(X\otimes1)\Psi = (1\otimes V)\Psi$
forces $\alpha = \omega = 1/2$. Envariance under the swap holds exactly at equal shares.

**4. Fine-graining (Zurek's step).** For $\alpha = m/M$:
$$\Psi'' = M^{-1/2}\sum_{j=0}^{M-1} |f(j)\rangle_A\, |j\rangle_C\, |j\rangle_E,\qquad f(j) = 0 \ (j<m),\ 1 \ (j\ge m).$$
Checked for every m < M <= 6: $\rho_A = \mathrm{diag}(m/M, 1 - m/M)$, and every swap of two AC pointer states
$|f(j), j\rangle \leftrightarrow |f(j'), j'\rangle$ is undone by the swap $|j\rangle\leftrightarrow|j'\rangle$ on E.
So by Z0-Z2 each fine outcome has $1/M$ and by Z3
$$p(A = 0) = \frac{m}{M} = |z_0|^2 = \alpha .$$
Positivity comes out (a count of equal branches); it is not put in. The plain Schmidt state
$\sqrt{m/M}|0\rangle|e_0\rangle + \sqrt{1-m/M}|1\rangle|e_1\rangle$ is carried to $\Psi''$ by a unitary on the far side
alone (built exactly for 1/3 and 3/4), so by Z2 it has the same p. For 3/4 that far unitary needs entries $1/\sqrt3$.

**5. What P3 alone reaches (the brief's question).** Events of two (H on any two lines), permutations of lines and
the chronon's quarter and eighth turns (phases i, e^{i pi/4}) keep every amplitude in $\mathbb Z[\zeta_8, 1/2]$, so
every weight $|z|^2 \in \mathbb Z[\sqrt2, 1/2]$. By hand: an amplitude is (algebraic integer)/2^k, so a rational
weight n/2^k has n an algebraic integer in Q, i.e. in Z: **every rational weight P3 reaches is dyadic**.
Computed (exact breadth-first search, 2 lines depth 12, 3 lines depth 7, 4 lines depth 6; up to 57,117 states):
no non-dyadic rational weight, 1/3 never reached; dyadic weights 1/64 ... reached as line or bundle weights;
irrational weights in Q(sqrt2) ARE reached by halves that overlap, e.g. (1,0,0) -H01-> -H12-> -H01-> gives
weights $3/8 + \sqrt2/4,\ 3/8 - \sqrt2/4,\ 1/4$.
E8's own turns: the 120 icosians (generated, 120 elements) turn |0> to weights
$\{0, 1, \tfrac12, \tfrac14, \tfrac34, \tfrac{3\pm\sqrt5}{8}, \tfrac{5\pm\sqrt5}{8}\}$; rational ones dyadic again.
The same proof covers any gate set whose entries are algebraic integers over powers of 2 (E8 and P3 together
included): an odd denominator q needs an entry like $1/\sqrt q$, an event of q, which P3 does not have
(no meeting of three; TopDown/Rule/NoMeetingOfThree, cited from CRY-2006, not reopened).
Every dyadic $m/2^k$ is reached exactly and already fine-grained: k pairs from P3's difference channel give
$2^{-k/2}\sum_j |j\rangle_C|j\rangle_E$ (each singlet turned to $(|00\rangle+|11\rangle)/\sqrt2$ by a local turn), then
the marking $|0\rangle_A|j\rangle_C \mapsto |f(j)\rangle_A|j\rangle_C$, a permutation of joint lines (entries 0, 1). The marking
is a controlled permutation: not P3's two-line event and not a local turn; a put-in of this construction.
So: **P3 + envariance give Born exactly on the dyadic weights; every other weight (1/3, 3/8 + sqrt2/4, the
icosian (3 + sqrt5)/8) needs Z4.** Since dyadic rationals are dense, monotonicity is enough:
if p is monotone in alpha and p(d) = d on dyadics, then p(alpha) = alpha for all alpha in [0, 1].
If Z2 is granted for every far unitary (not only those P3 builds), Zurek's step reaches every rational m/M.

**6. The race of forgetting clocks under fine-graining.** M equal clocks grouped m | M - m give exactly m/M at
every step s (symmetry), for linear or exponential clocks and ties thrown away or split. Two coarse clocks of
rates m/M and (M - m)/M do not:

| m/M | clock | ties | coarse race to O(s^2) |
|---|---|---|---|
| 1/3 | linear | dropped | 1/3 - 2s/27 - 8s^2/243 |
| 1/3 | linear | split | 1/3 - s/27 - 2s^2/243 |
| 1/3 | exp | dropped | 1/3 - s/27 - s^2/486 |
| 1/3 | exp | split | 1/3 + s^2/162 |
| 1/4 | exp | split | 1/4 + s^2/128 |
| 2/5 | exp | split | 2/5 + s^2/250 |

(The exp rows reproduce QUA-116: first order (w^2 - w S2)/(2T) = -1/27 with ties dropped, and
-w1 w2 (w1 - w2)/(12 T^2) = 1/162 with ties split.) So the finite-step race depends on how outcomes are grouped:
it breaks Z3. With envariance, Born comes without clocks, and the race (if kept as the timing of a reading) must sit
at its small-step limit; QUA-112/116's bending would be a grouping-dependent departure, not a fine-graining-invariant one.

## Failed predictions
- P5: I predicted an explicit far unitary for 1/3; it holds and uses only 1/sqrt2 (one branch kept, one split in
  two). I did not predict that 3/4 needs 1/sqrt3 on the far side while the fine-grained state itself has entries
  1/2 only: Zurek's step and "born fine-grained" differ in what they need.
- P6 held: only dyadic rationals. Extra, not predicted: on two lines alone with eighth turns the rational weights
  3/8, 5/8 appear (|1 + i sqrt2|^2 = 3), still dyadic.
- P7 held in shape; the exp clock with ties split departs at O(s^2) only, as predicted.
None of P1 to P4 failed.

## Slips
- First run stopped at section C: sympy could not solve alpha = conj(sqrt(1 - alpha)) sqrt(1 - alpha); fixed by
  taking alpha and omega as two positive symbols with alpha + omega = 1. Nothing else changed.
- A line in section B printed a garbled formula; reworded (D_A Psi = (1 x D_B^-1) Psi, Z2 alone).

## Limits
- Z2 is not a consequence of QUA-089. QUA-089 says the far place writes nothing; but it also says the pair's one
  reading is where the two meet. Then "A's chance" is A's marginal at the meeting, and Z2 says that marginal does
  not depend on B's turn: no-signalling, put in. Read with QUA-089 it is natural (B wrote nothing), but not forced.
- Z0 is the big one, as Zurek's critics say (Schlosshauer and Fine, Found. Phys. 2005; Barnum 2003; from memory):
  that chance is a function of the state at all, and Z1 that labels carry chances. In the plate's terms it is
  CRY-1829's equal weight over the hidden period-3 and period-5 parts. The run does not derive it.
- The marking permutation (a controlled permutation of joint lines) is put in; P3's event alone does not entangle
  a chronon with a register.
- Z4 is needed for every weight that is not dyadic, including the irrational weights P3 and E8 themselves produce.
- BFS depths are finite; the dyadic statement is by hand for all depths.
- References are from memory, not opened: Zurek PRL 90, 120404 (2003) and PRA 71, 052105 (2005); Deutsch,
  Proc. R. Soc. A 455, 3129 (1999); Wallace (2003 to 2012, The Emergent Multiverse); Gleason (1957); Busch (2003).

## How it sits against the published routes and the map (from memory, flagged)
- Zurek: this run is his argument with his three facts as Z0-Z2 and his fine-graining as Z3. What the tower adds:
  the entangled pair is P3's difference channel (CRY-2006), the swap is the chronon's half turn m (CRY-2007), and
  the singlet's envariance group is the whole turn group SU(2) of one chronon; and the reach theorem: P3's events
  produce exactly the dyadic weights, so the counting covers precisely what the events of two make, and the rest
  is by monotonicity.
- Deutsch-Wallace: the same symmetry core (a swap undone elsewhere), with Z0 replaced by decision-theoretic
  rationality and branching indifference. Here Z0 is stated as a premise about the machine (no hidden weighting),
  not as rational choice.
- Gleason: needs dimension >= 3, additivity over all frames and the continuum, and gives positivity. A chronon is
  a qubit (dimension 2), where Gleason fails; envariance works there because of the partner. On the 120 lines
  (CRY-642) the frame-additive form came without positivity; here positivity comes out on the dyadic set.
- QUA-023 (race): the race needs clocks with rates equal to the shares (QUA-074), which is the Born identification
  put in, plus the small-step limit. Envariance needs no clocks and no limit, and shows the finite-step race is
  grouping-dependent (table above). So for Born the race is no longer needed, given Z0-Z4; the race keeps only
  whatever it says about when a reading happens.

## NEW relative to which records
- New relative to QUA-023 / QUA-074: Born without clocks, on P3's pair; the race at finite step fails fine-graining
  (exact series), consistent with QUA-116's coefficients.
- New relative to CRY-2006 / CRY-2007: their singlet and half turn are the two ingredients of the equal-odds chain.
- New relative to WAL-193 / BOT-062 (dyadic odds from counts and turns): the general reach statement: every rational
  weight from P3, quarter/eighth turns and E8's icosians is dyadic; irrational weights in Q(sqrt2) and Q(sqrt5)
  are reached and need monotonicity.
- New relative to CRY-642 / H-025: a two-dimensional route with positivity as an output, on the dyadic set.

## Lean statement draft (for the reviewer's queue; text only, no .lean file written)

```lean
/-! Born from envariance (conditional). Rests on: P3 (the singlet as the difference channel), the chronon's turns.
Shows: equal odds on the singlet; p = m/M on the fine-grained state; p = alpha on dyadic alpha.
Does NOT show: Z0-Z2 themselves; the marking permutation from P3; irrational alpha (needs monotonicity). -/

open Matrix Complex

/-- A chance assignment on two-party pure states, outcome read on the first factor. -/
structure EnvChance (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] where
  p : (a × b → ℂ) → a → ℝ
  sum_one : ∀ ψ, (∑ i, ‖ψ i‖ ^ 2 = 1) → ∑ k, p ψ k = 1                         -- Z0
  phase   : ∀ ψ (c : ℂ), ‖c‖ = 1 → p (c • ψ) = p ψ                              -- Z0
  far     : ∀ ψ (V : Matrix.unitaryGroup b ℂ), p ((1 ⊗ₖ (V : Matrix b b ℂ)) *ᵥ ψ) = p ψ   -- Z2
  perm    : ∀ ψ (σ : Equiv.Perm a) k,
              p ((σ.permMatrix ℂ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ψ) (σ k) = p ψ k     -- Z1

/-- P3's difference channel on |0>|1>. -/
def singlet : Fin 2 × Fin 2 → ℂ := ![![0, 1/√2], ![-1/√2, 0]] -- read as ψ (i, j)

theorem envariance_singlet (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ((U : Matrix _ _ ℂ) ⊗ₖ (U : Matrix _ _ ℂ)) *ᵥ singlet = singlet

theorem equal_odds (P : EnvChance (Fin 2) (Fin 2)) : P.p singlet 0 = 1/2 ∧ P.p singlet 1 = 1/2

/-- Fine-grained state on (A × C) ⊗ E, C = E = Fin M, A-label f j = (j ≥ m). -/
def fine (m M : ℕ) : ((Fin 2 × Fin M) × Fin M) → ℂ :=
  fun ⟨⟨k, j⟩, e⟩ => if j = e ∧ k = (if (j : ℕ) < m then 0 else 1) then (1 / Real.sqrt M : ℂ) else 0

theorem fine_equal (m M : ℕ) (hm : m ≤ M) (hM : 0 < M) (P : EnvChance (Fin 2 × Fin M) (Fin M)) (j : Fin M) :
    P.p (fine m M) (if (j : ℕ) < m then 0 else 1, j) = 1 / M

/-- Z3 enters as a hypothesis: the chance of A = 0 is the sum over the fine outcomes. -/
theorem born_rational (m M : ℕ) (hm : m ≤ M) (hM : 0 < M) (P : EnvChance (Fin 2 × Fin M) (Fin M))
    (pA : ℝ) (Z3 : pA = ∑ j : Fin M, if (j : ℕ) < m then P.p (fine m M) (0, j) else 0) :
    pA = m / M

/-- Reach: P3's halves, line permutations and eighth-turn phases keep amplitudes in Z[ζ8, 1/2]; a rational
weight is dyadic. Statement on the ring: if x ∈ (algebraic integers)[1/2] and x = q : ℚ then q.den is a power of 2. -/
theorem rational_weight_dyadic (q : ℚ) (n : ℕ) (hq : IsIntegral ℤ ((2 : ℚ) ^ n * q)) : ∃ k, q.den = 2 ^ k
```
The first three are finite linear algebra (decide/norm_num after unfolding); `fine_equal` is the swap chain with
σ a transposition of AC labels and V the matching permutation of E; `born_rational` then counts. The reach
theorem is the one-line fact that a rational algebraic integer is an integer.

## Rung of the draft records
"The first atom" (the coordinator's fallback): QUA-023's rung ("Born: the race") is an old-map rung and new
records take a spine section's short title. "Quantum equations" or "Bell" may be the better home; the
coordinator decides.
