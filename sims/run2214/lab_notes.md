# Run 2214: Z2 ("a far turn changes nothing here") from the tensor product, the cone and QUA-089

9 Dec 2026. Asked through the measurement discussion: reduce the put-ins of run 2212's Born derivation (CRY-2026, CRY-2027), one premise
a run. This run: Z2. Exact sympy and exact Gaussian-integer matrices; runtime about 10 s. Files: predictions.md
(written first), run.py, out.txt, draft_record.json. No .lean file; nothing outside this folder touched.

## Searched first
`registry.py find no signalling partial trace`, `find light cone far turn reduced`; `seen.py no-signalling partial
trace`, `seen.py signalling light cone locality`; `grep -ril 'partialTrace|no_signal|LightCone|light_cone' Physics/`.
Found and used, not redone:
- **CRY-098** (proven, Lean `Reached/CheapRebases.tower_no_signalling`, `no_signalling_right/left`): for every REAL
  state of two copies of the eight links, every A, every orthogonal U on one copy,
  $\langle (1\otimes U)\psi, (A\otimes 1)(1\otimes U)\psi\rangle = \langle\psi,(A\otimes1)\psi\rangle$. So the far-turn
  blindness of the reduced state is already in Lean, over the reals, in expectation form. I had not expected it
  to be there; the brief listed CRY-429 (parked) only.
- `Reached/SternGerlachAndNoSignalling.lean`: complex `partialTraceB`, `partialTraceB_unitary_inv` (a target,
  CRY-429, parked; Storeys may not import it, Attach may).
- `Mixed/Counts/ThePairAcrossTheWall.lean`: `partialTraceB (rhoPair h β) = diag(α, ω)`, its own `partialTraceB`.
- **CRY-065** (`Physics/SpaceTime/KinematicsOnTheWalk.light_cone_of_the_tick`, `support_chain`): the t-th iterate of the
  tick at a link is fed only from links a chain of t links away. **BOT-113** (`TopDown/Quantum/RecordsMeet.far_change_unseen`,
  `tick_far_unseen`): for anything held at a place and any local steps, a change at one place is unseen at every
  place it cannot reach in t links. `Reached/LightConeAndLocality.lean` and `Reached/QuantumFoundations.lean`
  (`localStep_noSignalling`) are the top-down target forms of the same.
- QUA-122 (Bell on a net; factorising from the cone), QUA-090 (marks at the meeting no sooner than both reach it),
  QUA-089, QUA-096, CRY-857 / CRY-860 (the one i = the quarter turn of time of the step), CRY-854 (real against
  complex composition), CRY-170 (open audit), CRY-429 (parked).
Nothing on the map states the step this run is about: that Z2 is equivalent to "the chance of a reading of A is a
function of A's reduced state", and what the cone does and does not add under QUA-089.

## What was tested, and the predictions
predictions.md, P1 to P6 (partial trace blind to far turns; real composition suffices; steering; Uhlmann
equivalence; the walk with and without a meeting; the verdict).

## Results

**A. The partial trace is blind to every far turn** (computed exactly, symbolic; by hand in general).
For any $\rho$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ and any matrix $V$ on B,
$$\big(\mathrm{tr}_B[(1\otimes V)\rho(1\otimes V)^\dagger]\big)_{ij} = \sum_{b',b''}\rho_{(ib')(jb'')}\,(V^\dagger V)_{b''b'} ,$$
checked symbolically for generic $V$ (3 x 3) and $\rho$ (6 x 6). So
$$\mathrm{tr}_B[(1\otimes V)\rho(1\otimes V)^\dagger] = \mathrm{tr}_B\rho\ \ \forall\rho \iff V^\dagger V = 1 .$$
On 2 x 2 with $V = w + xi + yj + zk$ symbolic and $\rho$ a generic Hermitian 4 x 4 (16 symbols), the residual is
$(|q|^2 - 1)\,\mathrm{tr}_B\rho$, zero on the unit sphere. A non-selective far reading in any basis
($\sum_a (1\otimes P_a)\rho(1\otimes P_a)$, outcome not kept) leaves $\rho_A$ too.

**B. Real against complex composition.** On the real tensor product $\mathbb R^4\otimes\mathbb R^4$ (two chronons as
quaternions) every orthogonal far map leaves $\rho_A$: a left turn by a symbolic unit quaternion, quaternion
conjugation, and complex conjugation realified $K_c = \mathrm{diag}(1,-1,1,-1)$ (which anticommutes with i).
So **no-signalling of the reduced state does not need the one shared i** (CRY-857); CRY-098 already has it over the
reals. What the one i does: on $\mathbb C^2\otimes_{\mathbb C}\mathbb C^2$, $(ia)\otimes b = a\otimes(ib)$, and a far
conjugation sends them to $i\,a\otimes\bar b$ and $-i\,a\otimes\bar b$: it is not a map of the pair at all. With the
one i the far operations are the C-linear ones, and each of them leaves $\rho_A$ (A). The one i narrows the far maps;
it is not what makes them blind.

**C. Steering.** On the singlet, $\rho_A = \tfrac12 1$; conditioning on B's reading 0 (chance 1/2) gives
$\rho_A = |1\rangle\langle1|$, on 1 gives $|0\rangle\langle0|$; averaged, $\tfrac12 1$ again. A far reading that is kept
and conditioned on changes A's odds. **QUA-089 removes exactly this route**: the far place writes nothing, so there is
no far record to condition on and the far operation is a turn (or, at most, an unread channel: A covers both).

**D. Z2 is the same statement as "the odds see only $\rho_A$"** (exact example; by hand in general). Two pure states
with one $\rho_A$ are related by a far unitary (Schmidt / Uhlmann): $\Psi = \sum_k\sqrt{\lambda_k}|a_k\rangle|b_k\rangle$,
$\Phi = \sum_k\sqrt{\lambda_k}|a_k\rangle|b'_k\rangle$, $V|b_k\rangle = |b'_k\rangle$ extended (dim B >= rank). Exact
example: $\Psi = \tfrac35|00\rangle + \tfrac45|11\rangle$, $\Phi = \tfrac35|0\rangle|b_0\rangle + \tfrac45|1\rangle|b_1\rangle$,
$b_0 = (\tfrac35, \tfrac{4i}5)$, $b_1 = (\tfrac{4i}5, \tfrac35)$: equal $\rho_A$, $\Phi = (1\otimes V)\Psi$. Hence, for
chances defined on pure states,
$$\big[\,p_\Psi = f(\rho_A(\Psi))\,\big] \iff \big[\,p_{(1\otimes V)\Psi} = p_\Psi\ \ \forall V\in U(d_B)\,\big]\quad(\text{Z2}).$$
With A, the left side implies Z2 at once; D gives the converse. **The algebra can therefore not supply Z2 on its own:
it moves Z2 into one premise, "the chance of a reading of A is a function of A's reduced state", Z0's local form.**

**E. Two chronons walking, exact** (Gaussian integers, ring of 10 places, two links a place (R, L), a spin each:
40 states a walker, 1600 for the pair; coin $C_4 = (|R\rangle\langle R|\otimes S + |L\rangle\langle L|\otimes S')(C_d\otimes1)$,
$C_d = \tfrac15\begin{pmatrix}3&4i\\4i&3\end{pmatrix}$, $S, S'$ the rotations by $(3,4)/5$; shift one link a step. Walker 1
starts at A = place 0, walker 2 at B = place 4, $d(A,B) = 4$, spins $\tfrac35|\uparrow\downarrow\rangle - \tfrac45|\downarrow\uparrow\rangle$.
The far turn $U = (1 + 2i + 2j + 4k)/5$ on the spin of whatever is at B, at t = 0.)

| what is compared, turned against not turned | product walk $W\otimes W$: first t that differs | walk with a meeting (spins swap when both at one place): first t |
|---|---|---|
| walker 1's whole reduced state $\rho_1$ (40 x 40) | none through t = 10 | **2** = the first tick the two can share a place |
| A block of $\rho_1$ (place 0) | none | 4 = d |
| A block of $\rho_2$ (walker 2 arriving at A) | 4 = d | 4 |
| both walkers at A | 6 | 4 |
| region {9, 0, 1} (d = 3), $\rho_1$ / $\rho_2$ | none / 3 | 3 / 3 |

So: (a) every A-local odds (either walker, both, any one-body or two-body block) is unchanged exactly for $t < d$,
with or without the meeting interaction, and can change from $t = d$ on, when walker 2 itself can arrive: a signal
at one link a step, allowed; (b) with the product walk walker 1's whole reduced state never changes (A of this run,
carried by $W\rho_1W^\dagger$); (c) with a meeting, walker 1's reduced state changes from the first meeting on,
inside the cone of B. (Odd ticks after d show no change only by parity: on a ring of 10 a walker from B reaches A
on even ticks.)

**F. Heisenberg form, one walker.** $[W^{-t}X_AW^t, u_B] = 0$ exactly for $t < d$ and $\ne 0$ at $t = d$, for $X_A$ the
projector on A and the spin z at A, for A = {0} (d = 4) and A = {9, 0, 1} (d = 3). For the pair the same follows by
tensoring ($W^{-t}(X\otimes1)W^t = (W^{-t}XW^t)\otimes1$, and $u_B\otimes u_B$ commutes with it) and, with the meeting,
by the strict cone of a local step (computed in E, by hand in general).

## Verdict: is Z2 supplied?
**In part.** Proven (by hand, plus CRY-098 in Lean over the reals) and computed exactly:
1. a far turn leaves A's reduced state unchanged, $\mathrm{tr}_B[(1\otimes U)\rho(1\otimes U)^\dagger] = \mathrm{tr}_B\rho$, for every
   unitary, in the real composition and in the complex one (the one shared i is not needed for this; it only
   rules out non-C-linear far maps);
2. the walk keeps it: A-local quantities are unchanged for $t < d(A,B)$ whatever the walk (cone, CRY-065, BOT-113),
   and walker 1's reduced state is unchanged for all t until the two meet;
3. QUA-089 supplies the hypothesis that the far operation is a turn with no record, so the steering route (C)
   is closed.
**Still put in, one premise:** the chance of a reading of A is a function of A's reduced state (call it Z0L, Z0's local
form). By D it is equivalent to Z2 on pure states, so Z2 is not removed but merged with Z0: run 2212's Z0 and Z2
become one premise, "chances are fixed by the state, and the chances of a reading at A by A's reduced state".
**QUA-089 suggests Z0L, it does not force it.** It says the far place writes nothing, so nothing of B is at A but B's
share of the amplitude; but it also puts the pair's one reading at the meeting, where B's turned chronon is
present. There the cone gives nothing (E, column 1, the meeting run: walker 1's state changes at the first
meeting), and only the marginal argument works: if the reading at the meeting is a fixed product reading
$E_{ab} = |a\rangle\langle a|\otimes|b\rangle\langle b|$ and A's chance is a function of $\rho_{\chi_A}$ (Z0L at the meeting),
then A's marginal is blind to B's setting. So under QUA-089 Z0L must be stated for the chronon's reduced state at
the reading, not for the place's.

## Failed predictions
None of P1 to P6 failed. Two things not predicted: CRY-098 already proves the real form in Lean (the brief pointed
to CRY-429 only); and the meeting run changes walker 1's whole reduced state at t = 2, two ticks before d, while
every A-local block waits for t = d: the cone protects places, not walkers.

## Slips
- Section B first tested whether quaternion conjugation anticommutes with left multiplication by i: it does not
  (conj(iq) = -conj(q) i is right multiplication), so the line printed False. Replaced by the right test: complex
  conjugation of C^2 realified, diag(1,-1,1,-1), anticommutes with i, and leaves rho_A over the reals. The
  well-definedness counterexample on the complex tensor product was unaffected.

## Limits
- The walk is a 1D ring of 10 places with a rational coin, not the tower's eight-link tick; the cone statements
  are general (CRY-065 for the tower's kernel, BOT-113 for any local step), the numbers are this chain's.
- The meeting gate (swap spins when both at one place) is a stand-in for whatever a meeting does; any two-body
  gate local to a place gives the same cone, by hand.
- Mixed global states: D is for pure states (the chance in run 2212 is defined on pure states); for mixed states
  "same rho_A" does not imply "related by a far unitary" without a purification.
- Z0L itself is not derived. In the machine's terms it would follow if the odds at A are counts over what A holds
  (the plate's hidden values at A, CRY-1829) and the far place's hidden values do not enter: that is BOT-113's
  statement for holdings, but the step from holdings to a reduced density matrix is not made on the map.

## NEW relative to
- **CRY-2026, CRY-2027** (run 2212): Z2 is no longer a free premise: it is equivalent (D) to Z0's local form, and
  given that, a theorem (A). Z0 and Z2 merge into one premise Z0L. Z1, Z3, Z4 untouched.
- **QUA-023, QUA-116**: nothing new for the race; the race is not used.
- **QUA-089**: what it supplies made exact: the far operation is a turn (no record), which closes steering (C); what
  it does not: Z0L. And under it the reading is at the meeting, where the cone is no protection (E).
- **CRY-065, BOT-113**: used, not redone. New: the cone keeps A-local odds blind for t < d even with a meeting
  interaction, but a walker's reduced state changes at its first meeting, before d: the cone protects places.
- **CRY-098**: same identity, now in the reduced-state form and in the complex composition, and shown not to need
  the one shared i; the one i only narrows the far maps to C-linear ones.
- **CRY-170, CRY-429**: their "partial-trace no-signalling" is the identity in A; what they lack on the clean crystal
  (a complex partial trace in Storeys/Attach) is drafted below.

## Lean statement draft (text only; for Attach/, since it names a target; no .lean file written)

```lean
/-! No signalling for the pair, in the reduced-state form (run 2214).
**Rests on:** TOWER, MATH, MEET (for reading the far operation as a turn).
Shows: the partial trace over B is blind to every far unitary (complex) and every far orthogonal map (real);
Z2 for any chance that is a function of the reduced state; the converse for pure states (Uhlmann).
Does NOT show: that chances are functions of the reduced state (Z0L, put in). -/

open Matrix

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def ptraceB (ρ : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ := Matrix.of fun i j => ∑ k, ρ (i, k) (j, k)

/-- The far turn is invisible to A's reduced state. -/
theorem ptraceB_far_turn (ρ : Matrix (a × b) (a × b) ℂ) (U : Matrix.unitaryGroup b ℂ) :
    ptraceB ((1 ⊗ₖ (U : Matrix b b ℂ)) * ρ * (1 ⊗ₖ (U : Matrix b b ℂ))ᴴ) = ptraceB ρ

/-- And only unitaries are: for every ρ iff Vᴴ V = 1. -/
theorem ptraceB_far_iff (V : Matrix b b ℂ) :
    (∀ ρ, ptraceB ((1 ⊗ₖ V) * ρ * (1 ⊗ₖ V)ᴴ) = ptraceB ρ) ↔ Vᴴ * V = 1

/-- Z2 from Z0L: a chance that sees only the reduced state does not see a far turn. -/
theorem Z2_of_Z0L (f : Matrix a a ℂ → a → ℝ) (ψ : a × b → ℂ) (U : Matrix.unitaryGroup b ℂ) :
    f (ptraceB (vecMulVecᴴ ((1 ⊗ₖ (U : Matrix b b ℂ)) *ᵥ ψ))) = f (ptraceB (vecMulVecᴴ ψ))

/-- Converse on pure states (dim b ≥ dim a, say a = b): same reduced state ⇒ related by a far unitary. -/
theorem uhlmann_pure (ψ φ : a × a → ℂ) (h : ptraceB (vecMulVecᴴ ψ) = ptraceB (vecMulVecᴴ φ)) :
    ∃ U : Matrix.unitaryGroup a ℂ, φ = (1 ⊗ₖ (U : Matrix a a ℂ)) *ᵥ ψ

/-- The cone on the pair, any net, any local step on configurations (tower: `scatter (towerNet n hn) 8`):
an A-local observable evolved t ticks commutes with a turn supported at B when no chain of t links joins them. -/
theorem far_turn_unseen_in_cone (t : ℕ) (X uB : Matrix L L ℂ) (hX : X supported on links at A)
    (hu : uB - 1 supported on links at B) (hd : ¬ ∃ chain of t links from A to B) :
    (Wᴴ ^ t * X * W ^ t) * uB = uB * (Wᴴ ^ t * X * W ^ t)
```
(`vecMulVecᴴ ψ` for $|\psi\rangle\langle\psi|$ is notation to be fixed; `supported on` to be written as entrywise
vanishing, as in `support_chain`.) The first two are finite sums (`Finset.sum_comm`, `Matrix.mul_apply`); the third is
a rewrite with the first; the fourth needs a Schmidt decomposition (Mathlib has the SVD only for real/complex
matrices via `Matrix.IsHermitian.eigenvectorBasis`, so it is the hardest); the fifth is `support_chain` of CRY-065
applied twice.
