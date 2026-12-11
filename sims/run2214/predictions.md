# Run 2214: predictions (written before any computation)

9 Dec 2026. Z2 of run 2212 (CRY-2026): "a far turn changes nothing here", p_{(1 x V)Psi}(k) = p_Psi(k).
Aim: supply it from the walk's locality (CRY-065, BOT-113) and QUA-089, or say exactly what stays put in.

## Searched first (before writing this)
`registry.py find no signalling partial trace`, `find light cone far turn reduced`, `seen.py no-signalling partial
trace`, `seen.py signalling light cone locality`. Found, and to be built on, not redone:
- CRY-098 (proven, Lean, Reached/CheapRebases.tower_no_signalling): for every REAL state on two copies of the eight
  links, every A and every ORTHOGONAL U on one copy, <(1 x U)psi, (A x 1)(1 x U)psi> = <psi, (A x 1) psi>.
  So no-signalling of the reduced state is already in Lean, over the reals, in expectation form.
- Reached/SternGerlachAndNoSignalling.lean: complex partialTraceB and its invariance under (1 x U_B), as a
  top-down target (CRY-429, parked), not on the clean crystal.
- Mixed/Counts/ThePairAcrossTheWall.lean: partialTraceB of the hinge pair = diag(alpha, omega).
- CRY-065 / Physics/SpaceTime/KinematicsOnTheWalk.light_cone_of_the_tick: the tick's iterate at a link is fed only by links
  a chain of t links away. BOT-113 / TopDown/Quantum/RecordsMeet.far_change_unseen: a change at one place is unseen at
  every place it cannot reach in t links, for anything held at a place and any local steps.
- QUA-122 (Bell on a net: far readouts give at most 2), QUA-090 (marks at the meeting no sooner than both reach it).
- CRY-857 / CRY-860 (the one i is the quarter turn of time of the step), CRY-854 (real vs complex composition).

## Predictions
P1 (by hand, to be checked exactly): tr_B[(1 x U) rho (1 x U)^dagger] = tr_B rho for every rho and every unitary U,
   in every dimension, by cyclicity of the trace on the B index. Exact on symbolic 2 x 2 (U a symbolic unit
   quaternion, rho a symbolic Hermitian 4 x 4) and on 2 x 3. Also for any far channel that is not read
   (non-selective far measurement). Expect: holds, zero residual.
P2: The same holds in the REAL tensor product (two chronons as R^4 x R^4, U any orthogonal map of B's R^4),
   so no-signalling of the reduced state does NOT need the one shared i. The one i only restricts which far
   maps exist on the complex composition (they must be C-linear; a far conjugation is not even well defined
   on C^2 (x)_C C^2). Expect: real holds; far conjugation ill-defined (exact counterexample).
P3: Selective far reading (conditioning on a far record) changes rho_A (steering): on the singlet, conditioning
   on B's outcome makes rho_A pure. QUA-089 removes this route (B writes nothing, so there is no record to
   condition on). Expect: rho_A changes from 1/2 to a projector; averaged it is back to 1/2.
P4 (Uhlmann, by hand + exact example): two pure states with the same rho_A are related by a far unitary.
   So for pure states "p depends only on rho_A" and "p invariant under every far turn" are the SAME statement.
   Hence the algebra cannot supply Z2 without a premise; it can only move Z2 into "the chance of a reading of A
   is a function of A's reduced state" (Z0's local form). Expect: exact example found.
P5 (walk, exact, Gaussian rationals): two chronons on a chain of 7 places, two links a place, a spin C^2 each,
   a unitary coin with entries in Q(i). A far turn U at place B (on whatever is at B):
   (a) region-A odds (both walkers, any one-body observable at A) unchanged exactly for t < d(A, B);
       can change at t = d or later when a walker starting at B is there (a light-speed signal is allowed);
   (b) walker 1's whole reduced state rho_1(t) unchanged for ALL t when the walk is a product W x W and walker 1
       has no amplitude at B when the turn is made;
   (c) with a meeting interaction (a two-body gate when both are at one place), rho_1 CAN change after the
       walkers meet: exactly where QUA-089 puts the reading. Before the meeting it does not.
   (d) Heisenberg form: [W^-t X_A W^t, U_B] = 0 for t < d and != 0 at some t >= d (one walker; tensoring
       gives the pair).
P6 (verdict, predicted): Z2 is supplied only in part. Proven/computed: the reduced state of A is blind to any far
   turn (tensor product, real or complex) and stays blind under the walk until the cone or a meeting brings B's
   turn in. Put in, one premise: the chance of a reading of A is a function of A's reduced state (Z0-local). By
   P4 this is equivalent to Z2 for pure states, so Z2 is reduced to Z0's local form, not removed: Z0 and Z2 merge.
   QUA-089 suggests it (B writes nothing, so no steering) and supplies the hypothesis "the far operation is a
   unitary on B's factor"; it does not force that the odds see only rho_A. Under QUA-089 the reading is at the
   meeting, where the cone does NOT protect A from B's turn: there only the marginal argument works.
