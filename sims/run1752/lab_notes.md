# Run 1752: kinematics on the walk (light cone, boosts, no cloning, Weyl)

**Searched first.** `registry.py find length contraction` (CRY-149 title names contraction; owed, only the clock part Lean),
`find light cone` (CRY-065 empty), `find no-cloning` (CRY-102 empty). Audit `notes/map-audit-2026-12-01-night.md` s.3 and s.5.
Name `KinematicsOnTheWalk` and folder `sims/run1752` were free. No `boost` exists in `Storeys/`; `boost_invariant` lives in
`Reached/TargetsAttachSecond` (on omega, a) and `TopDown/Cosmos/SwellingWorld` (on counts tau, eta).

**Predicted (coordinator).** Items 2, 3, 4 land; 1 lands in the momentum-space form.

**Tested.** `check.py`: Q invariance, null link stays null, dilation, contraction, velocity addition, inner product 1/2, Weyl on N=5,
and the support of K^t on a periodic box n=3 grows by at most one place per tick (t=1,2,3). All pass.
Lean: `lake build Physics.Storeys.KinematicsOnTheWalk` passes; axioms only propext, Classical.choice, Quot.sound (`axioms.lean`).

**Results.** Item 1 landed in POSITION space (not momentum space): the repo has the position-space kernel K on links
(`SumOverPathsOnLinks`), so no degree argument was needed. Items 2, 3, 4 and 5 (Weyl relation only) landed.

**Slips.** My first guess of the Weyl direction was wrong in numpy (S Z = w^-1 Z S for a roll shift); Lean uses (S f)(x)=f(x+1), S Z = w Z S.
Several rewrites needed `<-` direction (Kronecker lemmas). Prediction that item 1 would need the momentum form failed (good).

**Limits.** Light cone is for the net's scatter kernel K, not the matrix V* (momentum space only). Boost is defined here, 1 space axis,
on (T, x) of TwoTimes; c = sqrt3/2 per unit of T (not per tick). No-cloning is real-amplitude. Weyl is the commutation relation,
not the uncertainty inequality, and not the half-angle momentum of the walk. File not added to Physics.lean.
