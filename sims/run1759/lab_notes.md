# Run 1759: the force half of Ehrenfest for the tower's field step

File: `Mixed/Gravity/EhrenfestWithField.lean` (name checked free; `sims/run1759` free).

## Searched first
`registry.py find Ehrenfest force potential`: 44 records; QUA-016 (position step; "mean force from a
potential not built"), CRY-092 (tight-binding chain, demoted to open: top-down target, not
derived from the crystal). `EhrenfestOnTheRuleLemma` NOT-shown list: "Potential / force equation
d<p>/dt = -<grad V> (no field/potential on the rule in time)". So the force half was open.
`seen.py dealt events clock frequency phase per tick`: ThreeFamiliesOneClock / MatterWaveInGravity
(phase mu*N(Phi) per tick), CowOnTheTowerPair (instance on DP.Kp, DP.U0).

## Tested (Lean, all proven)
Model (the one put-in): psi : ZMod n -> E (E = tower pair space), field tick psi(x) -> R(mu N(Phi x)) psi(x),
R(m) = cos m - sin m K. a_x = <psi x, psi(x+1)>, b_x = <K psi x, psi(x+1)>, <sin p> = sum b_x.
1. Exact: a'_x = cos d a + sin d b, b'_x = cos d b - sin d a, d = theta(x+1)-theta(x)
   (= conj psi(x) psi(x+1) e^{-i d}).
2. |Delta<sin p> + sum d_x a_x| <= (3/4) delta^2 ||psi||^2 for |d_x| <= delta <= 1.
3. a_x = (|psi x|^2+|psi(x+1)|^2)/2 - |psi(x+1)-psi x|^2/2; bond vs density mean differ by <= (M/2) Dirichlet energy.
4. ehrenfest_force: |Delta<sin p> - mu sum a_x (Phi(x+1)-Phi x)| <= (3/4)(mu M)^2 ||psi||^2 + mu sum |a_x|(Phi^2+Phi'^2)/2.
5. Free tick commuting with shift and K and isometric leaves <cos p>, <sin p> unchanged.
6. Instance on EuclideanSpace R DP.P16, K = toEuclideanLin DP.Kp.
Build: `lake build Physics.Attach.EhrenfestWithField` passes; axioms propext, Classical.choice, Quot.sound.

## Results / sign
Delta<sin p> = +mu <grad Phi> (bond-weighted): rest energy mu N = mu + mu U with U = -Phi, so
this is -<grad V>, V = mu U. Force toward larger Phi (attractive), as Newton. Predicted this sign
only after noting that the user's "<grad(-Phi)>" needs U = -Phi; first derivation gave +, checked.

## Slips
Mathlib's `sin_gt_sub_cube` has no |x|<=1 hypothesis and constant 1/6 (my first draft assumed 1/4 with bound);
fixed. A stray `include in` syntax error. Nothing else failed.

## Limits
The field phase mu N(Phi) is the tower's dealing hypothesis (not derived here). The free-tick
hypotheses (commutes with shift and K, isometric) are stated for an abstract F, not proved for the
tower's actual 16-dim tick (which is pointwise in this model). Weight is the bond weight, not |psi|^2.
One tick, first order in mu*M; second remainder is O(mu Phi^2), not O(mu^2): a real weak-field
correction. No continuum limit, no many-tick statement, no normalisation <cos p> -> 1. Velocity half
is EhrenfestOnTheRuleLemma. No comparison with measurement.
