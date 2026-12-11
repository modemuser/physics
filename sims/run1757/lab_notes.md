# Run 1757: weak equivalence principle for every path (Lean only)

**Searched first.** `registry.py find equivalence principle free fall` (72 records; QUA-080 on weight
against inertia on the old lattice; the released-at-rest fall on the tower pair is in
Mixed/Gravity/EquivalenceOnTheTowerPair.lean). `seen.py towerH mass independent` run too (long
output, only the Night file and GravityPremisesOnTheTower define/use towerH). Name `EquivalenceEveryPath` and
folder `sims/run1757` were free.

**Tested (Lean, Mixed/Gravity/EquivalenceEveryPath.lean).** For GP.towerH with E = sqrt(m^2+s^2):
H_m(x,y,p,q) = m H_1(x,y,p/m,q/m) (`towerH_scale`, any M); partials rescale (`deriv_scale_*`);
`rescaled_solves_mass_one`: a Hamilton solution (X,Y,P,Q) of H_m gives (X,Y,P/m,Q/m) solving H_1, same path;
`motion_independent_of_mass`: vector field in (x,y,P/m,Q/m) has no m; `same_state_same_rates`: two masses,
same position and same momentum per mass at an instant, same velocity and same rate of momentum per mass.

**Result.** Build passes; axioms: propext, Classical.choice, Quot.sound.

**Slips.** First build: `rad` lives in Physics.LightBending (open it); `deriv_comp_mul_left` needed
an explicit `show` for the beta-form.

**Limits.** No ODE uniqueness (Picard-Lindelof), so no "same initial data gives the same path for all
times" theorem; X'' not computed. Hamilton's motion and E = sqrt(m^2+p^2) are assumed; the source M is a fixed
parameter. Not shown that the net forces either.
