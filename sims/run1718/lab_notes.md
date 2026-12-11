# Run 1718: does a family step carry one third of the tick's phase? (test of delta = nu/3, nu = 2/3)

Exploration, 1 Dec 2026. Floats (1e-15 for identities), no Lean, no hostile read. Nothing in registry/, MAP.md, map.html, the working rules, PREMISES.md edited; no git; nothing published. Folder `sims/run1718/` was free (`ls`). Code: `lib18.py` (general family step for any hop order and either sigma), `t1`..`t10.py`, result `t5_results.json`. Builds on `sims/run1717/lib17.py` (version IIa: hop `1 (x) F_a` on both blocks, meeting `S'_n` after each third, one `Rev` at the end).

## Searched first
`registry.py find family phase` (374 half-hits; CRY-654 the Koide numbers as guide, run 1704 / CRY-607 the flux kappa = -nu), `find two ninths`, `seen.py rest phase third`. BOT-126 read in full: it says the observer's angle moves **by the share of ticks times the share of bits PER TICK** (2/9 a tick, "everywhere"; our reading (2), not derived, not tested). Read: run 1717 notes and `lib17.py`, 1704 (nu = 2/3, m = 0.07 put in), 1698, 1697 headers, `FamilyTriangle.lean`, `MeetingGivesMass.lean`, `InnerWalkGivesMass.lean`. No earlier record found that tests delta = nu/3 or the branch structure of P~.

## Predictions (honest timing)
Written after the first pair checks (t1 to t4: that a family step exists per hand, that no X commutes with it) and before t5 to t10. Coordinator's guess: the phase relation holds; nu = 2/3 not settled. Mine:
* P-A: P~_m exists with P~_m^3 = U_m^-1 and each cube root appears. (Expected a hit; it was a miss, see A.)
* P-B: on the axis phase(P~) = -phase(T)/3 + 2 pi j/3 with all three j for each band sign. (Partly a miss: only two j per sign.)
* P-C: M built from the walk's own P~ gives three eigenvalues 1 + sqrt2 cos(w/3 + 2 pi j/3). (Miss: two of three.)
* P-D: nothing in the tower gives 2/9 per family step; BOT-126 read per tick gives 2/27. (Hit.)
* P-E: V* and the n = (1,1,1) tick have no lattice-natural P~. (Hit for n = (1,1,1) strongly, V* weakly.)

## Results

### A. Mass meeting on IIa
What is built (exact): pair `U(k) = diag(T1(k), T2(-k))`, T1 = IIa xyz delta 1 (one chirality, cos w = C - S), T2 = IIa zyx delta 0 (the opposite-hand partner, cos w = C + S at k, so at -k it is C - S). 16 states. `X = [[0,W],[W^T,0]]` with W orthogonal from the 16-dimensional null space of `T1(k)^T W = W T2(-k)` (6 random k); then `X X = 1`, `X U X = U^-1` (1e-15). `U_m(k) = e^{-i m X} U(k)`; `cos w = cos m cos phi` holds (1e-16; MeetingGivesMass).
1. **The family step has a direction tied to the hand.** `P~` with `P~ T(k) = T(sigma k) P~` and `P~^3 = T^-1` exists for xyz under sigma (x -> y -> z) and for zyx under sigma^-1 only (t1: the other sign still intertwines, 0e0, but P~^3 is neither T^-1 nor T: eigenphases of P~^3 are +-2w and +-(pi - 2w), not a helix). So in a pair (k, -k) with opposite hands the two members step round OPPOSITE ways: `(k, -k) -> (sigma k, -sigma^-1 k)`, not a pair momentum. They agree only on the axis k = (q,q,q) and at rest, so everything below is on the axis and at rest.
2. **Nothing built from the lattice commutes with the meeting.** Linear solve for constant W: conditions `T1^T W = W T2(-k)` AND `P1 W = W P2` (rest + 4 axis points): null dimension **0**. The other relation `P1 W = W P2^-1` (X inverts the step): null dimension **8**, i.e. every X that inverts the tick inverts the family step too: `X P~ X = P~^-1` (1.6e-15). (This is run 1698's "the meeting reverses the family cycle", now as an exact fact in IIa.)
3. Hence `P~ U_m P~^-1 = e^{-i m P^2 X} U` (checked, `P X P^-1 = P^2 X` 1.6e-15), and `|P~ U_m P~^-1 - U_m| = 0.190` at m = 0.2 (rest), 0.196 on the axis: the family step is BROKEN at first order in m. The tested products `P~ e^{i m X/3}` and `e^{i m X/3} P~` fail `P_m^3 = U_m^-1` (0.12) and `[P_m, U_m] = 0` (0.22).
4. What survives: at rest `P~(0)` on the 16 states has eigenvalue 1 x8, `omega` x4, `omega^2` x4; X inverts P~, so (P~, X) generate an S3: P~ = 1 on 8 states (X = +-1 there), and four 2-dim irreps (X swaps omega and omega^2). On the 8-state P~ = 1 sector a step `e^{i m X/3}` works: `P_m^3 = e^{imX} = U_m^-1`, phases +-m/3 (the j = 0 branch only). On the 8 states of the omega, omega^2 sectors "mass" (X) and "family phase" (P~) do not commute; no cube-root branch is assigned by the walk. A cube root of `U_m^-1` that commutes with `U_m` exists trivially (any function of U_m) but is not built from the relabelling: **NOT FOUND HERE** as a lattice family step. Not tested: a W depending on k; a different pairing than opposite hands; a meeting that acts on only one of the two members.
5. Lead (guide, not result): the three involutions `X_j = P^j X P^-j` are what one family step turns the meeting into; their sum/3 has eigenvalues +-1 (x4 each) and 0 (x8): a family-symmetric meeting lives only on the P~ = 1 sector and gives the omega, omega^2 sectors no mass.
6. Lead, alternative: put the meeting into the family step, `P^ = P~ e^{i mu X}`, define `U_m := P^^-3` (a tick with three meetings, one per third, as 1717's IIa). Then `P^^3 = U_m^-1` and `[P^, U_m] = 0` by construction (not a result), and the law of MeetingGivesMass applies to the step: `cos Omega = cos mu cos phi_P`, phi_P = 2 pi j / 3 at rest (error 2e-16 on the axis). Rest phases of P^: sector j = 0: `+-mu` (8 states); sectors +-1: `+-arccos(-cos mu/2)` (8 states). So the TICK rest phases are `nu_0 = 3 mu` (4+4 states, first order) and `nu_1 = 3 arccos(-cos mu/2) - 2 pi ~ -(sqrt3/2) mu^2` (4+4 states, second order). At mu = 2/9 (guide): nu_0 = 0.666667 = 2/3, nu_1 = 0.0424 (checked to 6 digits, mu = 0.05, 2/9, 0.5). So one meeting angle per step gives 2/3 for ONE family and ~0.04 for the other two: not a common nu. (An alternative reading of why 2/3 = 3 x 2/9 could appear; but it needs mu = 2/9 put in.)

### B. Branches and pitch on the axis k = (q,q,q) (t5; all eight bands, xyz d0, d1, d2, zyx d0, q = 0, 0.02, 0.1, 0.3, 0.8; joint eigenvectors, eigen-errors <= 1.3e-15)
* For each band with T-phase w' the P~ phase is `p = (-w' + 2 pi j)/3` exactly (checked `j = (3p + w')/2 pi` integer to 4 digits). **Only two of the three j occur per band sign: T-phase -w (w > 0): j = 0 (x2 or x4) and j = +1; T-phase +w: j = 0 and j = -1.** The branch `(w - 2pi)/3` for T-phase -w never appears. Counts: xyz d1: j = 0 on 4 states, +-1 on 2 + 2 (each sign); xyz d0, d2, zyx d0: the two w-values (0.27156 and 0.24545 at q = 0.3) are split between the branches (j = 0 and +1 in the same sign each appear on one of each pair).
* j = 0 branch: `phase(P~) = -phase(T)/3`, ratio -0.33333 to 5 digits at q = 0.02 to 0.8 (e.g. 0.09052 / 0.27156): a helix of pitch w/3 per step on those states, valid at small k continuously. At q = 0 (rest, T = 1): j = -1, 0, 0, 0, 0, 0, 0, +1 each x2 / x4 / x2 as in 1717 (4, 2, 2). The j != 0 branches are `(2 pi + w)/3` in magnitude: they are NOT -w/3.
* Off the axis P~ is not an operator on one k; but `P~(sigma^2 k) P~(sigma k) P~(k) = T(k)^-1` (1717) fixes only the cube; the branch j is defined by continuity from the axis.
* Reason (by hand + numbers): P~^3 = T^-1 and [P~, T] = 0 give the cube roots, and the multiplicities (4, 2, 2) at rest must be kept by continuity: the 4 zero-phase states split into j = 0 states of both signs, the 2 + 2 others follow `+2 pi/3` with `+w` and `-2 pi/3` with `-w` (sign pairing from T real: complex conjugation sends w -> -w, j -> -j). The third branch is never populated: not an accident of one k.

### C. From the step to the triangle
1. **From the walk's own P~** (xyz d1, `M = 1 + (P~ + P~^-1)/sqrt2` on the 8 states, axis): the eigenvalues are TWO distinct numbers only, `1 + sqrt2 cos(w/3)` (x4) and `1 + sqrt2 cos((2 pi + w)/3)` (x4) (q = 0.3: 2.408423 and 0.185075; the third value `1 + sqrt2 cos((2 pi - w)/3)` = 0.406502 does NOT occur). The orbit `{psi, P~ psi, P~^2 psi}` of a T-eigenstate at w != 0 spans a 2-dim space (rank 2 at q = 0.1, 0.3, 0.8), 3-dim only at rest. So a 3-dimensional triangle with delta = w/3 is **NOT FOUND HERE** in IIa: only two of the three Koide-form eigenvalues exist, and Koide's `Q = 2/3` needs `sum cos = 0` over all three (Q of the two-value set is not defined by that identity). At rest (delta = 0): 1 + sqrt2 (x4) and 1 - sqrt2/2 (x4 effective), degenerate masses.
2. **Abstract twisted cycle** (what FamilyTriangle plus the helix relation would give if all three branches existed): basis `e_j = P^j psi`, `P e_2 = e^{i nu} e_0` (twist = the tick phase, P^3 = e^{i nu}); `M = 1 + (P + P^-1)/sqrt2`; eigenvalues `1 + sqrt2 cos((nu + 2 pi j)/3)` (verified: matrix built and diagonalised, 1e-15). So `u = e^{i nu/3}` comes out of the twist, delta = nu/3 is an identity, not a result, GIVEN a 3-cycle with the twist nu (the gauge `e'_j = e^{-i j nu/3} e_j` removes it from the cycle into u).
3. **Numbers (guide only)** for nu = 2/3, delta = 2/9: masses (squares of eigenvalues, normalised) 0.00163, 0.33665, 5.66173; `tau/mu = 16.8180`, `mu/e = 206.7703`, `tau/e = 3477.47`; Q = 2/3 exactly. Against the listed 16.817, 206.768, 3477.2: relative deviations +6.2e-5, +1.1e-5 (tau/e +7.8e-5). Against the best fit delta = 0.222222047 (16.81806, 206.76828, 3477.44): consistent: 2/9 - 0.222222047 = 1.75e-7.
   Sensitivity (d ln ratio / d nu at 2/3): tau/mu -1.64; mu/e **+18.7**; tau/e +17.1. nu = 0.6667 +- 1e-4 moves mu/e by about +-0.19 percent; nu = 0.65 gives mu/e 154, 0.70 gives 425, 0.75 gives 2710. nu fixing mu/e = 206.768 exactly: 0.666666068; fixing tau/mu = 16.817: 0.6667046 (the two guides differ by 3.9e-5 in nu).
4. Other deltas (guide): 2/27 (BOT-126 per tick as nu = 2/9): tau/mu 39.1, mu/e 3.56; pi/6 (octant holonomy pi/2 as nu): eigenvalues 2.2247, -0.2247, 1; squares 4.95 : 0.0505 : 1, ratios 4.95 and 19.8. Signed Koide Q = 2/3 for every delta (FamilyTriangle). (Slip: the code's printed Q = 0.504 for pi/6 used |lambda| for sqrt(m); a convention artefact, not a result.)

### D. What would force nu = 2/3
(i) **BOT-126**: per TICK the angle moves by (1/3)(2/3) = 2/9. Per family step (3 steps a tick) that is 2/27, nu = 2/9, delta = 2/27 = 0.0741: tau/mu 39.1, mu/e 3.6. So reading BOT-126 per tick CONTRADICTS the hypothesis (which needs 2/9 per step, 2/3 per tick). The hypothesis fits only if BOT-126's 2/9 is read per third of a tick (per family step): then nu = 3 x 2/9 = 2/3 = the share of bits itself. That reading is not what BOT-126 says; it is a rereading to be adopted, not tested. The walk does not fix it: IIa at rest has nu = 0 (T(0) = 1); no 2/9 or 2/3 anywhere in 1717 (checked there).
(ii) Mass meeting angle m: free in IIa. In run 1704 m = 0.07 is a put-in and nu = 2/3 a separate put-in; the Koide singular values 0.0016281, 0.336646, 5.661726 give m sigma = 1.1e-4, 0.0236, 0.396: none is 2/3 or 2/9. The rest energy omega = arccos(cos(m sigma) cos nu) is 2/3 only to 3.5e-4 and 0.093 for the middle and heavy: nu is not the heaviest member's mass angle.
(iii) Inner E8 walk (`InnerWalkGivesMass`): `cos mu = Theta(xi)`, Theta the mean of `e^{i xi.e}` over the roots; small xi: mu = |xi|/2 (stated there as numerics). mu is set by a free vector xi: 2/3 needs |xi| = 4/3, 2/9 needs |xi| = 4/9: not forced. NOT FOUND HERE any value fixed by the E8 inner walk.
(iv) Thirds' own phase: octant holonomy pi/2 (1717) as nu gives delta = pi/6 = 0.5236 per step (0.159 times too big vs 2/9: ratio 2.36). Contradicts 2/9. 2 pi/3 is the cube root of 1, not nu/3.
Summary: nothing tested gives 2/9 per step; BOT-126 as written gives 2/27; the octant gives pi/6; the pair-meeting gives m free. One reading of BOT-126 (per third) is compatible but is itself a put-in.

### E. Specific to IIa?
* IIa: spectrum of T(k) is invariant under sigma (4e-16), P~ built from the lattice exists.
* V* (plain, real coin): spectrum invariant under sigma (9e-16): hence abstract intertwiners exist (dimension 8 = the commutant at generic k), and cube roots can always be chosen band by band; but the 24 natural candidates `P = Theta^-1 Phi` (Theta = diag(F, F), diag(F, F^-1), diag(F^-1, F), diag(F^-1, F^-1) at sigma k, with and without Rev, axes x, y, z) all fail by at least 0.50: NOT FOUND HERE a lattice-built P with P^3 = T^-1 on V*. Phi commutes with S8 and Rev.
* Rank-2 complex tick n = (1,1,1)/sqrt3: spectra of T(k) and T(sigma k) DIFFER (max 0.265, 40 random k), and the intertwiner space at a generic k has dimension 0: no P of any form. (n = x: dev 0.59.) The meeting direction is sigma-invariant but the tick is not.
So the family step is specific to IIa (the decoupled version), as run 1717 already found for IIb and I.

## Failed predictions and slips
* P-A MISS: with the meeting on, the lattice family step does not survive; it is inverted by X.
* P-B partly MISS: two of three j per band, not three.
* P-C MISS: two of three triangle eigenvalues from the walk's own P~; delta = nu/3 only in the abstract twisted cycle.
* Slip 1: first pair construction used the same sigma for both hands; zyx needs sigma^-1 (found in t1).
* Slip 2: pi/6 Koide Q with |lambda| (0.504) is a convention artefact; signed Q is 2/3.

## Limits
Axis and rest only; constant W only; one pair type (xyz d1 with zyx d0); floats; no off-axis branch labels; no Lean; no hostile read; no position-space form. V* candidate list not exhaustive. The nu = 2/3 guide (CRY-654, 1704) is the coordinator's and measured-mass-derived.

## Put-ins (ledger)
Rest phase nu or meeting angle mu (free here; 2/3 and 2/9 used as guides); the opposite-hand pair and its constant X; Phi (the 120-degree turn) as the family step; M = 1 + (P + P^-1)/sqrt2 (FamilyTriangle's form, not derived). Nothing fitted.

## Checklist
- [x] searched; BOT-126 read per tick
- [x] A pair, X, P-breaking, P^ lead (t1-t4, t6, t10)
- [x] B tables (t5, t5_results.json)
- [x] C triangle numbers and sensitivity (t7)
- [x] D candidates; E (t8, t9)
- [ ] hostile read; [ ] Lean; [ ] k-dependent W; [ ] derivation of the missing third branch
