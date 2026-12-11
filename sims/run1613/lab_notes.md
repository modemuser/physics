# run 1613: does the lattice M supply AXES, PARITY, LATTICE?

## Searched first
`registry.py find body-centred lattice axes parity` (93 hits: BOT-051, BOT-052, BOD-037, BOD-040, QUA-005,
BOT-059, COS-048 ...); `seen.py spin axis parity`. Read: TopDown/Rule/Bottom (m, corner, line), TopDown/Rule/FourLinks,
TopDown/Rule/TickAsRounds (par, round1..3), TopDown/Rule/TickAsGraph (G1 G2 G3, tick_in_thirds), TopDown/Dynamics/Body/DiracWalk
(qx qy qz, weyl, move, weylMove, latticeStep), TopDown/Dynamics/Body/DwellFlip (twoE, siteDwell),
TopDown/Dynamics/Body/DirectionFlip, TopDown/Quantum/ExtraTermSizesOnSites (par), Mixed/Quantum/FixedOrderHand, TopDown/Statics/Green/GreenFunction (steps).

## Where the premises enter (by reading)
* AXES: DiracWalk.move/weylMove: on sites Z3, `move q a` = P_a^- shifted by -e_a plus P_a^+ shifted by +e_a, with spin projectors
  P_a^pm = (1 -+ q_a . i)/2; weylMove = move Iq 0 (move Jq 1 (move Kq 2 psi)): z first, then y, then x, all in one tick.
  Plane waves: weyl p = qx qy qz, half trace r = ccc + sss.
* PARITY: ExtraTermSizesOnSites.par n = (-1)^(n 0); DwellFlip.twoE = stepE mu (-theta) * stepE mu theta (sign alternates each step);
  DirectionFlip rho, rho-bar alternate each step. Registry BOD-037: "needs two kinds of site".
* LATTICE: GreenFunction.steps = {+-1}^3 (8 hops, avg over them); TopDown/Rule/Bottom.m = the four sign triples with product +1,
  line (b, a) = (+-1) m a; corners_are_two_fours: the 8 links = +-m_a.

## Predictions (before running)
1. Future-null vectors of M at one tick are exactly the n_i (4), not 8; the other four sign triples (product -1) at +w/4 are NOT in M.
2. Old displacement per tick (+-1,+-1,+-1) in site units = 2 * (M space unit)... i.e. m_a = 2 s_a with old site = M-unit/2; old tick = one M tick.
3. Old par n = (-1)^(n0) equals (-1)^(Z4 class) and (-1)^(tick) on M slices.
4. The spin-projector sum over the product +1 triples is a scalar, so the walk weights both tetrahedra equally in modulus.
5. Dirac's r = Re[(1+i) S_+(p)] with S_+ the four-link symbol of M.
6. AXES: SUPPLIED IN PART (shifts and parity of displacement yes; sequential thirds, spin projectors, and the second tetrahedron no).

## Results (run.py -> results.json; computed, not Lean)
1. Prediction 1 holds: integer solutions of Q(a)=sum a^2-(sum a)^2=0 with sum a=1 are exactly e_1..e_4. The four parity images
   w/4 - s_i have n-coordinates (+-1/2,...): not in M. Time-reversed -n_i are in M but point to the past.
2. Prediction 2 holds: m_a = 2 s_a (TopDown/Rule/Bottom.m = the four product +1 triples = the n_i space parts); old site = half an M-unit; old tick = one M tick.
3. Prediction 3 holds: all four s_i are Z4 class 1; the slice after k forward ticks is the single class k mod 4 (counts 4,10,20,35,56,84);
   old par n=(-1)^(n0) with n=2x is (-1)^(class)=(-1)^k on every slice. M's slice is a FCC coset (half the density of the old BCC slice, which is classes k, k+2).
4. Prediction 4 holds, stronger: sum over product +1 triples of P_x P_y P_z = (1+i)/2 * 1, over product -1 = (1-i)/2 * 1; Tr of each triple 1/4(1+-i).
   w(p) = prod exp(i p_a sigma_a) = sum_eps P_eps e^{i p.eps} to 8e-16.
5. Prediction 5 holds: r = ccc+sss = Re[(1+i) S_+(p)], S_+ = (1/4) sum over the four forward links e^{i p.eps}, error 4e-16.
   (r^2 differs from |S_+|^2 by 2 ccc sss.)
6. Shells of A3* (cube side 1): norms 3/4:8, 1:6, 2:12, 11/4:24, 3:8. Second shell = s_i+s_j (6 axis vectors) = the six links of the fourteen.
   Symbol of the 8 minimal vectors = prod cos(k_a/2); Watson BCC = Gamma(1/4)^4/(4 pi^3) = 1.3932039297 (numeric double integral 1.39320396).
7. A third step (one site along one axis, (1/2,0,0) in M units) is not in A3*: it lies in the finer lattice (1/2)Z^3. The old thirds' intermediate sites are not M points.

## Failures / slips
None of the predictions failed. Not done: the walk's field/Dwell parts, the 8-link rule tick8 on M, any Lean. Watson number only checked by the closed form and a crude integral.

## Limits
By reading plus a numeric check of identities; no Lean. "Supplied" below means the dictionary is exact where stated, not that Lean was re-proved on M.
