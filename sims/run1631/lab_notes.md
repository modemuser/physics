# run1631: RULE from E12's net: the chain, the lattice Green function, the static metric

## Searched first
`registry.py find mean value harmonic rule counts` (59 hits: CRY-121 RestOnShifts, STA-001/002/016/021, BOT-024/035 ...),
`registry.py find scatter regular net rule in time` (BOT-024 proven, with BOT-052 LATTICE put-in), `seen.py Watson Green function BCC`,
`seen.py isotropic Schwarzschild clock ruler`. Read: TopDown/Rule/RuleInTime, TopDown/Charge/LightStreams (Net, hop_is_mean), TopDown/Statics/Rule/PairBridgeFromWalkers,
Defs, RuleUnique, TopDown/Dynamics/Field/Shares; runs 1613, 1615, 1616, 1617 notes; records STA-001/002/005/016/021/056, EIN-048, BOT-024, BOT-052, WAL-036.

## Tested
1. The chain RULE <- (net, S) arrow by arrow against the old Lean statements.
2. Lattice Green function of the 8-neighbour mean on A3* (BCC): G(0) (Watson), far-field constant A, anisotropy of the 1/r law.
3. Static metric from X harmonic: N, L, H^2 or H^4.
4. Light speed on the net.
5. Which named records (old map) rest on RULE/COUNTS.

## Predictions (written before running)
P1 G(0) = Gamma(1/4)^4/(4 pi^3) = 1.3932039297 with G(x) = <e^{iqx}/(1 - cos qx cos qy cos qz)> over the q-cube; G(nearest) = G(0) - 1 exactly.
P2 Small k: 1 - C = a^2 k^2/8 (a = cube side), so G ~ A/r with A = 4 v0 .../(...) : cube side 1 (M units): A = 1/pi; with |s| = 1 : A = 2/(sqrt3 pi) = 0.3676.
P3 r^3 (G - A/r) tends to a constant times the cubic harmonic K4 = (x^4+y^4+z^4)/r^4 - 3/5: different sign/size on axis, face diagonal, body diagonal.
P4 Static metric: S1 holds identically (N^2 = 1 - 2U/L); the isotropic Schwarzschild spatial coefficient is H^4 = L^2, so L = H^2 is the LENGTH factor
   (S2 in Defs: proper length L|dr|), not the metric coefficient. Expect NO mismatch, only a naming trap.
P5 Wave speed of the rule in time: p_tt = 2(mean - 1)p = (a^2/4) lap p: c = a/2 = 1/2 axis/tick in M units, = |s|/sqrt3.
P6 Chain: arrow (1)-(2) needs the 8-link net with arrival on the reverse link (both tetrahedra), not M's four forward links alone (run 1615/1617);
   arrow (3) trivial; arrow (4) has the real residue: total uniform is P1 itself (COUNTS), and counts >= 0 cannot be scattered amounts for q > 2.
P7 Counts: RULE named results 21, COUNTS 18 (brief says); I will report what the tags give.

## Results
Files: green.py (double integral), run.py -> results.json, run_output.txt; rebase_list.py -> rebase_list.json. Computed, not Lean.

**Green function** (cube side 1; sites all-integer or all-half-integer; G - mean_8 G = delta_0):
- G(0) = 1.393203929685 (double integral, graded Gauss-Legendre) vs Watson Gamma(1/4)^4/(4 pi^3) = 1.3932039296857: error 3e-13. G(nn) = G(0) - 1 to 6e-16.
  Residual G - mean8 G = 1 at origin, <1.2e-16 at four other sites. Normalisation: average over the q-cube [-pi,pi]^3 of e^{iq.n}/(1 - cos qx cos qy cos qz), n = 2X.
- 1 - C = k^2/8 - (k^4 + 4 sum_{i<j} k_i^2 k_j^2... see results.json)/384 (cube side 1). Continuum: (1/8) lap G = -v0 delta, v0 = 1/2: A = 1/pi (cube side 1) = 2/(sqrt3 pi) = 0.36755 with |s| = 1.
- r*G -> 0.318310 along all three directions (A = 0.318310): axis r=20: 0.318211; face r=28.3: 0.318322; body r=34.6: 0.318332.
- No 1/r^2 term. r^3 (G - A/r) = D K4, K4 = (x^4+y^4+z^4)/r^4 - 3/5 (axis 2/5, face -1/10, body -4/15): D = -0.0993 (axis, r=20), -0.0998 (face), -0.0996 (body), converging
  to about -0.0995 (a numerical guess 5/(16 pi) = -0.09947 is NOT checked; only a reading). Relative anisotropy of the potential ~ 0.31 K4 / r^2 (cube units): 0.1 percent at r = 10.
**Static metric**: N = (2-U)/(2+U) = T/H, L = H^2 = (1+U/2)^2, S1: N^2 - (1 - 2U/L) = 0 identically (any U, no harmonicity needed). With U = M/r:
  N = isotropic Schwarzschild's lapse exactly, L^2 = (1+M/2r)^4 exactly = the isotropic spatial coefficient. So L = H^2 is the LENGTH factor (Defs.S2: proper length L|dr|), the metric coefficient is L^2 = H^4. 1 - 2M/R = N^2 with R = rL.
  Coordinate light speed = c_net N/L = c_net 4r^2(2r-M)/(2r+M)^3 = c_net (1 - 2M/r + 9M^2/4r^2...). The 'L^(1/2)' form in the brief is wrong for this L.
**Wave speed**: rule in time p(t+1) + p(t-1) = 2 C p gives cos w = C, w = |k|/2 at leading order: c_net = 1/2 axis/tick = |s|/sqrt3 (cube side 1), link speed sqrt3/2.
**Records**: RULE: 102 proven records (old map) with a Lean file tagged RULE, 21 named; COUNTS: 111, 17 named (brief said 18); union of named 29. Details rebase_list.json.

## Failures / slips
- mp.nsum of the Watson series sum [C(2m,m)/4^m]^3 gave 1.3908 (wrong: m^(-3/2) tail not extrapolated); not used. mp.ellipk(cos^2) at the endpoint gave inf in green.py's own demo (unused).
- First green.py blew up (1 - c^2 rounded to 0 near the corners); fixed with the half-angle form of 1 - cos x cos y.
- P6 prediction on counts: held. P7: COUNTS gives 17 not 18.
- First run.py attempt in the foreground timed out (sympy series of acos, ~5 min); run in the background.

## Limits
Lean was read, not run; no registry edits. The static S2 (derivative) condition is a continuum statement; on the lattice only S1 is exact, U = M G/A has the cubic 1/r^3 correction above.
The chain verdicts are in the report.
