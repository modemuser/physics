# run1616: COUNTS and RULE in the null-link picture (E10 II_{1,1}, E12 four links)

## Searched first
`registry.py find null light-like links E10` (43 hits: BOT-068/069, CRY-078 ...), `seen.py two counts ticks bits budget`
(STA-001/002/008/009/013, BOT-001/088/126/133, CRY-184). Read: TopDown/Statics/Rule/Defs, RuleUnique, PairBridgeFromWalkers,
TopDown/Dynamics/Field/Shares, TopDown/Chi/CellChi, TopDown/Chi/DetChiLadder, Physics/Billiard/Ten (form_eq: nrm = q8(x) - 2 level frame),
Physics/Particles/E10126AndE11E12GravityLine (G_E8perp, det -3, signature (3,1)).

## Predictions (written before running)
P1 E10: alpha=a1/tau, omega=a2/tau, u=omega-alpha=tanh phi, phi=(1/2)ln(a2/a1) hold exactly; -x.x/tau^2 = 2 alpha omega.
P2 One normalisation (Minkowski s^2 = -2 x.x, t = a1+a2) gives 4 alpha omega = s^2/t^2, 2 sqrt(alpha omega) = s/t at once;
   the raw E10 form gives 2 alpha omega, so the factor 2 is the form's scale, not a mismatch of content.
P3 Clock N = alpha/omega = a1/a2 (boost weight 2). The ruler (2 omega)^2 counts same-link pairs (a2^2), which carry zero
   norm in the form: so the ruler is NOT an interval quantity; expect a genuine mismatch to report.
P4 RULE: a1, a2 separately harmonic (type-blind linear walk) with a1+a2 uniform => u harmonic, phi NOT harmonic.
   Expect RULE only restated (linearity in the lattice's own coordinates), not forced by the form.
P5 E12: x.x = sum c_i^2 - (sum c_i)^2; four null vectors with Gram -(J-I) form a basis of the E8-perp lattice (det -3, even,
   signature (3,1)): to be tested by search. Option "all four links as shares" 1 - sum alpha_i^2 = 2 e2, equals 2 alpha omega for n=2.
   Light-like = single link only for forward (nonnegative) paths.

## Results (run.py, sympy; results.json holds every line)
Exact, all verified: with tau=a1+a2, alpha=a1/tau, omega=a2/tau, x=a1 n1+a2 n2, x.x=-2 a1 a2:
- u = omega-alpha = tanh phi, phi=(1/2)ln(a2/a1); boost n1->lam n1, n2->n2/lam keeps x.x, shifts phi by ln lam.
- -x.x/tau^2 = 2 alpha omega;  1-u^2 = 4 alpha omega = (T^2-X^2)/T^2 with T=a1+a2, X=a2-a1, i.e. T^2-X^2 = -2 x.x.
- 2 sqrt(alpha omega) = sqrt(1-u^2) (STA-011 / BOT-133 / EIN-124 geometric mean = s/T), s^2=-2x.x.
- CRY-078 tau=c sqrt(l f) with c=1 is sqrt(-x.x/2) = sqrt(a1 a2) = s/2 (l,f = level, frame, Ten.form_eq).
- N = alpha/omega = a1/a2 = e^{-2 phi} (weight 2 under boost); Schwarzschild S1 N^2 = 1-2U/L with U=2u, L=(2 omega)^2 holds identically;
  L N = 4 alpha omega. L = 4 a2^2/tau^2.
- det chi = alpha omega - |c|^2 = -x.x/2 at tau=1 if the E8 part y has y.y = 2|c|^2 (then x.x=-2a1a2+y.y). Same normalisation.
- E12: x.x = sum c_i^2 - (sum c_i)^2 = -2 e2(c); -x.x/tau^2 = 1 - sum alpha_i^2 (Simpson index), = 2 alpha omega for n=2.
  The four null vectors with Gram -(J-I) are a basis of the E8-perp lattice of CRY-407 (Gram [[0,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]], det -3):
  found by search (16 quadruples with |det|=1). So four links are a genuine basis of E12's E8-perp, signature (3,1).
- (t;x): t=sum a_i, x=sum a_i s_i, |s_i|=1, s_i.s_j=-1/3 (tetrahedron): t^2-|x|^2 = (4/3)(-x.x) = (8/3) e2. Single link is null.
  General n: factor n/(n-1); n=2 gives 2 (above). Max of -x.x/tau^2 is (n-1)/n, so 4 alpha omega = (-x.x/tau^2)/(max) = 1 at alpha=omega=1/2.
- Light-like: for nonnegative a_i, null iff a single link; but c=(1,1,1,-1) is null too (net counts), and (-1/2,1/2,1/2,1/2) (spatial mirror of a link) is null.
- Option (iii) forward/backward classes: fails; c=(1,-1,0,0) has x.x=+2, not -2AB=-2.
- Option (ii) one link vs three: -x.x/tau^2 = 2 alpha omega + 2 e2(other three)/tau^2: reproduces 2 alpha omega only if the three are on one link.
- RULE: with a1+a2=T0 uniform, linear (harmonic) a2 gives u harmonic; phi is NOT harmonic: 1D phi'' = T0(2A-T0) A'^2/(2 A^2 (T0-A)^2) ne 0;
  3D, A=T0/2+m/r: phi lap = 16 T0 m^3/(r (T0 r-2m)^2 (T0 r+2m)^2) ne 0.

## Failures / mismatches, plainly
- Prediction P3 held: the ruler (2 omega)^2 = 4 a2^2/tau^2 counts same-link pairs, n2.n2 = 0, so it is not a quantity of the form -x.x
  (which counts pairs on different links). The E10 picture gives clock and interval-ratio, NOT the ruler. Only L N = 4 alpha omega ties it.
- At E12 none of the splits (i)-(iii) reproduces alpha+omega=1 together with 4 alpha omega except n-share form 1-sum alpha_i^2 normalised;
  no preferred two-way split exists in the symmetric (tetrahedral) case: the "two counts" is a choice of axis.
- The factor 2 between 2 alpha omega and 4 alpha omega is the form's scale; one normalisation (s^2 = -2 x.x, t = a1+a2) serves all of them.

## Limits
Nothing here is Lean. No space: one path, no neighbours; the rule is about neighbouring places, which E10 alone does not have.
a_i are naturals (l, f), shares rational; the old formulas take real shares. Identification tick<->n1, bit<->n2 is a naming (CRY-420 reading).
