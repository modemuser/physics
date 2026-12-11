# run1615: waves and a body on the tetrahedral net of M = E8-perp in E12

## Searched first
registry find: "tetrahedral light-like links BCC walk" (EIN-125, EIN-109/119/124, QUA-018); "light speed thirds ruler clock"
(BOD-032/033/034 two angles, light runs at N/L; BOT-059 thirds; COS-042/043 screw of period 3).
seen.py: "scattering walk speed of light", "Dirac walk axes spin". Read TopDown/Rule/FourLinks.lean, TopDown/Rule/TickAsGraph.lean header.
Findings before predicting: old crystal's net = 8 body diagonals, all forward in time; light = net's wave speed times N/L = cos(theta) (BOD-033/034), so in the old crystal light never exceeds the net's scalar wave speed.

## Setting / units
s_i = (1/2)(e1,e2,e3), e1e2e3=+1. D=diag(e^{i k.s_i}). Half angles a=kx/2,b=ky/2,c=kz/2. C=cos a cos b cos c, S=sin a sin b sin c.
Link speed |s|=sqrt(3)/2 per tick; axis component per tick 1/2.

## Predictions (written before running)
(by hand, partly derived before code) 
1. 4-link walk U=D S: char poly l^4 + (e1/2) l^3 - (conj e1/2) l - 1, e1 = 4C - 4iS. Real form: sin w (cos w + C) = S cos w.
   Predict: a band near w=0 with w ~ kx ky kz/16 (flat on coordinate planes), three bands near pi with w=pi+k u, 4u^3 - u = nx ny nz
   (hand derivation): ANISOTROPIC AT LEADING ORDER, so no single c; only on the coordinate planes u in {0, +-1/2}.
   (My brief expected isotropic; I expect that to fail for the 4-component directed walk.)
2. Speed of wave = |s|/sqrt(3) = 1/2 axis/tick (cos w = mean cos(k.d) over 8 corners gives w^2 = |k|^2/4). Null link of M is sqrt(3) faster. Old crystal's N/L<=1 cannot make up the factor.
3. Body: cos E = cos(theta) C(k) is the law for the 8-link old crystal; for the 4-link directed walk a different quartic; m = theta at k=0.
4. Pure three-shift spin walk U = e^{i kz sz}e^{i ky sy}e^{i kx sx}: cos E = cx cy cz - sx sy sz, isotropic cone E=|k| (k in units of the step), support on all 8 corners (not 4).

## Results (run.py -> run_output.txt, results.json; run_dirac.py -> results_dirac.json)
Exact (sympy, plus numeric residuals ~1e-15):
1. 4-link directed walk U=D S, S=J/2-I (arrival on the same label; M has no backward-in-time link to arrive on):
   char poly  l^4 + 2(C - iS) l^3 - 2(C + iS) l - 1 = 0  (e2 term cancels; e4=1 since sum s_i = 0; e1 = 4C - 4iS).
   With l=e^{iw}:  sin w (cos w + C) = S cos w.   On the coordinate planes (S=0): phases {0, pi, +-arccos(-C)}: the old law cos w = C shifted by pi.
   Small k: bands near pi: w = pi + |k| u, 4u^3 - u = nx ny nz (n = k/|k|), i.e. u_j = cos(phi + 2 pi j/3)/sqrt3, cos 3phi = 3 sqrt3 nx ny nz.
   Axes u = {0, +-1/2}; body diagonal u = {1/sqrt3, -1/(2 sqrt3), -1/(2 sqrt3)}. Band near 0: w = kx ky kz/16 (exactly 0 on kx=0, ky=0, kz=0 planes). No exactly flat band.
   => NOT isotropic at leading order; three cones, speeds depend on direction. Max |u| = 1/sqrt3 (= 2/3 of link speed sqrt3/2).
2. 8-link (old crystal; arrival on the reverse link: D Pi S8, S8=J/4-I): eigenphases are exactly +-arccos(C), C = cos(kx/2)cos(ky/2)cos(kz/2), plus 6 EXACTLY flat bands (3 at 0, 3 at pi; fraction 3/8 each); residual 9e-16. With arrival on the same label (my first attempt) this fails (slip, see below).
   Old law: w^2 = k^2/4 - (kx^2 ky^2 + kx^2 kz^2 + ky^2 kz^2)/48 + O(k^6). No cubic term. c = 1/2 axis/tick = |s|/sqrt3 (link speed / sqrt3).
3. Body, 4-link: exact law  2 sin(2E - th) + 2 Im(a e1 e^{iE}) + sin th * 2(cos kx + cos ky + cos kz) = 0, a = 3/4 - e^{-2 i th}/4, e1 = 4C - 4iS (resid 8e-15).
   Spectrum at k=0: -th (single) and pi+th (x3). cos E = cos th * C FAILS (residual up to 0.8-1). Single band: E = -th + (tan th/8) k^2 (sympy, isotropic at that order): a nonrelativistic band with 1/(2M) = tan(th)/8, no partner at +th, no E^2 = m^2 + c^2 k^2. The pi+th cluster is the same three cones as for th=0 (offsets identical to 1e-9 at th=0.3, 0.8), so th gives the cone no mass.
   Body, 8-link (with Pi): cos E = cos th * C exact (resid 3e-16); E^2 = th^2 + (th cot th/4) k^2 (c^2 -> 1/4 as th -> 0); so m = th, c = (1/2) sqrt(th cot th).
4. Spin 3-shift walk U = e^{i kz sz} e^{i ky sy} e^{i kx sx} (step h per axis; h=1/2 in M units): cos E = cx cy cz - sx sy sz (resid 4e-16).
   E^2 = h^2 k^2 + 2 h^3 kx ky kz - (h^4/3)(kx^2 ky^2 + kx^2 kz^2 + ky^2 kz^2) + O(k^6). Isotropic cone at leading order, c = h; h = 1/2 gives c = 1/2 axis/tick again; its quartic = old scalar law's quartic, plus an odd handed cubic term (parity-odd, QUA-127-like).
   Support per tick: weight on corner (e1,e2,e3) = |<e1 x|psi>|^2/4 for ALL 8 corners (independent of e2,e3; checked), so NOT supported on the four tetrahedral links. It needs both tetrahedra forward in time = the old 8-link net, not M.
   Coin scan on the 4 tetrahedral links (Grover, -Grover, Hadamard4, Fourier4, Fourier4*, Had*diag): none gives an isotropic cone at k=0 (Grover/-Grover/Hadamard: cubic-type clusters; Had*diag gapped). Scan is tiny, not exhaustive.

## Dictionary (by hand)
M metric: n_i.n_i = 0 means time part norm^2 -3/4 = space norm^2 |s|^2 = 3/4. Per tick: proper time sqrt3/2, space |s| = sqrt3/2: link speed c_M = 1.
Net wave: c_net = |s|/sqrt3 = 1/2 axis/tick (the axis component of one tick's displacement), so c_net/c_M = 1/sqrt3 in M's metric.
Old crystal: light runs at (N/L) c_net with N/L = cos(th) <= 1 (BOD-032/033/034), so light <= c_net; reaching c_M needs N/L = sqrt3 > 1, impossible. "Three thirds per tick, one axis step each": one tick = (+-1,+-1,+-1) in axis steps (diagonal), but x only advances in the x third, so a wave along x moves 1 axis step per tick, not per third.
So one light speed equal to the null links' own: NO for scalar 8-link, the spin walk, and the 4-link walk (best case 2/3 of c_M on one cone along a link diagonal, 1/sqrt3 c_M on axes).

## Slips / failures stated plainly
- First 8-link attempt arrived on the same label: no match to cos w = C (residual 2.2). Arrival on the reverse link (sent along j arrives on -j: a line is two opposite links) fixes it. The 4-link directed walk has no reverse link in M, so there it is the same label; this difference is a modelling choice I made, flagged.
- Prediction 3 wrong in detail: I expected a different quartic; there is no relativistic mass band at all (single band -th, nonrelativistic).
- Prediction 4: I missed the cubic handed term in E^2 until I printed it; leading isotropy and 8-corner support as predicted.
- Prediction 1 (anisotropic at leading order) held; the brief's expectation of isotropy fails.
- sympy acos series and sp.im were slow; replaced by u-series and explicit real/imag parts.

## Limits
No Lean. 4-link walk uses the Grover coin (the old rule for q=4), no other coin proven worse. Weyl walk compared with Bialynicki-Birula's lattice Weyl only from memory (not checked against the paper). Group velocities of the three cones not computed beyond the phase speed u(n)=w/|k| (radial group velocity equals u by homogeneity). Nothing registered.

## Slip: file location
Both scripts wrote results.json / results_dirac.json relative to the cwd (repo root). The repo root already had an untracked results.json (git status at start: "?? results.json") from before this run; my run overwrote it, and its old content is lost (untracked, so not in git). My files are now moved to sims/run1615/. Whoever owned the old root results.json should regenerate it.
