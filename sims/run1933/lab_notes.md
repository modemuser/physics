# Run 1933: the ladder of a one-electron atom on the BCC net (predictions written before the runs)

new: against CRY-1246 (two equal-footing walkers, boxes to 24, no hydrogenic ratio resolved), CRY-1202/1204 (kernel only, binding untested), QUA-108 (first atom, parked, "nothing checked"): the first hydrogenic LADDER on the net: a light walker with the walk's own dispersion bound to a fixed heavy site by -g K(r), boxes to L = 192 (1.77 million sites), three Bohr radii 4, 6, 8: states 1s, 2s, 2p, 3s, 3p, 3d found and labelled by cubic irreps; the lattice shifts of s states; virial and <r> as functions of a_B. The infinite-net kernel K_inf is rebuilt here from a 256^3 box with the background term fitted out (this replaces CRY-1246's periodic kernel + Madelung offset).
reproduced: K(0) = G0/2: fitted K_inf(0) = 0.6966035 against G0/2 = 0.6966020 (G0 = Gamma(1/4)^4/(4 pi^3)); K(0) - K(nn) = 1/2 to 4e-9 (Poisson at the origin); 4 pi r K/4 -> 1 within 0.1% at r = 17 and 52 (1/(pi r), CRY-1204); cubic multiplicities 1, 3, 2, 3 (A1g, T1u, Eg, T2g); m_eff = tan m: omega - m = k^2/(2 tan m) at k = 0.05 to 0.1%; hand check of cos(omega) = cos m cos(phi) is src/python/physics/walk.py's (CRY-623/726), not re-derived here.

## Searched first
`registry.py find hydrogen levels ladder`: QUA-108 (first atom, parked/open, "nothing checked"), BOT-153 and others; CRY-1246 (two equal-footing walkers, reduced mass 1/2, nothing hydrogenic resolved: boxes to 24 only, 1 : 0.39 : 0.07 after Madelung); CRY-1202/1204 (kernel K -> 1/(pi r)). No record has a light body of mass angle m on a FIXED heavy site with the walk's own dispersion and a ladder at a_B 4 to 8.

## Set-up (what is tested and why)
Light body: H0(k) = omega(k) - m, cos omega = cos m cos phi, cos phi = cx cy cz (src/python/physics/walk.py, CRY-623/726), applied by FFT on the Z^3 box restricted to the BCC sublattice x=y=z mod 2 (as in CRY-1246). Heavy body fixed at the origin. V(r) = -g (K_L(r) + Delta_L), K_L the exact periodic lattice Green function of 2 lambda = 2(1 - cx cy cz), Delta_L = K_inf(0) - K_L(0), K_inf(0) = G0/2 (Madelung offset: V matches the infinite net at the origin, threshold at E = 0). Slow motion: omega - m ~ k^2/(2 m_eff), m_eff = tan m (derived by hand: cos omega = cos m (1 - k^2/2)). Take m = pi/4 so m_eff = 1; Bohr radius a_B = pi/(m_eff g); a_B = 4, 6, 8 -> g = pi/a_B.
Hydrogenic law (continuum): E_n = -m_eff alpha^2/(2 n^2), alpha = g/pi.

## Predictions (before running)
1. 1s within 2% of -m alpha^2/2 for a_B = 4 at L >= 64; larger deviation for a_B = 8 (lattice smaller effect but box effects larger).
2. E_2/E_1 -> 1/4 within about 5% on the largest box for a_B = 4; E_3/E_1 within 10% only for a_B = 4 on L = 96, otherwise box-distorted (n = 3 <r> ~ 10 a_B > L/2).
3. Degeneracies: 1, then 1 + 3 split by the lattice, then 1 + 3 + (E+T2 = 5).
4. 2s above 2p (the net's K(0) is finite, weaker than 1/(pi r) at the core, so s states are pushed up); splitting / |E_1| ~ c/a_B^2.
5. Virial <T> = -<V>/2 to within a few percent (lattice breaks scale invariance).
6. Fine structure (item 6): not attempted in this run unless said below.

## Tested (how)
run.py L aB: one script per (a_B, L). H = H0 + V on the L^3/4 sites x=y=z mod 2 of the periodic Z^3 box (BCC net, hops (+-1,+-1,+-1)); H0 by rfftn with symbol arccos(cos m cx cy cz) - m, m = pi/4 (m_eff = 1); V(r) = -g K_inf(r_minimum-image), K_inf from a 256^3 box (K_L2 + c + b r^2 fitted to 1/(pi r) on 12 <= r <= 38: b = -4e-8, c = 0.00353, fit residual 9e-5), 1/(pi r) beyond r = 40; g = pi/a_B. Hermiticity |a.Hb - b.Ha|/|a.Hb| < 3e-13 (all runs). eigsh(which='SA', k = 18, ncv = 60, tol 1e-9) for L <= 128 (L = 192 at a_B = 4 too); for L = 192 at a_B = 6, 8: k = 8, ncv = 30 (memory), so degenerate copies may be missing there (a_B = 6: the T1u comes out as 2 of 3 copies). Irreps by character of the 24 proper rotations (E, C3, C2, C4, C2') plus inversion on each degenerate cluster. Raw: res_L*_a*.json, tables.md (every level of every run), named.md (named states).
Put in: g (one number, stands for alpha); the heavy site fixed; opposite bit attracts (CRY-1246); the light walker's mass angle m = pi/4; the kernel -g K (K -> 1/(pi r) is CRY-1204's). The net's own: three directions, K, the dispersion.

## Results (E in units of the continuum E_1c = -m_eff alpha^2/2, alpha = g/pi; L = 192 unless noted)
| a_B | g | 1s | 2s | 2p (x3) | 3s | 3p | 3d Eg (x2) | 3d T2g (x3) | virial T/(-V/2) | <r>_1s / a_B |
|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 0.785 | 1.5013 | 0.3190 | 0.2537 | 0.1316 (n.c.) | 0.1123 (n.c.) | 0.1120 | 0.1116 | 1.370 | 0.902 |
| 6 | 0.524 | 1.1379 | 0.2696 | 0.2516 | - | - | - | - | 1.145 | 1.294 |
| 8 | 0.393 | 1.0650 | 0.2617 (n.c.) | 0.2501 | - | - | - | - | 1.070 | 1.398 |
Hydrogen: 1, 0.25, 0.25, 0.1111 each, virial 1, <r>/a_B = 1.5. n.c. = box not converged. Box dependence at a_B = 4: 1s identical to 6 digits for L >= 64; 2s, 2p identical to 1e-4 for L >= 128 (2p/E1c: 0.2075, 0.2417, 0.2530, 0.2537, 0.2537 at L = 48, 64, 96, 128, 192); n = 3 needs L = 192: 3d T2g 0.0171, 0.0928, 0.1079, 0.1116 at L = 64, 96, 128, 192 (increments 0.0151, 0.0037: limit about 0.1120 +- 0.0005); 3p still moving (0.0929, 0.1064, 0.1123; limit 0.113 to 0.116, not pinned). a_B = 6: 2p 0.2391, 0.2496, 0.2516 at L = 96, 128, 192; a_B = 8: 2p 0.2026, 0.2382, 0.2501 at L = 96, 128, 192 (still rising).
Degeneracies found at a_B = 4, L = 192: n = 1: 1 (A1g); n = 2: 1 + 3 (A1g + T1u), split; n = 3: 1 + 3 + 2 + 3 = 9 (A1g + T1u + Eg + T2g) complete. 2s/2p/3p/3d splittings at a_B = 4 (E units): 2s below 2p by 2.04e-3 (0.065 E1c); at a_B = 6 by 2.5e-4 (0.018 E1c); at a_B = 8 by 9e-5 (0.012 E1c, box-limited); 4 to 6 scales as a_B^-3.1. n = 3, a_B = 4: 3s -0.004111, 3p -0.003510, 3d(Eg) -0.003499, 3d(T2g) -0.003488: cubic splitting Eg - T2g = 1.1e-5 (0.3% of the level; box-contaminated at that size).
Ratios free of the s-core: E(3d)/E(2p) = 0.4407 against 4/9 = 0.4444 (-0.8%); E(3p)/E(2p) = 0.4426 (-0.4%, 3p not converged); Balmer-alpha-like line 3d -> 2p over the binding of 2p: 0.5593 against 5/9 = 0.5556 (+0.7%). Absolute: E(2p)/E1c = 1.015, 1.006, 1.000 (a_B = 4, 6, 8); E(3d)/E1c = 1.007 at a_B = 4.
Lines (from the computed levels, a_B = 4, L = 192): 2p -> 1s 0.038988; 3p -> 1s 0.043407; ratio 0.8982 against 27/32 = 0.8438 (+6.4%); 3d -> 2p 0.004430; over 2p -> 1s: 0.1136 against 5/27 = 0.1852 (-39%). Because the 1s level is lattice-shifted by 50% at a_B = 4 (14% at 6, 6.5% at 8) the Lyman lines are NOT hydrogenic here; the lines that do not touch 1s are (3d->2p above).
1s shift delta = E_1s/E_1c - 1: 0.501, 0.138, 0.065: falls like a_B^-3.2 (4 to 6) and a_B^-2.6 (6 to 8), i.e. relative to the level close to (lattice/a_B)^2 to ^3; virial deviation 0.370, 0.145, 0.070 (a_B^-2.3, -2.5); <r> deficit 0.598, 0.206, 0.102. The 2s shift: +27.6%, +7.8%, <= +4.7% (n.c.). The 2p shift +1.5%, +0.6%, ~0.
Fine structure (item 6): NOT DONE. (Needs the 16-component walk with mass on 10^5 to 10^6 sites; not started.) Note for the reader: alpha = g/pi = 0.25, 0.167, 0.125, so the relativistic correction alpha^2 = 6%, 2.8%, 1.6% of a level is of the size of the 2p residuals above; the run does not separate it from the lattice effect.

## Predictions scored
1. 1s within 2% at a_B = 4: FAILED (+50%); +14% at 6, +6.5% at 8. The lattice (a_B = 2.5 site spacings; K finite at the source) and the walk's dispersion deepen the 1s; converging to the Bohr value as a_B grows.
2. E_2/E_1 within 5%: ratio to the lattice 1s: FAILED (0.169 against 0.25: because the 1s moved); ratio to the continuum value: 2p +1.5% (kept). n = 3 on L = 96: FAILED (needs 192, the n = 3 state reaches r ~ 45 to 80); on L = 192: 3d within 0.6%.
3. Degeneracies 1; 1+3; 1+3+5: kept (5 = Eg + T2g, split 0.3%).
4. 2s above 2p: FAILED, wrong sign: 2s lies BELOW 2p (the lattice core is more attractive than 1/(pi r), not less, for this body); size and scaling a_B^-3 not far from the guess.
5. Virial within a few percent: FAILED at a_B = 4 (37%), 14%, 7%: the deviation falls like a_B^-2.4 toward 1.

## Slips and limits
- First attempt (kernel from the periodic box with a Madelung offset, as in CRY-1246) gave a 1s that moved by 30% between L = 32 and 64: the periodic background potential distorts the levels; replaced by K_inf (above). Early runs discarded (res files rewritten).
- Memory: the two L = 192 runs of a_B = 6, 8 ran together at 1.4 GB each (2.8 GB in all, above the 2 GB asked); the a_B = 4 run took 620 s (over the 10 minutes).
- Naming of states in named.md is by rule (order of irreps) and is wrong for unconverged boxes; the tables in this file were read by hand; tables.md lists every level with irrep.
- The "heavy" body is a single site of unit charge: the kernel is that of a site (finite K(0)), not of a point; the 1s shift is of that origin.
- Nothing here says what g is. No spin, no fine structure, no Lamb-type or hyperfine splitting; one light walker; no proton structure; no electron mass in units.
- Extrapolations in L are by the visible increments only (3 to 4 box sizes); errors given are guides.
